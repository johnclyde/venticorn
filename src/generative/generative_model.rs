//! Local token models own their tokenizer and session as a pair.
use super::tactics_model::sample;
use ort::{session::Session, tensor::TensorElementType};
use std::{error::Error, fs, path::Path};
use tokenizers::Tokenizer;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(serde::Deserialize)]
struct Config {
    context_length: usize,
    vocab_size: usize,
    #[serde(default)]
    n_layers: usize,
    #[serde(default)]
    n_heads: usize,
    #[serde(default)]
    head_dim: usize,
}

pub struct GenerativeModel {
    session: Session,
    tokenizer: Tokenizer,
    config: Config,
    cache_names: Vec<(String, String)>,
}

impl GenerativeModel {
    pub fn load(dir: impl AsRef<Path>) -> Result<Self> {
        let dir = dir.as_ref();
        let config: Config = serde_json::from_slice(&fs::read(dir.join("config.json"))?)?;
        if !(1..=65536).contains(&config.context_length)
            || !(1..=i32::MAX as usize).contains(&config.vocab_size)
        {
            return Err("invalid context length or vocabulary size".into());
        }
        let tokenizer =
            Tokenizer::from_file(dir.join("tokenizer.json")).map_err(|e| e.to_string())?;
        if tokenizer
            .get_vocab(true)
            .values()
            .any(|&id| id as usize >= config.vocab_size)
        {
            return Err("vocabulary exceeds model output".into());
        }
        crate::ort_utils::initialize_runtime()?;
        let session = Session::builder()?
            .with_intra_threads(1)?
            .commit_from_file(dir.join("model.onnx"))?;
        if session.inputs.len() > 1 {
            let names = cache_layout(&config, &session)?;
            return Ok(Self {
                session,
                tokenizer,
                config,
                cache_names: names,
            });
        }
        let ([input], [output]) = (session.inputs.as_slice(), session.outputs.as_slice()) else {
            return Err("expected token and logits tensors".into());
        };
        let n = config.context_length as i64;
        if input.input_type.tensor_type() != Some(TensorElementType::Int64)
            || output.output_type.tensor_type() != Some(TensorElementType::Float32)
            || !matches!(input.input_type.tensor_dimensions().map(Vec::as_slice),Some([1|-1,l]) if *l==n || *l == -1)
            || !matches!(output.output_type.tensor_dimensions().map(Vec::as_slice),Some([1|-1,l,v]) if (*l==n || *l == -1) && *v==config.vocab_size as i64)
        {
            return Err("unexpected model token or logit shape".into());
        }
        Ok(Self {
            session,
            tokenizer,
            config,
            cache_names: vec![],
        })
    }
    pub fn encode(&self, text: &str) -> Result<Vec<u32>> {
        let tokens = self
            .tokenizer
            .encode(text, false)
            .map_err(|e| e.to_string())?;
        Ok(tokens.get_ids().to_vec())
    }
    pub fn decode(&self, ids: &[u32]) -> Result<String> {
        if ids
            .iter()
            .any(|&id| self.tokenizer.id_to_token(id).is_none())
        {
            return Err("unknown token id".into());
        }
        self.tokenizer
            .decode(ids, true)
            .map_err(|e| e.to_string().into())
    }
    fn infer(&self, ids: &[u32]) -> Result<Vec<f32>> {
        let n = self.config.context_length;
        let recent = &ids[ids.len().saturating_sub(n)..];
        if recent.is_empty() {
            return Err("empty model prompt".into());
        }
        let mut input = ndarray::Array2::<i64>::zeros((1, n));
        for (v, &id) in input.iter_mut().zip(recent) {
            *v = i64::from(id);
        }
        let out = self.session.run(ort::inputs![input]?)?;
        let logits = out[0].try_extract_tensor::<f32>()?;
        if logits.shape() != [1, n, self.config.vocab_size] {
            return Err("unexpected logits shape".into());
        }
        Ok(logits.slice(ndarray::s![0, recent.len() - 1, ..]).to_vec())
    }
    pub fn generate(&self, prompt: &str, count: usize, temperature: f32) -> Result<String> {
        self.continue_text(prompt, count, temperature, false)
    }

    /// Return at most one line, even when a token straddles the delimiter.
    pub fn generate_line(&self, prompt: &str, count: usize, temperature: f32) -> Result<String> {
        self.continue_text(prompt, count, temperature, true)
    }
    fn continue_text(
        &self,
        prompt: &str,
        count: usize,
        temperature: f32,
        line: bool,
    ) -> Result<String> {
        self.start(prompt)?
            .generate(count, temperature, line, || false)
    }
    pub fn context_length(&self) -> usize {
        self.config.context_length
    }
    pub fn start(&self, prompt: &str) -> Result<Generation<'_>> {
        self.start_with_reserve(prompt, 0, || false)?
            .ok_or_else(|| "generation interrupted".into())
    }

    /// Retain the most recent prompt tokens and at least one seed token.
    pub(super) fn start_with_reserve(
        &self,
        prompt: &str,
        reserve: usize,
        mut stop: impl FnMut() -> bool,
    ) -> Result<Option<Generation<'_>>> {
        let ids = self.encode(prompt)?;
        if ids.is_empty() {
            return Err("empty model prompt".into());
        }
        let mut state = Generation {
            model: self,
            ids: Vec::new(),
            cache: None,
        };
        let keep = self.context_length().saturating_sub(reserve).max(1);
        for &id in &ids[ids.len().saturating_sub(keep)..] {
            if stop() {
                return Ok(None);
            }
            state.advance(id)?;
        }
        Ok(Some(state))
    }
}

use ort::{
    session::input::SessionInputValue,
    value::{DynValue, Value},
};
use std::sync::Arc;

fn cache_layout(config: &Config, session: &Session) -> Result<Vec<(String, String)>> {
    let count = config
        .n_layers
        .checked_mul(2)
        .ok_or("invalid layer count")?;
    if count == 0
        || count != session.inputs.len() - 1
        || count != session.outputs.len().saturating_sub(1)
        || config.n_heads == 0
        || config.head_dim == 0
    {
        return Err("incompatible key/value cache configuration".into());
    }
    let input = session
        .inputs
        .iter()
        .find(|x| x.name == "input_ids")
        .ok_or("missing input_ids")?;
    let output = session
        .outputs
        .iter()
        .find(|x| x.name == "logits")
        .ok_or("missing logits")?;
    if input.input_type.tensor_type() != Some(TensorElementType::Int64)
        || output.output_type.tensor_type() != Some(TensorElementType::Float32)
    {
        return Err("invalid cached token or logit type".into());
    }
    let mut names = Vec::with_capacity(count);
    for i in 0..config.n_layers {
        for field in ["key", "value"] {
            let past = format!("past_key_values.{i}.{field}");
            let present = format!("present_key_values.{i}.{field}");
            let a = &session
                .inputs
                .iter()
                .find(|x| x.name == past)
                .ok_or("missing past tensor")?
                .input_type;
            let b = &session
                .outputs
                .iter()
                .find(|x| x.name == present)
                .ok_or("missing present tensor")?
                .output_type;
            for ty in [a, b] {
                let dims = ty.tensor_dimensions().ok_or("missing cache shape")?;
                if ty.tensor_type() != Some(TensorElementType::Float32)
                    || dims.len() != 4
                    || !matches!(dims[0], 1 | -1)
                    || dims[1] != config.n_heads as i64
                    || dims[3] != config.head_dim as i64
                {
                    return Err("invalid cache tensor shape or type".into());
                }
            }
            names.push((past, present));
        }
    }
    Ok(names)
}

struct Cache {
    tensors: Vec<DynValue>,
    scores: Vec<f32>,
}

/// A branch owns its history. Sibling attempts share immutable runtime tensors.
#[derive(Clone)]
pub struct Generation<'a> {
    model: &'a GenerativeModel,
    ids: Vec<u32>,
    cache: Option<Arc<Cache>>,
}

impl Generation<'_> {
    fn advance(&mut self, id: u32) -> Result<()> {
        let m = self.model;
        let config = &m.config;
        if id as usize >= config.vocab_size {
            return Err("out of range token".into());
        }
        if self.ids.len() == config.context_length {
            if m.cache_names.is_empty() {
                self.ids.remove(0);
            } else {
                // Rebuild positional state when the oldest token falls out.
                let old = std::mem::take(&mut self.ids);
                self.cache = None;
                for &prior in &old[1..] {
                    self.advance(prior)?;
                }
            }
        }
        if !m.cache_names.is_empty() {
            let mut inputs: Vec<(&str, SessionInputValue)> =
                Vec::with_capacity(1 + m.cache_names.len());
            inputs.push((
                "input_ids",
                Value::from_array(ndarray::arr2(&[[i64::from(id)]]))?.into(),
            ));
            for (i, (past, _)) in m.cache_names.iter().enumerate() {
                let tensor = if let Some(cache) = &self.cache {
                    cache.tensors[i].view().into()
                } else {
                    Value::from_array(ndarray::Array4::<f32>::zeros((
                        1,
                        config.n_heads,
                        0,
                        config.head_dim,
                    )))?
                    .into()
                };
                inputs.push((past, tensor));
            }
            let mut out = m.session.run(inputs)?;
            let logits = out
                .get("logits")
                .ok_or("missing logits")?
                .try_extract_tensor::<f32>()?;
            if logits.shape() != [1, 1, config.vocab_size]
                && logits.shape() != [1, config.vocab_size]
            {
                return Err("invalid next-token logits".into());
            }
            let scores = logits.iter().copied().collect();
            let mut tensors = Vec::with_capacity(m.cache_names.len());
            for (_, present) in &m.cache_names {
                let tensor = out.remove(present).ok_or("missing updated cache")?;
                if tensor.try_extract_tensor::<f32>()?.shape()
                    != [1, config.n_heads, self.ids.len() + 1, config.head_dim]
                {
                    return Err("incorrect cache length".into());
                }
                tensors.push(tensor);
            }
            self.cache = Some(Arc::new(Cache { tensors, scores }));
        }
        self.ids.push(id);
        Ok(())
    }
    pub fn generate(
        &mut self,
        count: usize,
        temperature: f32,
        line: bool,
        mut stop: impl FnMut() -> bool,
    ) -> Result<String> {
        let mut ids = Vec::new();
        let mut rng = rand::thread_rng();
        for _ in 0..count {
            if stop() {
                return Err("generation interrupted".into());
            }
            let full;
            let scores = if let Some(c) = &self.cache {
                &c.scores
            } else {
                full = self.model.infer(&self.ids)?;
                &full
            };
            let id = sample(scores, temperature, &mut rng)? as u32;
            if self.model.tokenizer.id_to_token(id).is_none() {
                return Err("unknown token id".into());
            }
            self.advance(id)?;
            ids.push(id);
            if line {
                let text = self.model.decode(&ids)?;
                if let Some((first, _)) = text.split_once('\n') {
                    return Ok(first.trim_end_matches('\r').to_owned());
                }
            }
        }
        self.model.decode(&ids)
    }
}
