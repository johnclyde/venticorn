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
}

pub struct TokenModel {
    session: Session,
    tokenizer: Tokenizer,
    config: Config,
}

impl TokenModel {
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
        let mut ids = self.encode(prompt)?;
        let start = ids.len();
        let mut rng = rand::thread_rng();
        for _ in 0..count {
            let scores = self.infer(&ids)?;
            let id = sample(&scores, temperature, &mut rng)? as u32;
            if self.tokenizer.id_to_token(id).is_none() {
                return Err("unknown token id".into());
            }
            ids.push(id);
            if line {
                let text = self.decode(&ids[start..])?;
                if let Some((first, _)) = text.split_once('\n') {
                    return Ok(first.trim_end_matches('\r').to_owned());
                }
            }
        }
        self.decode(&ids[start..])
    }
}
