//! Load an optional byte-level tactics model. Its output is never proof evidence.
use ort::session::Session;
use ort::tensor::TensorElementType;
use std::{error::Error, path::Path};

pub struct TacticsModel {
    session: Session,
    context_length: usize,
}

impl TacticsModel {
    /// Require one int64 token input and a distribution over bytes at each position.
    pub fn load(path: impl AsRef<Path>) -> Result<Self, Box<dyn Error>> {
        crate::ort_utils::initialize_runtime()?;
        let session = Session::builder()?
            .with_intra_threads(1)?
            .commit_from_file(path)?;
        let [input] = session.inputs.as_slice() else {
            return Err("expected one token input".into());
        };
        let [output] = session.outputs.as_slice() else {
            return Err("expected one logits output".into());
        };
        let shape = input
            .input_type
            .tensor_dimensions()
            .ok_or("expected token tensor")?;
        let logits = output
            .output_type
            .tensor_dimensions()
            .ok_or("expected logits tensor")?;
        if input.input_type.tensor_type() != Some(TensorElementType::Int64)
            || output.output_type.tensor_type() != Some(TensorElementType::Float32)
            || shape.len() != 2
            || !matches!(shape[0], -1 | 1)
            || !(1..=65536).contains(&shape[1])
            || logits.len() != 3
            || !matches!(logits[0], -1 | 1)
            || (logits[1] != -1 && logits[1] != shape[1])
            || logits[2] != 256
        {
            return Err("expected [1, context] tokens and [1, context, 256] logits".into());
        }
        let context_length = shape[1] as usize;
        Ok(Self {
            session,
            context_length,
        })
    }

    pub fn context_length(&self) -> usize {
        self.context_length
    }

    /// Next-byte scores at the last real position, never a padding row.
    pub fn infer(&self, prompt: &[u8]) -> Result<Vec<f32>, Box<dyn Error>> {
        let (tokens, row) = window(prompt, self.context_length)?;
        let input = ndarray::Array2::from_shape_vec((1, self.context_length), tokens)?;
        let output = self.session.run(ort::inputs![input]?)?;
        let logits = output[0].try_extract_tensor::<f32>()?;
        if logits.shape() != [1, self.context_length, 256] {
            return Err("unexpected logits shape".into());
        }
        Ok(logits.slice(ndarray::s![0, row, ..]).to_vec())
    }

    /// Return just the continuation. Preserve raw bytes across UTF-8 boundaries.
    pub fn generate(
        &self,
        prompt: &[u8],
        count: usize,
        temperature: f32,
    ) -> Result<Vec<u8>, Box<dyn Error>> {
        let mut bytes = prompt.to_vec();
        let mut rng = rand::thread_rng();
        for _ in 0..count {
            let logits = self.infer(&bytes)?;
            bytes.push(sample(&logits, temperature, &mut rng)? as u8);
        }
        Ok(bytes.split_off(prompt.len()))
    }
}

fn window(prompt: &[u8], length: usize) -> Result<(Vec<i64>, usize), Box<dyn Error>> {
    if prompt.is_empty() || length == 0 {
        return Err("expected a nonempty prompt and context".into());
    }
    let recent = &prompt[prompt.len().saturating_sub(length)..];
    let mut tokens = vec![0; length];
    for (token, byte) in tokens.iter_mut().zip(recent) {
        *token = i64::from(*byte);
    }
    Ok((tokens, recent.len() - 1))
}

pub(super) fn sample(
    logits: &[f32],
    temperature: f32,
    rng: &mut impl rand::Rng,
) -> Result<usize, Box<dyn Error>> {
    use rand::distributions::{Distribution, WeightedIndex};
    if logits.is_empty()
        || logits.iter().any(|x| !x.is_finite())
        || !temperature.is_finite()
        || temperature < 0.0
    {
        return Err("expected finite token scores and a nonnegative temperature".into());
    }
    let (best, &peak) = logits
        .iter()
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(b.1))
        .unwrap();
    if temperature == 0.0 {
        return Ok(best);
    }
    let weights = logits
        .iter()
        .map(|&x| ((x as f64 - peak as f64) / temperature as f64).exp());
    Ok(WeightedIndex::new(weights)?.sample(rng))
}

#[test]
fn sample_the_newest_bytes_and_reject_invalid_scores() {
    let mut rng = rand::thread_rng();
    assert_eq!(window("é".as_bytes(), 3).unwrap(), (vec![195, 169, 0], 1));
    assert_eq!(window(b"abcdef", 3).unwrap(), (vec![100, 101, 102], 2));
    assert!(window(b"", 2).is_err());
    let mut scores = vec![-1000.0; 256];
    scores[137] = 1000.0;
    assert_eq!(sample(&scores, 0.0, &mut rng).unwrap(), 137);
    assert_eq!(sample(&scores, 1.0, &mut rng).unwrap(), 137);
    assert!(sample(&scores, -1.0, &mut rng).is_err());
    let mut large = vec![0.0; 1200];
    large[999] = 9.0;
    assert_eq!(sample(&large, 0.0, &mut rng).unwrap(), 999);
    assert!(sample(&[], 1.0, &mut rng).is_err());
    scores[1] = f32::NAN;
    assert!(sample(&scores, 1.0, &mut rng).is_err());
}

#[test]
fn the_clause_scorer_is_not_a_tactics_model() {
    assert!(TacticsModel::load(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/files/models/model-2024-09-25-15-33-10.onnx"
    ))
    .is_err());
}
