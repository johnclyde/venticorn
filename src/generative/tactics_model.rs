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

    pub fn session(&self) -> &Session {
        &self.session
    }
}

#[test]
fn the_clause_scorer_is_not_a_tactics_model() {
    assert!(TacticsModel::load(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/files/models/model-2024-09-25-15-33-10.onnx"
    ))
    .is_err());
}
