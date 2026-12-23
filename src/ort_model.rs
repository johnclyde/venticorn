// Modified for Venticorn: embed the default scorer model in the executable.
use std::error::Error;
use std::path::Path;
use std::sync::{Arc, OnceLock};

use ndarray::{Axis, IxDyn};
use ort::execution_providers::CPUExecutionProvider;
use ort::session::builder::GraphOptimizationLevel;
use ort::session::Session;

use crate::features::Features;
use crate::scorer::Scorer;

// The OrtModel uses ort to load an onnx model and uses it to score feature vectors.
pub struct OrtModel {
    // The ONNX model.
    session: Arc<Session>,
}

static ORT_INIT: OnceLock<Result<(), String>> = OnceLock::new();
static BUNDLED: OnceLock<Result<Arc<Session>, String>> = OnceLock::new();

const MODEL_BYTES: &[u8] = include_bytes!("../files/models/model-2024-09-25-15-33-10.onnx");

impl OrtModel {
    fn initialize_runtime() -> Result<(), Box<dyn Error>> {
        ORT_INIT
            .get_or_init(|| {
                ort::init()
                    .with_execution_providers([CPUExecutionProvider::default()
                        .build()
                        .error_on_failure()])
                    .commit()
                    .map(|_| ())
                    .map_err(|e| e.to_string())
            })
            .clone()
            .map_err(Into::into)
    }

    // Loads a model from a specific file, for scorer experiments.
    pub fn load_file(p: impl AsRef<Path>) -> Result<Self, Box<dyn Error>> {
        Self::initialize_runtime()?;
        let session = Session::builder()?
            .with_optimization_level(GraphOptimizationLevel::Level3)?
            .commit_from_file(p)?;
        Ok(OrtModel {
            session: Arc::new(session),
        })
    }

    // Loads the bundled model without depending on the original checkout location.
    pub fn load() -> Result<Self, Box<dyn Error>> {
        let session = BUNDLED
            .get_or_init(|| {
                Self::load_bundled()
                    .map(|model| model.session)
                    .map_err(|e| e.to_string())
            })
            .clone()?;
        Ok(Self { session })
    }

    fn load_bundled() -> Result<Self, Box<dyn Error>> {
        Self::initialize_runtime()?;
        // A verifier may run many searches at once. Keep the small scoring
        // batches on the calling thread instead of creating worker pools.
        let session = Session::builder()?
            .with_intra_threads(1)?
            .with_inter_threads(1)?
            .with_optimization_level(GraphOptimizationLevel::Level3)?
            .commit_from_memory(MODEL_BYTES)?;
        Ok(OrtModel {
            session: Arc::new(session),
        })
    }
}

impl Scorer for OrtModel {
    // This assumes that the model is calculating a probability of the positive class,
    // where the positive class is a step that was actually taken in a proof.
    // There's a lot of unwrapping - it would be nice to handle errors more gracefully.
    fn score(&self, features: &Features) -> Result<f32, Box<dyn Error>> {
        let array = features.to_array().insert_axis(Axis(0));
        let inputs = ort::inputs![array]?;
        let outputs = self.session.run(inputs)?;
        let extracted = outputs[0].try_extract_tensor::<f32>()?;
        let ix = IxDyn(&[0, 0]);
        if let Some(score) = extracted.get(ix) {
            Ok(*score)
        } else {
            Err("No score at [0, 0]. Maybe the model is the wrong shape?".into())
        }
    }

    fn score_batch(&self, features: &[Features]) -> Result<Vec<f32>, Box<dyn Error>> {
        let array = Features::to_array2(features);
        let inputs = ort::inputs![array]?;
        let outputs = self.session.run(inputs)?;
        let extracted = outputs[0].try_extract_tensor::<f32>()?;
        let scores: Vec<f32> = extracted.iter().copied().collect();
        Ok(scores)
    }
}

#[cfg(test)]
mod tests {
    use crate::proof_step::ProofStep;

    use super::*;

    #[test]
    fn test_ort_model_score() {
        let step = ProofStep::mock("c0(c3) = c2");
        let features = Features::new(&step);

        // First ort
        let ort_model = OrtModel::load().unwrap();
        let ort_score = ort_model.score(&features).unwrap();
        assert!(ort_score.is_finite());
    }

    #[test]
    fn bundled_model_matches_file_model() {
        let features = Features::new(&ProofStep::mock("c0(c3) = c2"));
        let bundled = OrtModel::load().unwrap();
        let other = std::thread::spawn(|| OrtModel::load().unwrap())
            .join()
            .unwrap();
        assert!(Arc::ptr_eq(&bundled.session, &other.session));
        let file = OrtModel::load_file(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/files/models/model-2024-09-25-15-33-10.onnx"
        ))
        .unwrap();
        assert!(!Arc::ptr_eq(&bundled.session, &file.session));
        assert_eq!(
            bundled.score(&features).unwrap(),
            file.score(&features).unwrap()
        );
    }

    #[test]
    fn test_ort_model_batch_score() {
        let step1 = ProofStep::mock("c0(c3) = c2");
        let features1 = Features::new(&step1);
        let step2 = ProofStep::mock("c4(c1, c1) = c4(c2, c2)");
        let features2 = Features::new(&step2);
        let ort_model = OrtModel::load().unwrap();

        let score1 = ort_model.score(&features1).unwrap();
        let score2 = ort_model.score(&features2).unwrap();

        // The scores should be different, even up to floating point error
        assert!((score1 - score2).abs() > 1e-6);

        // Recalculate the scores in a batch
        let scores = ort_model.score_batch(&[features1, features2]).unwrap();
        assert_eq!(scores.len(), 2);
        assert!((scores[0] - score1).abs() < 1e-6);
        assert!((scores[1] - score2).abs() < 1e-6);
    }
}
