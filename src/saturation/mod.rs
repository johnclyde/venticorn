// Modified for Venticorn.

pub mod active_set;
pub mod proof;

pub mod dataset;
#[cfg(feature = "onnx")]
pub mod ort_model;
pub mod passive_set;
pub mod score;
pub mod scorer;

pub mod features;
pub mod fingerprint;
pub mod rewrite_tree;

pub mod saturation_prover;
// Existing callers may still import the concrete engine through this path.
pub use saturation_prover as prover;
pub use saturation_prover::Processor as SaturationProver;
pub use saturation_prover::{Outcome, Processor, Prover, ProverParams};
