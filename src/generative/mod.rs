//! Text and training data produced from checked proof contexts.
pub mod goal_context;
pub mod training_data_writer;

#[cfg(feature = "onnx")]
pub mod tactics_model;
