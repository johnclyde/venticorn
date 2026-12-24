//! Shared CPU runtime for scoring and optional text generation.
use ort::execution_providers::CPUExecutionProvider;
use std::error::Error;
use std::sync::OnceLock;
static ORT_INIT: OnceLock<Result<(), String>> = OnceLock::new();

pub(crate) fn initialize_runtime() -> Result<(), Box<dyn Error>> {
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
