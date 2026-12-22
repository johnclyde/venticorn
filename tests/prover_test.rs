// Modified for Venticorn.
#[path = "support/proof.rs"]
mod proof;

use self::proof::*;
use venticorn::project::Project;
use venticorn::prover::Outcome;

// Keep both groups in one integration target so they share the same proof fixtures.
#[path = "prover/core.rs"]
mod core;
#[path = "prover/language.rs"]
mod language;
