//! Evaluate source expressions using one lexical environment and its project.
use crate::acorn_type::AcornType;
use crate::binding_map::BindingMap;
use crate::compilation;
use crate::expression::Expression;
use crate::project::Project;

pub struct Evaluator<'a> {
    bindings: &'a BindingMap,
    project: &'a Project,
}

impl<'a> Evaluator<'a> {
    pub fn new(bindings: &'a BindingMap, project: &'a Project) -> Self {
        Self { bindings, project }
    }

    pub fn evaluate_type(&self, expression: &Expression) -> compilation::Result<AcornType> {
        self.bindings.evaluate_type(self.project, expression)
    }
}
