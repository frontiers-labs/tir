use std::fmt;

/// Compiler error returned across Graphlog frontend, checker, lowering, and optimizer stages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error(pub String);

impl std::error::Error for Error {}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<graphlog_core::Error> for Error {
    fn from(e: graphlog_core::Error) -> Self {
        Self(e.to_string())
    }
}
