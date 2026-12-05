mod database;
mod node;
/// Free functions operating on [`Table`]s for VM integration and isolated testing.
pub mod ops;
mod trie;
mod types;
mod uf;

pub use database::{Database, DatabaseBuilder};
pub use node::{ExternFn, Partition, Table, TableBuilder};
pub use trie::{ColumnarTrie, SetRepr, TrieLevel};
pub use types::{
    Action, Atom, CtorId, CtorSchema, CustomMergeFn, Error, ExternId, ExtractedArg, ExtractedTerm,
    Guard, MergePolicy, Pattern, RowId, SaturateReport, TOMBSTONE, TableId, Term, Type, Variance,
};
pub use uf::UnionFind;
