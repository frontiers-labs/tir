use crate::node::Table;
use crate::types::{Error, TableId};

/// Builder for a multi-table [`Database`].
#[derive(Default)]
pub struct DatabaseBuilder {
    tables: Vec<Table>,
}

impl DatabaseBuilder {
    /// Creates an empty builder.
    pub fn new() -> Self {
        Self { tables: Vec::new() }
    }

    /// Registers a [`Table`] and returns its dense [`TableId`].
    pub fn add_table(&mut self, table: Table) -> TableId {
        let id = TableId(self.tables.len() as u32);
        self.tables.push(table);
        id
    }

    /// Builds the [`Database`].
    pub fn build(self) -> Database {
        Database {
            tables: self.tables,
        }
    }
}

/// Thin registry of per-sort [`Table`]s owned by a VM or compiler pass.
///
/// Operations on tables live as free functions in [`crate::ops`].
#[derive(Default)]
pub struct Database {
    tables: Vec<Table>,
}

impl Database {
    /// Creates a new [`DatabaseBuilder`].
    pub fn builder() -> DatabaseBuilder {
        DatabaseBuilder::new()
    }

    /// Number of registered tables.
    #[inline]
    pub fn len(&self) -> usize {
        self.tables.len()
    }

    /// Returns `true` if no tables are registered.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tables.is_empty()
    }

    /// Returns an immutable reference to `table`.
    pub fn table(&self, table: TableId) -> Result<&Table, Error> {
        self.tables
            .get(table.0 as usize)
            .ok_or(Error::UnknownTable(table))
    }

    /// Returns a mutable reference to `table` for passing into [`crate::ops`] free functions.
    pub fn table_mut(&mut self, table: TableId) -> Result<&mut Table, Error> {
        self.tables
            .get_mut(table.0 as usize)
            .ok_or(Error::UnknownTable(table))
    }
}
