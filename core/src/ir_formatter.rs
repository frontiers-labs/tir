use std::collections::HashMap;
use std::fmt::Write;

use crate::expr::ExprId;
use crate::utils::Rng;
use crate::{BlockId, ValueId};

pub struct IRFormatter<'a> {
    w: &'a mut dyn Write,
    padding: usize,
    new_line: bool,
    region_block_numbers: Vec<HashMap<BlockId, u32>>,
    /// Expression values printed as `#name` because the file defines an alias for
    /// them; see [`print_ir`](crate::print_ir).
    expr_aliases: Vec<(String, ExprId)>,
    /// Set, an unordered region prints one random linearization of its
    /// dependence graph instead of the canonical one; see
    /// [`IRFormatter::shuffle_nodes`].
    shuffle: Option<Rng>,
    type_params: Vec<String>,
}

impl<'a> IRFormatter<'a> {
    pub fn new(w: &'a mut dyn Write) -> Self {
        Self {
            w,
            padding: 0,
            new_line: true,
            region_block_numbers: vec![],
            expr_aliases: vec![],
            shuffle: None,
            type_params: vec![],
        }
    }

    /// The number used to print a value's stable IR identity.
    pub fn value_number(&self, value: ValueId) -> u32 {
        value.number()
    }

    /// Print every unordered region in a random order its dependencies allow,
    /// drawn from `seed`. Parsing the result back assigns ids and insertion
    /// order along that text, so whatever runs on it walks a different order
    /// of the same graph: an oracle for code that must not read either.
    pub fn shuffle_nodes(&mut self, seed: u64) {
        self.shuffle = Some(Rng::new(seed));
    }

    pub(crate) fn shuffle(&mut self) -> Option<&mut Rng> {
        self.shuffle.as_mut()
    }

    /// Name the bound variables of the type terms printed next.
    pub fn set_type_params(&mut self, names: Vec<String>) {
        self.type_params = names;
    }

    pub(crate) fn type_param(&self, index: u32) -> Option<&str> {
        self.type_params.get(index as usize).map(String::as_str)
    }

    pub fn set_expr_aliases(&mut self, aliases: Vec<(String, ExprId)>) {
        self.expr_aliases = aliases;
    }

    pub(crate) fn write_expr_alias(&mut self, value: ExprId) -> Result<bool, std::fmt::Error> {
        let Some(index) = self
            .expr_aliases
            .iter()
            .position(|(_, aliased)| *aliased == value)
        else {
            return Ok(false);
        };
        if self.new_line {
            for _ in 0..self.padding {
                self.w.write_str("  ")?;
            }
        }
        self.new_line = false;
        self.w.write_char('#')?;
        self.w.write_str(&self.expr_aliases[index].0)?;
        Ok(true)
    }

    pub fn push_region_block_numbers(&mut self, numbers: HashMap<BlockId, u32>) {
        self.region_block_numbers.push(numbers);
    }

    pub fn pop_region_block_numbers(&mut self) {
        self.region_block_numbers.pop();
    }

    pub fn region_block_number(&self, block: BlockId) -> u32 {
        self.region_block_numbers
            .last()
            .and_then(|numbers| numbers.get(&block).copied())
            .unwrap_or_else(|| block.number())
    }

    /// Whether the next write opens a line, so a caller can choose between
    /// `{` and ` {`.
    pub fn at_line_start(&self) -> bool {
        self.new_line
    }

    pub fn push(&mut self) {
        self.padding += 1;
    }

    pub fn pop(&mut self) {
        assert_ne!(self.padding, 0);
        self.padding -= 1;
    }

    pub fn writeln<S: AsRef<str>>(&mut self, s: S) -> Result<(), std::fmt::Error> {
        if self.new_line {
            for _ in 0..self.padding {
                self.w.write_str("  ")?;
            }
        }

        self.w.write_str(s.as_ref())?;
        self.new_line = true;
        self.w.write_char('\n')
    }

    pub fn write<S: AsRef<str>>(&mut self, s: S) -> Result<(), std::fmt::Error> {
        if self.new_line {
            for _ in 0..self.padding {
                self.w.write_str("  ")?;
            }
        }

        self.new_line = s.as_ref().ends_with("\n");
        self.w.write_str(s.as_ref())
    }

    pub fn write_fmt(&mut self, args: std::fmt::Arguments<'_>) -> Result<(), std::fmt::Error> {
        if self.new_line {
            for _ in 0..self.padding {
                self.w.write_str("  ")?;
            }
        }

        self.new_line = false;
        self.w.write_fmt(args)
    }
}
