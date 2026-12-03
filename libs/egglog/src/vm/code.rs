// Compiled rule trie IR: tables, indexes, and primitives are file-local IDs
// mapped to `Database` IDs on load. Registers are bound sequentially.

pub(crate) type Reg = u32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Slice {
    New,
    Old,
    All,
    Any,
}

#[derive(Clone, Copy)]
pub(crate) enum Bind {
    New,
    Same(Reg),
}

pub(crate) fn bind(word: u32) -> Bind {
    if word.is_multiple_of(2) {
        Bind::New
    } else {
        Bind::Same(word / 2)
    }
}

#[derive(Clone)]
pub(crate) enum Step {
    Scan(u32, Slice, Vec<Bind>),
    Lookup(u32, Vec<Reg>, Option<Bind>, Slice),
    Expand(u32, Vec<Reg>, Vec<Bind>, Slice),
    Check(u32, Vec<Reg>, bool),
    Same(Reg, Reg),
    Prim(u32, Vec<Reg>, Bind),
}

#[derive(Clone)]
pub(crate) enum Action {
    Entry(u32, Vec<Reg>),
    Set(u32, Vec<Reg>),
    Union(Reg, Reg),
    Delete(u32, Vec<Reg>),
    Subsume(u32, Vec<Reg>),
    Call(u32, Vec<Reg>),
    Panic(String),
}

#[derive(Clone)]
pub(crate) struct Node {
    pub(crate) step: Step,
    pub(crate) actions: Vec<Action>,
    pub(crate) children: Vec<u32>,
}
