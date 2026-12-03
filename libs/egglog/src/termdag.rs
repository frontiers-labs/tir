// Copyright (c) 2025 egraphs-good
// SPDX-License-Identifier: MIT
// Adapted from egglog 4b5686be, src/termdag.rs. See libs/egglog/LICENSE-MIT.

use std::cmp::Ordering;
use std::collections::HashMap;

use tir_adt::FxBuildHasher;

use crate::Literal;

pub type TermId = usize;

/// An extracted term node whose children index into a [`TermDag`].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    Lit(Literal),
    Var(String),
    App(String, Vec<TermId>),
}

/// A hash-consing arena of [`Term`]s.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct TermDag {
    nodes: Vec<Term>,
    ids: HashMap<Term, TermId, FxBuildHasher>,
}

impl TermDag {
    pub fn get(&self, id: TermId) -> &Term {
        &self.nodes[id]
    }

    pub fn ast_cmp(&self, a: TermId, b: TermId) -> Ordering {
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            if a == b {
                continue;
            }
            let order = match (self.get(a), self.get(b)) {
                (Term::Lit(x), Term::Lit(y)) => x.cmp(y),
                (Term::Lit(_), _) => Ordering::Less,
                (_, Term::Lit(_)) => Ordering::Greater,
                (Term::Var(x), Term::Var(y)) => x.cmp(y),
                (Term::Var(_), _) => Ordering::Less,
                (_, Term::Var(_)) => Ordering::Greater,
                (Term::App(f, xs), Term::App(g, ys)) => {
                    let order = f.cmp(g).then(xs.len().cmp(&ys.len()));
                    if order.is_eq() {
                        work.extend(xs.iter().copied().zip(ys.iter().copied()).rev());
                    }
                    order
                }
            };
            if order.is_ne() {
                return order;
            }
        }
        Ordering::Equal
    }

    pub fn app(&mut self, sym: String, children: Vec<TermId>) -> TermId {
        assert!(
            children.iter().all(|&c| c < self.nodes.len()),
            "children of this dag"
        );
        self.add(Term::App(sym, children))
    }

    pub fn lit(&mut self, lit: Literal) -> TermId {
        self.add(Term::Lit(lit))
    }

    pub fn var(&mut self, sym: String) -> TermId {
        self.add(Term::Var(sym))
    }

    fn add(&mut self, node: Term) -> TermId {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        id
    }
}
