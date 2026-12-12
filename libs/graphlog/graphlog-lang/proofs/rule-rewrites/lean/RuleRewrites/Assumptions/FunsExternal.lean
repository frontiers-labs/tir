module

@[expose] public section

/-- The external Graphlog core constant type used by the optimizer. -/
inductive graphlog_core.bytecode.ConstVal where
  | Raw (value : UInt32)
  | IntPool (index : UInt32)
  | StrPool (index : UInt32)
  | ScalarOptionNone
  | ScalarOptionSome (value : UInt32)
  | NodeOptionNone
  | EmptyNodeList
  | ExternSlot (slot : UInt32)
