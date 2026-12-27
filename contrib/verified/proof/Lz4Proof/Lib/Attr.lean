import Lean

/-!
# Simp sets of the proofs
-/

/-- Lemmas that give the integer of an offset expression (sizes of types, offsets). -/
register_simp_attr step_ofs_simp

/-- The definitions of sets of locations (`rng`, the locations that a function changes). The
tactics that compare sets of locations unfold them. -/
register_simp_attr step_fp_simp

/-- Frame lemmas: a fact about a memory stays true in a later memory. The explicit arguments of
such a lemma are, in this sequence: the link between the two memories, the proof that the
first memory is well formed, the fact, and then the conditions on the locations of the fact. -/
register_label_attr mem_frame

/-- Lemmas that give `b < m.nextblock` (the block is valid) from a fact about the memory `m`.
The explicit arguments are the proof that the memory is well formed, and then the fact. -/
register_label_attr mem_valid
