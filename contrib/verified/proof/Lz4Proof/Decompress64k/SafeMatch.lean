import Lz4Proof.Decompress64k.State

/-!
# Error labels, `safe_match_copy`, `safe_match_copy_body`, and return epilogue

Proves:
- `label_outputError_ok`: `_output_error:` returns `-1` and satisfies `Decompress64kPost`.
- `label_dstTooSmall_ok`: `_dst_too_small:` returns `-2` and satisfies `Decompress64kPost`.
- `safe_after_while_ok`: post-loop epilogue `return (int)((char*)op - dst)` from `SafeBreakInv`.
- `safeMatchBody_triple`: `TripleG` for `safe_match_copy_body:` through the end of the
  `safe_decode` loop body (handling both `LZ4_copyMatchExact` near the end and
  `LZ4_memcpy_using_offset_base` for both `offset = 0` and `offset > 0`).
- `safeMatchCopy_triple`: `safe_match_copy:` initializes `shortiend`/`shortoend`/`iendRvlLit`/
  `iendRvlMatch` and jumps to `safe_match_copy_body`.
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Generic WP / Goto / Void helpers -/

/-- Skip `((void)0)` emitted from `assert(...)` when `NDEBUG` is defined. -/
theorem step_void_zero_stmt {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
    {k : Cont} {n : Nat} {t : Trace} {m : Mem}
    (hw : Wp c Q n t (.State f .Sskip k e m)) :
    Wp c Q n t (.State f (.Sdo (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T12)) k e m) :=
  wp_det det_do
    (wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) (by rfl))
      (wp_det det_val_do hw))

/-- Discharge `Sgoto lbl` at step index `j ≤ N` using `LabelsBelow`. -/
theorem wp_goto_lbl {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
    {G : Label → Trace → Mem → Prop} {k : Cont} {N j : Nat} {lbl : Label}
    {s' : Statement} {k' : Cont} {t : Trace} {m : Mem}
    (hk : callCont k = .Kstop)
    (hj : j ≤ N)
    (hLbl : LabelsBelow c Q f e G N)
    (hfl : findLabel lbl f.fnBody .Kstop = some (s', k'))
    (hG : G lbl t m) :
    Wp c Q j t (.State f (.Sgoto lbl) k e m) := by
  cases j with
  | zero => exact wp_zero
  | succ j =>
    exact wp_det_later (det_goto (by rw [hk]; exact hfl))
      ((hLbl j (by omega) lbl s' k' hfl t m hG) j (Nat.le_refl _))

/-- Helper: extract a local value from `Loc` given `vs[idx f x]? = some (some v)`. -/
theorem ev_loc_of_getElem? {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {x : Ident} {ty : CType} {chunk : MemoryChunk} {v : Val}
    (hL : Loc ge f e m₀ W m vs)
    (hj : idx f x < (decls f).length)
    (hx : (decls f)[idx f x].1 = x)
    (hty : (decls f)[idx f x].2 = ty)
    (hvol : typeIsVolatile ty = false)
    (ham : accessMode ty = .By_value chunk)
    (hsz : sizeof ge.genvCenv ty = chunk.size)
    (hv : vs[idx f x]? = some (some v)) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar x ty) ty) v := by
  obtain ⟨_, hslot⟩ := hL.frame.blk (idx f x) hj
  obtain ⟨ch', hcm, hld⟩ := hslot v hv
  have hch_eq : ch' = chunk := by
    unfold declChunk at hcm
    rw [hty, ham] at hcm
    simp only [hsz, ite_true, Option.some.injEq] at hcm
    exact hcm.symm
  subst ch'
  refine ev_load (ty := ty)
    (.esl_var_local x ty (m₀.nextblock + idx f x) (hL.get hj hx hty))
    rfl ham hvol ?_
  show Mem.load chunk m (m₀.nextblock + idx f x) Ptrofs.zero.unsigned = some v
  rw [show Ptrofs.zero.unsigned = 0 from rfl]
  exact hld

theorem ptrofs_mul_one (p : Ptrofs) : (Ptrofs.repr 1).mul p = p :=
  BitVec.one_mul p

/-- Helper: `semSub` on two `T19` (`char*`) pointers in the same block `b`. -/
theorem semSub_ptr_T19 (ce : CompositeEnv) (m : Mem) (b : Block) (o1 o2 : Int) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr o1)) T19 (.Vptr b (Ptrofs.repr o2)) T19 m =
      some (.Vlong (Wrd.repr 64 (o1 - o2))) := by
  have h := semSub_T3 ce m b o1 o2
  unfold semBinaryOperation semSub at h ⊢
  rw [show classifySub T19 T19 = SubCase.pp (.Tint .I8 .Signed noattr) from rfl]
  rw [show classifySub T3 T3 = SubCase.pp T2 from rfl] at h
  simp only [beq_self_eq_true, ite_true] at h ⊢
  rw [show sizeof ce (.Tint .I8 .Signed noattr) = 1 from rfl]
  rw [show sizeof ce T2 = 1 from rfl] at h
  exact h

/-- Helper: `semSub` of a `T3` pointer minus a `T17` signed int `d`. -/
theorem semSub_T3_int (ce : CompositeEnv) {b : Block} {s d : Int}
    (hd : -2 ^ 31 ≤ d ∧ d < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 d)) T17 m =
      some (.Vptr b (Ptrofs.repr (s - d))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T3 T17 = SubCase.pi T2 .Signed from rfl]
  simp only []
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Signed (Wrd.repr 32 d) = Ptrofs.repr d := by
    simp only [ptrofsOfInt, Ptrofs.ofInts, Ptrofs.repr]
    rw [LibMem.signed_repr32 (z := d) (by omega) (by omega)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.sub, Ptrofs.repr, sub_repr]

/-- Helper: `semSub` of a `T3` pointer minus a `T0` unsigned int `u`. -/
theorem semSub_T3_uint (ce : CompositeEnv) {b : Block} {s : Int} {u : Nat}
    (hu : u < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 u)) T0 m =
      some (.Vptr b (Ptrofs.repr (s - (u : Int)))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T3 T0 = SubCase.pi T2 .Unsigned from rfl]
  simp only []
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Unsigned (Wrd.repr 32 u) = Ptrofs.repr (u : Int) := by
    simp only [ptrofsOfInt, Ptrofs.ofIntu, Ptrofs.ofInt, Ptrofs.repr,
      LibMem.unsigned_repr (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 32)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.sub, Ptrofs.repr, sub_repr]

/-- Helper: `semAdd` of a `T3` pointer plus a `T8` (`size_t`) unsigned 64-bit value `u`. -/
theorem semAdd_T3_u64 (ce : CompositeEnv) {b : Block} {s : Int} {u : Nat}
    (hu : u < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr s)) T3 (.Vlong (Wrd.repr 64 u)) T8 m =
      some (.Vptr b (Ptrofs.repr (s + (u : Int)))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T3 T8 = AddCase.pl T2 from rfl]
  simp only [semAddPtrLong]
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : Ptrofs.ofInt64 (Wrd.repr 64 u) = Ptrofs.repr (u : Int) := by
    simp only [Ptrofs.ofInt64, Ptrofs.repr,
      LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 64)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.add, Ptrofs.repr, add_repr]

/-- Helper: `semSub` of a `T3` pointer minus a `T8` (`size_t`) unsigned 64-bit value `u`. -/
theorem semSub_T3_u64 (ce : CompositeEnv) {b : Block} {s : Int} {u : Nat}
    (hu : u < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr s)) T3 (.Vlong (Wrd.repr 64 u)) T8 m =
      some (.Vptr b (Ptrofs.repr (s - (u : Int)))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T3 T8 = SubCase.pl T2 from rfl]
  simp only []
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : Ptrofs.ofInt64 (Wrd.repr 64 u) = Ptrofs.repr (u : Int) := by
    simp only [Ptrofs.ofInt64, Ptrofs.repr,
      LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 64)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.sub, Ptrofs.repr, sub_repr]

/-- Helper: `baseWrittenLen op (op + ml) ≤ ml + 12` for all `ml ≥ 4`. -/
theorem baseWrittenLen_le_add12 {op ml : Nat} (hml : 4 ≤ ml) :
    baseWrittenLen op (op + ml) ≤ ml + 12 := by
  unfold baseWrittenLen
  split
  · rename_i hlt
    have hwc : wildCopyLen 8 (op + 16) (op + ml) ≤ (ml - 16) + 8 := by
      unfold wildCopyLen
      split
      · rename_i hle; omega
      · omega
    omega
  · omega

/-! ## Error labels: `_output_error` (`return -1`) and `_dst_too_small` (`return -2`) -/

/-- Shared proof for `_output_error` (`code = -1`) and `_dst_too_small` (`code = -2`). -/
private theorem err_label_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) (code : Int)
    (hcode : code = -1 ∨ code = -2)
    (sRet : Statement)
    (hsRet : sRet = .Ssequence
      (.Sreturn (some (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 (-code))) T17) T17)))
      (if code = -1 then bodyTail 35 else bodyTail 37))
    (N : Nat) :
    ∀ t m, ErrInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic
          (.Sifthenelse (.Evalof (.Evar 1808068370485178052319954386 T17) T17)
            (.Sgoto lblIncomplete) .Sskip)
          (.Kseq sRet .Kstop) e m) := by
  rintro t m ⟨rfl, vs, hL, hinc, hK, hwf, hnext⟩ j _
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386)
    (by decide) rfl rfl rfl rfl rfl hinc
  -- `if (incompleteInput)` -> false (since `incompleteInput == 0`)
  refine wp_det det_if (wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_)
  refine wp_det (det_val_if (b := false) rfl) ?_
  refine wp_det det_skip_seq ?_
  rw [hsRet]
  refine wp_det det_seq ?_
  refine wp_det det_return_some ?_
  have hev_neg : Cstrategy.EvalSimpleRvalue ge e m
      (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 (-code))) T17) T17)
      (.Vint (Wrd.repr 32 code)) := by
    refine ev_unop (.esr_val _ _) ?_
    rcases hcode with rfl | rfl <;> rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_neg) ?_
  apply wp_ret_loc' hL rfl
    (show semCast (.Vint (Wrd.repr 32 code)) T17 T17 m =
      some (.Vint (Wrd.repr 32 code)) from rfl)
  intro m' hu' hu''
  have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL hK hu' hu''
  refine ⟨rfl, ⟨code, by rcases hcode with rfl | rfl <;> omega,
    by rcases hcode with rfl | rfl <;> omega, rfl, fun hge => by
      rcases hcode with rfl | rfl <;> omega⟩, hmodif⟩

theorem label_outputError_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) (N : Nat) :
    ∀ t m, ErrInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 33))
          (.Kseq (bodyTail 34) .Kstop) e m) :=
  err_label_ok S hS x e m₀ (-1) (Or.inl rfl) (bodyTail 34) rfl N

theorem label_dstTooSmall_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) (N : Nat) :
    ∀ t m, ErrInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 35))
          (.Kseq (bodyTail 36) .Kstop) e m) := by
  rintro t m ⟨rfl, vs, hL, hinc, hK, _, _⟩ j _
  refine wp_det det_if ?_
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386)
    (by decide) rfl rfl rfl rfl rfl hinc
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_unop (.esr_val _ _) (show semUnaryOperation .Oneg (.Vint (Wrd.repr 32 2)) T17 m =
      some (.Vint (Wrd.repr 32 (-2))) from rfl)) ?_
  apply wp_ret_loc' hL rfl rfl
  intro m' hu' hu''
  exact ⟨rfl, ⟨-2, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL hK hu' hu''⟩

/-! ## Post-`safe_decode` epilogue (`bodyTail 28`): `(void)0; return (int)((char*)op - dst);` -/

theorem safe_after_while_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x) (N : Nat) :
    ∀ t m, SafeBreakInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (bodyTail 28) .Kstop e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, out, hout_le, hdec, hout_in, hK, hwf, hnext, vs, hL, hdst, hop⟩ j _
  have hcap_lt : outCap x < 2 ^ 31 := by
    obtain ⟨_, _, _, _, _, _, _, hout_lt, _⟩ := hvalid
    unfold outCap; simp only [houtPos, ite_true]; omega
  -- Step 28: `(void)0;`
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 29: `return (int)((char*)op - dst);`
  refine wp_det det_seq (wp_det det_return_some ?_)
  have hev_op := ev_loc_of_getElem? hL (x := 5720) (by decide) rfl rfl rfl rfl rfl hop
  have hev_dst := ev_loc_of_getElem? hL (x := 382733) (by decide) rfl rfl rfl rfl rfl hdst
  have hev_dst_c : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Evalof (.Evar 382733 T19) T19) T3)
      (.Vptr x.bDst (Ptrofs.repr (x.dstOff : Int))) :=
    ev_cast hev_dst rfl
  have hev_sub : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
        (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15)
      (.Vlong (Wrd.repr 64 (out.length : Int))) := by
    refine ev_binop hev_op hev_dst_c ?_
    have h := semSub_T3 ge.genvCenv m x.bDst ((x.dstOff + out.length : Nat) : Int) (x.dstOff : Int)
    have hd : ((x.dstOff + out.length : Nat) : Int) - (x.dstOff : Int) = (out.length : Int) := by omega
    rwa [hd] at h
  have hev_ret : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
        (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15) T17)
      (.Vint (Wrd.repr 32 (out.length : Int))) := by
    refine ev_cast hev_sub ?_
    change some (Val.Vint (castIntInt .I32 .Signed
      (Wrd.repr 32 (Wrd.unsigned (Wrd.repr 64 (out.length : Int)))))) =
      some (Val.Vint (Wrd.repr 32 (out.length : Int)))
    congr 2
    dsimp only [castIntInt]
    apply BitVec.eq_of_toNat_eq
    simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
    omega
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
  apply wp_ret_loc' hL rfl
    (show semCast (.Vint (Wrd.repr 32 (out.length : Int))) T17 T17 m =
      some (.Vint (Wrd.repr 32 (out.length : Int))) from rfl)
  intro m' hu' hu''
  have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL hK hu' hu''
  have hlink' := ret_link hwf hu''
  have hout_m' : BytesIn m' x.bDst x.dstOff out := by
    have hdst_lt : x.bDst < m₀.nextblock := by
      obtain ⟨_, _, _, _, _, _, _, _, _, hpre_len, hpre, _⟩ := hvalid
      exact (block_of_bytesIn hL.wf₀ hpre (by omega)).2
    exact hlink'.bytesIn hwf hout_in fun _ _ _ => Or.inl hdst_lt
  refine ⟨rfl, ⟨(out.length : Int), by omega, by omega, rfl, fun _ => ?_⟩, hmodif⟩
  exact ⟨by omega, out, by simp, hdec, hout_m'⟩

/-! ## Local-frame update helpers (zero caller-memory perturbation) -/

/-- Extract `Mem.Wf m` from the `Wp` state invariant. -/
theorem wp_mem_wf {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem}
    (h : Mem.Wf m → Wp c Q n t (.ExprState f a k e m)) :
    Wp c Q n t (.ExprState f a k e m) :=
  fun hE ⟨lo, hF, hOk⟩ => h hF.wf hE ⟨lo, hF, hOk⟩

/-- Extract `Mem.Wf m` from `Wp` at a `Returnstate`. -/
theorem wp_mem_wf_ret {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {v : Val} {k : Cont} {m : Mem}
    (h : Mem.Wf m → Wp c Q n t (.Returnstate v k m)) :
    Wp c Q n t (.Returnstate v k m) :=
  fun hE hI => h hI.1 hE hI

/-- Drop tracked values in `Loc` by replacing selected slots with `none`. -/
theorem loc_weaken_vals {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs₁ vs₂ : List (Option Val)}
    (hL : Loc ge f e m₀ W m vs₁)
    (hlen : vs₂.length = (decls f).length)
    (hsub : ∀ (i : Nat) (v : Val), vs₂[i]? = some (some v) → vs₁[i]? = some (some v)) :
    Loc ge f e m₀ W m vs₂ := by
  refine ⟨⟨hlen, fun i hi => ?_⟩, hL.fr, hL.wf₀, hL.next, hL.ent⟩
  obtain ⟨hbk, hl⟩ := hL.frame.blk i hi
  exact ⟨hbk, fun w hw => hl w (hsub i w hw)⟩

/-- Helper: slots `21..35` in `frame64k ... none none none none` are all `none`. -/
theorem frame64k_none_ge21 (x : Decompress64kArgs) (ip iend op oend si so rl rm : Option Nat)
    {i : Nat} {v : Val} (hge : 21 ≤ i)
    (hv : (frame64k x ip iend op oend si so rl rm none none none none)[i]? = some (some v)) :
    False := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    omega
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 =>
    cases hv
  | _ + 36 =>
    cases hv

/-- Update slot 13 (`op`) in `frame64k` and drop slots 21..35 (`match`/`offset`/`ml`/`cpy`). -/
theorem loc_frame64k_set_op {ge : CGenv} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {x : Decompress64kArgs} {ip iend oldOp oend si so rl rm : Option Nat}
    {mo off ml fo : Option Nat} {newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m
      ((frame64k x ip iend oldOp oend si so rl rm mo off ml fo).set 13
        (some (.Vptr x.bDst (Ptrofs.repr newOp))))) :
    Loc ge fn_LZ4_decompress_generic e m₀ W m
      (frame64k x ip iend (some newOp) oend si so rl rm none none none none) := by
  refine loc_weaken_vals hL rfl fun i v hv => ?_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    exact hv
  | 13 => exact hv
  | _ + 21 => exact False.elim (frame64k_none_ge21 _ _ _ _ _ _ _ _ _ (by omega) hv)

/-- Update slot 13 (`op`) after also having set slot 35 (`matchStatus`), and drop slots 21..35. -/
theorem loc_frame64k_set_status_op {ge : CGenv} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {x : Decompress64kArgs} {ip iend oldOp oend si so rl rm : Option Nat}
    {mo off ml fo : Option Nat} {stVal : Option Val} {newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m
      (((frame64k x ip iend oldOp oend si so rl rm mo off ml fo).set 13
        (some (.Vptr x.bDst (Ptrofs.repr newOp)))).set 35 stVal)) :
    Loc ge fn_LZ4_decompress_generic e m₀ W m
      (frame64k x ip iend (some newOp) oend si so rl rm none none none none) := by
  refine loc_weaken_vals hL rfl fun i v hv => ?_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    exact hv
  | 13 => exact hv
  | _ + 21 => exact False.elim (frame64k_none_ge21 _ _ _ _ _ _ _ _ _ (by omega) hv)

/-- Helper: memory invariants preserved across a store to a local variable cell
    `(m₀.nextblock + j, 0)`. -/
theorem local_store_link {m₀ m m' : Mem} {chunk : MemoryChunk} {j : Nat} {v : Val}
    (hst : Mem.store chunk m (m₀.nextblock + j) 0 v = some m') :
    Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m m' :=
  (link_store_block hst).mono (fun _ _ hb => by bomega) (fun _ _ h => h)

/-- Helper: `Lz4Consts` preserved under any `Link` that keeps caller blocks `< m₀.nextblock` unchanged
    outside `x.bDst`. -/
theorem consts_of_modif_dst {m m' : Mem} {b : Block} {lo hi : Int}
    (hwf : Mem.Wf m) (hC : Lz4Consts m)
    (hmod : Modif (rng b lo hi) m m')
    (hbInc : b ≠ inc32table_blk) (hbDec : b ≠ dec64table_blk) (hbRvl : b ≠ rvl_error_blk) :
    Lz4Consts m' := by
  obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC.blocks hwf
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact load_unchanged hmod.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ ⟨hEq, _, _⟩ => hbInc hEq.symm) (hC.inc32 i hi)
  · exact load_unchanged hmod.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ ⟨hEq, _, _⟩ => hbDec hEq.symm) (hC.dec64 i hi)
  · exact load_unchanged hmod.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ ⟨hEq, _, _⟩ => hbRvl hEq.symm) hC.rvlErr

/-- Helper: `Lz4Consts` preserved across a local variable store at `m₀.nextblock + j`. -/
theorem consts_of_local_store {m₀ m m' : Mem} {chunk : MemoryChunk} {j : Nat} {v : Val}
    (hwf₀ : Mem.Wf m₀) (hC₀ : Lz4Consts m₀) (hC : Lz4Consts m)
    (hnext : m₀.nextblock ≤ m.nextblock)
    (hst : Mem.store chunk m (m₀.nextblock + j) 0 v = some m') :
    Lz4Consts m' := by
  obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC₀.blocks hwf₀
  have hlink := local_store_link hst
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact load_unchanged hlink.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => hInc_lt) (hC.inc32 i hi)
  · exact load_unchanged hlink.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => hDec_lt) (hC.dec64 i hi)
  · exact load_unchanged hlink.unch (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => hRvl_lt) hC.rvlErr

/-- Helper: extract the `ml`-byte prefix from `BytesIn m b op bs` where `bs.length = written ≥ ml`. -/
theorem bytesIn_take_prefix {m : Mem} {b : Block} {op : Int} {bs : List UInt8} {ml : Nat}
    (h : BytesIn m b op bs) (hle : ml ≤ bs.length) :
    BytesIn m b op (bs.take ml) := by
  have hw := bytesIn_window h 0 ml (by omega)
  simpa using hw

/-- Helper: `(a ++ b) ++ c = a ++ (b ++ c)` for `BytesIn` append after match copy. -/
theorem bytesIn_prefix_extend {m : Mem} {b : Block} {dstOff : Nat}
    {pre mid matchBytes : List UInt8}
    (h64 : 65535 ≤ dstOff) (hpre_len : pre.length = 65535)
    (h1 : BytesIn m b ((dstOff - 65535 : Nat) : Int) (pre ++ mid))
    (h2 : BytesIn m b ((dstOff + mid.length : Nat) : Int) matchBytes) :
    BytesIn m b ((dstOff - 65535 : Nat) : Int) (pre ++ (mid ++ matchBytes)) := by
  have happ := bytesIn_append h1 (by
    have hoff : ((dstOff - 65535 : Nat) : Int) + ((pre ++ mid).length : Int) =
        ((dstOff + mid.length : Nat) : Int) := by
      simp [hpre_len]; omega
    rwa [hoff])
  simpa [List.append_assoc] using happ

/-- Helper: `semAdd` of a `T8` unsigned 64-bit value `a` plus a `T17` int `k ≥ 0` (`a + k < 2^64`). -/
theorem semAdd_u64_i32 (ce : CompositeEnv) {a k : Nat}
    (hk : k < 2 ^ 31) (_hsum : a + k < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 k)) T17 m =
      some (.Vlong (Wrd.repr 64 (a + k : Nat))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T8 T17 = AddCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Unsigned noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := (k : Int)) (by omega) (by omega)]
  rw [hc1, hc2]
  dsimp only
  congr 2
  show Wrd.add (Wrd.repr 64 a) (Wrd.repr 64 k) = Wrd.repr 64 ((a + k : Nat) : Int)
  rw [add_repr]
  simp only [Int.natCast_add]

/-- Helper: `semCmp .Ogt` on two `T8` (`size_t`) unsigned 64-bit values `a, b < 2^64`. -/
theorem semGt_u64 (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Ogt (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (b < a))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]
  dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cgt (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (b < a))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ b) (by omega : (b : Int) < 2 ^ 64)]
  by_cases h : b < a
  · simp [h, show (b : Int) < (a : Int) by omega]
  · simp [h, show ¬ ((b : Int) < (a : Int)) by omega]

/-- Helper: `semCmp .Olt` on two `T8` (`size_t`) unsigned 64-bit values `a, b < 2^64`. -/
theorem semLt_u64 (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Olt (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (a < b))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]
  dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Clt (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (a < b))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ b) (by omega : (b : Int) < 2 ^ 64)]
  by_cases h : a < b
  · simp [h, show (a : Int) < (b : Int) by omega]
  · simp [h, show ¬ ((a : Int) < (b : Int)) by omega]

/-! ## Standalone specification & proof of `LZ4_decompress_copyMatchSafe` (`noDict` & `withPrefix64k`) -/

/-- Arguments for `LZ4_decompress_copyMatchSafe` in `noDict` (`dict = 0`) or `withPrefix64k` (`dict = 1`).
    Handles all `0 ≤ offset < 2^16` (including malicious `offset = 0` and out-of-bounds `offset > op - lowPrefix`
    when `dict = 0`), full and partial decoding, and all end-of-block conditions. -/
structure CopyMatchSafeArgs where
  bOpPtr : Block
  bDst : Block
  op : Nat
  oend : Nat
  lowPrefix : Nat
  matchVal : Val
  offset : Nat
  ml : Nat
  partialDecode : Bool
  dict : Nat           -- 0 = noDict, 1 = withPrefix64k
  checkOffset : Int
  pref : List UInt8

/-- Memory footprint modified by `LZ4_decompress_copyMatchSafe`:
    the `*opPtr` cell `(bOpPtr, [0, 8))` and `[op, oend)` in `bDst`. -/
def copyMatchSafeModif (a : CopyMatchSafeArgs) : Mem.LocPred :=
  fun b o => rng a.bOpPtr 0 8 b o ∨ rng a.bDst a.op a.oend b o

/-- Effective match length written on success (clamped to `oend - op` in partial decoding). -/
def copyMatchSafeLen (a : CopyMatchSafeArgs) : Nat :=
  if a.oend - a.op < a.ml + 5 then min a.ml (a.oend - a.op) else a.ml

/-- Specification of `LZ4_decompress_copyMatchSafe` for `dict ∈ {0 (noDict), 1 (withPrefix64k)}`. -/
def copyMatchSafeSpec : WP.Spec where
  X := CopyMatchSafeArgs
  Pre := fun m args a =>
    args = [
      .Vptr a.bOpPtr Ptrofs.zero,
      .Vptr a.bDst (Ptrofs.repr a.oend),
      a.matchVal,
      .Vlong (Wrd.repr 64 a.offset),
      .Vlong (Wrd.repr 64 a.ml),
      .Vint (Wrd.repr 32 (if a.partialDecode then 1 else 0)),
      .Vint (Wrd.repr 32 a.dict),
      .Vptr a.bDst (Ptrofs.repr a.lowPrefix),
      .Vlong (Wrd.repr 64 0),
      .Vlong (Wrd.repr 64 0),
      .Vint (Wrd.repr 32 a.checkOffset)
    ] ∧
    Lz4Consts m ∧
    a.bDst ≠ inc32table_blk ∧ a.bDst ≠ dec64table_blk ∧ a.bDst ≠ rvl_error_blk ∧
    a.bOpPtr ≠ inc32table_blk ∧ a.bOpPtr ≠ dec64table_blk ∧ a.bOpPtr ≠ rvl_error_blk ∧
    a.bOpPtr ≠ a.bDst ∧
    (a.dict = 0 ∨ a.dict = 1) ∧
    (a.dict = 1 → a.offset ≤ a.op - a.lowPrefix ∧
      a.matchVal = .Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int))) ∧
    a.lowPrefix ≤ a.op ∧ a.op ≤ a.oend ∧ a.oend < 2 ^ 64 ∧
    a.offset < 2 ^ 16 ∧ 4 ≤ a.ml ∧ a.ml + 12 < 2 ^ 64 ∧
    Mem.load .Mptr m a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr a.op)) ∧
    Mem.validAccess m .Mptr a.bOpPtr 0 .Writable = true ∧
    (a.offset ≤ a.op - a.lowPrefix →
      a.pref.length = a.offset ∧
      BytesIn m a.bDst ((a.op - a.offset : Nat) : Int) a.pref ∧
      Mem.weakValidPointer m a.bDst ((a.op - a.offset : Nat) : Int) = true) ∧
    Mem.rangePerm m a.bDst a.op a.oend .Cur .Writable = true ∧
    Mem.weakValidPointer m a.bDst a.op = true ∧
    Mem.weakValidPointer m a.bDst a.oend = true
  Post := fun a _ m t v m' =>
    t = E0 ∧
    (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
      v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m m'
    else if a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false then
      v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m m'
    else
      let ml' := copyMatchSafeLen a
      v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
      Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
      BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
      Modif (copyMatchSafeModif a) m m')

private theorem copyMatchOut_length_cms {pref : List UInt8} (hp : 0 < pref.length) (n : Nat) :
    (copyMatchOut pref n).length = n := by
  have h : copyMatchOut pref n = applyMatch pref pref.length n := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  rw [h]; exact applyMatch_length (by omega)

private theorem copyMatchOut_take_cms {pref : List UInt8} (hp : 0 < pref.length)
    {m n : Nat} (hmn : m ≤ n) :
    (copyMatchOut pref n).take m = copyMatchOut pref m := by
  have h1 : copyMatchOut pref n = applyMatch pref pref.length n := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  have h2 : copyMatchOut pref m = applyMatch pref pref.length m := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  rw [h1, h2]; exact applyMatch_take (by omega) hmn

private theorem deref_store_opPtr {m : Mem} {bOpPtr bDst : Block} {newOp : Nat}
    (hva : Mem.validAccess m .Mptr bOpPtr 0 .Writable = true) :
    ∃ m', Mem.store .Mptr m bOpPtr 0 (.Vptr bDst (Ptrofs.repr newOp)) = some m' := by
  unfold Mem.store; simp only [hva, ite_true]; exact ⟨_, rfl⟩

private theorem weakValid_of_link {P Q : Mem.LocPred} {m m' : Mem} {b : Block} {o : Int}
    (h : Link P Q m m') (hw : Mem.weakValidPointer m b o = true)
    (hQ1 : Q b o) (hQ2 : Q b (o - 1)) :
    Mem.weakValidPointer m' b o = true := by
  unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
  rcases Bool.or_eq_true_iff.1 hw with h1 | h2
  · exact Bool.or_eq_true_iff.2 (Or.inl (h.perm b o .Cur .Nonempty hQ1 h1))
  · exact Bool.or_eq_true_iff.2 (Or.inr (h.perm b (o - 1) .Cur .Nonempty hQ2 h2))

/-- Body verification for `LZ4_decompress_copyMatchSafe` (`noDict` and `withPrefix64k`). -/
theorem LZ4_decompress_copyMatchSafe_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_copyMatchSafe copyMatchSafeSpec := by
  intro m₀ args a hpre hflat n
  dsimp only [copyMatchSafeSpec] at hpre ⊢
  rcases hpre with ⟨rfl, hConsts₀, hbInc, hbDec, hbRvl, hopInc, hopDec, hopRvl, hneOpDst,
    hdict_case, hdict1_spec, hlow_le, hop_le, hoend_lt, hoff_lt, hml4, hml_bound,
    hop_ld₀, hop_va₀, hpref_spec, hW₀, hw_op₀, hw_oend₀⟩
  step_entry LZ4_decompress_copyMatchSafe
  have hlink : Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m₀ m :=
    (loc_entry_link hL hK).mono (fun _ _ hb => ⟨hb, fun h => h.elim⟩) (fun _ _ _ => trivial)
  have hbOpPtr_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hop_va₀).2
  have hbDst_lt : a.bDst < m₀.nextblock := by
    have hrv : Mem.perm m₀ a.bDst a.op .Cur .Nonempty = true ∨
        Mem.perm m₀ a.bDst (a.op - 1) .Cur .Nonempty = true := by
      simpa [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true] using hw_op₀
    rcases hrv with h | h <;> exact (block_of_perm hwf₀ h).2
  have hConsts_m : Lz4Consts m := by
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts₀.blocks hwf₀
    exact ⟨fun i hi => hlink.load hwf₀ (hConsts₀.inc32 i hi) (fun _ _ _ => hInc_lt),
      fun i hi => hlink.load hwf₀ (hConsts₀.dec64 i hi) (fun _ _ _ => hDec_lt),
      hlink.load hwf₀ hConsts₀.rvlErr (fun _ _ _ => hRvl_lt)⟩
  have hW_m : Mem.rangePerm m a.bDst a.op a.oend .Cur .Writable = true :=
    hlink.rangePerm hwf₀ hW₀ (fun _ _ _ => trivial)
  have hop_ld_m : Mem.load .Mptr m a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr a.op)) :=
    hlink.load hwf₀ hop_ld₀ (fun _ _ _ => hbOpPtr_lt)
  have hop_va_m : Mem.validAccess m .Mptr a.bOpPtr 0 .Writable = true := by
    unfold Mem.validAccess at hop_va₀ ⊢
    rcases Bool.and_eq_true_iff.1 hop_va₀ with ⟨hrp, hal⟩
    refine Bool.and_eq_true_iff.2 ⟨hlink.rangePerm hwf₀ hrp (fun _ _ _ => trivial), hal⟩
  have hw_op_m : Mem.weakValidPointer m a.bDst a.op = true :=
    weakValid_of_link hlink hw_op₀ trivial trivial
  have hw_oend_m : Mem.weakValidPointer m a.bDst a.oend = true :=
    weakValid_of_link hlink hw_oend₀ trivial trivial
  -- Step 0: `op = *opPtr;` (slot 11)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr0 := ev_loc_of_getElem? hL (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_deref_op : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3) T3)
      (.Vptr a.bDst (Ptrofs.repr a.op)) :=
    ev_load (ty := T3) (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr0) rfl rfl rfl
      (by simpa [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl] using hop_ld_m)
  refine wp_set_loc_at' (C := id) rfl hL (x := 5720) (by decide) rfl rfl rfl rfl
    hev_deref_op rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext0 : m₀.nextblock ≤ m.nextblock := Nat.le_trans (Nat.le_add_right _ _) hL.next
  have hnext1 : m₀.nextblock ≤ m1.nextblock := Nat.le_trans hnext0 hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 := consts_of_local_store hwf₀ hConsts₀ hConsts_m hnext0 hst1
  have hW1 : Mem.rangePerm m1 a.bDst a.op a.oend .Cur .Writable = true :=
    hlink1.rangePerm hwf hW_m (fun _ _ _ => trivial)
  have hop_va1 : Mem.validAccess m1 .Mptr a.bOpPtr 0 .Writable = true := by
    unfold Mem.validAccess at hop_va_m ⊢
    rcases Bool.and_eq_true_iff.1 hop_va_m with ⟨hrp, hal⟩
    exact Bool.and_eq_true_iff.2 ⟨hlink1.rangePerm hwf hrp (fun _ _ _ => trivial), hal⟩
  have hw_op1 : Mem.weakValidPointer m1 a.bDst a.op = true :=
    weakValid_of_link hlink1 hw_op_m trivial trivial
  have hw_oend1 : Mem.weakValidPointer m1 a.bDst a.oend = true :=
    weakValid_of_link hlink1 hw_oend_m trivial trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 1: `assert(op <= oend);` -> `(void)0`
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Shared continuation after the `dict` check (once `match = op - offset` is validated & stored in slot 2).
  have hAfterDict : ∀ (m2 : Mem) (hL2 : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (fun _ _ => False) m2
      [ some (.Vptr a.bOpPtr Ptrofs.zero)
      , some (.Vptr a.bDst (Ptrofs.repr a.oend))
      , some (.Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int)))
      , some (.Vlong (Wrd.repr 64 a.offset))
      , some (.Vlong (Wrd.repr 64 a.ml))
      , some (.Vint (Wrd.repr 32 (if a.partialDecode then 1 else 0)))
      , some (.Vint (Wrd.repr 32 a.dict))
      , some (.Vptr a.bDst (Ptrofs.repr a.lowPrefix))
      , some (.Vlong (Wrd.repr 64 0))
      , some (.Vlong (Wrd.repr 64 0))
      , some (.Vint (Wrd.repr 32 a.checkOffset))
      , some (.Vptr a.bDst (Ptrofs.repr a.op))
      , none, none, none ]),
      a.offset ≤ a.op - a.lowPrefix →
      Lz4Consts m2 →
      Mem.rangePerm m2 a.bDst a.op a.oend .Cur .Writable = true →
      Mem.validAccess m2 .Mptr a.bOpPtr 0 .Writable = true →
      Mem.weakValidPointer m2 a.bDst a.op = true →
      Mem.weakValidPointer m2 a.bDst a.oend = true →
      BytesIn m2 a.bDst ((a.op - a.offset : Nat) : Int) a.pref →
      Mem.weakValidPointer m2 a.bDst ((a.op - a.offset : Nat) : Int) = true →
      PermsGe (fun _ _ => True) m₀ m2 →
      Mem.Wf m2 →
      m₀.nextblock ≤ m2.nextblock →
      Wp (ctx S hS) (fun t v m' =>
        t = E0 ∧
        (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
          v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m₀ m'
        else if a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false then
          v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m₀ m'
        else
          let ml' := copyMatchSafeLen a
          v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
          Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
          BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
          Modif (copyMatchSafeModif a) m₀ m')) n E0
        (.State fn_LZ4_decompress_copyMatchSafe
          (dropSeq 3 fn_LZ4_decompress_copyMatchSafe.fnBody) .Kstop e m2) := by
    intro m2 hL2 hoff_ok hConsts2 hW2 hop_va2 hw_op2 hw_oend2 hpref2 hw_match2 hK2 hwf2 hnext2
    have hnot_off_err : ¬ (a.dict = 0 ∧ a.op - a.lowPrefix < a.offset) := by omega
    have hpref_len : a.pref.length = a.offset := (hpref_spec hoff_ok).1
    have hrem_lt : a.oend - a.op < 2 ^ 64 := by omega
    have hrem_eq : ((a.oend : Int) - (a.op : Int)) = ((a.oend - a.op : Nat) : Int) := by omega
    -- Step 3: `assert(match >= lowPrefix);` -> `(void)0`
    refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
    -- Step 4: `if (unlikely(ml + (2*8 - 4) > (size_t)(oend - op)))`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_oend2 := ev_loc_of_getElem? hL2 (x := 20280216) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op2 := ev_loc_of_getElem? hL2 (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ml2 := ev_loc_of_getElem? hL2 (x := 5462) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_rem2 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
        (.Vlong (Wrd.repr 64 ((a.oend - a.op : Nat) : Int))) :=
      ev_cast (ev_binop hev_oend2 hev_op2 (by
        have h := semSub_T3 ge.genvCenv m2 a.bDst a.oend a.op; rwa [hrem_eq] at h)) rfl
    have hev_12 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
          (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17)
        (.Vint (Wrd.repr 32 12)) :=
      ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
    have hev_ml12 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8)
          (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
            (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T8)
        (.Vlong (Wrd.repr 64 ((a.ml + 12 : Nat) : Int))) :=
      ev_binop hev_ml2 hev_12 (semAdd_u64_i32 ge.genvCenv (by omega) hml_bound m2)
    let cond12 := decide (a.oend - a.op < a.ml + 12)
    have hev_gt12 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .One
          (.Ebinop .Ogt
            (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8)
              (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T8)
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool cond12) :=
      ev_binop (ev_binop hev_ml12 hev_rem2 (semGt_u64 ge.genvCenv hml_bound hrem_lt m2))
        (.esr_val _ _) (semNe_ofBool_zero ge.genvCenv cond12 m2)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt12) ?_
    have hbv12 : boolVal (Val.ofBool cond12) T17 m2 = some cond12 := by cases cond12 <;> rfl
    refine wp_val_if hbv12 (fun hc12 => ?_) (fun hc12 => ?_)
    · -- Branch 1: `ml + 12 > oend - op` (near end of output buffer)
      have h12 : a.oend - a.op < a.ml + 12 := by simpa [cond12] using hc12
      have hExact : ∀ (ml' : Nat) (m_a : Mem),
          ml' = copyMatchSafeLen a →
          ¬ (a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false) →
          ml' ≤ a.oend - a.op →
          Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (fun _ _ => False) m_a
            [ some (.Vptr a.bOpPtr Ptrofs.zero)
            , some (.Vptr a.bDst (Ptrofs.repr a.oend))
            , some (.Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int)))
            , some (.Vlong (Wrd.repr 64 a.offset))
            , some (.Vlong (Wrd.repr 64 ml'))
            , some (.Vint (Wrd.repr 32 (if a.partialDecode then 1 else 0)))
            , some (.Vint (Wrd.repr 32 a.dict))
            , some (.Vptr a.bDst (Ptrofs.repr a.lowPrefix))
            , some (.Vlong (Wrd.repr 64 0))
            , some (.Vlong (Wrd.repr 64 0))
            , some (.Vint (Wrd.repr 32 a.checkOffset))
            , some (.Vptr a.bDst (Ptrofs.repr a.op))
            , none, none, none ] →
          Mem.rangePerm m_a a.bDst a.op a.oend .Cur .Writable = true →
          Mem.validAccess m_a .Mptr a.bOpPtr 0 .Writable = true →
          Mem.weakValidPointer m_a a.bDst a.op = true →
          Mem.weakValidPointer m_a a.bDst a.oend = true →
          BytesIn m_a a.bDst ((a.op - a.offset : Nat) : Int) a.pref →
          Mem.weakValidPointer m_a a.bDst ((a.op - a.offset : Nat) : Int) = true →
          PermsGe (fun _ _ => True) m₀ m_a →
          Mem.Wf m_a →
          Wp (ctx S hS) (fun t v m' =>
            t = E0 ∧
            (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
              v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m₀ m'
            else if a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false then
              v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m₀ m'
            else
              let ml' := copyMatchSafeLen a
              v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
              Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
              BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
              Modif (copyMatchSafeModif a) m₀ m')) n E0
            (.State fn_LZ4_decompress_copyMatchSafe
              (dropSeq 1 (match headSeq 4 fn_LZ4_decompress_copyMatchSafe.fnBody with
                | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
              (.Kseq (dropSeq 5 fn_LZ4_decompress_copyMatchSafe.fnBody) .Kstop) e m_a) := by
        intro ml' m_a hml'_eq hnot_small hml'_le hL_a hW_a hop_va_a hw_op_a hw_oend_a hpref_a hw_match_a hK_a hwf_a
        refine wp_det det_seq (wp_det det_do ?_)
        have hW_cme : Mem.rangePerm m_a a.bDst a.op (a.op + ml') .Cur .Writable = true :=
          rangePerm_sub hW_a (by omega) (by omega)
        have hExactPost : ∀ (m_b : Mem),
            Mem.Wf m_b →
            BytesIn m_b a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') →
            Modif (rng a.bDst a.op (a.op + ml')) m_a m_b →
            Wp (ctx S hS) (fun t v m' =>
              t = E0 ∧
              (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
                v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m₀ m'
              else if a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false then
                v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m₀ m'
              else
                let ml' := copyMatchSafeLen a
                v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
                Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
                BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
                Modif (copyMatchSafeModif a) m₀ m')) n E0
              (.ExprState fn_LZ4_decompress_copyMatchSafe
                (.Eassign (.Evar 5720 T3) (.Eval (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) T3) T3)
                (.Kdo (.Kseq (dropSeq 2 (match headSeq 4 fn_LZ4_decompress_copyMatchSafe.fnBody with
                  | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
                  (.Kseq (dropSeq 5 fn_LZ4_decompress_copyMatchSafe.fnBody) .Kstop))) e m_b) := by
          intro m_b hwf_b hcop_b hmod_b
          have hL_b : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (copyMatchSafeModif a) m_b _ :=
            (loc_modifies hL_a hmod_b.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
              fun b o h => by
                rcases h with h | ⟨hEq, h1, h2⟩
                · exact absurd h not_false
                · exact Or.inr ⟨hEq, h1, by omega⟩
          have hK_b := pk_link hK_a hmod_b
          have hop_va_b : Mem.validAccess m_b .Mptr a.bOpPtr 0 .Writable = true := by
            unfold Mem.validAccess at hop_va_a ⊢
            rcases Bool.and_eq_true_iff.1 hop_va_a with ⟨hrp, hal⟩
            exact Bool.and_eq_true_iff.2 ⟨hmod_b.rangePerm hwf_a hrp (fun _ _ _ => trivial), hal⟩
          have hw_oend_b : Mem.weakValidPointer m_b a.bDst a.oend = true :=
            weakValid_of_link hmod_b hw_oend_a trivial trivial
          have hW_b : Mem.rangePerm m_b a.bDst a.op a.oend .Cur .Writable = true :=
            hmod_b.rangePerm hwf_a hW_a (fun _ _ _ => trivial)
          have hw_opNew_b : Mem.weakValidPointer m_b a.bDst ((a.op + ml' : Nat) : Int) = true := by
            by_cases hfull : a.op + ml' = a.oend
            · rw [hfull]; exact hw_oend_b
            · exact weakValid_of_rangePerm_le hW_b (by omega) (by omega) (by omega)
          -- Store `op = op + ml'` (slot 11)
          refine wp_set_loc_at' (C := id) rfl hL_b (x := 5720) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m_c hL_c hst_c => ?_
          have hlink_c := local_store_link hst_c
          have hwf_c := Mem.wf_store_of_success hwf_b hst_c
          have hK_c := pk_link hK_b hlink_c
          have hcop_c : BytesIn m_c a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') :=
            hlink_c.bytesIn hwf_b hcop_b (fun _ _ _ => hbDst_lt)
          have hop_va_c : Mem.validAccess m_c .Mptr a.bOpPtr 0 .Writable = true := by
            unfold Mem.validAccess at hop_va_b ⊢
            rcases Bool.and_eq_true_iff.1 hop_va_b with ⟨hrp, hal⟩
            exact Bool.and_eq_true_iff.2 ⟨hlink_c.rangePerm hwf_b hrp (fun _ _ _ => trivial), hal⟩
          have hw_oend_c : Mem.weakValidPointer m_c a.bDst a.oend = true :=
            weakValid_of_link hlink_c hw_oend_b trivial trivial
          have hw_opNew_c : Mem.weakValidPointer m_c a.bDst ((a.op + ml' : Nat) : Int) = true :=
            weakValid_of_link hlink_c hw_opNew_b trivial trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `*opPtr = op;`
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_opPtr_c := ev_loc_of_getElem? hL_c (x := 1534539352) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_op_c := ev_loc_of_getElem? hL_c (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
          obtain ⟨m_d, hst_d⟩ := deref_store_opPtr (bDst := a.bDst) (newOp := a.op + ml') hop_va_c
          have hlink_d : Modif (rng a.bOpPtr 0 8) m_c m_d :=
            (link_store (by have := (block_of_validAccess hwf_c hop_va_c).1; bomega) hst_d).mono
              (fun _ _ h h' => h h') (fun _ _ _ => trivial)
          have hwf_d := Mem.wf_store_of_success hwf_c hst_d
          have hK_d := pk_link hK_c hlink_d
          have hL_d : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (copyMatchSafeModif a) m_d _ :=
            (loc_modifies hL_c hlink_d.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
              fun b o h => by rcases h with h | h; exact h; exact Or.inl h
          have hcop_d : BytesIn m_d a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') :=
            hlink_d.bytesIn hwf_c hcop_c (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
          have hld_op_d : Mem.load .Mptr m_d a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) := by
            have h := Mem.load_store_same (by have := (block_of_validAccess hwf_c hop_va_c).1; bomega) hst_d
            simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using h
          have hw_oend_d : Mem.weakValidPointer m_d a.bDst a.oend = true :=
            weakValid_of_link hlink_d hw_oend_c trivial trivial
          have hw_opNew_d : Mem.weakValidPointer m_d a.bDst ((a.op + ml' : Nat) : Int) = true :=
            weakValid_of_link hlink_d hw_opNew_c trivial trivial
          refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr_c) hev_op_c rfl
            (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
              (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst_d)) rfl rfl ?_
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `if (op == oend) return 1; return 0;`
          refine wp_det det_seq (wp_det det_if ?_)
          have hev_op_d := ev_loc_of_getElem? hL_d (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_oend_d := ev_loc_of_getElem? hL_d (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_eq : Cstrategy.EvalSimpleRvalue ge e m_d
              (.Ebinop .Oeq (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 20280216 T3) T3) T17)
              (Val.ofBool (decide (a.op + ml' = a.oend))) := by
            refine ev_binop hev_op_d hev_oend_d ?_
            have h := semEq_T3 ge.genvCenv (m := m_d) (b := a.bDst)
              (x := ((a.op + ml' : Nat) : Int)) (y := (a.oend : Int))
              ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_opNew_d hw_oend_d
            have hdec : decide (((a.op + ml' : Nat) : Int) = (a.oend : Int)) = decide (a.op + ml' = a.oend) := by
              by_cases he : a.op + ml' = a.oend
              · simp [he]
              · have hne : ¬ (((a.op + ml' : Nat) : Int) = (a.oend : Int)) := by omega
                rw [decide_eq_false hne, decide_eq_false he]
            rwa [hdec] at h
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq) ?_
          by_cases hfull : a.op + ml' = a.oend
          · rw [show decide (a.op + ml' = a.oend) = true by simp [hfull]]
            refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
            apply wp_ret_loc' hL_d rfl rfl
            intro m' hu' hu''
            have hmod' := ret_modif hL_d hK_d hu' hu''
            have hlink' := ret_link hwf_d hu''
            refine ⟨rfl, ?_⟩
            simp only [hnot_off_err, ↓reduceIte, hnot_small]
            rw [← hml'_eq]
            simp only [h12, hfull, and_self, ↓reduceIte]
            exact ⟨rfl, by rw [← hfull]; exact hlink'.load hwf_d hld_op_d (fun _ _ _ => Or.inl hbOpPtr_lt),
              hlink'.bytesIn hwf_d hcop_d (fun _ _ _ => Or.inl hbDst_lt), hmod'⟩
          · rw [show decide (a.op + ml' = a.oend) = false by simp [hfull]]
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
            apply wp_ret_loc' hL_d rfl rfl
            intro m' hu' hu''
            have hmod' := ret_modif hL_d hK_d hu' hu''
            have hlink' := ret_link hwf_d hu''
            refine ⟨rfl, ?_⟩
            simp only [hnot_off_err, ↓reduceIte, hnot_small]
            rw [← hml'_eq]
            simp only [h12, hfull, and_false, ↓reduceIte]
            exact ⟨rfl, hlink'.load hwf_d hld_op_d (fun _ _ _ => Or.inl hbOpPtr_lt),
              hlink'.bytesIn hwf_d hcop_d (fun _ _ _ => Or.inl hbDst_lt), hmod'⟩
        csp_call (LZ4_copyMatchExact_ok S hS hC)
        refine ⟨⟨a.bDst, a.op, a.op - a.offset, ml', a.pref⟩, ?_, ?_⟩
        · spec_open
          exact ⟨rfl, by omega, by omega, hpref_a, hW_cme, hw_op_a, hw_match_a, by omega⟩
        · intro t_b v_b m_b hpost_b _
          apply wp_mem_wf; intro hwf_b
          dsimp only [copyMatchExactSpec] at hpost_b
          rcases hpost_b with ⟨rfl, rfl, hcop_b, hmod_b⟩
          have hcop_b' : BytesIn m_b a.bDst a.op
              (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') := by
            have hEq : (if a.op - a.offset = a.op then List.replicate ml' 0 else copyMatchOut a.pref ml') =
                (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') := by
              by_cases h0 : a.offset = 0
              · simp [h0]
              · have hne : a.op - a.offset ≠ a.op := by omega
                simp [h0, hne]
            rwa [hEq] at hcop_b
          have h0 : ((a.op : Int) + (ml' : Int)) = ((a.op + ml' : Nat) : Int) := by omega
          rw [h0]
          exact hExactPost m_b hwf_b hcop_b' hmod_b
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_ml5 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8) (.Eval (.Vint (Wrd.repr 32 5)) T17) T8)
          (.Vlong (Wrd.repr 64 ((a.ml + 5 : Nat) : Int))) :=
        ev_binop hev_ml2 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := a.ml) (k := 5) (by omega) (by omega) m2)
      let cond5 := decide (a.oend - a.op < a.ml + 5)
      have hev_gt5 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Ogt
            (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8) (.Eval (.Vint (Wrd.repr 32 5)) T17) T8)
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
          (Val.ofBool cond5) :=
        ev_binop hev_ml5 hev_rem2 (semGt_u64 ge.genvCenv (by omega) hrem_lt m2)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt5) ?_
      have hbv5 : boolVal (Val.ofBool cond5) T17 m2 = some cond5 := by cases cond5 <;> rfl
      refine wp_val_if hbv5 (fun hc5 => ?_) (fun hc5 => ?_)
      · have h5 : a.oend - a.op < a.ml + 5 := by simpa [cond5] using hc5
        refine wp_det det_if ?_
        have hev_pd := ev_loc_of_getElem? hL2 (x := 1554462362287295468211122841)
          (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_pd) ?_
        cases hpd : a.partialDecode with
        | false =>
          refine wp_det (det_val_if (b := false) (by rfl)) (wp_det det_return_some ?_)
          apply wp_ret_loc' hL2 rfl rfl
          intro m' hu' hu''
          refine ⟨rfl, ?_⟩
          simp only [hnot_off_err, ↓reduceIte, h5, and_self]
          exact ⟨rfl, ret_modif hL2 hK2 hu' hu''⟩
        | true =>
          refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
          have hev_lt : Cstrategy.EvalSimpleRvalue ge e m2
              (.Ebinop .Olt (.Evalof (.Evar 5462 T8) T8)
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
              (Val.ofBool (decide (a.ml < a.oend - a.op))) :=
            ev_binop hev_ml2 hev_rem2 (semLt_u64 ge.genvCenv (by omega) hrem_lt m2)
          have hSetMin : ∀ (ml' : Nat), ml' = min a.ml (a.oend - a.op) →
              Wp (ctx S hS) (fun t v m' =>
                t = E0 ∧
                (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
                  v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m₀ m'
                else if a.oend - a.op < a.ml + 5 ∧ true = false then
                  v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m₀ m'
                else
                  let ml' := copyMatchSafeLen a
                  v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
                  Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
                  BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
                  Modif (copyMatchSafeModif a) m₀ m')) n E0
                (.ExprState fn_LZ4_decompress_copyMatchSafe
                  (.Eassign (.Evar 5462 T8) (.Eval (.Vlong (Wrd.repr 64 (ml' : Int))) T8) T8)
                  (.Kdo (.Kseq (dropSeq 1 (match headSeq 4 fn_LZ4_decompress_copyMatchSafe.fnBody with
                    | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
                    (.Kseq (dropSeq 5 fn_LZ4_decompress_copyMatchSafe.fnBody) .Kstop))) e m2) := by
            intro ml' hml'_min
            refine wp_set_loc_at' (C := id) rfl hL2 (x := 5462) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m3 hL3 hst3 => ?_
            have hlink3 := local_store_link hst3
            have hwf3 := Mem.wf_store_of_success hwf2 hst3
            have hK3 := pk_link hK2 hlink3
            have hW3 : Mem.rangePerm m3 a.bDst a.op a.oend .Cur .Writable = true :=
              hlink3.rangePerm hwf2 hW2 (fun _ _ _ => trivial)
            have hop_va3 : Mem.validAccess m3 .Mptr a.bOpPtr 0 .Writable = true := by
              unfold Mem.validAccess at hop_va2 ⊢
              rcases Bool.and_eq_true_iff.1 hop_va2 with ⟨hrp, hal⟩
              exact Bool.and_eq_true_iff.2 ⟨hlink3.rangePerm hwf2 hrp (fun _ _ _ => trivial), hal⟩
            have hw_op3 := weakValid_of_link hlink3 hw_op2 trivial trivial
            have hw_oend3 := weakValid_of_link hlink3 hw_oend2 trivial trivial
            have hpref3 := hlink3.bytesIn hwf2 hpref2 (fun _ _ _ => hbDst_lt)
            have hw_match3 := weakValid_of_link hlink3 hw_match2 trivial trivial
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            have hL3' : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (fun _ _ => False) m3
                [ some (.Vptr a.bOpPtr Ptrofs.zero)
                , some (.Vptr a.bDst (Ptrofs.repr a.oend))
                , some (.Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int)))
                , some (.Vlong (Wrd.repr 64 a.offset))
                , some (.Vlong (Wrd.repr 64 ml'))
                , some (.Vint (Wrd.repr 32 (if a.partialDecode then 1 else 0)))
                , some (.Vint (Wrd.repr 32 a.dict))
                , some (.Vptr a.bDst (Ptrofs.repr a.lowPrefix))
                , some (.Vlong (Wrd.repr 64 0))
                , some (.Vlong (Wrd.repr 64 0))
                , some (.Vint (Wrd.repr 32 a.checkOffset))
                , some (.Vptr a.bDst (Ptrofs.repr a.op))
                , none, none, none ] := by
              have hidx : idx fn_LZ4_decompress_copyMatchSafe 5462 = 4 := by decide
              simpa [hpd, Val.loadResult, hidx] using hL3
            simpa [hpd] using hExact ml' m3
              (by simp [copyMatchSafeLen, h5, hml'_min]) (by simp [hpd]) (by rw [hml'_min]; exact Nat.min_le_right _ _)
              hL3' hW3 hop_va3 hw_op3 hw_oend3 hpref3 hw_match3 hK3 hwf3
          by_cases hlt : a.ml < a.oend - a.op
          · rw [show decide (a.ml < a.oend - a.op) = true by simp [hlt]] at hev_lt
            refine wp_condition_at (C := fun r => .Eassign (.Evar 5462 T8) r T8) rfl hev_lt (b := true) rfl ?_
            refine wp_paren_at (C := fun r => .Eassign (.Evar 5462 T8) r T8) rfl hev_ml2 rfl ?_
            exact hSetMin a.ml (Nat.min_eq_left (by omega)).symm
          · rw [show decide (a.ml < a.oend - a.op) = false by simp [hlt]] at hev_lt
            refine wp_condition_at (C := fun r => .Eassign (.Evar 5462 T8) r T8) rfl hev_lt (b := false) rfl ?_
            refine wp_paren_at (C := fun r => .Eassign (.Evar 5462 T8) r T8) rfl hev_rem2 rfl ?_
            exact hSetMin (a.oend - a.op) (Nat.min_eq_right (by omega)).symm
      · have hnot5 : ¬ (a.oend - a.op < a.ml + 5) := by simpa [cond5] using hc5
        refine wp_det det_skip_seq ?_
        exact hExact a.ml m2
          (by simp [copyMatchSafeLen, hnot5]) (by intro ⟨h, _⟩; exact hnot5 h) (by omega)
          hL2 hW2 hop_va2 hw_op2 hw_oend2 hpref2 hw_match2 hK2 hwf2
    · -- Branch 2: `ml + 12 ≤ oend - op` (`LZ4_memcpy_using_offset_base`)
      have hnot12 : ¬ (a.oend - a.op < a.ml + 12) := by simpa [cond12] using hc12
      have hnot5 : ¬ (a.oend - a.op < a.ml + 5) := by omega
      have hnot_small : ¬ (a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false) := fun ⟨h, _⟩ => hnot5 h
      have hml'_eq : copyMatchSafeLen a = a.ml := by simp [copyMatchSafeLen, hnot5]
      refine wp_det det_skip_seq (wp_det det_seq (wp_det det_seq (wp_det det_do ?_)))
      have hev_cpy : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Oadd (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 5462 T8) T8) T3)
          (.Vptr a.bDst (Ptrofs.repr ((a.op + a.ml : Nat) : Int))) := by
        refine ev_binop hev_op2 hev_ml2 ?_
        have h := semAdd_T3_u64 ge.genvCenv (b := a.bDst) (s := a.op) (u := a.ml) (by omega) m2
        have heq : (a.op : Int) + (a.ml : Int) = ((a.op + a.ml : Nat) : Int) := by omega
        rwa [heq] at h
      refine wp_set_loc_at' (C := id) rfl hL2 (x := 403020) (by decide) rfl rfl rfl rfl
        hev_cpy rfl rfl fun m3 hL3 hst3 => ?_
      have hlink3 := local_store_link hst3
      have hwf3 := Mem.wf_store_of_success hwf2 hst3
      have hK3 := pk_link hK2 hlink3
      have hConsts3 := consts_of_local_store hwf₀ hConsts₀ hConsts2 hnext2 hst3
      have hW3 := hlink3.rangePerm hwf2 hW2 (fun _ _ _ => trivial)
      have hop_va3 : Mem.validAccess m3 .Mptr a.bOpPtr 0 .Writable = true := by
        unfold Mem.validAccess at hop_va2 ⊢
        rcases Bool.and_eq_true_iff.1 hop_va2 with ⟨hrp, hal⟩
        exact Bool.and_eq_true_iff.2 ⟨hlink3.rangePerm hwf2 hrp (fun _ _ _ => trivial), hal⟩
      have hpref3 := hlink3.bytesIn hwf2 hpref2 (fun _ _ _ => hbDst_lt)
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
      have hbw_le : baseWrittenLen a.op (a.op + a.ml) ≤ a.ml + 12 := baseWrittenLen_le_add12 hml4
      have hbw_cov := baseWrittenLen_covers a.op (a.op + a.ml)
      have hBasePost : ∀ (m4 : Mem),
          Mem.Wf m4 →
          BytesIn m4 a.bDst a.op (if a.offset = 0 then List.replicate a.ml 0 else copyMatchOut a.pref a.ml) →
          Modif (rng a.bDst a.op (a.op + baseWrittenLen a.op (a.op + a.ml))) m3 m4 →
          Wp (ctx S hS) (fun t v m' =>
            t = E0 ∧
            (if a.dict = 0 ∧ a.op - a.lowPrefix < a.offset then
              v = .Vint (Wrd.repr 32 (-3)) ∧ Modif (fun _ _ => False) m₀ m'
            else if a.oend - a.op < a.ml + 5 ∧ a.partialDecode = false then
              v = .Vint (Wrd.repr 32 (-2)) ∧ Modif (fun _ _ => False) m₀ m'
            else
              let ml' := copyMatchSafeLen a
              v = .Vint (Wrd.repr 32 (if a.oend - a.op < a.ml + 12 ∧ a.op + ml' = a.oend then 1 else 0)) ∧
              Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + ml' : Nat) : Int))) ∧
              BytesIn m' a.bDst a.op (if a.offset = 0 then List.replicate ml' 0 else copyMatchOut a.pref ml') ∧
              Modif (copyMatchSafeModif a) m₀ m')) n E0
            (.ExprState fn_LZ4_decompress_copyMatchSafe (.Eval .Vundef T12)
              (.Kdo (.Kseq (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3)
                (.Evalof (.Evar 403020 T3) T3) T3))
                (.Kseq (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 0)) T17))) .Kstop))) e m4) := by
        intro m4 hwf4 hcop4 hmod4
        have hL4 : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (copyMatchSafeModif a) m4 _ :=
          (loc_modifies hL3 hmod4.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
            fun b o h => by
              rcases h with h | ⟨hEq, h1, h2⟩
              · exact absurd h not_false
              · exact Or.inr ⟨hEq, h1, by omega⟩
        have hK4 := pk_link hK3 hmod4
        have hop_va4 : Mem.validAccess m4 .Mptr a.bOpPtr 0 .Writable = true := by
          unfold Mem.validAccess at hop_va3 ⊢
          rcases Bool.and_eq_true_iff.1 hop_va3 with ⟨hrp, hal⟩
          exact Bool.and_eq_true_iff.2 ⟨hmod4.rangePerm hwf3 hrp (fun _ _ _ => trivial), hal⟩
        refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
        have hev_opPtr4 := ev_loc_of_getElem? hL4 (x := 1534539352) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_cpy4 := ev_loc_of_getElem? hL4 (x := 403020) (by decide) rfl rfl rfl rfl rfl rfl
        obtain ⟨m5, hst5⟩ := deref_store_opPtr (bDst := a.bDst) (newOp := a.op + a.ml) hop_va4
        have hlink5 : Modif (rng a.bOpPtr 0 8) m4 m5 :=
          (link_store (by have := (block_of_validAccess hwf4 hop_va4).1; bomega) hst5).mono
            (fun _ _ h h' => h h') (fun _ _ _ => trivial)
        have hwf5 := Mem.wf_store_of_success hwf4 hst5
        have hK5 := pk_link hK4 hlink5
        have hL5 : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (copyMatchSafeModif a) m5 _ :=
          (loc_modifies hL4 hlink5.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
            fun b o h => by rcases h with h | h; exact h; exact Or.inl h
        have hcop5 : BytesIn m5 a.bDst a.op (if a.offset = 0 then List.replicate a.ml 0 else copyMatchOut a.pref a.ml) :=
          hlink5.bytesIn hwf4 hcop4 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
        have hld5 : Mem.load .Mptr m5 a.bOpPtr 0 = some (.Vptr a.bDst (Ptrofs.repr ((a.op + a.ml : Nat) : Int))) := by
          have h := Mem.load_store_same (by have := (block_of_validAccess hwf4 hop_va4).1; bomega) hst5
          simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using h
        refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr4) hev_cpy4 rfl
          (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
            (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst5)) rfl rfl ?_
        refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
        apply wp_ret_loc' hL5 rfl rfl
        intro m' hu' hu''
        have hmod' := ret_modif hL5 hK5 hu' hu''
        have hlink' := ret_link hwf5 hu''
        refine ⟨rfl, ?_⟩
        simp only [hnot_off_err, ↓reduceIte, hnot_small, hml'_eq, hnot12, false_and]
        exact ⟨rfl, hlink'.load hwf5 hld5 (fun _ _ _ => Or.inl hbOpPtr_lt),
          hlink'.bytesIn hwf5 hcop5 (fun _ _ _ => Or.inl hbDst_lt), hmod'⟩
      by_cases hoff0 : a.offset = 0
      · csp_call (LZ4_memcpy_using_offset_base_zero_ok S hS hC)
        refine ⟨⟨a.bDst, a.op, a.op + a.ml⟩, ?_, ?_⟩
        · spec_open
          refine ⟨?_, hConsts3, hbInc, hbDec, hbRvl,
            rangePerm_sub hW3 (by omega) (by omega),
            weakValid_of_rangePerm_le hW3 (by omega) (by omega) (by omega), by omega, by omega⟩
          simp only [hoff0, Nat.sub_zero]; rfl
        · intro t4 v4 m4 hpost4 _
          apply wp_mem_wf; intro hwf4
          dsimp only [memcpyUsingOffsetZeroSpec] at hpost4
          rcases hpost4 with ⟨rfl, rfl, hcop4, hmod4⟩
          have hcop_ml : BytesIn m4 a.bDst a.op (List.replicate a.ml 0) := by
            have htk := bytesIn_window hcop4 0 a.ml (by simp; omega)
            rw [List.drop_zero, List.take_replicate, Nat.min_eq_left (by omega)] at htk
            have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
            rwa [h0] at htk
          exact hBasePost m4 hwf4 (by simpa [hoff0] using hcop_ml) hmod4
      · csp_call (LZ4_memcpy_using_offset_base_ok S hS hC)
        refine ⟨⟨a.bDst, a.op, a.op - a.offset, a.op + a.ml, a.offset, a.pref⟩, ?_, ?_⟩
        · spec_open
          exact ⟨rfl, hConsts3, hbInc, hbDec, hbRvl, by omega, by omega, hpref_len, hpref3,
            rangePerm_sub hW3 (by omega) (by omega),
            weakValid_of_rangePerm_le hW3 (by omega) (by omega) (by omega),
            by omega, by omega⟩
        · intro t4 v4 m4 hpost4 _
          apply wp_mem_wf; intro hwf4
          dsimp only [memcpyUsingOffsetBaseSpec] at hpost4
          rcases hpost4 with ⟨rfl, rfl, hcop4, hmod4⟩
          have hcop_ml : BytesIn m4 a.bDst a.op (copyMatchOut a.pref a.ml) := by
            have htk := bytesIn_window hcop4 0 a.ml (by rw [copyMatchOut_length_cms (by omega)]; omega)
            rw [List.drop_zero, copyMatchOut_take_cms (by omega) (by omega)] at htk
            have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
            rwa [h0] at htk
          exact hBasePost m4 hwf4 (by simpa [hoff0] using hcop_ml) hmod4
  -- Step 2: `if (dict == 2) { ... } else if (dict == 0) { ... } else { assert(match == op - offset); }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_dict1 := ev_loc_of_getElem? hL1 (x := 24429709) (by decide) rfl rfl rfl rfl rfl rfl
  rcases hdict_case with hdict0 | hdict1
  · -- `dict == 0` (`noDict`)
    have hev_eq2 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
        (.Vint (Wrd.repr 32 0)) :=
      ev_binop hev_dict1 (.esr_val _ _) (by rw [hdict0]; rfl)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq2) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (.Vint (Wrd.repr 32 1)) :=
      ev_binop hev_dict1 (.esr_val _ _) (by rw [hdict0]; rfl)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    have hev_off1 := ev_loc_of_getElem? hL1 (x := 100100273112) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_low1 := ev_loc_of_getElem? hL1 (x := 27383283869156885) (by decide) rfl rfl rfl rfl rfl rfl
    have hdiff_eq : ((a.op : Int) - (a.lowPrefix : Int)) = ((a.op - a.lowPrefix : Nat) : Int) := by omega
    have hev_diff1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
        (.Vlong (Wrd.repr 64 ((a.op - a.lowPrefix : Nat) : Int))) :=
      ev_cast (ev_binop hev_op1 hev_low1 (by
        have h := semSub_T3 ge.genvCenv m1 a.bDst a.op a.lowPrefix; rwa [hdiff_eq] at h)) rfl
    let condOff := decide (a.op - a.lowPrefix < a.offset)
    have hev_gtOff : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .One
          (.Ebinop .Ogt (.Evalof (.Evar 100100273112 T8) T8)
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool condOff) :=
      ev_binop (ev_binop hev_off1 hev_diff1 (semGt_u64 ge.genvCenv (by omega) (by omega) m1))
        (.esr_val _ _) (semNe_ofBool_zero ge.genvCenv condOff m1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gtOff) ?_
    have hbvOff : boolVal (Val.ofBool condOff) T17 m1 = some condOff := by cases condOff <;> rfl
    refine wp_val_if hbvOff (fun hco => ?_) (fun hco => ?_)
    · have hoff_bad : a.op - a.lowPrefix < a.offset := by simpa [condOff] using hco
      refine wp_det det_return_some ?_
      apply wp_ret_loc' hL1 rfl rfl
      intro m' hu' hu''
      refine ⟨rfl, ?_⟩
      simp only [hdict0, hoff_bad, and_self, ↓reduceIte]
      exact ⟨rfl, ret_modif hL1 hK1 hu' hu''⟩
    · have hoff_ok : a.offset ≤ a.op - a.lowPrefix := by
        have : ¬ (a.op - a.lowPrefix < a.offset) := by simpa [condOff] using hco
        omega
      refine wp_det det_skip_seq (wp_det det_do ?_)
      have hev_m : Cstrategy.EvalSimpleRvalue ge e m1
          (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3)
          (.Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int))) := by
        refine ev_binop hev_op1 hev_off1 ?_
        have h := semSub_T3_u64 ge.genvCenv (b := a.bDst) (s := a.op) (u := a.offset) (by omega) m1
        have heq : (a.op : Int) - (a.offset : Int) = ((a.op - a.offset : Nat) : Int) := by omega
        rwa [heq] at h
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 1362219670) (by decide) rfl rfl rfl rfl
        hev_m rfl rfl fun m2 hL2 hst2 => ?_
      have hlink2 := local_store_link hst2
      have hwf2 := Mem.wf_store_of_success hwf1 hst2
      have hK2 := pk_link hK1 hlink2
      have hnext2 := Nat.le_trans hnext1 hlink2.unch.nextblock
      have hConsts2 := consts_of_local_store hwf₀ hConsts₀ hConsts1 hnext1 hst2
      have hW2 := hlink2.rangePerm hwf1 hW1 (fun _ _ _ => trivial)
      have hop_va2 : Mem.validAccess m2 .Mptr a.bOpPtr 0 .Writable = true := by
        unfold Mem.validAccess at hop_va1 ⊢
        rcases Bool.and_eq_true_iff.1 hop_va1 with ⟨hrp, hal⟩
        exact Bool.and_eq_true_iff.2 ⟨hlink2.rangePerm hwf1 hrp (fun _ _ _ => trivial), hal⟩
      have hw_op2 := weakValid_of_link hlink2 hw_op1 trivial trivial
      have hw_oend2 := weakValid_of_link hlink2 hw_oend1 trivial trivial
      obtain ⟨_, hpref₀, hw_match₀⟩ := hpref_spec hoff_ok
      have hpref_m : BytesIn m a.bDst ((a.op - a.offset : Nat) : Int) a.pref := hlink.bytesIn hwf₀ hpref₀ (fun _ _ _ => hbDst_lt)
      have hpref1 := hlink1.bytesIn hwf hpref_m (fun _ _ _ => hbDst_lt)
      have hpref2 := hlink2.bytesIn hwf1 hpref1 (fun _ _ _ => hbDst_lt)
      have hw_match_m := weakValid_of_link hlink hw_match₀ trivial trivial
      have hw_match1 := weakValid_of_link hlink1 hw_match_m trivial trivial
      have hw_match2 := weakValid_of_link hlink2 hw_match1 trivial trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      exact hAfterDict m2 hL2 hoff_ok hConsts2 hW2 hop_va2 hw_op2 hw_oend2 hpref2 hw_match2 hK2 hwf2 hnext2
  · -- `dict == 1` (`withPrefix64k`)
    obtain ⟨hoff_ok, hmatch_eq⟩ := hdict1_spec hdict1
    have hev_eq2 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
        (.Vint (Wrd.repr 32 0)) :=
      ev_binop hev_dict1 (.esr_val _ _) (by rw [hdict1]; rfl)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq2) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (.Vint (Wrd.repr 32 0)) :=
      ev_binop hev_dict1 (.esr_val _ _) (by rw [hdict1]; rfl)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := false) rfl) (step_void_zero_stmt (wp_det det_skip_seq ?_))
    obtain ⟨_, hpref₀, hw_match₀⟩ := hpref_spec hoff_ok
    have hpref_m : BytesIn m a.bDst ((a.op - a.offset : Nat) : Int) a.pref := hlink.bytesIn hwf₀ hpref₀ (fun _ _ _ => hbDst_lt)
    have hpref1 := hlink1.bytesIn hwf hpref_m (fun _ _ _ => hbDst_lt)
    have hw_match_m := weakValid_of_link hlink hw_match₀ trivial trivial
    have hw_match1 := weakValid_of_link hlink1 hw_match_m trivial trivial
    have hL1' : Loc ge fn_LZ4_decompress_copyMatchSafe e m₀ (fun _ _ => False) m1
        [ some (.Vptr a.bOpPtr Ptrofs.zero)
        , some (.Vptr a.bDst (Ptrofs.repr a.oend))
        , some (.Vptr a.bDst (Ptrofs.repr ((a.op - a.offset : Nat) : Int)))
        , some (.Vlong (Wrd.repr 64 a.offset))
        , some (.Vlong (Wrd.repr 64 a.ml))
        , some (.Vint (Wrd.repr 32 (if a.partialDecode then 1 else 0)))
        , some (.Vint (Wrd.repr 32 a.dict))
        , some (.Vptr a.bDst (Ptrofs.repr a.lowPrefix))
        , some (.Vlong (Wrd.repr 64 0))
        , some (.Vlong (Wrd.repr 64 0))
        , some (.Vint (Wrd.repr 32 a.checkOffset))
        , some (.Vptr a.bDst (Ptrofs.repr a.op))
        , none, none, none ] := by
      have h0 : Ptrofs.repr 0 = Ptrofs.zero := rfl
      have hidx : idx fn_LZ4_decompress_copyMatchSafe 5720 = 11 := by decide
      simpa [hmatch_eq, Val.loadResult, MemoryChunk.Mptr, Archi.ptr64, h0, hidx] using hL1
    exact hAfterDict m1 hL1' hoff_ok hConsts1 hW1 hop_va1 hw_op1 hw_oend1 hpref1 hw_match1 hK1 hwf1 hnext1

/-- Standalone specification theorem for `LZ4_decompress_copyMatchSafe` (`noDict` and `withPrefix64k`). -/
theorem LZ4_decompress_copyMatchSafe_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_copyMatchSafe
      (copyMatchSafeSpec.full ge fdC_LZ4_decompress_copyMatchSafe) :=
  (LZ4_decompress_copyMatchSafe_body S hS hC).ok

/-! ## `safe_match_copy_body` through end of `safe_decode` loop body -/

/-- Extract validAccess + current value of local `op` (slot 13) from `Loc` for `&op` calls. -/
theorem op_cell_of_loc {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bDst : Block} {opOff : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m vs)
    (hop : vs[13]? = some (some (.Vptr bDst (Ptrofs.repr opOff)))) :
    Mem.load .Mptr m (m₀.nextblock + 13) 0 = some (.Vptr bDst (Ptrofs.repr opOff)) ∧
    Mem.validAccess m .Mptr (m₀.nextblock + 13) 0 .Writable = true := by
  obtain ⟨hbk, hslot⟩ := hL.frame.blk 13 (by decide)
  obtain ⟨ch, hcm, hld⟩ := hslot _ hop
  have hch : ch = .Mptr := by
    dsimp only [declChunk, decls, fn_LZ4_decompress_generic, T3, accessMode] at hcm
    cases hcm; rfl
  subst hch
  refine ⟨hld, ?_⟩
  unfold Mem.validAccess
  refine Bool.and_eq_true_iff.2 ⟨?_, by decide⟩
  refine (rangePerm_iff m (m₀.nextblock + 13) .Cur .Writable 0 8).2 fun o h1 h2 => ?_
  have hfr := hbk.perm o h1 (by change o < sizeof ge.genvCenv T3; exact h2)
  exact perm_of_freeable hfr

/-- Update `Loc` after `LZ4_decompress_copyMatchSafe(&op, ...)` modifies `(m₀.nextblock + 13, [0,8))`
    and `[opCur, oend)` inside `outFootprint x`. -/
theorem loc_of_copyMatchSafe_op {e : CEnv} {m₀ m m' : Mem} {x : Decompress64kArgs}
    {vs : List (Option Val)} {opCur newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hDst_lt : x.bDst < m₀.nextblock)
    (hop_ge : x.dstOff ≤ opCur)
    (hmod : Modif (fun b o => rng (m₀.nextblock + 13) 0 8 b o ∨ rng x.bDst opCur (x.dstOff + outCap x) b o) m m')
    (hload : Mem.load .Mptr m' (m₀.nextblock + 13) 0 = some (.Vptr x.bDst (Ptrofs.repr newOp))) :
    Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m'
      (vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr newOp)))) := by
  have hn := hL.next
  refine ⟨⟨by simp [hL.frame.len], fun i hi => ?_⟩,
    Mem.unchangedOn_trans hL.fr (Mem.unchangedOn_mono hmod.unch fun b o hb hnotW => ?_),
    hL.wf₀, Nat.le_trans hL.next hmod.unch.nextblock, hL.ent⟩
  · obtain ⟨hbk, hl'⟩ := hL.frame.blk i hi
    have hv : Mem.validBlock m (m₀.nextblock + i) = true := by simp [Mem.validBlock]; bomega
    by_cases hij : i = 13
    · subst hij
      refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
      rw [List.getElem?_set_self (by rw [hL.frame.len]; exact hi)] at hw
      cases hw
      exact ⟨.Mptr, show declChunk ge.genvCenv T3 = some .Mptr from rfl, hload⟩
    · have hne13 : m₀.nextblock + i ≠ m₀.nextblock + 13 := by bomega
      have hneDst : m₀.nextblock + i ≠ x.bDst := by bomega
      have hP : ∀ o, ¬ (rng (m₀.nextblock + 13) 0 8 (m₀.nextblock + i) o ∨
          rng x.bDst opCur (x.dstOff + outCap x) (m₀.nextblock + i) o) := by
        intro o h; rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
        · exact hne13 hEq
        · exact hneDst hEq
      refine ⟨lblock_unchanged hmod.unch hbk hv (fun o _ _ => hP o), fun w hw => ?_⟩
      rw [List.getElem?_set_ne (by omega)] at hw
      obtain ⟨ch, hcm, hld⟩ := hl' w hw
      exact ⟨ch, hcm, load_unchanged hmod.unch hv (fun _ _ _ => hP _) hld⟩
  · intro h
    rcases h with ⟨hEq, _, _⟩ | ⟨hEq, h1, h2⟩
    · exact absurd hEq (by have := hb.1; bomega)
    · exact hb.2 ⟨hEq, by omega, h2⟩

/-- `WpA` for `sSafeMatchStart` with continuation `k` (`safe_match_copy_body:`
    through the end of the `safe_decode` `while (1)` loop body). -/
theorem safeMatchBody_k (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x)
    (k : Cont) (N : Nat) (hk : callCont k = .Kstop)
    (_hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hCont : Conts (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀)) :
    ∀ t m, SafeMatchBodyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic sSafeMatchStart k e m) := by
  intro t m hP j hj
  rcases hP with ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfter, mid, lits, offset, ml, ip0, op0, lim,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hSteps, hStep, hHist, hSrc, hW, hConsts, hK, hwf,
    hnext, hip0_le, hL⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, hout_lt, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hvalid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hcap_lt : outCap x < 2 ^ 31 := by rw [hcap_eq]; omega
  have hdst_cap_bound : x.dstOff + outCap x < 2 ^ 64 := by
    rw [hcap_eq]; exact (hout_valid houtPos).2
  obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
  let curOut := mid ++ lits
  have hcur_len : curOut.length ≤ outCap x := hcur_le
  have hHist' : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) := by
    simpa [curOut, List.append_assoc] using hHist
  let opCur := x.dstOff + curOut.length
  let oendCur := x.dstOff + outCap x
  let matchCur := opCur - offset
  have hhist_len : (x.prefix64k ++ curOut).length = 65535 + curOut.length := by simp [hpre_len]
  let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
  have hpref_len : prefSlice.length = offset := by
    simp only [prefSlice, List.length_drop, List.length_append, hpre_len]; omega
  have hpref_in : BytesIn m x.bDst matchCur prefSlice := by
    have hw := bytesIn_window hHist' (65535 + curOut.length - offset) offset (by rw [hhist_len]; omega)
    have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset = prefSlice := by
      simp only [prefSlice, hhist_len]
      exact List.take_of_length_le (by simp [hhist_len]; omega)
    rw [htake] at hw
    have hoff : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) = (matchCur : Int) := by omega
    rwa [hoff] at hw
  obtain ⟨hop_ld, hop_va⟩ := op_cell_of_loc hL (bDst := x.bDst) (opOff := opCur) rfl
  have hW_op : Mem.rangePerm m x.bDst opCur oendCur .Cur .Writable = true :=
    rangePerm_sub hW (by omega) (by omega)
  have hw_op : Mem.weakValidPointer m x.bDst opCur = true :=
    weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
  have hw_oend : Mem.weakValidPointer m x.bDst oendCur = true :=
    weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
  have hw_match : Mem.weakValidPointer m x.bDst matchCur = true :=
    weakValid_of_bytesIn hHist' (by omega) (by rw [hhist_len]; omega) (by rw [hhist_len]; omega)
  -- Step 1: `matchStatus = LZ4_decompress_copyMatchSafe(&op, oend, match, offset, ml, partialDecoding, dict, lowPrefix, dictEnd, dictSize, checkOffset);`
  refine wp_det det_seq (wp_det det_do ?_)
  let cmsArgs : CopyMatchSafeArgs :=
    { bOpPtr := m₀.nextblock + 13
      bDst := x.bDst
      op := opCur
      oend := oendCur
      lowPrefix := x.dstOff - 65535
      matchVal := .Vptr x.bDst (Ptrofs.repr matchCur)
      offset := offset
      ml := ml
      partialDecode := x.partialDecode
      dict := 1
      checkOffset := 0
      pref := prefSlice }
  csp_call (LZ4_decompress_copyMatchSafe_ok S hS hC)
  refine ⟨cmsArgs, ?_, ?_⟩
  · spec_open
    exact ⟨rfl, hConsts, hbInc, hbDec, hbRvl,
      by dsimp only [cmsArgs]; bomega, by dsimp only [cmsArgs]; bomega,
      by dsimp only [cmsArgs]; bomega, by dsimp only [cmsArgs]; bomega,
      Or.inr rfl, fun _ => ⟨by dsimp only [cmsArgs]; omega, rfl⟩,
      by dsimp only [cmsArgs]; omega, by dsimp only [cmsArgs]; omega,
      by dsimp only [cmsArgs]; omega, hoff_lt, hml4, hml_bound,
      hop_ld, hop_va, fun _ => ⟨hpref_len, hpref_in, hw_match⟩,
      hW_op, hw_op, hw_oend⟩
  · intro t1 v1 m1 hpost1 _
    apply wp_mem_wf; intro hwf1
    dsimp only [copyMatchSafeSpec] at hpost1
    rcases hpost1 with ⟨rfl, hres1⟩
    dsimp only [cmsArgs] at hres1; simp only [show ¬ ((1 : Nat) = 0 ∧ opCur - (x.dstOff - 65535) < offset) by omega] at hres1
    by_cases hsmall : oendCur - opCur < ml + 5 ∧ x.partialDecode = false
    · -- Error: `LZ4_dec_dstTooSmall` (`-2`)
      simp only [hsmall, ↓reduceIte] at hres1
      rcases hres1 with ⟨rfl, hmod1⟩
      have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
        (loc_modifies hL hmod1.unch (fun _ _ _ h => h.elim)).mono fun _ _ h => by
          rcases h with h | h; exact h; exact h.elim
      have hK1 := pk_link hK hmod1
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 106617419185039463062)
        (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
      have hlink2 := local_store_link hst2
      have hK2 := pk_link hK1 hlink2
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- `if (matchStatus == 0) continue;` -> false
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_st2 := ev_loc_of_getElem? hL2 (x := 106617419185039463062) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
        (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- `if (matchStatus == 1) break;` -> false
      refine wp_det det_seq (wp_det det_if ?_)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
        (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- `if (incompleteInput) goto _incomplete;` -> false
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_inc2 := ev_loc_of_getElem? hL2 (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc2) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
      -- `return (int)matchStatus;` (`-2`)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_st2 rfl) ?_
      apply wp_ret_loc' hL2 hk rfl
      intro m' hu' hu''
      exact ⟨rfl, ⟨-2, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL2 hK2 hu' hu''⟩
    · -- Success: match copied (`ml'` bytes)
      simp only [hsmall, ↓reduceIte] at hres1
      rcases hres1 with ⟨rfl, hld_op1, hcop1, hmod1⟩
      let ml' := if oendCur - opCur < ml + 5 then min ml (oendCur - opCur) else ml
      have hml'_le : ml' ≤ oendCur - opCur := by
        dsimp only [ml']
        by_cases h5 : oendCur - opCur < ml + 5
        · simp only [h5, ↓reduceIte]; exact Nat.min_le_right _ _
        · simp only [h5, ↓reduceIte]; omega
      have hld_op1' : Mem.load .Mptr m1 (m₀.nextblock + 13) 0 =
          some (.Vptr x.bDst (Ptrofs.repr ((opCur + ml' : Nat) : Int))) := by
        simpa [copyMatchSafeLen, ml'] using hld_op1
      have hL1 := loc_of_copyMatchSafe_op hL hbDst_lt (by dsimp only [opCur]; omega) hmod1 hld_op1'
      have hK1 := pk_link hK hmod1
      have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
      have hmod1' : Modif (fun b o => rng (m₀.nextblock + 13) 0 8 b o ∨ rng x.bDst opCur oendCur b o) m m1 :=
        hmod1
      have hConsts1 : Lz4Consts m1 := by
        refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
        · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbInc hEq.symm)
            (hConsts.inc32 i hi)
        · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbDec hEq.symm)
            (hConsts.dec64 i hi)
        · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbRvl hEq.symm)
            hConsts.rvlErr
      have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
        hmod1'.bytesIn hwf hSrc fun o ho1 ho2 h => by
          rcases h with ⟨hEq, _, _⟩ | ⟨hEq, h1, h2⟩
          · bomega
          · rcases hdisj hsrcPos houtPos with hne | hle | hge
            · exact hne hEq
            · dsimp only [opCur] at h1; omega
            · dsimp only [oendCur] at h2; rw [hcap_eq] at h2; omega
      have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod1'.rangePerm hwf hW (fun _ _ _ => trivial)
      have hHist_pre1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
        hmod1'.bytesIn hwf hHist' fun o ho1 ho2 h => by
          rcases h with ⟨hEq, _, _⟩ | ⟨_, h1, _⟩
          · bomega
          · rw [hhist_len] at ho2; dsimp only [opCur] at h1; omega
      have hmatchBytes_eq :
          (if offset = 0 then List.replicate ml' 0 else copyMatchOut prefSlice ml') =
            applyMatch (x.prefix64k ++ curOut) offset ml' := by
        unfold applyMatch
        by_cases h0 : offset = 0
        · simp [h0]
        · simp [h0, prefSlice]
      have hcop1' : BytesIn m1 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml') := by
        simpa [copyMatchSafeLen, ml', hmatchBytes_eq] using hcop1
      have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int)
          (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml')) :=
        bytesIn_prefix_extend h64 hpre_len hHist_pre1 hcop1'
      -- Store `matchStatus` (slot 35)
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 106617419185039463062)
        (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
      have hlink2 := local_store_link hst2
      have hwf2 := Mem.wf_store_of_success hwf1 hst2
      have hK2 := pk_link hK1 hlink2
      have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
      have hConsts2 := consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
      have hSrc2 := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
      have hHist2 := hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
      have hW2 := hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      have hev_st2 := ev_loc_of_getElem? hL2 (x := 106617419185039463062) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      by_cases hdone : oendCur - opCur < ml + 12 ∧ opCur + ml' = oendCur
      · -- `matchStatus == 1` (`LZ4_dec_done`): `partialDecoding` filled the output buffer -> `break`!
        have hpd_true : x.partialDecode = true := by
          cases hpd : x.partialDecode with
          | true => rfl
          | false =>
            have h5_not : ¬ (oendCur - opCur < ml + 5) := fun h5 => hsmall ⟨h5, hpd⟩
            have hml'_eq : ml' = ml := by simp [ml', h5_not]
            omega
        have hev_st2_1 : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 1)) := by
          have hcond : oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur := hdone
          have h1 : (if oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur then (1 : Int) else 0) = 1 :=
            by rw [ite_eq_left_iff]; intro h; exact absurd hcond h
          simpa [Val.loadResult, castIntInt, h1, cmsArgs] using hev_st2
        -- `if (matchStatus == 0) continue;` -> false
        refine wp_det det_seq (wp_det det_if ?_)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_st2_1 (.esr_val _ _) rfl) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `if (matchStatus == 1) break;` -> true!
        refine wp_det det_seq (wp_det det_if ?_)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_st2_1 (.esr_val _ _) rfl) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml'
        have hnewOut_len : newOut.length = outCap x := by
          have : (applyMatch (x.prefix64k ++ curOut) offset ml').length = ml' :=
            applyMatch_length (by simp [hpre_len]; omega)
          simp only [newOut, List.length_append, this]; dsimp only [opCur, oendCur] at hdone; omega
        have hout2 : BytesIn m2 x.bDst x.dstOff newOut := by
          have hw := bytesIn_window hHist2 65535 newOut.length (by simp [hpre_len, newOut])
          have hd : (x.prefix64k ++ newOut).drop 65535 = newOut := by
            rw [List.drop_append_of_le_length (by omega), ← hpre_len]; simp
          rw [hd, List.take_length] at hw
          have hoff : ((x.dstOff - 65535 : Nat) : Int) + ((65535 : Nat) : Int) = (x.dstOff : Int) := by omega
          rwa [hoff] at hw
        have hdec : DecodesSpec x newOut := by
          unfold DecodesSpec; simp only [hpd_true, ↓reduceIte]
          have hml'_le_ml : ml' ≤ ml := by
            dsimp only [ml']
            by_cases h5 : oendCur - opCur < ml + 5
            · simp only [h5, ↓reduceIte]; exact Nat.min_le_left _ _
            · simp only [h5, ↓reduceIte]; omega
          have hpref_take : (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset ml).take (outCap x) = newOut := by
            have hcur_eq : mid ++ lits = curOut := rfl
            have htk := List.take_append (i := outCap x) (l₁ := curOut)
              (l₂ := applyMatch (x.prefix64k ++ curOut) offset ml)
            rw [List.take_of_length_le hcur_len] at htk
            have hrem_eq : outCap x - curOut.length = ml' := by
              dsimp only [opCur, oendCur] at hdone; omega
            rw [hrem_eq, applyMatch_take (by simp [hpre_len]; omega) hml'_le_ml] at htk
            simpa [newOut, curOut, List.append_assoc] using htk
          refine Or.inr ⟨ipBefore, mid, hSteps, Or.inr ⟨ipAfter,
            mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset ml, hStep, ?_, hpref_take.symm⟩⟩
          have : (applyMatch (x.prefix64k ++ mid ++ lits) offset ml).length = ml :=
            applyMatch_length (by simp [hpre_len]; omega)
          simp only [List.length_append, this]
          dsimp only [opCur, oendCur, curOut] at hdone
          simp only [List.length_append] at hdone
          omega
        have hbreak : SafeBreakInv x e m₀ E0 m2 := by
          refine ⟨rfl, hsrcPos, houtPos, newOut, by rw [hnewOut_len]; exact Nat.le_refl _, hdec, hout2, hK2, hwf2, hnext2,
            _, hL2, ?_, ?_⟩
          · have hidx : idx fn_LZ4_decompress_generic 106617419185039463062 = 35 := by decide
            rw [hidx, List.getElem?_set_ne (by omega : 35 ≠ 1), List.getElem?_set_ne (by omega : 13 ≠ 1)]; rfl
          · have hop_eq : opCur + ml' = x.dstOff + newOut.length := by
              dsimp only [opCur, oendCur] at hdone ⊢; omega
            have hidx : idx fn_LZ4_decompress_generic 106617419185039463062 = 35 := by decide
            rw [hidx, List.getElem?_set_ne (by omega : 35 ≠ 13), List.getElem?_set_self (by simp [frame64k_length]), hop_eq]
            simp [Int.natCast_add]
        exact wp_det det_break_seq (hCont.brk E0 m2 hbreak j hj)
      · -- `matchStatus == 0` (`LZ4_dec_ok`): `ml' = ml`, continue safe loop!
        have hml'_eq : ml' = ml := by
          dsimp only [ml']
          by_cases h5 : oendCur - opCur < ml + 5
          · simp only [h5, ↓reduceIte]
            cases hpd : x.partialDecode with
            | false => exact False.elim (hsmall ⟨h5, hpd⟩)
            | true =>
              by_cases hlt : ml ≤ oendCur - opCur
              · exact Nat.min_eq_left hlt
              · exfalso; apply hdone
                refine ⟨by omega, ?_⟩
                simp only [ml', h5, ↓reduceIte,
                  Nat.min_eq_right (by omega : oendCur - opCur ≤ ml)]
                omega
          · simp only [h5, ↓reduceIte]
        have hev_st2_0 : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 0)) := by
          have hcond : ¬ (oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur) := hdone
          have h0 : (if oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur then (1 : Int) else 0) = 0 := by
            simp only [hcond, ↓reduceIte]
          simpa [Val.loadResult, castIntInt, h0, cmsArgs] using hev_st2
        -- `if (matchStatus == 0) continue;` -> true!
        refine wp_det det_seq (wp_det det_if ?_)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_st2_0 (.esr_val _ _) rfl) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml
        have hnewOut_len : newOut.length = curOut.length + ml := by
          have : (applyMatch (x.prefix64k ++ curOut) offset ml).length = ml :=
            applyMatch_length (by simp [hpre_len]; omega)
          simp [newOut, this]
        have hSteps' : Lz4Steps x.prefix64k x.srcBytes 0 [] ipAfter newOut := by
          refine Lz4Steps.step hSteps ?_
          simpa [newOut, curOut, List.append_assoc] using hStep
        have hL_next : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
            (frame64k x
              (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
              (some (x.dstOff + newOut.length)) (some oendCur)
              (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
              none none none none) := by
          have hop_eq : opCur + ml' = x.dstOff + newOut.length := by
            dsimp only [opCur]; omega
          rw [hop_eq] at hL2
          exact loc_frame64k_set_status_op hL2
        have hHist2' : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ newOut) := by
          simpa [newOut, hml'_eq] using hHist2
        have hloop : SafeLoopInv x e m₀ E0 m2 :=
          ⟨rfl, hsrcPos, houtPos, ipAfter, newOut, ip0, op0, lim,
            ⟨by omega, by omega, hSteps', hHist2', hSrc2, hW2, hConsts2, hK2, hwf2, hnext2⟩,
            hip_lt, hip0_le, hL_next⟩
        exact wp_det det_continue_seq (hCont.cont E0 m2 hloop j hj)

/-! ## `safe_match_copy:` (fast-loop handoff) -/

/-- `WpA` for `safe_match_copy:` (initializes safe-loop limits and jumps to `safe_match_copy_body:`). -/
theorem safeMatchCopy_kseq (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x) (N : Nat)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N) :
    ∀ t m, SafeMatchCopyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 18)) (.Kseq (bodyTail 19) .Kstop) e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, hsrc23, hout64,
    ipBefore, ipAfter, mid, lits, offset, ml,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt,
    hSteps, hStep, hHist, hSrc, hW, hConsts, hK, hwf, hnext, hL⟩ j hj
  obtain ⟨hConsts0, _, _, _, _, _, _, _, _, hpre_len, hpre0, hsrc_valid, hout_valid, _⟩ := hvalid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrc_end_bound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdst_end_bound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let iendOff := x.srcOff + x.srcBytes.length
  let oendOff := x.dstOff + outCap x
  let opCur := x.dstOff + (mid ++ lits).length
  let matchCur := opCur - offset
  -- Step 18: `shortiend = (iend - 14) - 2;` (slot 17)
  refine wp_det det_do ?_
  have hev_iend0 := ev_loc_of_getElem? hL (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_si : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 2)) T17) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 16 : Nat) : Int))) := by
    refine ev_binop (ev_binop hev_iend0 (.esr_val _ _)
      (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m)) (.esr_val _ _) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := (iendOff : Int) - 14) (d := 2)
      ⟨by omega, by omega⟩ m
    have heq : (iendOff : Int) - 14 - 2 = ((iendOff - 16 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL (x := 21775710170219612) (by decide) rfl rfl rfl rfl
    hev_si rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendOff .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 19: `shortoend = (oend - 14) - 18;` (slot 18)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_oend1 := ev_loc_of_getElem? hL1 (x := 20280216) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_so : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3)
        (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 18)) T17) T3)
      (.Vptr x.bDst (Ptrofs.repr ((oendOff - 32 : Nat) : Int))) := by
    refine ev_binop (ev_binop hev_oend1 (.esr_val _ _)
      (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m1)) (.esr_val _ _) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bDst) (s := (oendOff : Int) - 14) (d := 18)
      ⟨by omega, by omega⟩ m1
    have heq : (oendOff : Int) - 14 - 18 = ((oendOff - 32 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 21775716612670556) (by decide) rfl rfl rfl rfl
    hev_so rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 : Lz4Consts m2 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
  have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
  have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendOff .Cur .Writable = true :=
    hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 20: `iendRvlLit = iend - ((1U << (8 - 4)) - 1);` (`iend - 15`, slot 19)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_iend2 := ev_loc_of_getElem? hL2 (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_rl : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 15 : Nat) : Int))) := by
    refine ev_binop hev_iend2 hev_15 ?_
    have h := semSub_T3_uint ge.genvCenv (b := x.bSrc) (s := iendOff) (u := 15) (by omega) m2
    have heq : (iendOff : Int) - ((15 : Nat) : Int) = ((iendOff - 15 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL2 (x := 1680613796436341650) (by decide) rfl rfl rfl rfl
    hev_rl rfl rfl fun m3 hL3 hst3 => ?_
  have hlink3 := local_store_link hst3
  have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
  have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
  have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hConsts3 : Lz4Consts m3 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendOff .Cur .Writable = true :=
    hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 21: `iendRvlMatch = iend - (1 + 5);` (`iend - 6`, slot 20)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_iend3 := ev_loc_of_getElem? hL3 (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_rm : Cstrategy.EvalSimpleRvalue ge e m3
      (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 6 : Nat) : Int))) := by
    refine ev_binop hev_iend3 (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := iendOff) (d := 6) ⟨by omega, by omega⟩ m3
    have heq : (iendOff : Int) - 6 = ((iendOff - 6 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL3 (x := 5991105582827239207826) (by decide) rfl rfl rfl rfl
    hev_rm rfl rfl fun m4 hL4 hst4 => ?_
  have hlink4 := local_store_link hst4
  have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
  have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
  have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts4 : Lz4Consts m4 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist4 : BytesIn m4 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW4 : Mem.rangePerm m4 x.bDst x.dstOff oendOff .Cur .Writable = true :=
    hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 22: `goto safe_match_copy_body;`
  refine wp_det det_seq ?_
  let lim : SafeLimits x x.srcOff x.dstOff :=
    { si := iendOff - 16
      so := oendOff - 32
      rl := iendOff - 15
      rm := iendOff - 6
      hsi_lo := by omega
      hsi_hi := by omega
      hsi_safe := fun ip _ hip => ⟨by omega, by omega⟩
      hso_lo := by omega
      hso_hi := by omega
      hrl_lo := by omega
      hrl_hi := by omega
      hrl_eq := Or.inl (by omega)
      hrm_lo := by omega
      hrm_hi := by omega
      hrm_eq := Or.inl (by omega) }
  have hL_target : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4
      (frame64k x
        (some (x.srcOff + ipAfter)) (some iendOff)
        (some opCur) (some oendOff)
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        (some matchCur) (some offset) (some ml) none) := by
    refine loc_weaken_vals hL4 rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact hv
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 => exact hv
    | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
    | _ + 36 => cases hv
  exact wp_goto_lbl (lbl := lblSafeMatchCopyBody) rfl hj hLbl findLabel_safeMatchCopyBody
    (by
      simp only [labelInv, show lblSafeMatchCopyBody ≠ lblSafeDecode by decide,
        show lblSafeMatchCopyBody ≠ lblSafeMatchCopy by decide, ite_false, ite_true]
      exact ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfter, mid, lits, offset, ml,
        x.srcOff, x.dstOff, lim, hip_lt, hcur_le, hml4, hml_bound, hoff_lt,
        hSteps, hStep, hHist4, hSrc4, hW4, hConsts4, hK4, hwf4, hnext4, by omega, hL_target⟩)

end Decompress64k
end Lz4Proof
