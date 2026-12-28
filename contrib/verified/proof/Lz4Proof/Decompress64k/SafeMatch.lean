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
          (.Kseq (bodyTail 36) .Kstop) e m) :=
  err_label_ok S hS x e m₀ (-2) (Or.inr rfl) (bodyTail 36) rfl N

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
  have hev_op_c : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Evalof (.Evar 5720 T3) T3) T19)
      (.Vptr x.bDst (Ptrofs.repr ((x.dstOff + out.length : Nat) : Int))) :=
    ev_cast hev_op rfl
  have hev_sub : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ecast (.Evalof (.Evar 5720 T3) T3) T19)
        (.Evalof (.Evar 382733 T19) T19) T15)
      (.Vlong (Wrd.repr 64 (out.length : Int))) := by
    refine ev_binop hev_op_c hev_dst ?_
    have h := semSub_ptr_T19 ge.genvCenv m x.bDst ((x.dstOff + out.length : Nat) : Int) (x.dstOff : Int)
    have hd : ((x.dstOff + out.length : Nat) : Int) - (x.dstOff : Int) = (out.length : Int) := by omega
    rwa [hd] at h
  have hev_ret : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Ecast (.Evalof (.Evar 5720 T3) T3) T19)
        (.Evalof (.Evar 382733 T19) T19) T15) T17)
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

/-- Helper: slots `21..42` in `frame64k ... none none none none` are all `none`. -/
theorem frame64k_none_ge21 (x : Decompress64kArgs) (ip iend op oend si so rl rm : Option Nat)
    {i : Nat} {v : Val} (hge : 21 ≤ i)
    (hv : (frame64k x ip iend op oend si so rl rm none none none none)[i]? = some (some v)) :
    False := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    omega
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
  | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 =>
    cases hv
  | _ + 61 =>
    cases hv

/-- Update slot 13 (`op`) in `frame64k` and drop slots 21..42 (`match`/`offset`/`ml`/`cpy`). -/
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

/-- Update slot 13 (`op`) after also having set slot 56 (`cpy__1`), and drop slots 21..60. -/
theorem loc_frame64k_set_cpy_op {ge : CGenv} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {x : Decompress64kArgs} {ip iend oldOp oend si so rl rm : Option Nat}
    {mo off ml fo : Option Nat} {cpyVal : Option Val} {newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m
      (((frame64k x ip iend oldOp oend si so rl rm mo off ml fo).set 56 cpyVal).set 13
        (some (.Vptr x.bDst (Ptrofs.repr newOp))))) :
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

/-! ## `safe_match_copy_body` through end of `safe_decode` loop body -/

/-- `WpA` for `sSafeMatchStart` with continuation `.Kseq sSafeMatchRest k` (`safe_match_copy_body:`
    through the end of the `safe_decode` `while (1)` loop body). -/
theorem safeMatchBody_kseq (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x)
    (k : Cont) (N : Nat) (hk : callCont k = .Kstop)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hCont : Conts (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀)) :
    ∀ t m, SafeMatchBodyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic sSafeMatchStart (.Kseq sSafeMatchRest k) e m) := by
  intro t m hP j hj
  rcases hP with ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfter, mid, lits, offset, ml, ip0, op0, lim,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hSteps, hStep, hHist, hSrc, hW, hConsts, hK, hwf,
    hnext, hip0_le, hL⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, hout_lt, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, hwSrc0, hwDst0, hdisj, hsrc_bound, hdst_bound⟩ := hvalid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨hlen, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hcap_lt : outCap x < 2 ^ 31 := by rw [hcap_eq]; omega
  have hdst_cap_bound : x.dstOff + outCap x < 2 ^ 64 := by
    rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  have hcur_len : curOut.length ≤ outCap x := hcur_le
  have hHist : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) := by
    simpa [curOut, List.append_assoc] using hHist
  let opCur := x.dstOff + curOut.length
  let oendCur := x.dstOff + outCap x
  let matchCur := opCur - offset
  have hhist_len : (x.prefix64k ++ curOut).length = 65535 + curOut.length := by
    simp [hpre_len]
  have hrem_lt : outCap x - curOut.length < 2 ^ 64 := by omega
  have hrem_eq : ((oendCur : Int) - (opCur : Int)) = ((outCap x - curOut.length : Nat) : Int) := by
    omega
  -- Step 9 (`safe_match_copy_body:`): `assert(op <= oend)` -> `(void)0`
  refine step_void_zero_stmt (wp_det det_skip_seq ?_)
  -- Step 10: `if (dict == usingExtDict) { ... } else if (checkOffset && ...) goto _offset_error;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_dict := ev_loc_of_getElem? hL (x := 24429709) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dict_eq : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
      (.Vint (Wrd.repr 32 0)) :=
    ev_binop hev_dict (.esr_val _ _) rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_dict_eq) ?_
  refine wp_det (det_val_if (b := false) rfl) ?_
  -- `else if (dict == noDict)` -> `dict == 1 != 0`, false
  refine wp_det det_if ?_
  have hev_dict_noDict : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (.Vint (Wrd.repr 32 0)) :=
    ev_binop hev_dict (.esr_val _ _) rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_dict_noDict) ?_
  refine wp_det (det_val_if (b := false) rfl) ?_
  -- `else if (checkOffset && unlikely(match < lowPrefix))` -> `checkOffset == 0`, short-circuit false
  refine wp_det det_if ?_
  have hev_chk := ev_loc_of_getElem? hL (x := 107481849862433072204) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_seqand_at (C := id) rfl hev_chk (b := false) rfl ?_
  refine wp_det (det_val_if (b := false) rfl) ?_
  refine wp_det det_skip_seq ?_
  -- Step 11: `assert(match >= lowPrefix)` -> `(void)0`
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Helper: evaluate `(size_t)(oend - op)` = `outCap x - curOut.length`
  have hev_oend := ev_loc_of_getElem? hL (x := 20280216) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op := ev_loc_of_getElem? hL (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ml := ev_loc_of_getElem? hL (x := 5462) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_match := ev_loc_of_getElem? hL (x := 1362219670) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_off := ev_loc_of_getElem? hL (x := 100100273112) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_rem : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
      (.Vlong (Wrd.repr 64 ((outCap x - curOut.length : Nat) : Int))) :=
    ev_cast (ev_binop hev_oend hev_op (by
      have h := semSub_T3 ge.genvCenv m x.bDst oendCur opCur
      rwa [hrem_eq] at h)) rfl
  -- Step 13: `if (unlikely(ml + (2*8 - 4) > (size_t)(oend - op)))`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_12 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
        (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17)
      (.Vint (Wrd.repr 32 12)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  have hev_ml12 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8)
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
          (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T8)
      (.Vlong (Wrd.repr 64 ((ml + 12 : Nat) : Int))) :=
    ev_binop hev_ml hev_12 (semAdd_u64_i32 ge.genvCenv (by omega) hml_bound m)
  let cond12 := decide (outCap x - curOut.length < ml + 12)
  have hev_gt12 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One
        (.Ebinop .Ogt
          (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8)
            (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
              (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T8)
          (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool cond12) :=
    ev_binop (ev_binop hev_ml12 hev_rem (semGt_u64 ge.genvCenv hml_bound hrem_lt m))
      (.esr_val _ _) (semNe_ofBool_zero ge.genvCenv cond12 m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt12) ?_
  have hbv12 : boolVal (Val.ofBool cond12) T17 m = some cond12 := by cases cond12 <;> rfl
  refine wp_val_if hbv12 (fun hc12 => ?_) (fun hc12 => ?_)
  · -- Branch 1: `ml + 12 > oend - op` (near end of output buffer)
    -- Shared post-check continuation: `op = LZ4_copyMatchExact(op, match, ml'); if (op == oend) break; continue;`
    have hAfterCheck :
        ∀ {sAfter : Statement} (ml' : Nat) (m_a : Mem),
          ml' ≤ ml →
          ml' ≤ outCap x - curOut.length →
          ((ml' = ml ∧ curOut.length + ml' < outCap x) ∨
            (x.partialDecode = true ∧ curOut.length + ml' = outCap x)) →
          BytesIn m_a x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) →
          BytesIn m_a x.bSrc x.srcOff x.srcBytes →
          Mem.rangePerm m_a x.bDst x.dstOff oendCur .Cur .Writable = true →
          Lz4Consts m_a →
          PermsGe (fun _ _ => True) m₀ m_a →
          Mem.Wf m_a →
          m₀.nextblock + 61 ≤ m_a.nextblock →
          Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_a
            (frame64k x
              (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
              (some opCur) (some oendCur)
              (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
              (some matchCur) (some offset) (some ml') none) →
          Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) j E0
            (.State fn_LZ4_decompress_generic
              (dropSeq 1 (match headSeq 2 sSafeMatchRest with | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
              (.Kseq sAfter k) e m_a) := by
      intro sAfter ml' m_a hml'_le hml'_rem hml'_case hHist_a hSrc_a hW_a hConsts_a hK_a hwf_a hnext_a hL_a
      refine wp_det det_seq (wp_det det_do ?_)
      let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
      have hpref_len : prefSlice.length = offset := by
        simp only [prefSlice, List.length_drop, List.length_append, hpre_len]; omega
      have hpref_in : BytesIn m_a x.bDst matchCur prefSlice := by
        have hw := bytesIn_window hHist_a (65535 + curOut.length - offset) offset (by
          rw [hhist_len]; omega)
        have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
            prefSlice := by
          simp only [prefSlice, hhist_len]
          exact List.take_of_length_le (by simp [hhist_len]; omega)
        rw [htake] at hw
        have hoff : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
            (matchCur : Int) := by omega
        rwa [hoff] at hw
      have hW_cme : Mem.rangePerm m_a x.bDst opCur (opCur + ml') .Cur .Writable = true :=
        rangePerm_sub hW_a (by omega) (by omega)
      have hw_op : Mem.weakValidPointer m_a x.bDst opCur = true :=
        weakValid_of_rangePerm_le hW_a (by omega) (by omega) (by omega)
      have hw_match : Mem.weakValidPointer m_a x.bDst matchCur = true :=
        weakValid_of_bytesIn hHist_a (by omega) (by rw [hhist_len]; omega) (by rw [hhist_len]; omega)
      -- Call `LZ4_copyMatchExact(op, match, ml')`
      csp_call (LZ4_copyMatchExact_ok S hS hC)
      refine ⟨⟨x.bDst, opCur, matchCur, ml', prefSlice⟩, ?_, ?_⟩
      · spec_open
        refine ⟨rfl, by omega, by rw [hpref_len]; omega, hpref_in, hW_cme, hw_op, hw_match, by omega⟩
      · intro t' v' m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [copyMatchExactSpec] at hpost1
        rcases hpost1 with ⟨rfl, rfl, hcopied, hmod1⟩
        have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
          (loc_modifies hL_a hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
            fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
        have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK_a hmod1
        have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext_a hmod1.unch.nextblock
        have hConsts1 : Lz4Consts m1 := consts_of_modif_dst hwf_a hConsts_a hmod1 hbInc hbDec hbRvl
        have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
          hmod1.bytesIn hwf_a hSrc_a fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
            rcases hdisj hsrcPos houtPos with hne | hle | hge
            · exact hne hb
            · omega
            · omega
        have hHistPrev1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
          hmod1.bytesIn hwf_a hHist_a fun i h1 h2 ⟨_, hlo, _⟩ => by
            simp only [List.length_append, hpre_len] at h2; omega
        have hmatch_eq : (if matchCur = opCur then List.replicate ml' 0 else copyMatchOut prefSlice ml') =
            applyMatch (x.prefix64k ++ curOut) offset ml' := by
          unfold applyMatch
          by_cases h0 : offset = 0
          · have hmeq : matchCur = opCur := by omega
            simp [h0, hmeq]
          · have hmne : matchCur ≠ opCur := by omega
            simp [h0, hmne, prefSlice]
        rw [hmatch_eq] at hcopied
        have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int)
            (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml')) :=
          bytesIn_prefix_extend h64 hpre_len hHistPrev1 hcopied
        have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hmod1.rangePerm hwf_a hW_a fun _ _ _ => trivial
        -- Assign return value to `op` (`5720`, slot 13)
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 5720) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes :=
          hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int)
            (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml')) :=
          hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (op == oend) break;`
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_op2 := ev_loc_of_getElem? hL2 (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_oend2 := ev_loc_of_getElem? hL2 (x := 20280216) (by decide) rfl rfl rfl rfl rfl rfl
        have hw_op2 : Mem.weakValidPointer m2 x.bDst (opCur + ml') = true :=
          weakValid_of_rangePerm_le hW2 (by omega) (by omega) (by omega)
        have hw_oend2 : Mem.weakValidPointer m2 x.bDst oendCur = true :=
          weakValid_of_rangePerm_le hW2 (by omega) (by omega) (by omega)
        have hmatch_len : (applyMatch (x.prefix64k ++ curOut) offset ml').length = ml' :=
          applyMatch_length (by simp [hpre_len]; omega)
        let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml'
        have hnew_len : newOut.length = curOut.length + ml' := by simp [newOut, hmatch_len]
        have hEq_op : semBinaryOperation ge.genvCenv .Oeq
            (.Vptr x.bDst (Ptrofs.repr ((opCur : Int) + (ml' : Int)))) T3
            (.Vptr x.bDst (Ptrofs.repr oendCur)) T3 m2 =
            some (Val.ofBool (decide (((opCur : Int) + (ml' : Int)) = (oendCur : Int)))) :=
          semEq_T3 ge.genvCenv (m := m2) (b := x.bDst)
            (x := ((opCur : Int) + (ml' : Int))) (y := (oendCur : Int))
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by rwa [show ((opCur : Int) + (ml' : Int)) = ((opCur + ml' : Nat) : Int) by omega]) hw_oend2
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_op2 hev_oend2 hEq_op) ?_
        by_cases hfull : ((opCur : Int) + (ml' : Int)) = (oendCur : Int)
        · -- `op == oend` (`partial_decode` filled output buffer completely) -> `break;`
          have hpd_true : x.partialDecode = true := by
            rcases hml'_case with ⟨_, hlt⟩ | ⟨hpd, _⟩
            · omega
            · exact hpd
          have hbv_t : boolVal (Val.ofBool (decide (((opCur : Int) + (ml' : Int)) = (oendCur : Int)))) T17 m2 =
              some true := by
            rw [show decide (((opCur : Int) + (ml' : Int)) = (oendCur : Int)) = true by simp [hfull]]; rfl
          refine wp_det (det_val_if (b := true) hbv_t) ?_
          refine wp_det det_break_seq (wp_det det_break_seq ?_)
          have hout_in2 : BytesIn m2 x.bDst x.dstOff newOut := by
            have hw := bytesIn_window (bs := x.prefix64k ++ newOut) hHist2 65535 newOut.length (by simp [hpre_len])
            have hdrop : ((x.prefix64k ++ newOut).drop 65535).take newOut.length = newOut := by
              rw [List.drop_left' hpre_len, List.take_of_length_le (Nat.le_refl _)]
            rw [hdrop] at hw
            have hoff : ((x.dstOff - 65535 : Nat) : Int) + ((65535 : Nat) : Int) = (x.dstOff : Int) := by omega
            rwa [hoff] at hw
          have hdec_partial : DecodesSpec x newOut := by
            unfold DecodesSpec
            rw [hpd_true]; simp only [ite_true]
            refine Or.inr ⟨ipBefore, mid, hSteps,
              Or.inr ⟨ipAfter, curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml,
                by simpa [curOut, List.append_assoc] using hStep, ?_, ?_⟩⟩
            · have hfull_len : (applyMatch (x.prefix64k ++ curOut) offset ml).length = ml :=
                applyMatch_length (by simp [hpre_len]; omega)
              simp only [List.length_append, hfull_len]; omega
            · rw [List.take_append]
              have hcur_le' : curOut.length ≤ outCap x := by omega
              rw [List.take_of_length_le hcur_le']
              have hsub_eq : outCap x - curOut.length = ml' := by omega
              rw [hsub_eq, applyMatch_take (by simp [hpre_len]; omega) hml'_le]
          refine (hCont.brk E0 m2 ?_) j hj
          refine ⟨rfl, hsrcPos, houtPos, newOut, by omega, hdec_partial, hout_in2, hK2, hwf2, hnext2,
            _, hL2, rfl, ?_⟩
          have hoff : ((opCur : Int) + (ml' : Int)) = ((x.dstOff + newOut.length : Nat) : Int) := by omega
          show ((frame64k x (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
            (some opCur) (some oendCur) (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            (some matchCur) (some offset) (some ml') none).set 13
            (some (.Vptr x.bDst (Ptrofs.repr ((opCur : Int) + (ml' : Int))))))[13]? = _
          rw [hoff]; rfl
        · -- `op != oend`: `ml' = ml`, `continue;` -> re-establish `SafeLoopInv`
          have hml'_eq : ml' = ml := by
            rcases hml'_case with ⟨hEq, _⟩ | ⟨_, hcap⟩
            · exact hEq
            · omega
          have hbv_f : boolVal (Val.ofBool (decide (((opCur : Int) + (ml' : Int)) = (oendCur : Int)))) T17 m2 =
              some false := by
            rw [show decide (((opCur : Int) + (ml' : Int)) = (oendCur : Int)) = false by simp [hfull]]; rfl
          refine wp_det (det_val_if (b := false) hbv_f) (wp_det det_skip_seq ?_)
          refine wp_det det_continue_seq ?_
          have hL_final : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
              (frame64k x
                (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                (some (x.dstOff + newOut.length)) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none none) := by
            have hoff_eq : ((opCur : Int) + (ml' : Int)) = ((x.dstOff + newOut.length : Nat) : Int) := by
              omega
            have hL2' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
                ((frame64k x
                  (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                  (some opCur) (some oendCur)
                  (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                  (some matchCur) (some offset) (some ml') none).set 13
                  (some (.Vptr x.bDst (Ptrofs.repr ((opCur : Int) + (ml' : Int)))))) := hL2
            rw [hoff_eq] at hL2'
            exact loc_frame64k_set_op hL2'
          refine (hCont.cont E0 m2 ?_) j hj
          refine ⟨rfl, hsrcPos, houtPos, ipAfter, newOut, ip0, op0, lim,
            ⟨by omega, by omega,
              hSteps.step (by subst hml'_eq; simpa [newOut, curOut, List.append_assoc] using hStep),
              hHist2, hSrc2, hW2, hConsts2, hK2, hwf2, hnext2⟩,
            hip_lt, hip0_le, hL_final⟩
    -- Step 13a: `if (ml + 5 > (size_t)(oend - op))`
    refine wp_det det_seq (wp_det det_if ?_)
    have hml5_bound : ml + 5 < 2 ^ 64 := by omega
    have hev_ml5 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8) (.Eval (.Vint (Wrd.repr 32 5)) T17) T8)
        (.Vlong (Wrd.repr 64 ((ml + 5 : Nat) : Int))) :=
      ev_binop hev_ml (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (by omega) hml5_bound m)
    let cond5 := decide (outCap x - curOut.length < ml + 5)
    have hev_gt5 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Ogt
          (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8) (.Eval (.Vint (Wrd.repr 32 5)) T17) T8)
          (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
        (Val.ofBool cond5) :=
      ev_binop hev_ml5 hev_rem (semGt_u64 ge.genvCenv hml5_bound hrem_lt m)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt5) ?_
    have hbv5 : boolVal (Val.ofBool cond5) T17 m = some cond5 := by cases cond5 <;> rfl
    refine wp_val_if hbv5 (fun hc5 => ?_) (fun hc5 => ?_)
    · -- `ml + 5 > oend - op`: `if (partialDecoding) ml = MIN(ml, (size_t)(oend - op)); else goto _dst_too_small;`
      refine wp_det det_if ?_
      have hev_pd := ev_loc_of_getElem? hL (x := 1554462362287295468211122841)
        (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_pd) ?_
      cases hpd : x.partialDecode with
      | false =>
        have hbv_f : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m = some false := by
          rw [partialInt, hpd]; rfl
        refine wp_det (det_val_if (b := false) hbv_f) ?_
        exact wp_goto_lbl (lbl := lblDstTooSmall) (by simpa [callCont] using hk) hj hLbl
          findLabel_dstTooSmall
          (by
            simp only [labelInv, show lblDstTooSmall ≠ lblSafeDecode by decide,
              show lblDstTooSmall ≠ lblSafeMatchCopy by decide,
              show lblDstTooSmall ≠ lblSafeMatchCopyBody by decide,
              show lblDstTooSmall ≠ lblOutputError by decide, ite_false, ite_true]
            exact ⟨rfl, _, hL, rfl, hK, hwf, hnext⟩)
      | true =>
        have hbv_t : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m = some true := by
          rw [partialInt, hpd]; rfl
        refine wp_det (det_val_if (b := true) hbv_t) (wp_det det_do ?_)
        have hev_lt : Cstrategy.EvalSimpleRvalue ge e m
            (.Ebinop .Olt (.Evalof (.Evar 5462 T8) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (ml < outCap x - curOut.length))) :=
          ev_binop hev_ml hev_rem (semLt_u64 ge.genvCenv (by omega) hrem_lt m)
        by_cases hlt_rem : ml < outCap x - curOut.length
        · -- `ml < oend - op`: `MIN` keeps `ml`
          rw [show decide (ml < outCap x - curOut.length) = true by simp [hlt_rem]] at hev_lt
          refine wp_condition_at (C := fun a => .Eassign (.Evar 5462 T8) a T8) rfl hev_lt (b := true) rfl ?_
          refine wp_paren_at (C := fun a => .Eassign (.Evar 5462 T8) a T8) rfl hev_ml rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL (x := 5462) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m_a hL_a hst_a => ?_
          have hlink_a := local_store_link hst_a
          have hwf_a : Mem.Wf m_a := Mem.wf_store_of_success hwf hst_a
          have hL_a' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_a
              (frame64k x
                (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                (some opCur) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                (some matchCur) (some offset) (some ml) none) := hL_a
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          exact hAfterCheck ml m_a (Nat.le_refl _) (by omega) (Or.inl ⟨rfl, by omega⟩)
            (hlink_a.bytesIn hwf hHist fun _ _ _ => hbDst_lt)
            (hlink_a.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt)
            (hlink_a.rangePerm hwf hW fun _ _ _ => trivial)
            (consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst_a)
            (pk_link hK hlink_a) hwf_a (Nat.le_trans hnext hlink_a.unch.nextblock) hL_a'
        · -- `ml ≥ oend - op`: `MIN` clamps `ml` to `oend - op`
          let ml' := outCap x - curOut.length
          rw [show decide (ml < outCap x - curOut.length) = false by simp [hlt_rem]] at hev_lt
          refine wp_condition_at (C := fun a => .Eassign (.Evar 5462 T8) a T8) rfl hev_lt (b := false) rfl ?_
          refine wp_paren_at (C := fun a => .Eassign (.Evar 5462 T8) a T8) rfl hev_rem rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL (x := 5462) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m_a hL_a hst_a => ?_
          have hlink_a := local_store_link hst_a
          have hwf_a : Mem.Wf m_a := Mem.wf_store_of_success hwf hst_a
          have hL_a' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_a
              (frame64k x
                (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                (some opCur) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                (some matchCur) (some offset) (some ml') none) := hL_a
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          exact hAfterCheck ml' m_a (by omega) (by omega) (Or.inr ⟨hpd, by omega⟩)
            (hlink_a.bytesIn hwf hHist fun _ _ _ => hbDst_lt)
            (hlink_a.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt)
            (hlink_a.rangePerm hwf hW fun _ _ _ => trivial)
            (consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst_a)
            (pk_link hK hlink_a) hwf_a (Nat.le_trans hnext hlink_a.unch.nextblock) hL_a'
    · -- `ml + 5 ≤ oend - op`: `op = LZ4_copyMatchExact(op, match, ml); if (op == oend) break; continue;`
      have hml5_le : ml + 5 ≤ outCap x - curOut.length := by
        have : ¬ (outCap x - curOut.length < ml + 5) := of_decide_eq_false hc5
        omega
      refine wp_det det_skip_seq ?_
      exact hAfterCheck ml m (Nat.le_refl _) (by omega) (Or.inl ⟨rfl, by omega⟩)
        hHist hSrc hW hConsts hK hwf hnext hL
  · -- Branch 2: `ml + 12 ≤ oend - op`:
    -- `cpy = op + ml; LZ4_memcpy_using_offset_base(op, match, cpy, offset); op = cpy;`
    have hml12_le : ml + 12 ≤ outCap x - curOut.length := by
      have : ¬ (outCap x - curOut.length < ml + 12) := of_decide_eq_false hc12
      omega
    refine wp_det det_skip_seq ?_
    -- `cpy = op + ml;` (`70849799756`, slot 39)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_op_ml : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oadd (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 5462 T8) T8) T3)
        (.Vptr x.bDst (Ptrofs.repr (opCur + ml))) :=
      ev_binop hev_op hev_ml (by
        have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ml) (by omega) m
        have hoff : (opCur : Int) + (ml : Int) = ((opCur + ml : Nat) : Int) := by omega
        rwa [hoff] at h)
    refine wp_set_loc_at' (C := id) rfl hL (x := 70849799756) (by decide) rfl rfl rfl rfl
      hev_op_ml rfl rfl fun m1 hL1 hst1 => ?_
    have hlink1 := local_store_link hst1
    have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
    have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
    have hConsts1 : Lz4Consts m1 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
      hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
    have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
      hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink1.rangePerm hwf hW fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- `LZ4_memcpy_using_offset_base(op, match, cpy, offset);`
    refine wp_det det_seq (wp_det det_do ?_)
    have hbase_le : baseWrittenLen opCur (opCur + ml) ≤ ml + 12 := baseWrittenLen_le_add12 hml4
    have hbase_ge : ml ≤ baseWrittenLen opCur (opCur + ml) := by
      have hc := baseWrittenLen_covers opCur (opCur + ml); omega
    have hW_base : Mem.rangePerm m1 x.bDst opCur (opCur + baseWrittenLen opCur (opCur + ml))
        .Cur .Writable = true :=
      rangePerm_sub hW1 (by omega) (by omega)
    have hw_cpy1 : Mem.weakValidPointer m1 x.bDst (opCur + ml) = true :=
      weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega)
    -- Shared continuation after `LZ4_memcpy_using_offset_base` produces `applyMatch ... offset ml`
    have hafter_base :
        ∀ (m2 : Mem),
          Mem.Wf m2 →
          BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) →
          Modif (rng x.bDst opCur (opCur + baseWrittenLen opCur (opCur + ml))) m1 m2 →
          Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) j E0
            (.ExprState fn_LZ4_decompress_generic (.Eval .Vundef T12)
              (.Kdo (.Kseq (.Sdo (.Eassign (.Evar 5720 T3) (.Evalof (.Evar 70849799756 T3) T3) T3)) k))
              e m2) := by
      intro m2 hwf2 hcopied2 hmod2
      have hL2 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2 _ :=
        (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
          fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
      have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
      have hConsts2 : Lz4Consts m2 := consts_of_modif_dst hwf1 hConsts1 hmod2 hbInc hbDec hbRvl
      have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes :=
        hmod2.bytesIn hwf1 hSrc1 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
          rcases hdisj hsrcPos houtPos with hne | hle | hge
          · exact hne hb
          · omega
          · omega
      have hHistPrev2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
        hmod2.bytesIn hwf1 hHist1 fun i h1 h2 ⟨_, hlo, _⟩ => by
          simp only [List.length_append, hpre_len] at h2; omega
      have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int)
          (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml)) :=
        bytesIn_prefix_extend h64 hpre_len hHistPrev2 hcopied2
      have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
      -- `op = cpy;`
      have hev_cpy2 := ev_loc_of_getElem? hL2 (x := 70849799756) (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_set_loc_at' (C := id) rfl hL2 (x := 5720) (by decide) rfl rfl rfl rfl
        hev_cpy2 rfl rfl fun m3 hL3 hst3 => ?_
      have hlink3 := local_store_link hst3
      have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
      have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
      have hnext3 : m₀.nextblock + 61 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
      have hConsts3 : Lz4Consts m3 :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
      have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes :=
        hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
      have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int)
          (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml)) :=
        hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
      have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
      refine wp_det det_val_do ?_
      have hmatch_len : (applyMatch (x.prefix64k ++ curOut) offset ml).length = ml :=
        applyMatch_length (by simp [hpre_len]; omega)
      let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml
      have hnew_len : newOut.length = curOut.length + ml := by simp [newOut, hmatch_len]
      have hL_final : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3
          (frame64k x
            (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
            (some (x.dstOff + newOut.length)) (some oendCur)
            (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            none none none none) := by
        have hoff_eq : ((opCur : Int) + (ml : Int)) = ((x.dstOff + newOut.length : Nat) : Int) := by
          omega
        have hL3' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3
            (((frame64k x
              (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
              (some opCur) (some oendCur)
              (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
              (some matchCur) (some offset) (some ml) none).set 56
              (some (.Vptr x.bDst (Ptrofs.repr ((opCur : Int) + (ml : Int)))))).set 13
              (some (.Vptr x.bDst (Ptrofs.repr ((opCur : Int) + (ml : Int)))))) := hL3
        rw [hoff_eq] at hL3'
        exact loc_frame64k_set_cpy_op hL3'
      refine (hCont.normal E0 m3 ?_) j hj
      refine ⟨rfl, hsrcPos, houtPos, ipAfter, newOut, ip0, op0, lim,
        ⟨by omega, by omega, hSteps.step (by simpa [newOut, curOut, List.append_assoc] using hStep),
         hHist3, hSrc3, hW3, hConsts3, hK3, hwf3, hnext3⟩,
        hip_lt, hip0_le, hL_final⟩
    -- Dispatch `offset == 0` vs `offset > 0`
    by_cases hoff0 : offset = 0
    · subst hoff0
      csp_call (LZ4_memcpy_using_offset_base_zero_ok S hS hC)
      refine ⟨⟨x.bDst, opCur, opCur + ml⟩, ?_, ?_⟩
      · spec_open
        exact ⟨by step_val, hConsts1, hbInc, hbDec, hbRvl, hW_base, hw_cpy1, by omega, by omega⟩
      · intro t' v' m2 hpost2 _
        apply wp_mem_wf; intro hwf2
        dsimp only [memcpyUsingOffsetZeroSpec] at hpost2
        rcases hpost2 with ⟨rfl, rfl, hzeros, hmod2⟩
        have hslice := bytesIn_take_prefix hzeros (by simp; omega)
        have htake : (List.replicate (baseWrittenLen opCur (opCur + ml)) (0 : UInt8)).take ml =
            applyMatch (x.prefix64k ++ curOut) 0 ml := by
          simp [applyMatch, List.take_replicate, Nat.min_eq_left hbase_ge]
        rw [htake] at hslice
        exact hafter_base m2 hwf2 hslice hmod2
    · have hoffPos : 0 < offset := by omega
      let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
      have hpref_len : prefSlice.length = offset := by
        simp only [prefSlice, List.length_drop, List.length_append, hpre_len]; omega
      have hpref_in : BytesIn m1 x.bDst matchCur prefSlice := by
        have hw := bytesIn_window hHist1 (65535 + curOut.length - offset) offset (by
          rw [hhist_len]; omega)
        have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
            prefSlice := by
          simp only [prefSlice, hhist_len]
          exact List.take_of_length_le (by simp [hhist_len]; omega)
        rw [htake] at hw
        have hoff : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
            (matchCur : Int) := by omega
        rwa [hoff] at hw
      csp_call (LZ4_memcpy_using_offset_base_ok S hS hC)
      refine ⟨⟨x.bDst, opCur, matchCur, opCur + ml, offset, prefSlice⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, hConsts1, hbInc, hbDec, hbRvl, hoffPos, by omega, hpref_len,
          hpref_in, hW_base, hw_cpy1, by omega, by omega⟩
      · intro t' v' m2 hpost2 _
        apply wp_mem_wf; intro hwf2
        dsimp only [memcpyUsingOffsetBaseSpec] at hpost2
        rcases hpost2 with ⟨rfl, rfl, hcm, hmod2⟩
        have hslice := bytesIn_take_prefix hcm (by
          have hpos : 0 < prefSlice.length := by omega
          unfold copyMatchOut; rw [copyMatchAcc_eq_periodic _ hpos]; simp [periodicList_length]; omega)
        have htake : (copyMatchOut prefSlice (baseWrittenLen opCur (opCur + ml))).take ml =
            applyMatch (x.prefix64k ++ curOut) offset ml := by
          have ht := applyMatch_take (hist := x.prefix64k ++ curOut) (offset := offset)
            (ml := ml) (k := baseWrittenLen opCur (opCur + ml))
            (by simp [hpre_len]; omega) hbase_ge
          simpa [applyMatch, hoff0, prefSlice] using ht
        rw [htake] at hslice
        exact hafter_base m2 hwf2 hslice hmod2

/-! ## `safe_match_copy:` label (`steps 18..22` -> `goto safe_match_copy_body`) -/

/-- Label proof for `safe_match_copy:`: computes the 4 safe-loop limit pointers
    (`shortiend = iend - 16`, `shortoend = oend - 32`, `iendRvlLit = iend - 15`,
    `iendRvlMatch = iend - 6`) from `srcSize ≥ 18, outputSize ≥ 64` and jumps to
    `safe_match_copy_body`. -/
theorem label_safeMatchCopy_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x) (N : Nat)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N) :
    ∀ t m, SafeMatchCopyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 18))
          (.Kseq (bodyTail 19) .Kstop) e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, hsrc18, hout64,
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
  have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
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
  have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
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
  have hnext3 : m₀.nextblock + 61 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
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
  have hnext4 : m₀.nextblock + 61 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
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
    | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
    | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 =>
      cases hv
    | _ + 61 => cases hv
  exact wp_goto_lbl (lbl := lblSafeMatchCopyBody) rfl hj hLbl findLabel_safeMatchCopyBody
    (by
      simp only [labelInv, show lblSafeMatchCopyBody ≠ lblSafeDecode by decide,
        show lblSafeMatchCopyBody ≠ lblSafeMatchCopy by decide, ite_false, ite_true]
      exact ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfter, mid, lits, offset, ml,
        x.srcOff, x.dstOff, lim, hip_lt, hcur_le, hml4, hml_bound, hoff_lt,
        hSteps, hStep, hHist4, hSrc4, hW4, hConsts4, hK4, hwf4, hnext4, by omega, hL_target⟩)

end Decompress64k
end Lz4Proof

