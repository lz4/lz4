import Lz4Proof.BlockSpec
import Lz4Proof.ReadLE16
import Lz4Proof.MemcpyUsingOffset
import Lz4Proof.CopyExtDictMatch
import SafeCompCert.CsemDirect.WP.Goto

/-!
# Shared state, specification, label extraction, and helpers for `LZ4_decompress_generic` (`withPrefix64k`)

Sets up the ProofCert verification infrastructure for `LZ4_decompress_generic` instantiated with:
- `partialDecoding = decode_full_block (0)`
- `dict = withPrefix64k (1)`
- `lowPrefix = dst - 65536`
- `dictStart = NULL`, `dictSize = 0`
- `incompleteInput = complete_input (0)`, `srcEndPtr = NULL`

Covers **all** inputs (valid and malicious: negative sizes, zero output capacity, truncated blocks,
`offset == 0`, overflow lengths, output buffer overflow, etc.) with:
1. Total absence of UB in CompCert C (`SpecOK`),
2. Exact memory framing (`Modif` restricted to `[dst, dst + max(0, outputSize))`),
3. Exact soundness (`ret ≥ 0 → ∃ out, out.length = ret ∧ Lz4DecodesBlock prefix src out ∧ BytesIn m' bDst dst out`).
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Labels of `LZ4_decompress_generic` -/

abbrev lblSafeDecode : Label := 90168873693031756444
abbrev lblSafeMatchCopy : Label := 1903265765558518403040866972
abbrev lblSafeMatchCopyBody : Label := 2039721753128229706729107973700383388
abbrev lblOutputError : Label := 431537856856952034158142
abbrev lblDstTooSmall : Label := 25789607118949023636374398
abbrev lblOffsetError : Label := 431537856856934900889150
abbrev lblIncomplete : Label := 90454329666774856894

/-! ## Statement spine extraction from `fn_LZ4_decompress_generic.fnBody` -/

/-- Drop `n` leading `.Ssequence` heads from a statement. -/
def dropSeq : Nat → Statement → Statement
  | 0, s => s
  | n + 1, .Ssequence _ s2 => dropSeq n s2
  | _ + 1, s => s

/-- Extract the head of the `n`-th `.Ssequence` step of a statement. -/
def headSeq (n : Nat) (s : Statement) : Statement :=
  match dropSeq n s with
  | .Ssequence s1 _ => s1
  | s' => s'

/-- Tail of `fn_LZ4_decompress_generic.fnBody` starting at top-level step `n`. -/
abbrev bodyTail (n : Nat) : Statement := dropSeq n fn_LZ4_decompress_generic.fnBody

/-- Top-level statement at step `n` of `fn_LZ4_decompress_generic.fnBody`. -/
abbrev bodyStep (n : Nat) : Statement := headSeq n fn_LZ4_decompress_generic.fnBody

/-- The `while (1)` loop statement of `safe_decode` (step 27). -/
abbrev sSafeWhile : Statement := bodyStep 27

/-- The body of the `safe_decode` `while (1)` loop. -/
def sSafeLoopBody : Statement :=
  match sSafeWhile with
  | .Swhile _ body => body
  | s => s

/-- The `while (1)` condition of `safe_decode` (`1`). -/
abbrev eOne : Expr := .Eval (.Vint (Wrd.repr 32 1)) T17

theorem sSafeWhile_eq : sSafeWhile = .Swhile eOne sSafeLoopBody := rfl

/-- The fast-loop nested block (step 16). -/
abbrev sFastBlock : Statement := bodyStep 16

/-- The `if (likely(ip < fastIend) && likely(op < fastOend)) do { ... } while (...)` inside `sFastBlock`. -/
abbrev sFastIf : Statement := dropSeq 5 sFastBlock

/-- The entry guard expression `likely(ip < fastIend) && likely(op < fastOend)`. -/
def eFastIfCond : Expr :=
  match sFastIf with
  | .Sifthenelse e _ _ => e
  | _ => eOne

/-- The `do { ... } while (likely((ip < fastIend) & (op < fastOend)))` statement. -/
def sFastDoWhile : Statement :=
  match sFastIf with
  | .Sifthenelse _ s _ => s
  | s => s

/-- The `do ... while` condition `likely((ip < fastIend) & (op < fastOend))`. -/
def eFastLoopCond : Expr :=
  match sFastDoWhile with
  | .Sdowhile e _ => e
  | _ => eOne

/-- The body of the fast-loop `do ... while`. -/
def sFastLoopBody : Statement :=
  match sFastDoWhile with
  | .Sdowhile _ body => body
  | s => s

theorem sFastIf_eq : sFastIf = .Sifthenelse eFastIfCond sFastDoWhile .Sskip := rfl

theorem sFastDoWhile_eq : sFastDoWhile = .Sdowhile eFastLoopCond sFastLoopBody := rfl

/-- Unwrap an `.Slabel` statement to its labeled body. -/
def unlabel : Statement → Statement
  | .Slabel _ s => s
  | s => s

/-- In `sSafeLoopBody`, step 9 is `safe_match_copy_body: if (checkOffset && ...) ...`. -/
abbrev sSafeMatchStart : Statement := unlabel (headSeq 9 sSafeLoopBody)
abbrev sSafeMatchRest : Statement := dropSeq 10 sSafeLoopBody

/-! ## `findLabel` equations (all checked by `rfl`) -/

theorem findLabel_outputError :
    findLabel lblOutputError fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 33), .Kseq (bodyTail 34) .Kstop) := rfl

theorem findLabel_dstTooSmall :
    findLabel lblDstTooSmall fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 35), .Kseq (bodyTail 36) .Kstop) := rfl

theorem findLabel_offsetError :
    findLabel lblOffsetError fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 37), .Kseq (bodyTail 38) .Kstop) := rfl

theorem findLabel_incomplete :
    findLabel lblIncomplete fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 30), .Kseq (bodyTail 31) .Kstop) := rfl

theorem findLabel_safeDecode :
    findLabel lblSafeDecode fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 23), .Kseq (bodyTail 24) .Kstop) := rfl

theorem findLabel_safeMatchCopy :
    findLabel lblSafeMatchCopy fn_LZ4_decompress_generic.fnBody .Kstop =
      some (unlabel (bodyStep 18), .Kseq (bodyTail 19) .Kstop) := rfl

theorem findLabel_safeMatchCopyBody :
    findLabel lblSafeMatchCopyBody fn_LZ4_decompress_generic.fnBody .Kstop =
      some (sSafeMatchStart,
        .Kseq sSafeMatchRest (.Kwhile2 eOne sSafeLoopBody (.Kseq (bodyTail 28) .Kstop))) := rfl

/-! ## Specification of `LZ4_decompress_generic` (`withPrefix64k`) and `LZ4_decompress_safe_withPrefix64k` -/

/-- Arguments for `LZ4_decompress_safe_withPrefix64k(src, dst, compressedSize, maxOutputSize)`.
    `srcSize` and `outputSize` are arbitrary 32-bit signed integers (including `≤ 0` for
    malicious / edge-case calls). -/
structure Decompress64kArgs where
  bSrc : Block
  srcOff : Nat
  srcSize : Int
  srcBytes : List UInt8
  bDst : Block
  dstOff : Nat
  outputSize : Int
  prefix64k : List UInt8
  partialDecode : Bool := false

/-- C `int` encoding of `partialDecoding` (`0` = `decode_full_block`, `1` = `partial_decode`). -/
def partialInt (x : Decompress64kArgs) : Int :=
  if x.partialDecode then 1 else 0

/-- Effective writable output capacity (`0` when `outputSize ≤ 0`). -/
def outCap (x : Decompress64kArgs) : Nat :=
  if 0 < x.outputSize then x.outputSize.toNat else 0

/-- Functional block-decoding specification parameterized by `partialDecode`. -/
def DecodesSpec (x : Decompress64kArgs) (out : List UInt8) : Prop :=
  if x.partialDecode then
    Lz4DecodesPartialBlock x.prefix64k x.srcBytes (outCap x) out
  else
    Lz4DecodesBlock x.prefix64k x.srcBytes out

/-- Output footprint: `[dstOff, dstOff + outCap x)`. -/
def outFootprint (x : Decompress64kArgs) : Mem.LocPred :=
  rng x.bDst x.dstOff (x.dstOff + outCap x)

/-- Shared precondition on memory and arguments for `withPrefix64k` decompression on ALL inputs.
    Requires `LZ4_DISTANCE_ABSOLUTE_MAX = 65535` readable prefix bytes immediately preceding `dst`. -/
def Decompress64kValid (m : Mem) (x : Decompress64kArgs) : Prop :=
  Lz4Consts m ∧
  x.bDst ≠ inc32table_blk ∧ x.bDst ≠ dec64table_blk ∧ x.bDst ≠ rvl_error_blk ∧
  -2 ^ 31 ≤ x.srcSize ∧ x.srcSize < 2 ^ 31 ∧
  -2 ^ 31 ≤ x.outputSize ∧ x.outputSize < 2 ^ 31 ∧
  65535 ≤ x.dstOff ∧
  x.prefix64k.length = 65535 ∧
  BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) x.prefix64k ∧
  (0 < x.srcSize →
    x.srcBytes.length = x.srcSize.toNat ∧
    BytesIn m x.bSrc x.srcOff x.srcBytes ∧
    x.srcOff + x.srcBytes.length < 2 ^ 64) ∧
  (0 < x.outputSize →
    Mem.rangePerm m x.bDst x.dstOff (x.dstOff + x.outputSize.toNat) .Cur .Writable = true ∧
    x.dstOff + x.outputSize.toNat < 2 ^ 64) ∧
  Mem.weakValidPointer m x.bSrc x.srcOff = true ∧
  Mem.weakValidPointer m x.bDst x.dstOff = true ∧
  (0 < x.srcSize → 0 < x.outputSize →
    x.bSrc ≠ x.bDst ∨
    x.srcOff + x.srcBytes.length ≤ x.dstOff ∨
    x.dstOff + x.outputSize.toNat ≤ x.srcOff) ∧
  x.srcOff < 2 ^ 64 ∧
  x.dstOff < 2 ^ 64

/-- Postcondition for `withPrefix64k` decompression:
    - No UB, silent trace `E0`,
    - Returns a 32-bit signed `int` `ret`:
      - If `ret ≥ 0`: `ret ≤ outCap x`, there exists `out` of length `ret.toNat` such that
        `Lz4DecodesBlock x.prefix64k x.srcBytes out` and `BytesIn m' x.bDst x.dstOff out`,
      - If `ret < 0`: error return (`-1` or `-2`),
    - Memory outside `[dstOff, dstOff + outCap x)` is untouched (`Modif`). -/
def Decompress64kPost (x : Decompress64kArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        DecodesSpec x out ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (outFootprint x) m m'

/-- Specification for `LZ4_decompress_generic` in `withPrefix64k`, complete-input mode
    (both `decode_full_block` and `partial_decode`). -/
def decompressGeneric64kSpec : WP.Spec where
  X := Decompress64kArgs
  Pre := fun m args x =>
    args = [
      .Vptr x.bSrc (Ptrofs.repr x.srcOff),
      .Vptr x.bDst (Ptrofs.repr x.dstOff),
      .Vint (Wrd.repr 32 x.srcSize),
      .Vint (Wrd.repr 32 x.outputSize),
      .Vint (Wrd.repr 32 (partialInt x)),                -- partialDecoding (0 or 1)
      .Vint (Wrd.repr 32 1),                             -- dict = withPrefix64k
      .Vptr x.bDst (Ptrofs.repr ((x.dstOff - 65535 : Nat) : Int)), -- lowPrefix = dst - 65535
      .Vlong (Wrd.repr 64 0),                            -- dictStart = NULL
      .Vlong (Wrd.repr 64 0),                            -- dictSize = 0
      .Vint (Wrd.repr 32 0),                             -- incompleteInput = complete_input
      .Vlong (Wrd.repr 64 0)                             -- srcEndPtr = NULL
    ] ∧
    Decompress64kValid m x
  Post := fun x _ m t v m' => Decompress64kPost x m m' t v

/-- Top-level public API specification for `LZ4_decompress_safe_withPrefix64k`. -/
def decompressSafeWithPrefix64kSpec : WP.Spec where
  X := Decompress64kArgs
  Pre := fun m args x =>
    x.partialDecode = false ∧
    args = [
      .Vptr x.bSrc (Ptrofs.repr x.srcOff),
      .Vptr x.bDst (Ptrofs.repr x.dstOff),
      .Vint (Wrd.repr 32 x.srcSize),
      .Vint (Wrd.repr 32 x.outputSize)
    ] ∧
    Decompress64kValid m x
  Post := fun x _ m t v m' => Decompress64kPost x m m' t v

/-- Arguments for `LZ4_decompress_safe_partial_withPrefix64k`. -/
structure DecompressPartial64kArgs where
  bSrc : Block
  srcOff : Nat
  srcSize : Int
  srcBytes : List UInt8
  bDst : Block
  dstOff : Nat
  targetOutputSize : Int
  dstCapacity : Int
  prefix64k : List UInt8

/-- Reduction of partial-withPrefix64k arguments to `Decompress64kArgs` with
    `outputSize = min targetOutputSize dstCapacity` and `partialDecode = true`. -/
def DecompressPartial64kArgs.toGeneric (y : DecompressPartial64kArgs) : Decompress64kArgs where
  bSrc := y.bSrc
  srcOff := y.srcOff
  srcSize := y.srcSize
  srcBytes := y.srcBytes
  bDst := y.bDst
  dstOff := y.dstOff
  outputSize := min y.targetOutputSize y.dstCapacity
  prefix64k := y.prefix64k
  partialDecode := true

/-- Top-level specification for `LZ4_decompress_safe_partial_withPrefix64k`. -/
def decompressSafePartialWithPrefix64kSpec : WP.Spec where
  X := DecompressPartial64kArgs
  Pre := fun m args y =>
    args = [
      .Vptr y.bSrc (Ptrofs.repr y.srcOff),
      .Vptr y.bDst (Ptrofs.repr y.dstOff),
      .Vint (Wrd.repr 32 y.srcSize),
      .Vint (Wrd.repr 32 y.targetOutputSize),
      .Vint (Wrd.repr 32 y.dstCapacity)
    ] ∧
    -2 ^ 31 ≤ y.targetOutputSize ∧ y.targetOutputSize < 2 ^ 31 ∧
    -2 ^ 31 ≤ y.dstCapacity ∧ y.dstCapacity < 2 ^ 31 ∧
    Decompress64kValid m y.toGeneric
  Post := fun y _ m t v m' => Decompress64kPost y.toGeneric m m' t v

/-! ## Compact 61-slot local frame builder for `fn_LZ4_decompress_generic` -/

/-- Local variable values tracked across `LZ4_decompress_generic` in `withPrefix64k` mode.
    Unused locals (extDict / partialDecoding / incompleteInput / temporaries) stay `none` in `Loc`. -/
def frame64k (x : Decompress64kArgs)
    (ip iend op oend : Option Nat)
    (shortiend shortoend iendRvlLit iendRvlMatch : Option Nat)
    (matchOff offset ml : Option Nat)
    (fastOend : Option Nat)
    (fastIend : Option Nat := none) : List (Option Val) :=
  [ some (.Vptr x.bSrc (Ptrofs.repr x.srcOff))                                    -- [0]  src
  , some (.Vptr x.bDst (Ptrofs.repr x.dstOff))                                    -- [1]  dst
  , some (.Vint (Wrd.repr 32 x.srcSize))                                          -- [2]  srcSize
  , some (.Vint (Wrd.repr 32 x.outputSize))                                       -- [3]  outputSize
  , some (.Vint (Wrd.repr 32 (partialInt x)))                                     -- [4]  partialDecoding
  , some (.Vint (Wrd.repr 32 1))                                                  -- [5]  dict (withPrefix64k)
  , some (.Vptr x.bDst (Ptrofs.repr ((x.dstOff - 65535 : Nat) : Int)))            -- [6]  lowPrefix
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [7]  dictStart (NULL)
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [8]  dictSize
  , some (.Vint (Wrd.repr 32 0))                                                  -- [9]  incompleteInput
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [10] srcEndPtr (NULL)
  , ip.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                                  -- [11] ip
  , iend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                                -- [12] iend
  , op.map fun v => .Vptr x.bDst (Ptrofs.repr v)                                  -- [13] op
  , oend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                                -- [14] oend
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [15] dictEnd (NULL)
  , some (.Vint (Wrd.repr 32 0))                                                  -- [16] checkOffset (0)
  , shortiend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                           -- [17] shortiend
  , shortoend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                           -- [18] shortoend
  , iendRvlLit.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                          -- [19] iendRvlLit
  , iendRvlMatch.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                        -- [20] iendRvlMatch
  , matchOff.map fun v => .Vptr x.bDst (Ptrofs.repr v)                            -- [21] match
  , offset.map fun v => .Vlong (Wrd.repr 64 v)                                    -- [22] offset
  , ml.map fun v => .Vlong (Wrd.repr 64 v)                                        -- [23] ml
  , none                                                                          -- [24] seqIp
  , none                                                                          -- [25] seqOp
  , fastIend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                            -- [26] fastIend
  , fastOend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                            -- [27] fastOend
  , none, none, none, none, none, none, none, none, none, none                    -- [28..37]
  , none, none, none, none, none, none, none, none, none, none                    -- [38..47]
  , none, none, none, none, none, none, none, none, none, none                    -- [48..57]
  , none, none, none                                                              -- [58..60]
  ]

theorem frame64k_length (x : Decompress64kArgs)
    (ip iend op oend si so rl rm mo off ml fo fi : Option Nat) :
    (frame64k x ip iend op oend si so rl rm mo off ml fo fi).length = 61 := rfl

/-! ## Loop & label invariants for `LZ4_decompress_generic` (`withPrefix64k`) -/

/-- Minimal invariant needed to safely jump to `_output_error` or `_dst_too_small`
    (`incompleteInput == 0`, memory framed by `outFootprint x`). -/
def ErrInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ vs : List (Option Val),
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs ∧
      vs[9]? = some (some (.Vint (Wrd.repr 32 0))) ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 61 ≤ m.nextblock

/-- Common memory/history state maintained at sequence boundaries `(ipRel, out)` when
    `0 < x.srcSize` and `0 < x.outputSize`. -/
def SeqMemInv (x : Decompress64kArgs) (m₀ m : Mem) (ipRel : Nat) (out : List UInt8) : Prop :=
  ipRel ≤ x.srcBytes.length ∧
  out.length ≤ outCap x ∧
  Lz4Steps x.prefix64k x.srcBytes 0 [] ipRel out ∧
  BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ out) ∧
  BytesIn m x.bSrc x.srcOff x.srcBytes ∧
  Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
  Lz4Consts m ∧
  PermsGe (fun _ _ => True) m₀ m ∧
  Mem.Wf m ∧
  m₀.nextblock + 61 ≤ m.nextblock

/-- Invariant upon entering `safe_decode:` (before initializing `shortiend`/`shortoend`/etc.). -/
def SafeEntryInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ ipRel out,
      SeqMemInv x m₀ m ipRel out ∧
      ipRel < x.srcBytes.length ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          none none none none none none none none)

/-- Clamped safe-loop limit offsets matching lines 2667–2672 of `lib/lz4.c`. -/
structure SafeLimits (x : Decompress64kArgs) (ip0 op0 : Nat) where
  si : Nat
  so : Nat
  rl : Nat
  rm : Nat
  hsi_lo : x.srcOff ≤ si
  hsi_hi : si ≤ x.srcOff + x.srcBytes.length
  hsi_safe : ∀ ip, ip0 ≤ ip → ip < si → ip + 16 < x.srcOff + x.srcBytes.length ∧ so + 32 = x.dstOff + outCap x
  hso_lo : x.dstOff ≤ so
  hso_hi : so ≤ x.dstOff + outCap x
  hrl_lo : x.srcOff ≤ rl
  hrl_hi : rl ≤ x.srcOff + x.srcBytes.length
  hrl_eq : rl ≤ x.srcOff + x.srcBytes.length - 15 ∨ rl = ip0
  hrm_lo : x.srcOff ≤ rm
  hrm_hi : rm ≤ x.srcOff + x.srcBytes.length
  hrm_eq : rm ≤ x.srcOff + x.srcBytes.length - 6 ∨ rm = ip0

/-- Loop invariant at the head of the `safe_decode` `while (1)` loop. -/
def SafeLoopInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ (ipRel : Nat) (out : List UInt8) (ip0 op0 : Nat) (lim : SafeLimits x ip0 op0),
      SeqMemInv x m₀ m ipRel out ∧
      ipRel < x.srcBytes.length ∧
      ip0 ≤ x.srcOff + ipRel ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          none none none none)

/-- Postcondition after `break` out of the `safe_decode` `while (1)` loop. -/
def SafeBreakInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ out : List UInt8,
      out.length ≤ outCap x ∧
      DecodesSpec x out ∧
      BytesIn m x.bDst x.dstOff out ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 61 ≤ m.nextblock ∧
      ∃ vs : List (Option Val),
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs ∧
        vs[1]? = some (some (.Vptr x.bDst (Ptrofs.repr x.dstOff))) ∧
        vs[13]? = some (some (.Vptr x.bDst (Ptrofs.repr (x.dstOff + out.length))))

/-- Invariant at `safe_match_copy_body:` (literals already copied, `offset` and `ml` decoded). -/
def SafeMatchBodyInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ (ipBefore ipAfter : Nat) (mid lits : List UInt8) (offset ml : Nat)
      (ip0 op0 : Nat) (lim : SafeLimits x ip0 op0),
      -- Sequence state before match copy:
      ipAfter < x.srcBytes.length ∧
      (mid ++ lits).length ≤ outCap x ∧
      4 ≤ ml ∧
      ml + 12 < 2 ^ 64 ∧
      offset < 65536 ∧
      -- Applying this match finishes a valid `Lz4SeqStep` from `(ipBefore, mid)`:
      Lz4Steps x.prefix64k x.srcBytes 0 [] ipBefore mid ∧
      Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid ipAfter
        (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset ml) ∧
      -- Memory holds `prefix ++ mid ++ lits`:
      BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) ∧
      BytesIn m x.bSrc x.srcOff x.srcBytes ∧
      Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
      Lz4Consts m ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 61 ≤ m.nextblock ∧
      ip0 ≤ x.srcOff + ipAfter ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipAfter))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + (mid ++ lits).length))
          (some (x.dstOff + outCap x))
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some (x.dstOff + (mid ++ lits).length - offset))
          (some offset)
          (some ml)
          none)

/-- Invariant at `safe_match_copy:` (jumped to from fast loop when `srcSize ≥ 23`, `outputSize ≥ 64`). -/
def SafeMatchCopyInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    23 ≤ x.srcBytes.length ∧ 64 ≤ outCap x ∧
    ∃ (ipBefore ipAfter : Nat) (mid lits : List UInt8) (offset ml : Nat),
      ipAfter < x.srcBytes.length ∧
      (mid ++ lits).length ≤ outCap x ∧
      4 ≤ ml ∧
      ml + 12 < 2 ^ 64 ∧
      offset < 65536 ∧
      Lz4Steps x.prefix64k x.srcBytes 0 [] ipBefore mid ∧
      Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid ipAfter
        (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset ml) ∧
      BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) ∧
      BytesIn m x.bSrc x.srcOff x.srcBytes ∧
      Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
      Lz4Consts m ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 61 ≤ m.nextblock ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipAfter))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + (mid ++ lits).length))
          (some (x.dstOff + outCap x))
          none none none none
          (some (x.dstOff + (mid ++ lits).length - offset))
          (some offset)
          (some ml)
          (some (x.dstOff + outCap x - 64))
          (some (x.srcOff + x.srcBytes.length - 23)))

/-- Invariant at the start of each `do ... while` iteration of the fast loop
    (`ip < fastIend = iend - 23` and `op < fastOend = oend - 64`). -/
def FastLoopInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    23 ≤ x.srcBytes.length ∧ 64 ≤ outCap x ∧
    ∃ ipRel out,
      SeqMemInv x m₀ m ipRel out ∧
      ipRel + 23 < x.srcBytes.length ∧
      out.length + 64 < outCap x ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          none none none none none none none
          (some (x.dstOff + outCap x - 64))
          (some (x.srcOff + x.srcBytes.length - 23)))

/-- Invariant at the end of a fast-loop iteration (normal exit or `continue`), right before
    testing `while (likely((ip < fastIend) & (op < fastOend)))`. -/
def FastLoopEndInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    23 ≤ x.srcBytes.length ∧ 64 ≤ outCap x ∧
    ∃ ipRel out,
      SeqMemInv x m₀ m ipRel out ∧
      ipRel < x.srcBytes.length ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frame64k x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          none none none none none none none
          (some (x.dstOff + outCap x - 64))
          (some (x.srcOff + x.srcBytes.length - 23)))

/-- The label invariant map `G : Label → Trace → Mem → Prop` for `LZ4_decompress_generic`. -/
def labelInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Label → Trace → Mem → Prop :=
  fun lbl =>
    if lbl = lblSafeDecode then SafeEntryInv x e m₀
    else if lbl = lblSafeMatchCopy then SafeMatchCopyInv x e m₀
    else if lbl = lblSafeMatchCopyBody then SafeMatchBodyInv x e m₀
    else if lbl = lblOutputError then ErrInv x e m₀
    else if lbl = lblDstTooSmall then ErrInv x e m₀
    else fun _ _ => False

end Decompress64k
end Lz4Proof
