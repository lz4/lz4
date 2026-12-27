import Lz4Proof.Lib.Heap

/-!
# Permissions of a part of a range of the memory
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP

/-- A part of a range of the memory that has a permission. -/
theorem rangePerm_sub {m : Mem} {b : Block} {lo hi : Int} {k : PermKind} {p : Permission}
    (h : Mem.rangePerm m b lo hi k p = true) {lo' hi' : Int} (h0 : lo ≤ lo') (h1 : hi' ≤ hi) :
    Mem.rangePerm m b lo' hi' k p = true :=
  (rangePerm_iff m b k p lo' hi').2 fun x a c =>
    (rangePerm_iff m b k p lo hi).1 h x (by omega) (by omega)

end Lz4Proof
