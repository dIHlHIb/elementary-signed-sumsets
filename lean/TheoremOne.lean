import SignedEquiv

namespace Signed
/-- Theorem 1 in the paper's integer-coefficient definition. -/
theorem theorem_one (p r m h : Nat) [NeZero p] (hp : Prime p) (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ p^r) (hh : 1 ≤ h) :
    MinAt (integerSums (G := V p r) h) m (answer p r m h) := by
  rw [signed_equiv]
  exact signed_min p r m h hp hr hm hmr hh

end Signed
