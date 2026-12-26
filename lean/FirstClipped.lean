import RowLower

namespace Signed
/-- The endpoint n=1 when the first row is full. -/
theorem first_clipped {p m : Nat} {a b : Nat → Nat} (h : Rows p (m+1) a b)
    (hm : 2 ≤ m) (hl : p < tot a (m+1)) (hb : p ≤ b 0) (ha : p ≤ 2*a 0) :
    3*p ≤ tot b (2*m+1) := by
  have h1 := row_lower h 0 1 (by omega) (by omega)
  have h2 := row_lower h 0 2 (by omega) (by omega)
  have h3 := row_lower h 1 2 (by omega) (by omega)
  simp only [Nat.add_zero, Nat.reduceAdd] at h1 h2 h3
  by_cases hm2 : m = 2
  · subst m
    have h4 := row_lower h 2 2 (by omega) (by omega)
    have h01 := h.pair 0 1 (by omega) (by omega)
    have h02 := h.pair 0 2 (by omega) (by omega)
    have h12 := h.pair 1 2 (by omega) (by omega)
    simp only [Nat.reduceAdd, Nat.zero_add] at h4 h01 h02 h12
    change 3*p ≤ tot b 5
    have := h.pos 2 (by omega)
    simp only [tot] at hl ⊢
    omega
  · have ini : tot b 3 ≤ tot b m := tot_le (by omega) fun i _ => Nat.le_refl _
    have fin : tot a (m+1) ≤ tot (tail b m) (m+1) :=
      tot_le (Nat.le_refl _) fun i hi => row_lower h i m hi (by omega)
    rw [show 2*m+1 = m+(m+1) by omega, tot_add]
    simp only [tot] at ini
    omega

end Signed
