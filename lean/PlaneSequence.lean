import RowsTail

namespace Signed
/-- Lee's plane sequence estimate for a longest fibre of size m+1.
No integrality condition on p other than the displayed inequalities is needed. -/
theorem plane_sequence {p n m : Nat} {a b : Nat → Nat}
    (h : Rows p (m+1) a b) (hn : 1 ≤ n) (hm : n+1 ≤ m)
    (hp : 2*(m+1) ≤ p) (mass : n*p < tot a (m+1)) :
    (2*n+1)*p ≤ tot b (2*m+1) := by
  induction n generalizing m a b with
  | zero => omega
  | succ k ih =>
    have e : (2*(k+1)+1)*p = 2*(k*p) + 3*p := by
      rw [Nat.succ_mul (2*(k+1)), Nat.mul_assoc, Nat.succ_mul k]; omega
    rw [e]
    rw [Nat.succ_mul] at mass
    have cap := h.cap 0 (by omega)
    have zero := h.pair 0 0 (by omega) (by omega)
    have mon := h.mono 0 1 (by omega) (by omega)
    have one := h.pair 0 1 (by omega) (by omega)
    simp only [Nat.zero_add] at zero one
    by_cases hs : a 0+a 1 ≤ p+1
    · have estimate := three_rows h (by omega) (by omega) hs
      by_cases cut : b 0 + 1 < 2*a 0
      · by_cases k0 : k = 0
        · subst k
          simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at mass ⊢
          exact first_clipped h (by omega) mass (by omega) (by omega)
        have : p ≤ k*p := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · omega
    · have full : p ≤ b 0 := by omega
      by_cases k0 : k = 0
      · subst k
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at mass ⊢
        exact first_clipped h (by omega) mass full (by omega)
      cases m with
      | zero => omega
      | succ m =>
        have hmass := tot_add a 1 (m+1)
        rw [Nat.add_comm 1, tot.eq_2 a 0, tot.eq_1, Nat.zero_add] at hmass
        have lower := ih (rows_tail h) (by omega) (by omega) (by omega) (by omega)
        have split := tot_add b 2 (2*m+1)
        rw [show 2+(2*m+1) = 2*(m+1)+1 by omega, tot.eq_2 b 1, tot.eq_2 b 0,
            tot.eq_1] at split
        rw [Nat.succ_mul, Nat.mul_assoc] at lower
        omega

end Signed
