import MeetBounds

namespace Signed
/-- Theorem 1. Every m-element subset satisfies the lower bound,
and some m-element subset attains it. -/
theorem signed_min (p r m h : Nat) [NeZero p] (hp : Prime p) (_hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ p^r) (hh : 1 ≤ h) :
    MinAt (signed (G := V p r) h) m (answer p r m h) := by
  by_cases one : m = 1
  · subst m
    rw [show answer p r 1 h = 1 by simp [answer]]
    apply meet_bounds
    · intro A n
      exact Nat.le_trans (sum_positive (A := A) (by omega) h) (card_mono (signed_base A h))
    · have w := group_witness (G := V p r) group_zero (Nat.le_refl _) h
      rwa [card_sing] at w
  by_cases first : h = 1
  · subst h
    rw [show answer p r m 1 = m by simp [answer,one]]
    apply meet_bounds _ (first_order hp hmr)
    intro A n
    have := card_mono (signed_base A 1)
    rwa [one_sum,n] at this
  obtain ⟨t,c,lt,hc,cp,lo,hi,e⟩ := leading_digit hp (by omega : 2 ≤ m) hmr (by omega : 2 ≤ h)
  rw [e]
  have el := vector_elementary hp r
  have o := vector_card p r
  apply meet_bounds _ (main_upper hp el o lt hc cp hi (by omega : 2 ≤ h))
  intro A n
  rw [← n]
  exact main_lower hp el o hc (by omega) (by omega)

end Signed
