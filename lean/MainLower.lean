import SkewTwo

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem main_lower (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (a : c*p^t < card A) (hh : 2 ≤ h) :
    target p (p^t) c (card A) h ≤ card (signed h A) := by
  have basic : min (p*p^t) (h*c*p^t+1) ≤ card (signed h A) := by
    apply Nat.le_trans _ (card_mono (signed_base A h))
    apply iterate_growth hp o hc a (k := 1) _ h (by omega)
    rw [one_sum,Nat.one_mul]; omega
  by_cases cp : h*c < p
  · have := Nat.mul_le_mul_right c hh
    have c2 : 2*c+1 ≤ p := by omega
    by_cases sk : skew A
    · by_cases two : h = 2
      · subst h; exact skew_two hp o hc a c2 sk
      by_cases z : t = 0
      · subst t
        unfold target
        simp only [Nat.pow_zero,Nat.mul_one] at basic ⊢
        omega
      have large : p ≤ p^t := by
        simpa using Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ t by omega)
      exact Nat.le_trans (Nat.sub_le ..) (skew_long hp o hc a (by omega) cp large sk)
    · apply Nat.le_of_not_gt; intro small
      apply sk
      intro x u v
      exact Nat.not_le_of_gt small (Nat.le_trans (Nat.sub_le ..) (sym_lower hp el o hc a hh c2 u v))
  · have := Nat.mul_le_mul_right (p^t) (Nat.le_of_not_gt cp)
    unfold target; omega

end Signed
