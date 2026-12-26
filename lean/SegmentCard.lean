import SegmentCap

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem segment_card (hp : Prime p) (o : card (allOf G) = p^r)
    (p3 : 3 ≤ p) (nx : x ≠ 0) (cp : c < p) : card (sums (pair x) c) = c+1 := by
  have n := pair_count (no_involution hp o p3 nx)
  have b : min (p*p^0) (0*1*p^0+1) ≤ card (sums (pair x) 0) := by
    change _ ≤ card (sing (0 : G))
    rw [card_sing]; exact Nat.min_le_right ..
  have := iterate_growth hp o (by decide : 1 ≤ 1) (A := pair x) (t := 0)
    (by simp [n]) b c (Nat.zero_le _)
  simp only [Nat.pow_zero,Nat.mul_one] at this
  have := segment_cap x c
  omega

end Signed
