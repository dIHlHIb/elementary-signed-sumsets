import SmallCoset

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem double_basic (hp : Prime p) (o : card (allOf G) = p^r)
    (a : 2 ≤ card A) : min p (2*card A-1) ≤ card (twice A) := by
  have w := growth hp o (t := 0) (c := card A - 1) (A := A) (B := A)
    (by omega) (by simp; omega) (by omega)
  simp only [Nat.pow_zero,Nat.mul_one] at w
  unfold twice; omega

end Signed
