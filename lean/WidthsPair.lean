import LayerPlus

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem widths_pair (hp : Prime p) (o : card (allOf G) = p^r)
    (g : GroupSet X) (h : GroupSet Y) (A : Sub G) {i j : Nat} (e : i+j < p)
    (a : 0 < widths A X Y i) (b : 0 < widths A X Y j) :
    p ≤ widths (delta A) X Y (i+j) ∨
      widths A X Y i + widths A X Y j ≤ widths (delta A) X Y (i+j) + 1 := by
  have h1 := cauchy hp o (A := layer A X Y i) (B := layer A X Y j)
    (i := widths A X Y i - 1) (j := widths A X Y j - 1)
    (by unfold widths at *; omega) (by unfold widths at *; omega)
  have h2 : _ ≤ widths (delta A) X Y (i+j) := Nat.le_trans h1 (card_mono (layer_plus hp o g h A e))
  omega

end Signed
