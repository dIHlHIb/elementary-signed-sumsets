import NegZero

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

theorem inv_sum (x y : G) : -(x+y) = -x + -y := by
  apply cancel (z := x+y)
  rw [neg_add, ← Abel.assoc, Abel.comm (-x), Abel.assoc (-y), neg_add, Abel.zero, neg_add]

end Signed
