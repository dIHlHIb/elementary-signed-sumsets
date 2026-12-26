import OneSum

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem two_sum (A : Sub G) : sums A 2 = twice A := by
  change plus (sums A 1) A = _
  rw [one_sum]; rfl

end Signed
