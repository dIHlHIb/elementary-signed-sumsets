import DeltaZero

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem minus_swap (a b c d : G) : a+b+ -(c+d) = a+ -c+(b+ -d) := by
  rw [inv_sum,Abel.assoc a,← Abel.assoc b,Abel.comm b (-c), Abel.assoc (-c), Abel.assoc a]

end Signed
