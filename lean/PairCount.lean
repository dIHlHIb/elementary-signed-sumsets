import Segment

namespace Signed
open Classical
variable {G : Type} [Small G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem pair_count (u : x ≠ -x) : card (pair x) = 2 := by
  unfold pair; rw [card_join,card_sing,card_sing]
  rintro _ rfl v; exact u v

end Signed
