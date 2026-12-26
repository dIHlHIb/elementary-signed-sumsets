import Pencil

namespace Signed
open Classical
variable {G : Type} [Small G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem strict_card (s : A ⊑ B) (h : B x) (n : ¬ A x) : card A < card B :=
  Nat.lt_of_not_ge fun e => n (by rw [eq_of_card s e]; exact h)

end Signed
