import DoubleBasic

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem double_move (A : Sub G) (x : G) : card (twice (move A x)) = card (twice A) := by
  unfold twice; rw [plus_move,move_card,plus_comm,plus_move,move_card]

end Signed
