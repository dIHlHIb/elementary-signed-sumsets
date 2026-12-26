import SegmentStep

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem segment_cap (x : G) (n : Nat) : card (sums (pair x) n) ≤ n+1 := by
  induction n with
  | zero => exact Nat.le_of_eq (card_sing 0)
  | succ n ih =>
    have l := card_mono (segment_step x n)
    have e := card_val (move (sums (pair x) n) x) (sing (times (-x) (n+1)))
    rw [move_card,card_sing] at e
    omega

end Signed
