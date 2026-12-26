import Layer

namespace Signed
open Classical
variable {G : Type} [Small G] [Add G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem layer_sum (A X Y : Sub G) (m : Nat) :
    tot (widths A X Y) m = weight X (fun x => min m (card (slice A Y x))) := by
  induction m with
  | zero => simp [tot]
  | succ m ih =>
    have f : (fun x => min (m+1) (card (slice A Y x))) =
        fun x => min m (card (slice A Y x)) + bit (m < card (slice A Y x)) := by
      funext x; unfold bit; split <;> omega
    rw [tot,ih,f,weight_add,weight_bit]
    rfl

end Signed
