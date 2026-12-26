import WordDefs

namespace Signed
open Classical
variable {G : Type} [Small G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem letter_bound (l : List G) : card (letters l) ≤ l.length := by
  induction l with
  | nil =>
    exact Nat.le_of_not_gt fun h => by
      obtain ⟨x,hx⟩ := card_pos.mp h
      exact List.not_mem_nil hx
  | cons a l ih =>
    have e : letters (a::l) = join (sing a) (letters l) :=
      funext fun x => propext List.mem_cons
    have := card_val (sing a) (letters l)
    rw [card_sing] at this
    rw [e,List.length_cons]; omega

end Signed
