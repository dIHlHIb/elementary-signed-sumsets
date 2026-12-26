import ComplementLine

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem large_slice (g : GroupSet X) (h : GroupSet Y) (i : independent X Y)
    (s : A ⊑ plus X Y) (a : card X * c < card A) :
    ∃ x, X x ∧ c < card (slice A Y x) := by
  apply byContradiction; intro n
  have le : weight X (fun x => card (slice A Y x)) ≤ weight X (fun _ => c) :=
    weight_le fun x hx => Nat.le_of_not_gt fun lt => n ⟨x,hx,lt⟩
  rw [mass g h i s, weight_const] at le
  omega

end Signed
