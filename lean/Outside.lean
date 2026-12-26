import PencilSize

namespace Signed
open Classical
variable {G : Type} [Small G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem outside (h : card A < card K) : ∃ x, K x ∧ ¬ A x := by
  apply byContradiction; intro n
  have s : K ⊑ A := fun x u => byContradiction fun v => n ⟨x,u,v⟩
  exact Nat.not_le_of_lt h (card_mono s)

end Signed
