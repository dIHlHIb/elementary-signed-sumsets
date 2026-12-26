import DeltaIn

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem delta_zero (h : 0 < card A) : delta A 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨x,-x,hx,⟨x,hx,rfl⟩,Abel.inv _⟩

end Signed
