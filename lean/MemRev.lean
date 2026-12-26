import SymDefs

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

@[simp] theorem mem_rev : rev A x ↔ A (-x) := by
  constructor
  · rintro ⟨u,hu,rfl⟩; simpa using hu
  · exact fun h => ⟨_,h,neg_neg _⟩

end Signed
