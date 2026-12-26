import InvSum

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

theorem mem_move {A : Sub G} {x y : G} : move A y x ↔ A (x + -y) := by
  constructor
  · rintro ⟨z,hz,rfl⟩; simpa using hz
  · exact fun h => ⟨_,h,redo x y⟩

end Signed
