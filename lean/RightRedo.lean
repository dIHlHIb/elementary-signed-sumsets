import RightUndo

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem redo (x y : G) : x+ -y+y = x := by rw [Abel.assoc, neg_add, Abel.zero]

end Signed
