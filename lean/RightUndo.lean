import InvLeft

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem undo (x y : G) : x+y+ -y = x := by rw [Abel.assoc, Abel.inv, Abel.zero]

end Signed
