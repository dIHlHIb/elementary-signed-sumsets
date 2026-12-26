import RightRedo

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

theorem cancel {x y z : G} (h : x+z = y+z) : x = y := by
  simpa using congrArg (fun w => w + -z) h

end Signed
