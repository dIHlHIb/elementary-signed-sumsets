import ZeroLeft

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem neg_add (x : G) : -x+x = 0 := (Abel.comm ..).trans (Abel.inv x)

end Signed
