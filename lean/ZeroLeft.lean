import Abel

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem zero_add (x : G) : 0+x = x := (Abel.comm ..).trans (Abel.zero x)

end Signed
