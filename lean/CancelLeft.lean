import Cancel

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

theorem cancel_left {x y z : G} (h : z+x = z+y) : x = y :=
  cancel ((Abel.comm x z).trans (h.trans (Abel.comm z y)))

end Signed
