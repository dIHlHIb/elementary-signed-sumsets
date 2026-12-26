import CancelLeft

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem neg_neg (x : G) : - -x = x :=
  cancel ((neg_add (-x)).trans (Abel.inv x).symm)

end Signed
