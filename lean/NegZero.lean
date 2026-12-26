import NegNeg

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem neg_zero : -(0 : G) = 0 := (Abel.zero _).symm.trans (neg_add 0)

end Signed
