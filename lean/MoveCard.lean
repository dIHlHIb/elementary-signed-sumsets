import MoveMem

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem move_card (A : Sub G) (x : G) : card (move A x) = card A :=
  card_img _ fun _ _ _ _ h => cancel h

end Signed
