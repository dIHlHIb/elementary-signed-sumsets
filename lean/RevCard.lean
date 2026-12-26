import MoveCard

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G]
variable [Abel G]

@[simp] theorem rev_card (A : Sub G) : card (rev A) = card A :=
  card_img (fun x => -x) fun _ _ _ _ h => by simpa using congrArg Neg.neg h

end Signed
