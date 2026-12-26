import CardInj

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

noncomputable def weight (A : Sub G) (f : G → Nat) :=
  ((enumerate A).choose.map f).sum

noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

end Signed
