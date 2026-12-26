import CardPos

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

@[simp] theorem card_sing (x : G) : card (sing x) = 1 :=
  Enum.card_eq (l := [x]) (by simp [Enum,sing])

end Signed
