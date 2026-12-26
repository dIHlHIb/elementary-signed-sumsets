import SymExtend

namespace Signed
open Classical
variable {G : Type} [Small G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem omit_card (a : A x) : card (omitPt A x) + 1 = card A := by
  have s : sing x ⊑ A := by rintro _ rfl; exact a
  simpa [omitPt] using card_diff s

end Signed
