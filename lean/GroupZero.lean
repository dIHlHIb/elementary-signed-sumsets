import GroupBoth

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem group_zero : GroupSet (sing (0 : G)) := by
  constructor
  · rfl
  · rintro _ _ rfl rfl; exact zero_add _
  · rintro _ rfl; exact neg_zero

end Signed
