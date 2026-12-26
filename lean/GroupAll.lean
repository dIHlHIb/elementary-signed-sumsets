import GroupZero

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem group_all : GroupSet (allOf G) := ⟨trivial,fun _ _ _ _ => trivial, fun _ _ => trivial⟩

end Signed
