import Generated

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem generated_group (A : Sub G) : GroupSet (generated A) :=
  ⟨fun _ g _ => g.zero, fun _ _ u v H g s => g.add (u H g s) (v H g s),
   fun _ u H g s => g.neg (u H g s)⟩

end Signed
