import PencilPlane

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

def layer (A X Y : Sub G) (i : Nat) : Sub G :=
  fun x => X x ∧ i < card (slice A Y x)

noncomputable def widths (A X Y : Sub G) (i : Nat) := card (layer A X Y i)

end Signed
