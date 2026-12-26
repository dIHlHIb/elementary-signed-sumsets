import HardRun

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem clean_skew (s : skew A) (i : X ⊑ sym A) (h : clean X) : skew X :=
  fun _ a b => sym_not_fixed s (i a) (h a b)

end Signed
