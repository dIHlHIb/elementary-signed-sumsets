import SymCard

namespace Signed
open Classical
variable {G : Type} [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem skew.subset (s : skew A) (b : B ⊑ A) : skew B := fun _ u v => s (b u) (b v)

end Signed
