import VectorLee

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

def sym (A : Sub G) := join A (rev A)
def skew (A : Sub G) := ∀ ⦃x⦄, A x → A (-x) → False
def twice (A : Sub G) := plus A A
def omitPt (A : Sub G) (x : G) := diff A (sing x)

end Signed
