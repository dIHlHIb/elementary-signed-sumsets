import GrowthLemma

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- All nonzero vectors lie on a line of order p. -/
def Elementary (G : Type) [Zero G] [Add G] [Neg G] (p : Nat) : Prop :=
  ∀ x : G, x ≠ 0 → ∃ L : Sub G, GroupSet L ∧ L x ∧ card L = p

def independent (A B : Sub G) := ∀ ⦃x⦄, A x → B x → x = 0

def slice (A H : Sub G) (x : G) : Sub G := fun y => H y ∧ A (x+y)

def delta (A : Sub G) := plus A (rev A)

end Signed
