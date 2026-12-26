import SkewLegal

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

def fits (A X : Sub G) (u : G) :=
  ∃ B a b d, X ⊑ B ∧ B ⊑ sym A ∧ skew B ∧ B a ∧ B b ∧ B d ∧ a ≠ d ∧
    a ≠ u ∧ b ≠ u ∧ d ≠ u ∧ a+b+d = u

def goodSet (A : Sub G) : Sub G := fun u => sym A u ∧ fits A (sing u) u

def ready (A : Sub G) (l : List G) :=
  letters l ⊑ sym A ∧ skew (letters l) ∧ varied l

end Signed
