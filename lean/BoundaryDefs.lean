import CardEqOfLe

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

def properSum (K A X : Sub G) :=
  X ⊑ K ∧ 0 < card X ∧ card (plus A X) < card K

structure Atom (K A X : Sub G) (d : Nat) : Prop where
  ok : properSum K A X
  size : card (plus A X) = card X + d
  low : ∀ Y, properSum K A Y → card Y + d ≤ card (plus A Y)
  least : ∀ Y, properSum K A Y → card (plus A Y) ≤ card Y + d → card X ≤ card Y

end Signed
