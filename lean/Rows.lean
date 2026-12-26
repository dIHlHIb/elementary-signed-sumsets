import Defs

namespace Signed

/-- Sum of entries with indices 0 through n-1. -/
def tot (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tot a n + a n

def tail (a : Nat → Nat) (d : Nat) : Nat → Nat := fun i => a (d+i)

/-- Rows of the two Ferrers diagrams in the plane. The conclusion of
Cauchy-Davenport twice gives the last field, including the cap. -/
structure Rows (p m : Nat) (a b : Nat → Nat) : Prop where
  pos : ∀ i, i < m → 0 < a i
  cap : ∀ i, i < m → a i ≤ p
  mono : ∀ i j, i ≤ j → j < m → a j ≤ a i
  pair : ∀ i j, i < m → j < m → p ≤ b (i+j) ∨ a i + a j ≤ b (i+j) + 1


end Signed
