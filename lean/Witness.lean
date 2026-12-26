import BandSums

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

def Witness (G : Type) [Zero G] [Add G] [Neg G] (m h n : Nat) :=
  ∃ A : Sub G, card A = m ∧ card (signed h A) ≤ n

end Signed
