import DirectCard

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

def pencil (p : Nat) (K H : Sub G) : Sub (Sub G) :=
  fun L => GroupSet L ∧ H ⊑ L ∧ L ⊑ K ∧ card L = p*card H

end Signed
