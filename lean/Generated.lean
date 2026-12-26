import RoundMultiple

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

def generated (A : Sub G) : Sub G := fun x => ∀ H, GroupSet H → A ⊑ H → H x

end Signed
