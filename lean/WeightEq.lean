import DirectUnique

namespace Signed
open Classical
variable {G : Type} [Small G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem weight_eq {f g : G → Nat} (h : ∀ x, A x → f x = g x) : weight A f = weight A g :=
  Nat.le_antisymm (weight_le fun x hx => Nat.le_of_eq (h x hx))
    (weight_le fun x hx => Nat.le_of_eq (h x hx).symm)

end Signed
