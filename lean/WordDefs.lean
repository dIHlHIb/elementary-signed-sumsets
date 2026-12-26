import Collision

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

def letters (l : List G) : Sub G := fun x => x ∈ l

def val : List G → G
  | [] => 0
  | x::l => x + val l

def clean (B : Sub G) := ∀ ⦃x⦄, B x → B (-x) → x = -x

def varied (l : List G) := ∃ x y, letters l x ∧ letters l y ∧ x ≠ y

end Signed
