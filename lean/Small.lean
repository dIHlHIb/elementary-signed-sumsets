import PlaneSequence

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

class Small (G : Type) : Prop where
  cover : ∃ l : List G, ∀ x, x ∈ l

def incl (A B : Sub G) := ∀ ⦃x⦄, A x → B x
infix:50 " ⊑ " => incl
def both (A B : Sub G) : Sub G := fun x => A x ∧ B x
def join (A B : Sub G) : Sub G := fun x => A x ∨ B x
def img (f : G → H) (A : Sub G) : Sub H := fun y => ∃ x, A x ∧ f x = y
def allOf (G : Type) : Sub G := fun _ => True
def sing (x : G) : Sub G := fun y => y = x

end Signed
