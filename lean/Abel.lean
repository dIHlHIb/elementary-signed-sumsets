import CardJoin

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G]

class Abel (G : Type) [Zero G] [Add G] [Neg G] : Prop where
  assoc (x y z : G) : x+y+z = x+(y+z)
  comm (x y : G) : x+y = y+x
  zero (x : G) : x+0 = x
  inv (x : G) : x+ -x = 0

attribute [simp] Abel.zero Abel.inv

def move (A : Sub G) (t : G) : Sub G := img (fun x => x+t) A
def rev (A : Sub G) : Sub G := img (fun x => -x) A
def diff (A B : Sub G) : Sub G := fun x => A x ∧ ¬ B x

structure GroupSet (K : Sub G) : Prop where
  zero : K 0
  add : ∀ ⦃x y⦄, K x → K y → K (x+y)
  neg : ∀ ⦃x⦄, K x → K (-x)

end Signed
