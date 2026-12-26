import WeightBit

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem double_count (A : Sub G) (C : Sub H) (R : G → H → Prop) :
    weight A (fun x => card (fun y => C y ∧ R x y)) =
    weight C (fun y => card (fun x => A x ∧ R x y)) := by
  have l : (fun x => card (fun y => C y ∧ R x y)) = (fun x => weight C (fun y => bit (R x y))) := funext fun x => (weight_bit C (R x)).symm
  have r : (fun y => card (fun x => A x ∧ R x y)) = (fun y => weight A (fun x => bit (R x y))) := funext fun y => (weight_bit A (fun x => R x y)).symm
  rw [l,r]
  exact weight_swap A C (fun x y => bit (R x y))

end Signed
