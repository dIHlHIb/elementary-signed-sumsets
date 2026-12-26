import WeightMul

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem weight_swap (A : Sub G) (C : Sub H) (f : G → H → Nat) :
    weight A (fun x => weight C (f x)) = weight C (fun y => weight A (fun x => f x y)) := by
  unfold weight
  generalize (enumerate A).choose = l
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; exact (show weight C (fun _ => 0) = 0 by simp).symm
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (weight_add C (f a) (fun y => (l.map (fun x => f x y)).sum)).symm

end Signed
