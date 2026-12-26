import WeightConst

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem weight_add (A : Sub G) (f g : G → Nat) :
    weight A (fun x => f x + g x) = weight A f + weight A g := by
  unfold weight
  generalize (enumerate A).choose = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

end Signed
