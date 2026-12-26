import WeightAdd

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem weight_mul (A : Sub G) (n : Nat) (f : G → Nat) :
    weight A (fun x => f x * n) = weight A f * n := by
  unfold weight
  generalize (enumerate A).choose = l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_mul]

end Signed
