import WeightLe

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

@[simp] theorem weight_const (A : Sub G) (n : Nat) :
    weight A (fun _ => n) = card A * n := by
  unfold weight
  rw [(enumerate A).choose_spec.card_eq]
  generalize (enumerate A).choose = l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

end Signed
