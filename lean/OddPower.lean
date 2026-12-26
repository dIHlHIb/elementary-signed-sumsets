import OddPrime

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem odd_power (h : p%2 = 1) (t : Nat) : p^t%2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,h,ih]

end Signed
