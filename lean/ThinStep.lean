import Outside

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem thin_step {a b l h k n u : Nat} (hn : 0 < n) (ha : 0 < a)
    (_hl : 0 < l) (hb : 0 < b) (av : n*l+a ≤ b+n*a)
    (cnt : n*u+h = k+n*h) (bd : (a-1)*k ≤ (b-1)*h) :
    (l-1)*k ≤ (b-1)*u := by
  have aux : n*(l-1) ≤ (b-1)+(n-1)*(a-1) := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_sub,Nat.mul_one,Nat.one_mul]
    have := Nat.le_mul_of_pos_left a hn
    omega
  have e : k+(n-1)*h = n*u := by
    rw [Nat.sub_mul,Nat.one_mul]; have := Nat.le_mul_of_pos_left h hn; omega
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right k aux) ?_
  rw [Nat.add_mul,Nat.mul_assoc (n-1)]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (n-1) bd) _) ?_
  rw [Nat.mul_left_comm (n-1),← Nat.mul_add,e,Nat.mul_left_comm]; exact Nat.le_refl _

end Signed
