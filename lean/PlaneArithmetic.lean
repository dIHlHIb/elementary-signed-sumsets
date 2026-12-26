import RichInDirection

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem plane_arith (hc : 1 ≤ c) (cp : 2*c+1 ≤ p) :
    (p+1)*((p-1)*(c+1)) < (c*p+1)*(p+1-c)*2 := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le cp
  subst p
  rw [show 2*c+1+y-1 = 2*c+y by omega,show 2*c+1+y+1-c = c+1+y+1 by omega]
  subst c
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_two,
    Nat.two_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

end Signed
