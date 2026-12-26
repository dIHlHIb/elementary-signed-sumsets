import FlipGain

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem unused_arith {u s m P q : Nat} (n : s+u=m) (hu : 4 ≤ u) (hs : 2 ≤ s)
    (_hp : 5 ≤ P) (a : c*P < m) (hc : 1 ≤ c)
    (lo : u ≤ q) (lo7 : 3 ≤ s → 7 ≤ q) (extra : s = 2 → u+1 = P → P+2 ≤ q) :
    (2*c+1)*P ≤ s*u + q := by
  rw [Nat.succ_mul, Nat.mul_assoc]
  have pc := Nat.le_mul_of_pos_left P hc
  by_cases two : s = 2
  · subst s
    by_cases one : c = 1
    · rw [one,Nat.one_mul] at a ⊢
      by_cases hh : u+1 = P
      · have := extra rfl hh; omega
      · omega
    · have := Nat.mul_le_mul_right P (show 2 ≤ c by omega); omega
  · have := lo7 (by omega)
    have e : (s-2)*(u-3) + 3*s + 2*u = s*u + 6 := by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub, Nat.mul_comm s 3]
      have := Nat.mul_le_mul_left s (show 3 ≤ u by omega)
      have := Nat.mul_le_mul_right (u-3) hs
      simp only [Nat.sub_mul,Nat.mul_sub,Nat.mul_comm s 3] at this
      omega
    by_cases hi : 3 ≤ (s-2)*(u-3)
    · omega
    · have h1 := Nat.le_mul_of_pos_left (u-3) (show 0 < s-2 by omega)
      have h2 := Nat.le_mul_of_pos_right (s-2) (show 0 < u-3 by omega)
      by_cases h : u = 4
      · subst u; omega
      · have hh : 2 ≤ u-3 := by omega
        have := Nat.mul_le_mul_left (s-2) hh
        have : s = 3 := by omega
        subst s; omega

end Signed
