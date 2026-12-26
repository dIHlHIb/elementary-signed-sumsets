import TopSpec

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem leading_digit (hp : Prime p) (hm : 2 ≤ m) (le : m ≤ p^r) (hh : 2 ≤ h) :
    ∃ t c, t < r ∧ 1 ≤ c ∧ c < p ∧ c*p^t < m ∧ m ≤ (c+1)*p^t ∧
      answer p r m h = target p (p^t) c m h := by
  obtain ⟨t,lt,e,u,v⟩ := top_spec hm le
  have pos := Nat.pow_pos (show 0 < p by have := hp.1; omega) (n := t)
  let c := (m-1)/p^t
  refine ⟨t,c,lt,(Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul]; omega),
    (Nat.div_lt_iff_lt_mul pos).mpr (by omega),?_,?_,?_⟩
  · have : c*p^t ≤ m-1 := Nat.div_mul_le_self _ _
    omega
  · have l : (m-1)/p^t < c+1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul pos).mp l
    omega
  · unfold answer
    rw [if_neg (by omega : m ≠ 1),if_neg (by omega : h ≠ 1),e]
    have f : p^t * min p (h*c+1) = min (p*p^t) ((h*c+1)*p^t) := by
      rw [Nat.mul_comm]
      by_cases z : p ≤ h*c+1
      · rw [Nat.min_eq_left z,Nat.min_eq_left (Nat.mul_le_mul_right _ z)]
      · have q := Nat.le_of_not_ge z
        rw [Nat.min_eq_right q,Nat.min_eq_right (Nat.mul_le_mul_right _ q)]
    exact congrArg (fun n => n - (if h = 2 ∧ 2*c+1 = p ∧ 2*m < p*p^t then 1 else 0)) f

end Signed
