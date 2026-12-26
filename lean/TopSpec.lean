import FirstOrder

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem top_spec (hm : 2 ≤ m) (le : m ≤ p^r) :
    ∃ t, t < r ∧ top p m r = p^t ∧ p^t < m ∧ m ≤ p*p^t := by
  induction r with
  | zero => simp at le; omega
  | succ r ih =>
    rw [top]
    split
    · rename_i u
      rw [Nat.pow_succ,Nat.mul_comm] at le
      exact ⟨r,Nat.lt_succ_self _,rfl,u,le⟩
    · obtain ⟨t,h,u⟩ := ih (by omega)
      exact ⟨t,by omega,u⟩

end Signed
