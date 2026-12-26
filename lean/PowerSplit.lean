import PrimePower

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem power_split (h : Prime p) (e : d ∣ p^r) (t : Nat) :
    d ∣ p^t ∨ p*p^t ≤ d := by
  obtain ⟨n,rfl⟩ := prime_power h e
  by_cases hn : n ≤ t
  · exact Or.inl (Nat.pow_dvd_pow p hn)
  · right
    rw [Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.1) (by omega)

end Signed
