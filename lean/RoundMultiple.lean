import PowerSplit

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem round_multiple {a b : Nat} (da : d ∣ a) (db : d ∣ b) (lt : a < b) :
    a+d ≤ b := by
  obtain ⟨u,rfl⟩ := da
  obtain ⟨v,rfl⟩ := db
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left lt)

end Signed
