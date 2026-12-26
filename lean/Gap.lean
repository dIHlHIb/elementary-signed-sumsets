import StrictCard

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem order_gap (hp : Prime p) (lo : d ∣ t) (hi : t ∣ p*d) (lt : d < t) : t = p*d := by
  obtain ⟨k,rfl⟩ := lo
  by_cases hd : d = 0
  · simp [hd] at lt
  rw [Nat.mul_comm p] at hi ⊢
  rcases hp.2 k (Nat.dvd_of_mul_dvd_mul_left (by omega) hi) with rfl|rfl
  · simp at lt
  · rfl

end Signed
