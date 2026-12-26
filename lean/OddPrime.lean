import Target

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem odd_prime (hp : Prime p) (h : 3 ≤ p) : p%2 = 1 := by
  by_cases e : p%2 = 0
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero e) with u|u <;> omega
  · omega

end Signed
