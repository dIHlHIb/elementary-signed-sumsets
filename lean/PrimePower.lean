import GroupOrder

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem prime_power (h : Prime p) (e : d ∣ p^r) : ∃ n, d = p^n := by
  induction r generalizing d with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one e⟩
  | succ r ih =>
    rw [Nat.pow_succ] at e
    obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,eq⟩ := Nat.dvdProdDvdOfDvdProd e
    change d = a*b at eq
    obtain ⟨n,rfl⟩ := ih ha
    rcases h.2 b hb with rfl|rfl
    · exact ⟨n,by simpa using eq⟩
    · exact ⟨n+1, by rw [eq,Nat.pow_succ]⟩

end Signed
