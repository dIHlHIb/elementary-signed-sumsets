import CardVal

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem card_join (h : ∀ x, A x → B x → False) : card (join A B) = card A + card B := by
  have z : card (both A B) = 0 := by
    apply Nat.eq_zero_of_not_pos
    rintro hn
    obtain ⟨x,hx,hy⟩ := card_pos.mp hn
    exact h x hx hy
  simpa [z] using card_val A B

end Signed
