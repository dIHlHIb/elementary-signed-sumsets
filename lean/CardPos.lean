import EnumCard

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem card_pos [Small G] : 0 < card A ↔ ∃ x, A x := by
  obtain ⟨l,h⟩ := enumerate A
  rw [h.card_eq]
  cases l with
  | nil => simp [← h.2]
  | cons a t => exact ⟨fun _ => ⟨a,(h.2 a).mp (by simp)⟩, fun _ => Nat.succ_pos _⟩

end Signed
