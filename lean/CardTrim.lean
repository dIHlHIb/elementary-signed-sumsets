import CardMono

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem trim [Small G] {n : Nat} (h : n ≤ card A) : ∃ B, B ⊑ A ∧ card B = n := by
  obtain ⟨l,u⟩ := enumerate A
  rw [u.card_eq] at h
  let B : Sub G := fun x => x ∈ l.take n
  have e : Enum B (l.take n) :=
    ⟨List.Nodup.sublist (List.take_sublist _ _) u.1, fun _ => Iff.rfl⟩
  exact ⟨B, fun {x} hx => (u.2 x).mp (List.mem_of_mem_take hx),
    e.card_eq.trans (by simp [Nat.min_eq_left h])⟩

end Signed
