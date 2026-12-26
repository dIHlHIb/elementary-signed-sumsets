import BoundaryDefs

namespace Signed
theorem minimize {α : Type} (P : α → Prop) (f : α → Nat) (ex : ∃ y, P y) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨z,hz⟩ := ex
  suffices ∀ n, ∀ w, P w → f w = n → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y from
    this _ z hz rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw hn
    by_cases h : ∃ y, P y ∧ f y < n
    · obtain ⟨y,hy,hl⟩ := h
      exact ih _ hl y hy rfl
    · exact ⟨w,hw, fun y hy => Nat.le_of_not_gt fun lt => h ⟨y,hy,hn ▸ lt⟩⟩

end Signed
