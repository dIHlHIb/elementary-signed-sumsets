import DirUpper

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem maximize {α : Type} (P : α → Prop) (f : α → Nat) (ex : ∃ x, P x)
    (b : ∀ x, P x → f x ≤ d) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  obtain ⟨x,h,u⟩ := minimize P (fun y => d - f y) ex
  exact ⟨x,h,fun y hy => by have := u y hy; have := b y hy; omega⟩

end Signed
