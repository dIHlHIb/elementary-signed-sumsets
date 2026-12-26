import DoubleCount

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem card_val (A B : Sub G) :
    card (join A B) + card (both A B) = card A + card B := by
  have eq : ∀ P : Sub G, card P = weight (allOf G) (fun x => bit (P x)) := by
    intro P; rw [weight_bit]; simp [allOf]
  rw [eq (join A B), eq (both A B), eq A,eq B, ← weight_add, ← weight_add]
  congr 1; funext x
  by_cases h : A x <;> by_cases k : B x <;> simp [join,both,bit,h,k]

end Signed
