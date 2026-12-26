import Weight

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem weight_le {f g : G → Nat} (h : ∀ x, A x → f x ≤ g x) :
    weight A f ≤ weight A g := by
  have aux : ∀ l : List G, (∀ x, x ∈ l → A x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h a (hl a (by simp))) (ih (fun x hx => hl x (by simp [hx])))
  exact aux _ (fun x => ((enumerate A).choose_spec.2 x).mp)

end Signed
