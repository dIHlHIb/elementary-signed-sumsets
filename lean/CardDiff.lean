import PlusLe

namespace Signed
open Classical
variable {G : Type} [Small G]

theorem card_diff {A B : Sub G} (h : B ⊑ A) :
    card (diff A B) + card B = card A := by
  have e : join (diff A B) B = A := by
    funext x; apply propext
    exact ⟨fun q => q.elim And.left fun b => h b,
      fun a => if b : B x then .inr b else .inl ⟨a,b⟩⟩
  rw [← card_join (fun x (t : diff A B x) (u : B x) => t.2 u),e]

end Signed
