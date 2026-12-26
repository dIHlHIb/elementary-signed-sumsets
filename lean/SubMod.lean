import AtomHalf

namespace Signed
open Classical
variable {G : Type} [Small G] [Add G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

theorem submod (A X Y : Sub G) :
    card (plus A (join X Y)) + card (plus A (both X Y)) ≤
      card (plus A X) + card (plus A Y) := by
  have ej : plus A (join X Y) = join (plus A X) (plus A Y) := by
    funext z; apply propext
    constructor
    · rintro ⟨u,v,hu,hv|hv,rfl⟩
      · exact Or.inl ⟨u,v,hu,hv,rfl⟩
      · exact Or.inr ⟨u,v,hu,hv,rfl⟩
    · rintro (⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩)
      · exact ⟨u,v,hu,Or.inl hv,rfl⟩
      · exact ⟨u,v,hu,Or.inr hv,rfl⟩
  rw [ej, ← card_val (plus A X) (plus A Y)]
  apply Nat.add_le_add_left
  apply card_mono
  rintro _ ⟨u,v,hu,⟨hv,hw⟩,rfl⟩
  exact ⟨⟨u,v,hu,hv,rfl⟩,⟨u,v,hu,hw,rfl⟩⟩

end Signed
