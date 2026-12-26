import RevCard

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable [Abel G]

theorem plus_move (A B : Sub G) (x : G) : plus A (move B x) = move (plus A B) x := by
  funext z; apply propext
  constructor
  · rintro ⟨u,_,hu,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,v,hu,hv,rfl⟩,Abel.assoc ..⟩
  · rintro ⟨_,⟨u,v,hu,hv,rfl⟩,rfl⟩
    exact ⟨u,_,hu,⟨v,hv,rfl⟩,(Abel.assoc ..).symm⟩

end Signed
