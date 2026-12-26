import LayerSum

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem delta_in (g : GroupSet K) (s : A ⊑ K) : delta A ⊑ K := by
  rintro _ ⟨u,_,hu,⟨v,hv,rfl⟩,rfl⟩
  exact g.add (s hu) (g.neg (s hv))

end Signed
