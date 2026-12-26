import AtomExists

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

theorem plus_in (g : GroupSet K) (ha : A ⊑ K) (hb : B ⊑ K) : plus A B ⊑ K := by
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact g.add (ha hu) (hb hv)

end Signed
