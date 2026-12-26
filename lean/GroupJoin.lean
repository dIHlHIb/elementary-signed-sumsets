import SmallPred

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem group_plus (g : GroupSet A) (h : GroupSet B) : GroupSet (plus A B) := by
  constructor
  · exact ⟨0,0,g.zero,h.zero,zero_add _⟩
  · rintro _ _ ⟨u,v,hu,hv,rfl⟩ ⟨s,t,hs,ht,rfl⟩
    refine ⟨_,_,g.add hu hs,h.add hv ht,?_⟩
    rw [Abel.assoc u,← Abel.assoc s,Abel.comm s v,Abel.assoc v,Abel.assoc u]
  · rintro _ ⟨u,v,hu,hv,rfl⟩
    exact ⟨_,_,g.neg hu,h.neg hv,(inv_sum u v).symm⟩

end Signed
