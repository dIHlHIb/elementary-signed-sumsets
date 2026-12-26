import PlusComm

namespace Signed
open Classical
variable {G : Type} [Add G]

theorem plus_mono {A B C D : Sub G} (ha : A ⊑ C) (hb : B ⊑ D) :
    plus A B ⊑ plus C D := by
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact ⟨u,v,ha hu,hb hv,rfl⟩

end Signed
