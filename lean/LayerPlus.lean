import Cauchy

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem layer_plus (hp : Prime p) (o : card (allOf G) = p^r)
    (g : GroupSet X) (h : GroupSet Y) (A : Sub G) {i j : Nat} (e : i+j < p) :
    plus (layer A X Y i) (rev (layer A X Y j)) ⊑ layer (delta A) X Y (i+j) := by
  rintro _ ⟨u,_,hu,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨g.add hu.1 (g.neg hv.1),?_⟩
  have le := Nat.le_trans (cauchy hp o hu.2 hv.2) (card_mono (slice_delta A h u v))
  change i+j < card (slice (delta A) Y (u+ -v))
  omega

end Signed
