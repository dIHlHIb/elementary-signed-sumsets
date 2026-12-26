import MinusSwap

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem slice_delta (A : Sub G) (g : GroupSet Y) (x y : G) :
    plus (slice A Y x) (rev (slice A Y y)) ⊑ slice (delta A) Y (x + -y) := by
  rintro _ ⟨u,_,hu,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨g.add hu.1 (g.neg hv.1),x+u,-(y+v),hu.2,⟨y+v,hv.2,rfl⟩,minus_swap ..⟩

end Signed
