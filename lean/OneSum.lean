import PadSym

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

@[simp] theorem one_sum (A : Sub G) : sums A 1 = A := by
  funext x; apply propext
  constructor
  · rintro ⟨u,v,h,hv,rfl⟩; change u = 0 at h; rwa [h,zero_add]
  · exact fun h => ⟨0,x,rfl,h,zero_add _⟩

end Signed
