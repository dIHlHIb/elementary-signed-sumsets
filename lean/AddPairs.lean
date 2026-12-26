import HardInclusion

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem add_pairs (a : A x) (b : A (-x)) (v : sums A n z) (d : Nat) :
    sums A (n+2*d) z := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [show n+2*(d+1) = n+2*d+1+1 by omega]
    exact ⟨z+x,-x,⟨z,x,ih,a,rfl⟩,b,undo ..⟩

end Signed
