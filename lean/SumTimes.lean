import PickSigns

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_times (h : A x) (n : Nat) : sums A n (times x n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_,_,ih,h,rfl⟩

end Signed
