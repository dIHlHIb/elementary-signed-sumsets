import VectorAbel

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem times_add (x : G) (m n : Nat) :
    times x (m+n) = times x m + times x n := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [← Nat.add_assoc,times,ih,Abel.assoc,times.eq_2 x n]

end Signed
