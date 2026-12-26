import Orbit

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem vector_times [NeZero p] (x : V p r) (n : Nat) (i : Fin r) :
    (times x n i).val = (n*(x i).val)%p := by
  induction n with
  | zero => simp [times]; rfl
  | succ n ih =>
    change ((times x n i).val + (x i).val)%p = _
    rw [ih,Nat.mod_add_mod,Nat.succ_mul]

end Signed
