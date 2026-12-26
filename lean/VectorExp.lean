import VectorTimes

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem vector_exp [NeZero p] (x : V p r) : times x p = 0 := by
  funext i; apply Fin.ext
  rw [vector_times,Nat.mul_mod_right]; rfl

end Signed
