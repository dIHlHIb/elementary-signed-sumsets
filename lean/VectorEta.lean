import VectorCons

namespace Signed
open Classical
variable {p r : Nat}

theorem vc_eta (v : V p (r+1)) : vc (v 0) (fun i => v i.succ) = v := by
  funext i; cases i using Fin.cases <;> rfl

end Signed
