import LeeDifference

namespace Signed
open Classical
variable {p r : Nat}

instance fin_small : Small (Fin p) :=
  ⟨List.finRange p,fun x => List.mem_ofFn.mpr ⟨x,rfl⟩⟩

end Signed
