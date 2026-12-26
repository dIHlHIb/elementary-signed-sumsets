import FinCard

namespace Signed
open Classical
variable {p r : Nat}

def vc (x : Fin p) (v : V p r) : V p (r+1) := Fin.cases x v

end Signed
