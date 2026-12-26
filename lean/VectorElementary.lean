import VectorExp

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem vector_elementary [NeZero p] (hp : Prime p) (r : Nat) :
    Elementary (V p r) p := fun x ne => orbit hp (vector_card p r) (vector_exp x) ne

end Signed
