import MemSym

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

@[simp] theorem sym_neg : sym A (-x) ↔ sym A x := by simp [mem_sym,or_comm]

end Signed
