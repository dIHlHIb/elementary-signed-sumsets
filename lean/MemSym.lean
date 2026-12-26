import MemRev

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem mem_sym : sym A x ↔ A x ∨ A (-x) := by simp [sym,join]

end Signed
