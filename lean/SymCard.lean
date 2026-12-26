import SymNeg

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem sym_card (s : skew A) : card (sym A) = 2*card A := by
  unfold sym; rw [card_join,rev_card]; omega
  exact fun _ u v => s u (mem_rev.mp v)

end Signed
