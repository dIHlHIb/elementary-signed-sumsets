import ReplaceDefs

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sym_not_fixed (s : skew A) (u : sym A x) : x ≠ -x := by
  intro e
  rcases mem_sym.mp u with a|a
  · exact s a (e ▸ a)
  · exact s (show A x by rw [e]; exact a) a

end Signed
