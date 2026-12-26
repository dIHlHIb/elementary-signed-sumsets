import AfterTwo

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sym_delta (A : Sub G) : delta (sym A) = twice (sym A) := by
  have e : rev (sym A) = sym A := funext fun x => propext (by simp)
  unfold delta; rw [e]; rfl

end Signed
