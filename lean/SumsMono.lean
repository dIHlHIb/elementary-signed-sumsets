import SumWord

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sums_mono (n : Nat) (s : A ⊑ B) : sums A n ⊑ sums B n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact plus_mono ih s

end Signed
