import SumJoin

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_in (k : GroupSet K) (s : A ⊑ K) (n : Nat) : sums A n ⊑ K := by
  induction n with
  | zero => rintro _ rfl; exact k.zero
  | succ n ih => exact plus_in k ih s

end Signed
