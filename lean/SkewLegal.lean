import Legal

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem skew_legal (s : B ⊑ sym A) (h : skew B) (n : Nat) :
    sums B n ⊑ signed n A := legal s (fun _ u v => False.elim (h u v)) n

end Signed
