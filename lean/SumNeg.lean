import SumIn

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_neg (b : ∀ x, A x → A (-x)) (n : Nat) :
    ∀ x, sums A n x → sums A n (-x) := by
  induction n with
  | zero => rintro _ rfl; exact neg_zero
  | succ n ih =>
    rintro _ ⟨u,v,a,h,rfl⟩
    exact ⟨_,_,ih _ a,b _ h,(inv_sum ..).symm⟩

end Signed
