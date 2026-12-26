import TimesAdd

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem times_mod (h : times x p = 0) (n : Nat) : times x n = times x (n%p) := by
  have aux : ∀ m, times x (p*m) = 0 := by
    intro m; induction m with
    | zero => simp [times]
    | succ m ih => rw [Nat.mul_succ,times_add,ih,h,zero_add]
  have e := times_add x (n%p) (p*(n/p))
  rw [Nat.mod_add_div,aux,Abel.zero] at e
  exact e

end Signed
