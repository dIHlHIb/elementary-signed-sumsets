import UpperBound

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sym_witness (A : Sub G) (n : card A = m) (s : ∀ x, A x → A (-x)) :
    Witness G m 1 m := by
  have i : signed 1 A ⊑ A := by
    have u := signed_cap A 1
    rw [one_sum] at u
    intro x hx
    exact (mem_sym.mp (u hx)).elim id (fun h => by simpa using s _ h)
  exact ⟨A,n,Nat.le_trans (card_mono i) (Nat.le_of_eq n)⟩

end Signed
