import SymNotFixed

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem pair_set (s : skew A) (a : sym A x) (b : sym A y) (e : x ≠ y) (f : y ≠ -x) :
    join (sing x) (sing y) ⊑ sym A ∧ skew (join (sing x) (sing y)) ∧
    card (join (sing x) (sing y)) = 2 := by
  refine ⟨?_,?_,?_⟩
  · rintro _ (rfl|rfl) <;> assumption
  · simp only [skew,join,sing]
    rintro _ (rfl|rfl) (u|u)
    · exact sym_not_fixed s a u.symm
    · exact f u.symm
    · exact f (by rw [← u,neg_neg])
    · exact sym_not_fixed s b u.symm
  · rw [card_join,card_sing,card_sing]
    rintro _ rfl h; exact e h

end Signed
