import AvoidZero

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem many_pairs (hp : Prime p) (o : card (allOf G) = p^r) (p3 : 3 ≤ p)
    (K : Sub G) : ∃ A, A ⊑ K ∧ skew A ∧ card K ≤ 2*card A + 1 := by
  let P := fun A => A ⊑ K ∧ skew A
  have ex : ∃ A, P A := ⟨fun _ => False,fun _ h => False.elim h,fun _ h => False.elim h⟩
  obtain ⟨A,⟨s,h⟩,maxi⟩ := maximize P card ex (d := card K) (fun _ u => card_mono u.1)
  have sub : K ⊑ join (sym A) (sing 0) := by
    intro x hx
    by_cases z : x = 0
    · exact .inr z
    left
    apply byContradiction; intro bad
    have b : ¬ A x := fun a => bad (.inl a)
    have c : ¬ A (-x) := fun a => bad (mem_sym.mpr (.inr a))
    have sk : skew (join A (sing x)) := by
      intro y hy hn
      rcases hy with u|e
      · rcases hn with v|e
        · exact h u v
        · change -y = x at e
          exact c (by rw [← e,neg_neg]; exact u)
      · change y = x at e; subst y
        exact hn.elim c (fun v => no_involution hp o p3 z (Eq.symm v))
    have le := maxi (join A (sing x)) ⟨fun _ u => u.elim (fun a => s a)
      (by rintro rfl; exact hx),sk⟩
    rw [card_join,card_sing] at le
    · omega
    · rintro _ a rfl; exact b a
  have := card_mono sub
  have e := card_val (sym A) (sing 0)
  rw [sym_card h,card_sing] at e
  exact ⟨A,s,h,by omega⟩

end Signed
