import Replace

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- Two bad letters from different opposite pairs would allow a replacement at one of them.
This leaves at most two bad letters. -/
theorem Hard.good_count (q : Hard A p r t c) : 2*card A ≤ card (goodSet A) + 2 := by
  let D := diff (sym A) (goodSet A)
  have d : card D + card (goodSet A) = card (sym A) :=
    card_diff (fun _ h => h.1)
  rw [sym_card q.askew] at d
  by_cases pos : 0 < card D
  · obtain ⟨x,hx⟩ := card_pos.mp pos
    have sub : D ⊑ join (sing x) (sing (-x)) := by
      intro y hy
      by_cases xy : x = y
      · exact Or.inl xy.symm
      by_cases yx : y = -x
      · exact Or.inr yx
      obtain ⟨i,s,n⟩ := pair_set q.askew hx.1 hy.1 xy yx
      obtain ⟨u,hu,B,a,b,w,k,v⟩ := q.replace i s (by omega) (by have := q.five; omega)
      have h : D u := by rcases hu with rfl|rfl <;> assumption
      exact False.elim (h.2 ⟨h.1,B,a,b,w,by rintro _ rfl; exact k hu,v⟩)
    have := card_mono sub
    have e := card_val (sing x) (sing (-x))
    rw [card_sing,card_sing] at e; omega
  · omega

end Signed
