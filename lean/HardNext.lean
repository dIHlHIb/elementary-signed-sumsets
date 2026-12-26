import ZeroStart

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem Hard.next (q : Hard A p r t c) (u : ready A l) (sz : l.length+3 ≤ p) :
    ∃ w, w.length = l.length+2 ∧ val w = val l ∧ ready A w := by
  obtain ⟨s,sk,x,y,hx,hy,e⟩ := u
  have l2 : 2 ≤ card (letters l) := by
    have := strict_card (show sing x ⊑ letters l by rintro _ rfl; exact hx) hy (Ne.symm e)
    rw [card_sing] at this; omega
  obtain ⟨x,hx,f⟩ := q.replace s sk l2 (by have := letter_bound l; omega)
  exact replace_word hx f

end Signed
