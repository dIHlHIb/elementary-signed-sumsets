import DoubleMove

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem no_meet (s : skew A) (g : GroupSet K) (h : A ⊑ move K x)
    (n : card K < 2*card A) : ∀ z, twice A z → K z → False := by
  rintro _ ⟨u,v,hu,hv,rfl⟩ hz
  have b : ∀ a b, A a → A b → K (a + -b) := by
    intro a b ha hb
    have e := g.add (mem_move.mp (h ha)) (g.neg (mem_move.mp (h hb)))
    rw [minus_swap,Abel.inv,Abel.zero] at e
    exact e
  have m : sym A ⊑ move K u := by
    intro y hy
    apply mem_move.mpr
    rcases mem_sym.mp hy with w|w
    · exact b _ _ w hu
    · have e := g.add (b _ _ hv w) (g.neg hz)
      rw [neg_neg,Abel.comm u v,minus_swap,Abel.inv,zero_add] at e
      exact e
  have := card_mono m
  rw [sym_card s,move_card] at this; omega

end Signed
