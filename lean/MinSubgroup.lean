import AtomGroup

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Inside K, choose an incomplete sum A + X minimizing the increase in size. A smallest
such X, translated to contain zero, is a subgroup. -/
theorem min_subgroup (g : GroupSet K) (s : A ⊑ K) (a : A 0) (w : properSum K A Y) :
    ∃ X, GroupSet X ∧ properSum K A X ∧ card (plus A X) + card Y ≤ card (plus A Y) + card X := by
  obtain ⟨d,U,h⟩ := atom_exists a w
  obtain ⟨u,hu⟩ := card_pos.mp h.ok.2.1
  have j := h.shift g (g.neg (h.ok.1 hu))
  refine ⟨_, j.group g s ⟨u,hu,Abel.inv _⟩,j.ok,?_⟩
  have := j.low _ w
  rw [j.size]
  omega

end Signed
