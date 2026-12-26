import PlusIn

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

theorem Atom.shift (h : Atom K A X d) (g : GroupSet K) (k : K x) :
    Atom K A (move X x) d := by
  have ⟨hs,hp,hc⟩ := h.ok
  constructor
  · refine ⟨?_,by simpa using hp,by rw [plus_move,move_card]; assumption⟩
    rintro _ ⟨u,hu,rfl⟩
    exact g.add (hs hu) k
  · rw [plus_move,move_card,move_card,h.size]
  · exact h.low
  · rw [move_card]; exact h.least

end Signed
