import ShortLines

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem slice_move (g : GroupSet Y) (hy : Y y) (A : Sub G) (x : G) :
    card (slice A Y (x+y)) = card (slice A Y x) := by
  have e : move (slice A Y (x+y)) y = slice A Y x := by
    funext z; apply propext
    rw [mem_move]
    constructor
    · rintro ⟨hz,ha⟩
      have ht := g.add hz hy
      rw [redo] at ht
      have u : x+y+(z+ -y) = x+z := by
        rw [Abel.assoc, Abel.comm y,redo]
      exact ⟨ht, u ▸ ha⟩
    · rintro ⟨hz,ha⟩
      exact ⟨g.add hz (g.neg hy),by rw [Abel.assoc, Abel.comm y,redo]; exact ha⟩
  rw [← e,move_card]

end Signed
