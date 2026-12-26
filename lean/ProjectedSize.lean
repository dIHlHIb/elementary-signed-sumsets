import ComplementPlane

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem projected_size (g : GroupSet X) (h : GroupSet Y) (i : independent X Y)
    (s : A ⊑ plus X Y) (bound : card (both (delta A) Y) ≤ 1) :
    card A = widths A X Y 0 := by
  have eq : widths A X Y 0 = tot (widths A X Y) 1 := by simp [tot]
  rw [eq,layer_sum, ← mass g h i s]
  apply weight_eq; intro x _
  symm; apply Nat.min_eq_right
  by_cases u : 0 < card (slice A Y x)
  · obtain ⟨y,hy⟩ := card_pos.mp u
    have le := plus_le (B := rev (slice A Y x)) hy
    rw [rev_card] at le
    exact Nat.le_trans le (Nat.le_trans (card_mono (slice_self A h x)) bound)
  · omega

end Signed
