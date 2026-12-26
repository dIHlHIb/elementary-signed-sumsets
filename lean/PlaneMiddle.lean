import WidthsPair

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Use the cardinalities of the level sets of the fibres as row lengths. The two
applications of Cauchy–Davenport are in layer_plus and widths_pair. -/
theorem plane_middle (hp : Prime p) (o : card (allOf G) = p^r)
    (g : GroupSet X) (h : GroupSet Y) (i : independent X Y) (nx : card X = p)
    (s : A ⊑ plus X Y) (hc : 1 ≤ c) (a : c*p < card A)
    {m : Nat} (mc : c+1 ≤ m) (mp : 2*(m+1) ≤ p)
    (hx : X x) (mx : card (slice A Y x) = m+1)
    (maxi : ∀ y, X y → card (slice A Y y) ≤ m+1) :
    (2*c+1)*p ≤ card (delta A) := by
  have pos : ∀ j, j < m+1 → 0 < widths A X Y j :=
    fun j hj => card_pos.mpr ⟨x,hx,by omega⟩
  have rows : Rows p (m+1) (widths A X Y) (widths (delta A) X Y) := by
    refine ⟨pos,fun j _ => ?_,?_,fun j k hj hk => widths_pair hp o g h A (by omega)
      (pos j hj) (pos k hk)⟩
    · rw [← nx]; exact card_mono (fun _ u => u.1)
    · intro j k hj _
      exact card_mono (fun _ u => ⟨u.1,Nat.lt_of_le_of_lt hj u.2⟩)
  have eq : tot (widths A X Y) (m+1) = card A := by
    rw [layer_sum,← mass g h i s]
    exact weight_eq fun y hy => Nat.min_eq_right (maxi y hy)
  have le := plane_sequence rows hc mc mp (by omega)
  rw [layer_sum] at le
  rw [← mass g h i (delta_in (group_plus g h) s)]
  exact Nat.le_trans le (weight_le fun _ _ => Nat.min_le_right ..)

end Signed
