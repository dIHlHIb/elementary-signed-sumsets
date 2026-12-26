import SubMod

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Two minimum fragments that meet coincide. The half-size bound makes the union eligible
for the same minimum. -/
theorem Atom.overlap (h : Atom K A X d) (j : Atom K A Y d)
    (g : GroupSet K) (s : A ⊑ K) (hx : X x) (hy : Y x) : X = Y := by
  have ⟨sx,px,cx⟩ := h.ok
  have ⟨sy,py,cy⟩ := j.ok
  have bx : both X Y ⊑ X := fun _ m => m.1
  have byy : both X Y ⊑ Y := fun _ m => m.2
  have bi : 0 < card (both X Y) := card_pos.mpr ⟨x,hx,hy⟩
  have ok : properSum K A (both X Y) :=
    ⟨fun _ m => sx (bx m), bi, Nat.lt_of_le_of_lt
      (card_mono (plus_mono (fun _ a => a) bx)) cx⟩
  have low := h.low _ ok
  have hx' := h.half g s
  have hy' := j.half g s
  have sub := submod A X Y
  have val := card_val X Y
  have ex := h.size
  have ey := j.size
  have sj : join X Y ⊑ K := fun _ m => m.elim (fun a => sx a) (fun a => sy a)
  have lo := h.low (join X Y) ⟨sj,card_pos.mpr ⟨x,.inl hx⟩,by omega⟩
  exact (eq_of_card bx (h.least _ ok (by omega))).symm.trans
    (eq_of_card byy (j.least _ ok (by omega)))

end Signed
