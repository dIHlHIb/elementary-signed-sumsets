import FillFlip

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem Hard.fill (h : Hard A p r t c) (i : X ⊑ sym A) (s : skew X)
    (lo : 2 ≤ card X) (hi : card X+3 ≤ p) :
    ∃ U, Filling A X U ∧ (2*c+1)*p^t ≤ card X*card U + card (twice U) := by
  obtain ⟨U,f⟩ := fill_start h.askew i s
  have pa := h.five
  have pp := h.big
  have pc := Nat.le_mul_of_pos_left (p^t) h.pos
  have ma := h.many
  have aux : ∀ Y, Filling A X Y →
      (card Y+1 = p^t → p^t+2 ≤ card (twice Y)) →
      (2*c+1)*p^t ≤ card X*card Y + card (twice Y) := by
    intro Y y e
    have sy := y.size
    have q : 4 ≤ card Y := by omega
    obtain ⟨v,hv⟩ := (card_pos (A := Y)).mp (by omega)
    apply unused_arith sy q lo (by omega : 5 ≤ p^t) ma h.pos (plus_le hv) _ (fun _ => e)
    intro hx
    have k := double_basic h.prime h.order (A := Y) (by omega)
    unfold twice at k
    have : p ≠ 6 := by
      intro z; rcases h.prime.2 2 ⟨3,z⟩ with w|w <;> omega
    omega
  by_cases z : card U+1 = p^t ∧ card (twice U) ≤ p^t+1
  · obtain ⟨x,hx⟩ := (card_pos (A := U)).mp (by omega)
    have sk : skew U := f.sk.subset (fun _ a => .inr a)
    exact ⟨_,f.flipped hx,aux _ (f.flipped hx) (fun _ =>
      flip_gain h.prime h.order pa (by omega) sk z.1 z.2 hx)⟩
  · exact ⟨U,f,aux _ f (by intro; omega)⟩

end Signed
