import GrowthZero

namespace Signed
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Growth by a multiple of a p-power, up to the next p-power. -/
theorem growth (hp : Prime p) (order : card (allOf G) = p^r) (hc : 0 < c)
    (ha : c*p^t < card A) (hb : 0 < card B) :
    min (p*p^t) (card B + c*p^t) ≤ card (plus B A) := by
  obtain ⟨a,ua⟩ := (card_pos (A := A)).mp (by omega)
  obtain ⟨b,ub⟩ := card_pos.mp hb
  have h := growth_zero (A := move A (-a)) (B := move B (-b)) hp order hc
    (t := t) (by simpa using ha) ⟨a,ua,Abel.inv _⟩ ⟨b,ub,Abel.inv _⟩
  rw [move_card,plus_move,move_card,plus_comm,plus_move,move_card] at h
  exact h

end Signed
