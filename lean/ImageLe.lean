import TimesMod

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem image_le {H : Type} [Small H] (f : G → H) (A : Sub G) : card (img f A) ≤ card A := by
  let u : H → G := fun y => if h : img f A y then h.choose else 0
  have aux : ∀ y, img f A y → A (u y) ∧ f (u y) = y := by
    intro y h; unfold u; rw [dif_pos h]; exact h.choose_spec
  refine card_inj u (fun y h => (aux y h).1) ?_
  intro y z hy hz eq
  exact (aux y hy).2.symm.trans ((congrArg f eq).trans (aux z hz).2)

end Signed
