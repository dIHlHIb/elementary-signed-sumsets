import ThinSubgroup

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem pencil_plane (hp : Prime p) (el : Elementary G p) (g : GroupSet A)
    (k : GroupSet K) (s : A ⊑ K) (size : card K = p*p*card A) :
    card (pencil p K A) = p+1 := by
  have h := pencil_size hp el g k s
  rw [size,← Nat.succ_mul] at h
  have ha : 0 < card A := card_pos.mpr ⟨0,g.zero⟩
  have h' := Nat.mul_right_cancel ha h
  have hpp := hp.1
  apply Nat.mul_right_cancel (show 0 < p-1 by omega)
  rw [Nat.succ_mul p, Nat.mul_sub p,Nat.mul_one]
  have := Nat.le_mul_of_pos_left p (by omega : 0 < p)
  omega

end Signed
