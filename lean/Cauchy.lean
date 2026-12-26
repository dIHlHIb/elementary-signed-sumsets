import SliceSelf

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem cauchy (hp : Prime p) (o : card (allOf G) = p^r)
    {i j : Nat} (ha : i < card A) (hb : j < card B) :
    min p (i+j+1) ≤ card (plus A (rev B)) := by
  have rb := rev_card B
  by_cases z : i = 0
  · obtain ⟨x,hx⟩ := (card_pos (A := A)).mp (by omega)
    have := plus_le (B := rev B) hx
    omega
  have h := growth hp o (t := 0) (c := i) (A := A) (B := rev B)
    (by omega) (by simpa) (by omega)
  rw [plus_comm] at h
  simp only [Nat.pow_zero,Nat.mul_one] at h
  omega

end Signed
