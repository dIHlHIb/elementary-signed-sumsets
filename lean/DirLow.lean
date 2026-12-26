import LargeSlice

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem dir_low (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (cp : 2*c+1 ≤ p) (j : pencil p K (sing 0) Y) :
    2*c+1 ≤ card (both (delta A) Y) := by
  have y := j.1
  have ny : card Y = p := by simpa using j.2.2.2
  obtain ⟨X,g,n,i,e⟩ := complement_line hp el k y j.2.2.1 (by rw [ny,size])
  obtain ⟨x,_,hx⟩ := large_slice g y i (A := A) (c := c) (by rw [e]; exact s)
    (by rw [n,Nat.mul_comm]; exact a)
  have := Nat.le_trans (cauchy hp o hx hx) (card_mono (slice_self A y x))
  omega

end Signed
