import Projection

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Use the largest parallel slice in each of the p + 1 hyperplanes through a thin subspace
of codimension two. -/
theorem lee_step (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (s : A ⊑ K) (hc : 1 ≤ c)
    (a : c*p^(t+2) < card A)
    (ih : ∀ {H B : Sub G}, GroupSet H → B ⊑ H → c*p^(t+1) < card B →
      (2*c+1)*p^(t+1) ≤ card (delta B)) :
    (2*c+1)*p^(t+2) ≤ card (delta A) := by
  apply Nat.le_of_not_gt; intro bad
  have big : p < card K := by
    have pp := hp.1
    have := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ t+2 by omega)
    rw [Nat.pow_one] at this
    have := Nat.le_mul_of_pos_left (p^(t+2)) hc
    have := card_mono s
    omega
  let d := (2*c+1)*p^t
  have e : (2*c+1)*p^(t+2) = p*p*d := by
    unfold d
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    have f := Nat.mul_comm (p*p) ((2*c+1)*p^t)
    rw [f,← Nat.mul_assoc]
  have sd := delta_in k s
  obtain ⟨H,g,u,size,b⟩ := codim_two hp el o k sd (delta_zero (by omega)) big
    (d := d) (by omega)
  let P := pencil p K H
  have n : card P = p+1 := pencil_plane hp el g k u size
  have le : weight P (fun _ => p*d) ≤ weight P (fun L => card (both (delta A) L)) := by
    apply weight_le
    intro L j
    obtain ⟨X,h,m,i,rfl⟩ := complement_line hp el k j.1 j.2.2.1
      (by rw [j.2.2.2,size,Nat.mul_assoc])
    obtain ⟨x,_,hx⟩ := large_slice h j.1 i s (c := c*p^(t+1))
      (by rw [m,Nat.mul_comm,Nat.mul_assoc,← Nat.pow_succ]; exact a)
    have est := ih j.1 (B := slice A L x) (fun _ v => v.1) hx
    unfold d
    rw [Nat.mul_comm p,Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.le_trans est (card_mono (slice_self A j.1 x))
  have eq := pencil_mass hp el g k u sd
  change weight P _ + _ = _ + card P * _ at eq
  rw [weight_const,n,Nat.succ_mul,← Nat.mul_assoc] at le
  rw [n,Nat.succ_mul] at eq
  have := Nat.mul_le_mul_left p b
  omega

end Signed
