import PlaneArithmetic

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- A small difference set would force all lines to have at most c + 1 points. Count
incidences with full lines by point and by direction. -/
theorem plane_bound (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p) :
    (2*c+1)*p ≤ card (delta A) := by
  apply Nat.le_of_not_gt; intro bad
  let P := pencil p K (sing (0 : G))
  have cnt : card P = p+1 :=
    pencil_plane hp el group_zero k (by rintro _ rfl; exact k.zero) (by simpa)
  have low : weight A (fun _ => p+1-c) ≤
      weight A (fun x => card (fun Y => P Y ∧ c < card (slice A Y x))) :=
    weight_le fun _ hx => rich_at_point hp el o k size s a hc cp bad hx
  have high : weight P (fun Y => card (fun x => A x ∧ c < card (slice A Y x))*2) ≤
      weight P (fun _ => (p-1)*(c+1)) :=
    weight_le fun _ j => rich_in_direction hp el o k size s a hc cp bad j
  rw [weight_const,double_count A P (fun x Y => c < card (slice A Y x))] at low
  rw [weight_mul,weight_const,cnt] at high
  have low' := Nat.mul_le_mul_right 2 (Nat.le_trans (Nat.mul_le_mul_right (p+1-c) a) low)
  exact Nat.not_le_of_gt (plane_arith hc cp) (Nat.le_trans low' high)

end Signed
