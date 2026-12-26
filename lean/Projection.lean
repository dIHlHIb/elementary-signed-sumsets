import ProjectedSize

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- For t = 1 a small difference set admits a codimension-two kernel meeting it only at
zero. Project onto a complementary plane. -/
theorem projection (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (s : A ⊑ K) (a : c*p < card A) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p) :
    (2*c+1)*p ≤ card (delta A) := by
  apply Nat.le_of_not_gt; intro bad
  have big := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left p hc) (Nat.lt_of_lt_of_le a (card_mono s))
  have sd := delta_in k s
  have lt : card (delta A) ≤ p*p*1 := by
    rw [Nat.mul_one]; exact Nat.le_trans (Nat.le_of_lt bad) (Nat.mul_le_mul_right _ cp)
  obtain ⟨Y,h,sy,size,b⟩ := codim_two hp el o k sd (delta_zero (by omega)) big lt
  obtain ⟨X,g,n,i,e⟩ := complement_plane hp el k h sy size
  rw [← e] at s sd
  have ca := projected_size g h i s b
  have pl := plane_bound hp el o g n (A := layer A X Y 0) (fun _ u => u.1)
    (c := c) (by rw [ca] at a; exact a) hc cp
  have pos : 0+0 < p := by have := hp.1; omega
  have le : card (delta (layer A X Y 0)) ≤ widths (delta A) X Y 0 :=
    card_mono (layer_plus hp o g h A pos)
  have eq : widths (delta A) X Y 0 = tot (widths (delta A) X Y) 1 := by simp [tot]
  rw [eq,layer_sum] at le
  have u := Nat.le_trans (Nat.le_trans pl le)
    (weight_le (g := fun x => card (slice (delta A) Y x)) (fun _ _ => Nat.min_le_right ..))
  rw [mass g h i sd] at u
  omega

end Signed
