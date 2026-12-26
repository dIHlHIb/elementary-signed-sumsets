import RichAtPoint

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem rich_few (hp : Prime p) (o : card (allOf G) = p^r)
    (g : GroupSet X) (h : GroupSet Y) (i : independent X Y)
    (n : card X = p) (s : A ⊑ plus X Y) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p)
    (bad : card (delta A) < (2*c+1)*p) :
    2*widths A X Y c ≤ p-1 := by
  apply Nat.le_of_not_gt; intro gt
  have pos : 0 < widths A X Y c := by omega
  have pair := widths_pair hp o g h A (i := c) (j := c) (by omega) pos pos
  have odd : 2*widths A X Y c ≠ p := by
    intro he
    rcases hp.2 2 ⟨_,he.symm⟩ with f|f <;> omega
  have le : p ≤ widths (delta A) X Y (c+c) := by omega
  have eq : layer (delta A) X Y (c+c) = X :=
    eq_of_card (fun _ u => u.1) (by rw [n]; exact le)
  have w : weight X (fun _ => 2*c+1) ≤ weight X (fun x => card (slice (delta A) Y x)) := by
    apply weight_le; intro x hx
    have u : layer (delta A) X Y (c+c) x := by rw [eq]; exact hx
    have := u.2; omega
  rw [weight_const,n,Nat.mul_comm,mass g h i (delta_in (group_plus g h) s)] at w
  omega

end Signed
