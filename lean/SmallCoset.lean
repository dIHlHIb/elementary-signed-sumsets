import Flip

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- A set of size P − 1 containing zero with at most P + 1 double sums generates a subgroup
of size at most P. -/
theorem small_coset (hp : Prime p) (o : card (allOf G) = p^r)
    (p5 : 5 ≤ p) {P : Nat} (pow : P = p^t) (large : 5 ≤ P) (z : A 0) (a : card A + 1 = P)
    (sm : card (twice A) ≤ P+1) : card (generated A) ≤ P := by
  let K := generated A
  change card K ≤ P
  have g : GroupSet K := generated_group A
  have ak : A ⊑ K := fun _ u _ _ j => j u
  by_cases hi : P+1 < card K
  · obtain ⟨H,gh,w,le⟩ := min_subgroup g ak z (Y := A)
      ⟨ak,card_pos.mpr ⟨0,z⟩,Nat.lt_of_le_of_lt sm hi⟩
    have dv : card H ∣ card (plus A H) := by
      apply periodic_dvd gh
      rintro _ v ⟨x,y,hx,hy,rfl⟩ hv
      exact ⟨x,y+v,hx,gh.add hy hv,(Abel.assoc ..).symm⟩
    have v : H ⊑ plus A H := fun x hx => ⟨0,x,z,hx,zero_add _⟩
    have u : A ⊑ plus A H := fun x hx => ⟨x,0,hx,gh.zero,Abel.zero _⟩
    have lt : card H < card (plus A H) := by
      apply Nat.lt_of_not_ge; intro l
      have ah : A ⊑ H := by rw [eq_of_card v l]; exact u
      have kh : K ⊑ H := fun _ hx => hx H gh ah
      exact Nat.not_le_of_gt w.2.2 (Nat.le_trans (card_mono kh) (card_mono v))
    have := round_multiple (Nat.dvd_refl _) dv lt
    have := card_mono u
    have hd := group_order gh
    rw [o] at hd
    unfold twice at sm
    rcases power_split hp hd 0 with e|e
    · have := Nat.eq_one_of_dvd_one e; omega
    · simp at e; omega
  · have hg := group_order g
    rw [o] at hg
    rcases power_split hp hg t with e|e
    · have := Nat.le_of_dvd (Nat.pow_pos (show 0 < p by omega)) e
      omega
    · have := Nat.mul_le_mul_right (p^t) p5
      omega

end Signed
