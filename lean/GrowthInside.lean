import GeneratedGroup

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem growth_inside (hp : Prime p) (order : card (allOf G) = p^r) (hc : 0 < c)
    (ha : c*p^t < card A) (a : A 0) (s : B ⊑ generated A) (b : B 0)
    (small : card (plus A B) < p*p^t) :
    card B + c*p^t ≤ card (plus A B) := by
  let K := generated A
  have g : GroupSet K := generated_group A
  have ak : A ⊑ K := fun _ u _ _ j => j u
  have ord : ∀ H : Sub G, GroupSet H → card H ∣ p^t ∨ p*p^t ≤ card H := by
    intro H gh
    exact power_split hp (order ▸ group_order gh : card H ∣ p^r) t
  have pk : p*p^t ≤ card K := by
    rcases ord K g with e|e
    · have := Nat.le_of_dvd (Nat.pow_pos (show 0 < p by have := hp.1; omega)) e
      have := Nat.le_mul_of_pos_left (p^t) hc
      have := card_mono ak
      omega
    · exact e
  obtain ⟨H,gh,w,le⟩ := min_subgroup g ak a
    (Y := B) ⟨s,card_pos.mpr ⟨0,b⟩,by omega⟩
  have dv : card H ∣ card (plus A H) := by
    apply periodic_dvd gh
    rintro _ v ⟨x,y,hx,hy,rfl⟩ hv
    exact ⟨x,y+v,hx,gh.add hy hv,(Abel.assoc ..).symm⟩
  have u : A ⊑ plus A H := fun x hx => ⟨x,0,hx,gh.zero,Abel.zero _⟩
  rcases ord H gh with e|e
  · have := round_multiple (Nat.dvd_mul_left_of_dvd e c) dv
      (Nat.lt_of_lt_of_le ha (card_mono u))
    omega
  · have v : H ⊑ plus A H := fun x hx => ⟨0,x,a,hx,zero_add _⟩
    have lt : card H < card (plus A H) := by
      apply Nat.lt_of_not_ge
      intro l
      have ah : A ⊑ H := by rw [eq_of_card v l]; exact u
      have kh : K ⊑ H := fun _ hx => hx H gh ah
      exact Nat.not_le_of_gt w.2.2 (Nat.le_trans (card_mono kh) (card_mono v))
    have := round_multiple (Nat.dvd_refl _) dv lt
    have cap : c*p^t < p*p^t := by
      have : card A ≤ card (plus A B) := by rw [plus_comm]; exact plus_le b
      omega
    omega

end Signed
