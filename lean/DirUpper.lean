import DirLow

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem dir_upper (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (cp : 2*c+1 ≤ p) (j : pencil p K (sing 0) Y)
    (bad : card (delta A) < (2*c+1)*p) : card (both (delta A) Y) < p := by
  apply Nat.lt_of_not_ge; intro big
  let P := pencil p K (sing (0 : G))
  have z : sing 0 ⊑ K := by rintro _ rfl; exact k.zero
  have n : card P = p+1 := pencil_plane hp el group_zero k z (by simpa)
  have w : weight P (fun L => 2*c+1 + bit (sing Y L)*(p-(2*c+1))) ≤
      weight P (fun L => card (both (delta A) L)) := by
    apply weight_le; intro L h
    have := dir_low hp el o k size s a cp h
    by_cases e : L = Y
    · subst L; simp [bit,sing]; omega
    · simp [bit,sing,e]; omega
  have v : (fun L => P L ∧ sing Y L) = sing Y :=
    funext fun L => propext ⟨And.right, by rintro rfl; exact ⟨j,rfl⟩⟩
  rw [weight_add,weight_const,weight_mul,weight_bit,v,card_sing,Nat.one_mul,n] at w
  have eq := pencil_sum hp el k size (delta_in k s) (delta_zero (by omega))
  change weight P _ = _ at eq
  rw [eq,Nat.succ_mul,Nat.mul_comm p] at w
  omega

end Signed
