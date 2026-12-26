import RichFew

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem rich_in_direction (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p)
    (bad : card (delta A) < (2*c+1)*p) (j : pencil p K (sing 0) Y) :
    card (fun x => A x ∧ c < card (slice A Y x)) * 2 ≤ (p-1)*(c+1) := by
  let B : Sub G := fun x => A x ∧ c < card (slice A Y x)
  have y := j.1
  have ny : card Y = p := by simpa using j.2.2.2
  obtain ⟨X,g,n,i,e⟩ := complement_line hp el k y j.2.2.1 (by rw [ny,size])
  have few := rich_few hp o g y i n (by rw [e]; exact s) hc cp bad
  have sb : B ⊑ plus X Y := by rw [e]; exact fun _ u => s u.1
  have w : weight X (fun x => card (slice B Y x)) ≤
      weight X (fun x => bit (c < card (slice A Y x)) * (c+1)) := by
    apply weight_le; intro x hx
    have hk : K x := by rw [← e]; exact ⟨x,0,hx,y.zero,Abel.zero x⟩
    unfold bit
    split
    · rw [Nat.one_mul]
      exact Nat.le_trans (card_mono (show slice B Y x ⊑ slice A Y x from
        fun _ u => ⟨u.1,u.2.1⟩)) (short_lines hp el o k size s a hc cp j bad x hk)
    · rename_i hh
      apply Nat.le_of_not_gt; intro gt
      obtain ⟨v,hv,u⟩ := (card_pos (A := slice B Y x)).mp (by omega)
      exact hh (by rw [← slice_move y hv]; exact u.2)
  rw [mass g y i sb,weight_mul,weight_bit] at w
  change card B ≤ widths A X Y c * (c+1) at w
  refine Nat.le_trans (Nat.mul_le_mul_right 2 w) ?_
  rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ few

end Signed
