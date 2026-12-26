import Maximize

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem short_lines (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p) (j : pencil p K (sing 0) Y)
    (bad : card (delta A) < (2*c+1)*p) :
    ∀ x, K x → card (slice A Y x) ≤ c+1 := by
  have y := j.1
  have ny : card Y = p := by simpa using j.2.2.2
  obtain ⟨X,g,n,i,e⟩ := complement_line hp el k y j.2.2.1 (by rw [ny,size])
  obtain ⟨x,hx,m⟩ := maximize X (fun v => card (slice A Y v)) ⟨0,g.zero⟩
    (d := p) (fun v _ => by rw [← ny]; exact card_mono fun _ u => u.1)
  have le : card (slice A Y x) ≤ c+1 := by
    apply Nat.le_of_not_gt; intro lt
    generalize en : card (slice A Y x) = M at *
    cases M with
    | zero => omega
    | succ m' =>
      have u : m' < card (slice A Y x) := by omega
      have := Nat.le_trans (cauchy hp o u u) (card_mono (slice_self A y x))
      have := dir_upper hp el o k size s a cp j bad
      exact Nat.not_le_of_gt bad (plane_middle hp o g y i n (by rw [e]; exact s) hc a
        (by omega) (by omega) hx en m)
  intro u hu
  rw [← e] at hu
  obtain ⟨v,w,hv,hw,rfl⟩ := hu
  apply Nat.le_trans _ (Nat.le_trans (m v hv) le)
  apply card_inj (fun z => w+z) _ (fun _ _ _ _ he => cancel_left he)
  intro z hz
  exact ⟨y.add hw hz.1,by rw [← Abel.assoc]; exact hz.2⟩

end Signed
