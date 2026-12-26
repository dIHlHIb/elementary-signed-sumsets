import Witness

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- The c-fold sums of an opposite pair in a complementary line index a symmetric union of c
+ 1 cosets. Trim this union to m points. -/
theorem band_witness (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (nk : card K = p*p^t) (p3 : 3 ≤ p)
    (cp : c < p) (mle : m ≤ (c+1)*p^t) (h : Nat) :
    Witness G m h ((h*c+1)*p^t) := by
  obtain ⟨H,g,s,n⟩ := flag hp el k (t := t)
    (by rw [nk]; exact Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨X,j,nx,i,e⟩ := complement_line hp el k g s (by rw [nk,n])
  obtain ⟨x,hx,nz⟩ := outside (A := sing 0) (K := X) (by rw [card_sing,nx]; omega)
  let D := plus (sums (pair x) c) H
  have cnt : card D = (c+1)*p^t := by
    unfold D
    rw [band_count j g i hx, segment_card hp o p3 nz cp,n]
  obtain ⟨A,u,z⟩ := trim (A := D) (n := m) (by omega)
  have sub : sym A ⊑ D := by
    intro y hy
    rcases mem_sym.mp hy with a|a
    · exact u a
    · simpa using band_sym g x c _ (u a)
  refine ⟨A,z,?_⟩
  have v : signed h A ⊑ plus (sums (pair x) (h*c)) H :=
    fun _ a => band_sums g (pair x) h c (sums_mono h sub (signed_cap A h a))
  apply Nat.le_trans (card_mono v)
  rw [band_count j g i hx,n]
  exact Nat.mul_le_mul_right _ (segment_cap x _)

end Signed
