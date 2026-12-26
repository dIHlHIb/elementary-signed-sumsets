import ExceptionWitness

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem main_upper (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (lt : t < r) (hc : 1 ≤ c) (cp : c < p)
    (le : m ≤ (c+1)*p^t) (hh : 2 ≤ h) :
    Witness G m h (target p (p^t) c m h) := by
  obtain ⟨K,k,_,nk⟩ := flag hp el (group_all (G := G)) (t := t+1)
    (by rw [o]; exact Nat.pow_le_pow_right (by have := hp.1; omega) lt)
  rw [Nat.pow_succ,Nat.mul_comm] at nk
  unfold target
  split
  · rename_i v
    obtain ⟨rfl,e,n⟩ := v
    rw [e,Nat.min_self,← nk]
    exact exception_witness hp o (by omega) k (by omega)
  · rw [Nat.sub_zero]
    by_cases e : p ≤ h*c+1
    · rw [Nat.min_eq_left (Nat.mul_le_mul_right _ e),← nk]
      exact group_witness k (by rw [nk]; exact Nat.le_trans le (Nat.mul_le_mul_right _ cp)) _
    · rw [Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega : h*c+1 ≤ p))]
      have := Nat.le_mul_of_pos_right h hc
      exact band_witness hp el o k nk (by omega) cp le _

end Signed
