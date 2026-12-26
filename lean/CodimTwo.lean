import PlaneBound

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem codim_two (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (b : B ⊑ K) (z : B 0) (big : p < card K) (lt : card B ≤ p*p*d) :
    ∃ H, GroupSet H ∧ H ⊑ K ∧ card K = p*p*card H ∧ card (both B H) ≤ d := by
  have dv := group_order k
  rw [o] at dv
  obtain ⟨n,hn⟩ := prime_power hp dv
  have pp := hp.1
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    cases n with
    | zero => simp at hn; omega
    | succ n =>
      rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc,Nat.mul_comm] at hn
      have hpp : 0 < p*p := Nat.mul_pos (by omega) (by omega)
      obtain ⟨H,g,s,e,bd⟩ := thin_subgroup hp el k b z n
        (by rw [hn]; exact Nat.le_mul_of_pos_left _ hpp)
      have size : card K = p*p*card H := by rw [e,hn]
      refine ⟨H,g,s,size,?_⟩
      rw [size,← Nat.mul_assoc] at bd
      have ph : 0 < card H := card_pos.mpr ⟨0,g.zero⟩
      have bp : 0 < card B := card_pos.mpr ⟨0,z⟩
      have le := Nat.le_of_mul_le_mul_right bd ph
      rw [Nat.mul_comm] at le
      exact Nat.le_of_not_gt fun gt => by
        have := Nat.mul_le_mul_left (p*p) (show d ≤ card (both B H)-1 by omega)
        omega

end Signed
