import SymWitness

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem first_order [NeZero p] (hp : Prime p) (le : m ≤ p^r) : Witness (V p r) m 1 m := by
  have o := vector_card p r
  by_cases eq : p = 2
  · obtain ⟨A,_,n⟩ := trim (A := allOf (V p r)) (n := m) (by omega)
    apply sym_witness A n
    intro x hx
    have e : x+x = 0 := by
      have h := vector_exp x
      rw [show times x p = times x 2 by exact congrArg (times x) eq] at h
      simpa [times] using h
    rwa [show -x = x from cancel_left ((Abel.inv _).trans e.symm)]
  · obtain ⟨A,_,s,n⟩ := many_pairs hp o (by have := hp.1; omega) (allOf (V p r))
    obtain ⟨B,u,b⟩ := trim (A := A) (n := m/2) (by omega)
    have sb := s.subset u
    have sz := sym_card sb
    by_cases even : m%2 = 0
    · exact sym_witness (sym B) (by omega) (fun _ => sym_neg.mpr)
    · apply sym_witness (join (sym B) (sing 0))
      · rw [card_join,card_sing]
        · omega
        · rintro _ h rfl; exact sym_not_fixed sb h neg_zero.symm
      · rintro x (h|rfl)
        · exact .inl (sym_neg.mpr h)
        · exact .inr neg_zero

end Signed
