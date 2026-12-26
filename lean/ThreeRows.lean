import Diagonals

namespace Signed
variable {a b : Nat → Nat} {p m : Nat}

/-- At most the first row can be clipped. Charge its loss explicitly. -/
theorem three_rows (h : Rows p (m+1) a b)
    (hm : 1 ≤ m) (hl : 2*(m+1) ≤ tot a (m+1))
    (hs : a 0 + a 1 ≤ p+1) :
    3 * tot a (m+1) ≤ tot b (2*m+1) + 3 + (2*a 0 - (b 0+1)) := by
  have free : ∀ i j, i ≤ m → j ≤ m → 0 < i+j → a i + a j ≤ b (i+j)+1 := by
    intro i j hi hj hij
    rcases h.pair i j (by omega) (by omega) with hu | hu
    · by_cases hn : i = 0
      · subst i
        have := h.mono 1 j (by omega) (by omega)
        omega
      · have := h.mono 1 i (by omega) (by omega)
        have := h.mono 0 j (by omega) (by omega)
        omega
    · exact hu
  obtain ⟨d,e⟩ := diagonals h free m (Nat.le_refl _)
  have split := tot_add b (m+1) m
  rw [show m+1+m = 2*m+1 by omega] at split
  by_cases hsmall : a 0 + a m + 2*m ≤ tot a (m+1) + 2
  · omega
  · let s := a 0 + a m
    have hs4 : 4 ≤ s := by unfold s; omega
    have prod := Nat.mul_le_mul_left (m-1) hs4
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at prod
    have : s ≤ m*s := Nat.le_mul_of_pos_left _ hm
    unfold s at *
    omega

end Signed
