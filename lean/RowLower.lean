import TotLe

namespace Signed
theorem row_lower {p m : Nat} {a b : Nat → Nat} (h : Rows p m a b)
    (i j : Nat) (hi : i < m) (hj : j < m) : a i ≤ b (j+i) := by
  have := h.cap i hi
  have := h.pos j hj
  rcases h.pair j i hj hi with h'|h' <;> omega

end Signed
