import FirstClipped

namespace Signed
theorem rows_tail {p m : Nat} {a b : Nat → Nat} (h : Rows p (m+1) a b) :
    Rows p m (tail a 1) (tail b 2) := by
  constructor
  · exact fun i hi => h.pos (1+i) (by omega)
  · exact fun i hi => h.cap (1+i) (by omega)
  · exact fun i j hij hj => h.mono (1+i) (1+j) (by omega) (by omega)
  · intro i j hi hj
    unfold tail
    rw [show 2+(i+j) = (1+i)+(1+j) by omega]
    exact h.pair _ _ (by omega) (by omega)

end Signed
