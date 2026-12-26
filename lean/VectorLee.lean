import VectorElementary

namespace Signed
open Classical
variable {p r m n h t c d : Nat}

theorem vector_lee [NeZero p] (hp : Prime p) (S : Sub (V p r)) (hc : 1 ≤ c)
    (cp : 2*c+1 ≤ p) (a : c*p^t < card S) :
    (2*c+1)*p^t ≤ card (delta S) :=
  lee hp (vector_elementary hp r) (vector_card p r) hc cp a

end Signed
