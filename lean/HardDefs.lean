import UnusedArithmetic

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

structure Hard (A : Sub G) (p r t c : Nat) : Prop where
  prime : Prime p
  order : card (allOf G) = p^r
  five : 5 ≤ p
  big : p ≤ p^t
  pos : 1 ≤ c
  many : c*p^t < card A
  askew : skew A
  few : ∀ B, B ⊑ sym A → skew B → card B = card A → card (twice B) < (2*c+1)*p^t

structure Filling (A X U : Sub G) : Prop where
  sep : ∀ x, X x → U x → False
  sk : skew (join X U)
  sub : join X U ⊑ sym A
  size : card X + card U = card A

end Signed
