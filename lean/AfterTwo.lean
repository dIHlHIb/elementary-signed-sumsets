import IterateGrowth

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem after_two (hp : Prime p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (a : c*p^t < card A) (hh : 2 ≤ h)
    (v : (2*c+1)*p^t ≤ card (twice A)) :
    min (p*p^t) ((h*c+1)*p^t) ≤ card (sums A h) := by
  rw [Nat.succ_mul (h*c)]
  apply iterate_growth hp o hc a (k := 2) _ h hh
  rw [two_sum]
  rw [Nat.succ_mul] at v
  omega

end Signed
