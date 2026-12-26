import SumPositive

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem iterate_growth (hp : Prime p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (a : c*p^t < card A) {k e : Nat}
    (base : min (p*p^t) (k*c*p^t+e) ≤ card (sums A k)) (n : Nat) (le : k ≤ n) :
    min (p*p^t) (n*c*p^t+e) ≤ card (sums A n) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    rwa [this] at base
  | succ n ih =>
    by_cases l : k ≤ n
    · have prev := ih l
      have step := growth hp o hc a (sum_positive (A := A) (by omega) n)
      rw [sums,Nat.succ_mul n,Nat.add_mul]
      omega
    · rwa [show n+1 = k by omega]

end Signed
