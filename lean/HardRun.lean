import HardNext

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem Hard.run (q : Hard A p r t c) (u : ready A l) (n : Nat) (sz : l.length+2*n < p) :
    signed (l.length+2*n) A (val l) := by
  induction n generalizing l with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact skew_legal u.1 u.2.1 _ (word_sums (fun _ h => h))
  | succ n ih =>
    obtain ⟨w,le,e,r⟩ := q.next u (by omega)
    have v := ih r (by omega)
    rwa [e,show w.length+2*n = l.length+2*(n+1) by omega] at v

end Signed
