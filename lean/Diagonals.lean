import TotAdd

namespace Signed
variable {a b : Nat → Nat} {p m : Nat}

theorem diagonals (_h : Rows p (m+1) a b)
    (free : ∀ i j, i ≤ m → j ≤ m → 0 < i+j → a i + a j ≤ b (i+j)+1)
    (n : Nat) (hn : n ≤ m) :
    4 * tot a (n+1) + b 0 ≤ tot b (2*n+1) + 3*a 0 + a n + 2*n ∧
    2 * tot a (n+1) + n*(a 0 + a m) + b 0 ≤
      tot b (n+1) + tot (tail b (m+1)) n + 2*a 0 + 2*n := by
  induction n with
  | zero => simp [tot]; omega
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have d := free n (n+1) (by omega) hn (by omega)
    have e := free (n+1) (n+1) hn hn (by omega)
    have f := free 0 (n+1) (by omega) hn (by omega)
    have g := free (n+1) m hn (by omega) (by omega)
    rw [show n+(n+1) = 2*n+1 by omega] at d
    rw [show n+1+(n+1) = 2*n+1+1 by omega] at e
    rw [Nat.zero_add] at f
    rw [show n+1+m = m+1+n by omega] at g
    rw [tot.eq_2 a (n+1), show 2*(n+1)+1 = 2*n+1+1+1 by omega,
        tot.eq_2 b (2*n+1+1), tot.eq_2 b (2*n+1), Nat.succ_mul n (a 0 + a m),
        tot.eq_2 b (n+1), tot.eq_2 (tail b (m+1)) n]
    simp only [tail] at *
    omega

end Signed
