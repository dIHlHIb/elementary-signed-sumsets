import Rows

namespace Signed
theorem tot_add (a : Nat → Nat) (d n : Nat) :
    tot a (d+n) = tot a d + tot (tail a d) n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [← Nat.add_assoc, tot, ih, tot, Nat.add_assoc]; rfl

end Signed
