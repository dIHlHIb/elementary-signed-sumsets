import LeeStep

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Lee's difference bound in the range 2c+1 ≤ p used for signed sums. -/
theorem lee (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (cp : 2*c+1 ≤ p) (a : c*p^t < card A) :
    (2*c+1)*p^t ≤ card (delta A) := by
  suffices ∀ {K : Sub G}, GroupSet K → A ⊑ K → (2*c+1)*p^t ≤ card (delta A) from
    this group_all (fun _ _ => trivial)
  induction t generalizing A with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at a ⊢
    intro K k s
    have := cauchy hp o a a
    unfold delta; omega
  | succ t ih =>
    intro K k s
    cases t with
    | zero =>
      change c*p^1 < card A at a
      change (2*c+1)*p^1 ≤ _
      rw [Nat.pow_one] at a ⊢; exact projection hp el o k s a hc cp
    | succ t =>
      exact lee_step hp el o k s hc a (fun g sb b => ih b g sb)

end Signed
