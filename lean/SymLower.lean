import SymDelta

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sym_lower (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (a : c*p^t < card A) (hh : 2 ≤ h) (cp : 2*c+1 ≤ p)
    (b : A x) (v : A (-x)) :
    min (p*p^t) ((h*c+1)*p^t) ≤ card (signed h A) := by
  have n : c*p^t < card (sym A) :=
    Nat.lt_of_lt_of_le a (card_mono (fun _ u => .inl u))
  have l := lee hp el o hc cp n
  rw [sym_delta] at l
  exact Nat.le_trans (after_two hp o hc n hh l) (card_mono (pad_sym b v h))

end Signed
