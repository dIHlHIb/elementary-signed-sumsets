import SignedCap

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_positive (a : 0 < card A) (n : Nat) : 0 < card (sums A n) := by
  obtain ⟨x,hx⟩ := card_pos.mp a
  induction n with
  | zero => exact card_pos.mpr ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := card_pos.mp ih
    exact card_pos.mpr ⟨y+x,y,x,hy,hx,rfl⟩

end Signed
