import MainLower

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_join (u : sums A m x) (v : sums A n y) : sums A (m+n) (x+y) := by
  induction n generalizing y with
  | zero =>
    change y = 0 at v
    rwa [v,Abel.zero x,Nat.add_zero]
  | succ n ih =>
    obtain ⟨v,w,hv,hw,rfl⟩ := v
    rw [← Nat.add_assoc]
    exact ⟨x+v,w,ih hv,hw,Abel.assoc ..⟩

end Signed
