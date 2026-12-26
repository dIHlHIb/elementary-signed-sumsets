import SplitFirst

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem make_integer (h : y = x ∨ y = -x) (n : Nat) :
    ∃ z : Int, z.natAbs = n ∧ zsmul z x = times y n := by
  rcases h with rfl|rfl
  · exact ⟨.ofNat n,rfl,rfl⟩
  · cases n with
    | zero => exact ⟨0,rfl,rfl⟩
    | succ n => exact ⟨.negSucc n,rfl,rfl⟩

end Signed
