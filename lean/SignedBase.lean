import TwoSum

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem signed_base (A : Sub G) (n : Nat) : sums A n ⊑ signed n A := by
  intro x hx
  exact ⟨id,fun _ _ => .inl rfl,sums_mono n (fun y u => ⟨y,u,rfl⟩) hx⟩

end Signed
