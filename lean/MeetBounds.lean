import LeadingDigit

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem meet_bounds (lo : ∀ A : Sub G, card A = m → n ≤ card (signed h A))
    (hi : Witness G m h n) : MinAt (signed (G := G) h) m n := by
  obtain ⟨A,u,v⟩ := hi
  exact ⟨lo,A,u,Nat.le_antisymm v (lo A u)⟩

end Signed
