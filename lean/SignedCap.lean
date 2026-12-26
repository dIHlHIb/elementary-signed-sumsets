import SignedBase

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem signed_cap (A : Sub G) (n : Nat) : signed n A ⊑ sums (sym A) n := by
  rintro z ⟨f,h,v⟩
  refine sums_mono n ?_ v
  rintro _ ⟨x,hx,rfl⟩
  rcases h x hx with e|e <;> rw [e]
  · exact .inl hx
  · exact sym_neg.mpr (.inl hx)

end Signed
