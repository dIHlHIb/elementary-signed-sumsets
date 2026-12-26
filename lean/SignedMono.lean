import SumsMono

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem signed_mono (n : Nat) (s : A ⊑ B) : signed n A ⊑ signed n B := by
  rintro _ ⟨f,h,v⟩
  let g := fun x => if A x then f x else x
  refine ⟨g,fun x _ => ?_,sums_mono n ?_ v⟩
  · by_cases hx : A x
    · simpa [g,hx] using h x hx
    · exact Or.inl (by simp [g,hx])
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,s hx,by simp [g,hx]⟩

end Signed
