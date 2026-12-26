import OddPower

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem keep_doubles (A : Sub G) :
    twice (sym A) ⊑ join (signed 2 A) (sing 0) := by
  rintro _ ⟨x,y,hx,hy,rfl⟩
  by_cases e : x+y = 0
  · exact .inr e
  let B := join (sing x) (sing y)
  have i : B ⊑ sym A := by rintro _ (rfl|rfl) <;> assumption
  have k : clean B := by
    unfold clean B join sing
    rintro _ (rfl|rfl) (u|u)
    · exact u.symm
    · exact False.elim (e (by rw [← u,Abel.inv]))
    · exact False.elim (e (by rw [← u,neg_add]))
    · exact u.symm
  left
  apply legal i k
  rw [two_sum]
  exact ⟨x,y,.inl rfl,.inr rfl,rfl⟩

end Signed
