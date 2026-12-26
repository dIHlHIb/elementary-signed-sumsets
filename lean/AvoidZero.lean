import GroupWitness

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem avoid_zero (s : skew A) : ¬ signed 2 A 0 := by
  rintro ⟨f,u,v⟩
  rw [two_sum] at v
  obtain ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,eq⟩ := v
  have e : f y = -f x := cancel_left (eq.trans (Abel.inv _).symm)
  have ne := sym_not_fixed s (x := f x)
    (by rcases u x hx with a|a <;> rw [a]
        · exact .inl hx
        · exact sym_neg.mpr (.inl hx))
  rcases u x hx with a|a <;> rcases u y hy with b|b <;> rw [b,a] at e
  · exact s hx (e ▸ hy)
  · have : y = x := by simpa using congrArg Neg.neg e
    subst y; exact ne (by rw [a]; exact a.symm.trans b)
  · rw [neg_neg] at e; subst y
    exact ne (by rw [b]; exact b.symm.trans a)
  · have : y = -x := by simpa using congrArg Neg.neg e
    exact s hx (this ▸ hy)

end Signed
