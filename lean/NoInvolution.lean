import NegLimit

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem no_involution (hp : Prime p) (o : card (allOf G) = p^r)
    (p3 : 3 ≤ p) (nx : x ≠ 0) : x ≠ -x := by
  intro e
  let B := join (sing (0 : G)) (sing x)
  have n : card B = 2 := by
    unfold B; rw [card_join,card_sing,card_sing]
    rintro _ rfl h; exact nx (Eq.symm h)
  have zz : x+x = 0 := (congrArg (fun y => x+y) e).trans (Abel.inv x)
  have s : twice B ⊑ B := by
    rintro _ ⟨u,v,(rfl|rfl),(rfl|rfl),rfl⟩
    · exact .inl (zero_add _)
    · exact .inr (zero_add _)
    · exact .inr (Abel.zero _)
    · exact .inl zz
  have := card_mono s
  have := double_basic hp o (A := B) (by omega)
  omega

end Signed
