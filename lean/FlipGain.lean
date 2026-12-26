import NoMeet

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Flip x to its negative. Sums avoiding that letter lie outside K, while the new sums with
−x and an unflipped letter belong to K. -/
theorem flip_gain (hp : Prime p) (o : card (allOf G) = p^r) (p5 : 5 ≤ p)
    (large : 5 ≤ p^t) (s : skew A) (a : card A+1 = p^t)
    (small : card (twice A) ≤ p^t+1) (hx : A x) :
    p^t+2 ≤ card (twice (join (omitPt A x) (sing (-x)))) := by
  let K := generated (move A (-x))
  let U := omitPt A x
  let F := join U (sing (-x))
  have k : GroupSet K := generated_group _
  have size : card K ≤ p^t := small_coset hp o p5 rfl large ⟨x,hx,Abel.inv _⟩
    (by rw [move_card]; exact a) (by rw [double_move]; exact small)
  have ak : A ⊑ move K x := by
    intro y hy; apply mem_move.mpr
    exact fun _ _ sb => sb ⟨y,hy,rfl⟩
  have dis : ∀ z, twice U z → move U (-x) z → False := by
    rintro _ hz ⟨v,hv,rfl⟩
    exact no_meet s k ak (by omega) _
      (plus_mono (fun _ u => u.1) (fun _ u => u.1) hz) (mem_move.mp (ak hv.1))
  have u : U ⊑ F := fun _ h => .inl h
  have j : join (twice U) (move U (-x)) ⊑ twice F := by
    rintro _ (h|⟨v,hv,rfl⟩)
    · exact plus_mono u u h
    · exact ⟨v,-x,u hv,.inr rfl,rfl⟩
  have n : card U + 1 = card A := omit_card hx
  have l := card_mono j
  rw [card_join dis,move_card] at l
  have := double_basic hp o (A := U) (by omega)
  change p^t+2 ≤ card (twice F)
  omega

end Signed
