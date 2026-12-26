import GrowthInside

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem growth_zero (hp : Prime p) (order : card (allOf G) = p^r) (hc : 0 < c)
    (ha : c*p^t < card A) (a : A 0) (b : B 0) :
    min (p*p^t) (card B + c*p^t) ≤ card (plus A B) := by
  by_cases hi : p*p^t ≤ card (plus A B)
  · exact Nat.le_trans (Nat.min_le_left ..) hi
  let K := generated A
  let D := both B K
  have db : D ⊑ B := fun _ h => h.1
  have dk : D ⊑ K := fun _ h => h.2
  have ak : A ⊑ K := fun _ u _ _ j => j u
  have u : plus A D ⊑ plus A B := plus_mono (fun _ h => h) db
  have v := card_mono u
  have est := growth_inside hp order hc ha a dk ⟨b,ak a⟩ (by omega)
  have ext : diff B D ⊑ diff (plus A B) (plus A D) := by
    intro x hx
    exact ⟨⟨0,x,a,hx.1,zero_add _⟩, fun h =>
      hx.2 ⟨hx.1,plus_in (generated_group A) ak dk h⟩⟩
  have := card_mono ext
  have := card_diff db
  have := card_diff u
  omega

end Signed
