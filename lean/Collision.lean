import FillLarge

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- If all completions have small doubling, a sum crossing from the used to the unused
letters has a second, disjoint representation. -/
theorem Hard.collision (h : Hard A p r t c) (i : X ⊑ sym A) (s : skew X)
    (lo : 2 ≤ card X) (hi : card X+3 ≤ p) :
    ∃ B u v a b, X ⊑ B ∧ B ⊑ sym A ∧ skew B ∧ X u ∧ B v ∧ ¬ X v ∧ B a ∧ B b ∧
      u+v = a+b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
  obtain ⟨U,f,w⟩ := h.fill i s lo hi
  let B := join X U
  have l : X ⊑ B := fun _ q => .inl q
  have j : U ⊑ B := fun _ q => .inr q
  have small := h.few B f.sub f.sk (by unfold B; rw [card_join f.sep,f.size])
  suffices ∃ u v a b, X u ∧ U v ∧ B a ∧ B b ∧ u+v = a+b ∧ a ≠ u ∧ a ≠ v by
    obtain ⟨u,v,a,b,hu,hv,ha,hb,e,r,q⟩ := this
    refine ⟨B,u,v,a,b,l,f.sub,f.sk,hu,j hv,fun x => f.sep _ x hv,ha,hb,e,r,q,?_,?_⟩
    · rintro rfl
      exact q (cancel (e.symm.trans (Abel.comm ..)))
    · rintro rfl; exact r (cancel e.symm)
  apply byContradiction; intro n
  have count : card (plus X U) = card X*card U := by
    apply cross_card
    intro x y u v hx hy hu hv e
    apply byContradiction; intro ne
    exact n ⟨x,u,y,v,hx,hu,l hy,j hv,e,Ne.symm ne,by rintro rfl; exact f.sep _ hy hu⟩
  have dis : ∀ z, plus X U z → twice U z → False := by
    rintro _ ⟨x,u,hx,hu,rfl⟩ ⟨a,b,ha,hb,e⟩
    apply n
    refine ⟨x,u,a,b,hx,hu,j ha,j hb,e.symm,by rintro rfl; exact f.sep _ hx ha,?_⟩
    rintro rfl
    have := cancel ((Abel.comm ..).trans e)
    exact f.sep _ hx (this ▸ hb)
  have sub : join (plus X U) (twice U) ⊑ twice B :=
    fun _ m => m.elim (fun x => plus_mono l j x) (fun x => plus_mono j j x)
  have := card_mono sub
  rw [card_join dis,count] at this
  omega

end Signed
