import PairSet

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem Hard.replace (q : Hard A p r t c) (i : X ⊑ sym A) (s : skew X)
    (lo : 2 ≤ card X) (hi : card X+3 ≤ p) : ∃ u, X u ∧ fits A X u := by
  obtain ⟨B,u,v,a,b,k,f,g,hu,hv,nv,ha,hb,e,a1,a2,b1,b2⟩ := q.collision i s lo hi
  let F := join (omitPt B v) (sing (-v))
  have sk : skew F := (flip g hv).1
  have incl : X ⊑ F := by
    intro y hy
    exact .inl ⟨k hy,by rintro rfl; exact nv hy⟩
  have sub : F ⊑ sym A := by
    rintro _ (h|rfl)
    · exact f h.1
    · exact sym_neg.mpr (f hv)
  refine ⟨u,hu,F,a,b,-v,incl,sub,sk,.inl ⟨ha,a2⟩,.inl ⟨hb,b2⟩,.inr rfl,
    ?_,a1,b1,?_,?_⟩
  · intro h; exact g hv (h ▸ ha)
  · intro h; exact g hv (by rw [h]; exact k hu)
  · rw [← e,undo]

end Signed
