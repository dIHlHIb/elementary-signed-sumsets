import ReplaceWord

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem zero_start (h : goodSet A x) : ∃ w : List G, w.length = 4 ∧ val w = 0 ∧ ready A w := by
  obtain ⟨hx,B,a,b,d,i,s,k,u,v,y,ne,a1,b1,d1,eq⟩ := h
  let F := join (omitPt B x) (sing (-x))
  have sk : skew F := (flip k (i (show sing x x from rfl))).1
  have sub : F ⊑ sym A := by
    rintro _ (h|rfl)
    · exact s h.1
    · exact sym_neg.mpr hx
  have m : letters [a,b,d,-x] ⊑ F := by
    intro z hz; simp only [letters,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact .inl ⟨u,a1⟩
    · exact .inl ⟨v,b1⟩
    · exact .inl ⟨y,d1⟩
    · exact .inr rfl
  refine ⟨[a,b,d,-x],rfl,?_,fun _ h => sub (m h),sk.subset m,
    a,d,by simp [letters],by simp [letters],ne⟩
  simp only [val,Abel.zero,← Abel.assoc,eq,Abel.inv]

end Signed
