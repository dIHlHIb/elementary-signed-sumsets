import GoodCount

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem replace_word (hx : letters l x) (h : fits A (letters l) x) :
    ∃ w, w.length = l.length+2 ∧ val w = val l ∧ ready A w := by
  obtain ⟨B,a,b,d,i,s,k,u,v,y,ne,_,_,_,eq⟩ := h
  obtain ⟨t,n,e,sub,_⟩ := peel hx
  have m : letters (a::b::d::t) ⊑ B := by
    intro x hx; simp only [letters,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|h
    · exact u
    · exact v
    · exact y
    · exact i (sub h)
  refine ⟨a::b::d::t,by simp; omega,?_,fun _ h => s (m h),k.subset m,
    a,d,by simp [letters],by simp [letters],ne⟩
  rw [val,val,val,e,← eq,Abel.assoc,Abel.assoc]

end Signed
