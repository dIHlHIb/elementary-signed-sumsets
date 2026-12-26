import LetterBound

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem peel (u : letters l x) :
    ∃ w, w.length+1 = l.length ∧ val l = x + val w ∧ letters w ⊑ letters l ∧
      ∀ y, letters l y → y ≠ x → letters w y := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil u)
  | cons a l ih =>
    rcases List.mem_cons.mp u with rfl|h
    · exact ⟨l,rfl,rfl,fun _ v => List.mem_cons.mpr (.inr v),
        fun _ v ne => (List.mem_cons.mp v).resolve_left ne⟩
    obtain ⟨w,n,e,s,m⟩ := ih h
    refine ⟨a::w,by simp [n],?_,?_,?_⟩
    · rw [val,val.eq_2 a w,e,← Abel.assoc,Abel.comm a x,Abel.assoc]
    · intro y v; exact List.mem_cons.mpr ((List.mem_cons.mp v).imp id fun t => s t)
    · intro y v ne; exact List.mem_cons.mpr ((List.mem_cons.mp v).imp id fun t => m y t ne)

end Signed
