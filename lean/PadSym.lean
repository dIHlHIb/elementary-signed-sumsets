import AddPairs

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem pad_sym (a : A x) (b : A (-x)) (h : Nat) :
    sums (sym A) h ⊑ signed h A := by
  intro z hz
  obtain ⟨l,n,e,u⟩ := sum_word hz
  obtain ⟨w,m,i,j,k,cl⟩ := reduce_word l
  let B := letters w
  let f := fun y => if A (-y) ∨ ¬ B (-y) then y else -y
  let F := img f A
  have s : B ⊑ F := by
    intro y hy
    by_cases ay : A y
    · refine ⟨y,ay,?_⟩
      unfold f; split
      · rfl
      · rename_i h
        exact (cl hy (byContradiction fun v => h (.inr v))).symm
    · exact ⟨-y,(mem_sym.mp (u (k hy))).resolve_left ay, by simp [f,ay,hy]⟩
  refine ⟨f,fun y _ => by unfold f; split <;> simp,?_⟩
  have v := add_pairs (A := F) (x := x) ⟨x,a,by simp [f,b]⟩
    ⟨-x,b,by simp [f,a]⟩ (word_sums s) m
  rwa [i,n,j,e] at v

end Signed
