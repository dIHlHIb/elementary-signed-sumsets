import SignedMono

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem legal (s : B ⊑ sym A) (h : clean B) (n : Nat) :
    sums B n ⊑ signed n A := by
  let f := fun x => if A (-x) ∨ ¬ B (-x) then x else -x
  intro z hz
  refine ⟨f,fun x _ => by unfold f; split <;> simp,sums_mono n ?_ hz⟩
  intro x hx
  by_cases ax : A x
  · refine ⟨x,ax,?_⟩
    unfold f; split
    · rfl
    · rename_i u
      have b : B (-x) := byContradiction fun b => u (.inr b)
      exact (h hx b).symm
  · exact ⟨-x,(mem_sym.mp (s hx)).resolve_left ax,by simp [f,ax,hx]⟩

end Signed
