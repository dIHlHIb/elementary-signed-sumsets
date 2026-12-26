import MakeInteger

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem encode (f : G → G) (s : ∀ x, letters l x → f x = x ∨ f x = -x)
    (v : sums (img f (letters l)) n y) :
    ∃ w : List (G × Int), w.map Prod.fst = l ∧ norm w = n ∧ linear w = y := by
  induction l generalizing n y with
  | nil =>
    cases n with
    | zero => exact ⟨[],rfl,rfl,Eq.symm v⟩
    | succ n =>
      obtain ⟨_,_,_,⟨_,h,_⟩,_⟩ := v
      exact False.elim (List.not_mem_nil h)
  | cons a l ih =>
    obtain ⟨i,j,u,e,d,h⟩ := split_first f a l v
    obtain ⟨w,k,rfl,rfl⟩ := ih (fun x b => s x (List.mem_cons.mpr (.inr b))) h
    obtain ⟨z,u1,u2⟩ := make_integer (s a List.mem_cons_self) i
    refine ⟨(a,z)::w, by simp [k],?_,?_⟩
    · change z.natAbs + norm w = _
      rw [u1,e]
    · rw [linear,u2,d]

end Signed
