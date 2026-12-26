import WordSums

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem sum_word (a : sums A n x) :
    ∃ l : List G, l.length = n ∧ val l = x ∧ letters l ⊑ A := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,Eq.symm a,by intro y hy; exact False.elim (List.not_mem_nil hy)⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := a
    obtain ⟨l,nl,rfl,s⟩ := ih hu
    exact ⟨v::l,by simp [nl],Abel.comm ..,
      fun y h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hv) (fun b => s b)⟩

end Signed
