import Peel

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem reduce_word (l : List G) :
    ∃ w k, w.length + 2*k = l.length ∧ val w = val l ∧
      letters w ⊑ letters l ∧ clean (letters w) := by
  generalize e : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases cl : clean (letters l)
    · exact ⟨l,0,by omega,rfl,fun _ u => u,cl⟩
    have bad : ∃ x, letters l x ∧ letters l (-x) ∧ x ≠ -x := by
      apply byContradiction; intro f
      exact cl fun x a b => byContradiction fun u => f ⟨x,a,b,u⟩
    obtain ⟨x,hx,hy,ne⟩ := bad
    obtain ⟨w,t,u,s,r⟩ := peel hx
    obtain ⟨v,t',u',s',_⟩ := peel (r _ hy (Ne.symm ne))
    obtain ⟨a,k,len,eq,ss,cc⟩ := ih v.length (by omega) v rfl
    exact ⟨a,k+1,by omega, by rw [u,u',← Abel.assoc,Abel.inv,zero_add,eq],
      fun _ b => s (s' (ss b)),cc⟩

end Signed
