import Verified

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- Assign all occurrences of the first signed image to its index. When images coincide this
choice still represents the same sum. -/
theorem split_first (f : G → G) (a : G) (l : List G)
    (v : sums (img f (letters (a::l))) n y) :
    ∃ i j u, i+j = n ∧ times (f a) i + u = y ∧ sums (img f (letters l)) j u := by
  induction n generalizing y with
  | zero => exact ⟨0,0,0,rfl,(zero_add _).trans (Eq.symm v),rfl⟩
  | succ n ih =>
    obtain ⟨z,_,hz,⟨x,hx,rfl⟩,rfl⟩ := v
    obtain ⟨i,j,u,e,rfl,h⟩ := ih hz
    rcases List.mem_cons.mp hx with rfl|b
    · refine ⟨i+1,j,u,by omega,?_,h⟩
      rw [times.eq_2,Abel.assoc,Abel.comm _ u,Abel.assoc]
    · exact ⟨i,j+1,u+f x,by omega,(Abel.assoc ..).symm,⟨u,f x,h,⟨x,b,rfl⟩,rfl⟩⟩

end Signed
