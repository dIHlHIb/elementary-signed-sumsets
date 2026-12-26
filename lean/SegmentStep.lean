import PairCount

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem segment_step (x : G) (n : Nat) :
    sums (pair x) (n+1) ⊑ join (move (sums (pair x) n) x) (sing (times (-x) (n+1))) := by
  induction n with
  | zero =>
    rw [one_sum]
    rintro _ (rfl|rfl)
    · exact .inl ⟨0,rfl,zero_add _⟩
    · exact .inr (zero_add _).symm
  | succ n ih =>
    rintro _ ⟨u,v,hu,(rfl|rfl),rfl⟩
    · exact .inl ⟨u,hu,rfl⟩
    · rcases ih hu with ⟨a,ha,rfl⟩|e
      · refine .inl ⟨a+ -x,⟨a,-x,ha,.inr rfl,rfl⟩,?_⟩
        change a + -x + x = a+x+ -x
        rw [redo,undo]
      · exact .inr (congrArg (fun z => z + -x) (show u = times (-x) (n+1) from e))

end Signed
