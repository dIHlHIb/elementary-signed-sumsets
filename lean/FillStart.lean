import CrossCard

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem fill_start (s : skew A) (i : X ⊑ sym A) (h : skew X) :
    ∃ U, Filling A X U := by
  obtain ⟨B,sb,b,u,n⟩ := orient s i h
  let U := diff B X
  have j : join X U ⊑ B := fun _ v => v.elim (fun z => sb z) And.left
  exact ⟨U,fun _ a d => d.2 a,b.subset j,fun _ v => u (j v),
    by rw [Nat.add_comm,card_diff sb,n]⟩

end Signed
