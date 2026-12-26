import LineIn

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem extension (hp : Prime p) (el : Elementary G p) (g : GroupSet A)
    (k : GroupSet K) (s : A ⊑ K) (hx : K x) (e : ¬ A x) :
    ∃ L, GroupSet L ∧ card L = p ∧ L x ∧ L ⊑ K ∧ independent L A ∧
      pencil p K A (plus L A) := by
  have ne : x ≠ 0 := fun h => e (h.symm ▸ g.zero)
  obtain ⟨L,l,hl,n⟩ := el x ne
  have sub := line_in hp l n k hl hx ne
  have i : independent L A := fun y a b => byContradiction fun z =>
    e (line_in hp l n g a b z hl)
  refine ⟨L,l,n,hl,sub,i,group_plus l g,?_,plus_in k sub s,?_⟩
  · exact fun y h => ⟨0,y,l.zero,h,zero_add y⟩
  · rw [direct_card l g i,n]

end Signed
