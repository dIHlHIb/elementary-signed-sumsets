import PencilCount

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- The intermediate subgroups L cover each point outside A exactly once. Every point of A
belongs to all of them. -/
theorem pencil_mass (hp : Prime p) (el : Elementary G p) (g : GroupSet A)
    (k : GroupSet K) (s : A ⊑ K) (b : B ⊑ K) :
    weight (pencil p K A) (fun L => card (both B L)) + card (both B A) =
      card B + card (pencil p K A) * card (both B A) := by
  have eq : weight (pencil p K A) (fun L => card (both B L)) =
      weight (pencil p K A) (fun L => card (fun x => diff B A x ∧ L x) + card (both B A)) := by
    apply weight_eq
    intro L h
    have sub : both B A ⊑ both B L := fun _ u => ⟨u.1,h.2.1 u.2⟩
    have e : (fun x => diff B A x ∧ L x) = diff (both B L) (both B A) := by
      funext x; apply propext
      exact ⟨fun u => ⟨⟨u.1.1,u.2⟩,fun v => u.1.2 v.2⟩,
        fun u => ⟨⟨u.1.1,fun v => u.2 ⟨u.1.1,v⟩⟩,u.1.2⟩⟩
    rw [e,card_diff sub]
  have diffEq : diff B (both B A) = diff B A := by
    funext x; apply propext
    exact ⟨fun u => ⟨u.1,fun v => u.2 ⟨u.1,v⟩⟩,fun u => ⟨u.1,fun v => u.2 v.2⟩⟩
  have c := card_diff (A := B) (B := both B A) (fun _ v => v.1)
  rw [diffEq] at c
  rw [eq,weight_add,pencil_count hp el g k s b,weight_const]
  omega

end Signed
