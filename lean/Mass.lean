import WeightEq

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem mass (g : GroupSet X) (h : GroupSet Y) (i : independent X Y) (s : A ⊑ plus X Y) :
    weight X (fun x => card (slice A Y x)) = card A := by
  have e : (fun x => card (slice A Y x)) = fun x => card (fun z => A z ∧ move Y x z) := by
    funext x
    have eq : move (slice A Y x) x = (fun z => A z ∧ move Y x z) := by
      funext z; apply propext
      constructor
      · rintro ⟨u,⟨hu,ha⟩,rfl⟩
        exact ⟨by change A (u+x); rw [Abel.comm]; exact ha,u,hu,rfl⟩
      · rintro ⟨ha,⟨u,hu,rfl⟩⟩
        exact ⟨u,⟨hu,by rw [Abel.comm]; exact ha⟩,rfl⟩
    rw [← eq,move_card]
  rw [e, double_count X A (fun x z => move Y x z)]
  have eq : weight A (fun z => card (fun x => X x ∧ move Y x z)) = weight A (fun _ => 1) := by
    apply weight_eq
    intro z hz
    obtain ⟨u,v,hu,hv,rfl⟩ := s hz
    have m : (fun x => X x ∧ move Y x (u+v)) = sing u := by
      funext x; apply propext
      constructor
      · rintro ⟨hx,⟨w,hw,he⟩⟩
        exact direct_unique g h i hx hw hu hv ((Abel.comm x w).trans he)
      · rintro rfl; exact ⟨hu,v,hv,Abel.comm ..⟩
    rw [m,card_sing]
  rw [eq,weight_const,Nat.mul_one]

end Signed
