import Extension

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem pencil_count (hp : Prime p) (el : Elementary G p) (g : GroupSet A)
    (k : GroupSet K) (s : A ⊑ K) (b : B ⊑ K) :
    weight (pencil p K A) (fun L => card (fun x => diff B A x ∧ L x)) =
      card (diff B A) := by
  rw [double_count (pencil p K A) (diff B A) (fun L x => L x)]
  suffices weight (diff B A) (fun x => card (fun L => pencil p K A L ∧ L x)) =
      weight (diff B A) (fun _ => 1) by simpa using this
  apply weight_eq
  intro x hx
  obtain ⟨L,l,n,hl,_,_,u⟩ := extension hp el g k s (b hx.1) hx.2
  have h : plus L A x := ⟨x,0,hl,g.zero,Abel.zero x⟩
  have eq : (fun Y => pencil p K A Y ∧ Y x) = sing (plus L A) := by
    funext Y; apply propext
    exact ⟨fun v => pencil_unique hp g v.1 u v.2 h hx.2,by rintro rfl; exact ⟨u,h⟩⟩
  rw [eq,card_sing]

end Signed
