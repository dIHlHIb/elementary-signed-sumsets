import HardDefs

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem cross_card (sep : ∀ x y u v, X x → X y → Y u → Y v → x+u = y+v → x = y) :
    card (plus X Y) = card X * card Y := by
  let C := plus X Y
  have e : weight X (fun x => card (fun z => C z ∧ move Y x z)) =
      weight X (fun _ => card Y) := by
    apply weight_eq; intro x hx
    have h : (fun z => C z ∧ move Y x z) = move Y x := by
      funext z; apply propext
      refine ⟨And.right,?_⟩
      rintro ⟨y,hy,rfl⟩; exact ⟨⟨x,y,hx,hy,Abel.comm ..⟩,y,hy,rfl⟩
    rw [h,move_card]
  rw [double_count X C (fun x z => move Y x z),weight_const] at e
  have v : weight C (fun z => card (fun x => X x ∧ move Y x z)) = weight C (fun _ => 1) := by
    apply weight_eq
    rintro _ ⟨x,y,hx,hy,rfl⟩
    have r : (fun u => X u ∧ move Y u (x+y)) = sing x := by
      funext u; apply propext
      constructor
      · rintro ⟨hu,⟨v,hv,he⟩⟩
        exact sep u x v y hu hx hv hy ((Abel.comm ..).trans he)
      · rintro rfl; exact ⟨hx,y,hy,Abel.comm ..⟩
    rw [r,card_sing]
  rw [v,weight_const,Nat.mul_one] at e
  exact e

end Signed
