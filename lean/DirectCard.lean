import Mass

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem direct_card (g : GroupSet X) (h : GroupSet Y) (i : independent X Y) :
    card (plus X Y) = card X * card Y := by
  rw [← mass g h i (A := plus X Y) (fun _ a => a), ← weight_const]
  apply weight_eq
  intro x hx
  have e : slice (plus X Y) Y x = Y :=
    funext fun y => propext ⟨And.left, fun hy => ⟨hy,x,y,hx,hy,rfl⟩⟩
  rw [e]

end Signed
