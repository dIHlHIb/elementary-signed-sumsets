import PlusMono

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G]

theorem plus_le [Abel G] {A B : Sub G} {x : G} (hx : A x) :
    card B ≤ card (plus A B) :=
  card_inj (fun y => x+y) (fun y hy => ⟨x,y,hx,hy,rfl⟩)
    (fun _ _ _ _ h => cancel_left h)

end Signed
