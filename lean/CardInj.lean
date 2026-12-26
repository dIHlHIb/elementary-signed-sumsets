import CardImage

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem card_inj [Small G] [Small H] {C : Sub H} (f : G → H)
    (hf : ∀ x, A x → C (f x)) (hi : ∀ x y, A x → A y → f x = f y → x = y) :
    card A ≤ card C := by
  rw [← card_img f hi]
  apply card_mono
  rintro y ⟨x,hx,rfl⟩
  exact hf x hx

end Signed
