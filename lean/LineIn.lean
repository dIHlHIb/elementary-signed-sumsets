import PencilUnique

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem line_in (hp : Prime p) (l : GroupSet X) (n : card X = p)
    (g : GroupSet K) (hx : X x) (hk : K x) (ne : x ≠ 0) : X ⊑ K := by
  have f := group_both l g
  have s : both X K ⊑ X := fun _ m => m.1
  have d := subgroup_dvd f l s
  rw [n] at d
  rcases hp.2 _ d with h|h
  · have z : sing 0 ⊑ both X K := by rintro _ rfl; exact f.zero
    have := strict_card z (x := x) ⟨hx,hk⟩ ne
    rw [card_sing,h] at this; omega
  · have e := eq_of_card s (by simp [n,h])
    rw [← e]; exact fun _ m => m.2

end Signed
