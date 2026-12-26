import Minimize

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

theorem atom_exists (a : A 0) (w : properSum K A Y) : ∃ d X, Atom K A X d := by
  let f := fun Z => card (plus A Z) - card Z
  obtain ⟨U,hu,low⟩ := minimize (properSum K A) f ⟨Y,w⟩
  obtain ⟨X,⟨hx,he⟩,least⟩ := minimize
    (fun Z => properSum K A Z ∧ f Z ≤ f U) card ⟨U,hu,Nat.le_refl _⟩
  refine ⟨f U,X,hx,?_,?_,?_⟩
  · have := low X hx
    have := plus_le (B := X) a
    unfold f at *
    omega
  · intro Z hz
    have := low Z hz
    have := plus_le (B := Z) a
    unfold f at *
    omega
  · intro Z hz hez
    exact least Z ⟨hz,by unfold f at *; omega⟩

end Signed
