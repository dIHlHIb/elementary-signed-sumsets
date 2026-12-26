import SliceDelta

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem slice_self (A : Sub G) (g : GroupSet Y) (x : G) :
    delta (slice A Y x) ⊑ both (delta A) Y := by
  intro z hz
  obtain ⟨u,v⟩ := slice_delta A g x x hz
  rw [Abel.inv,zero_add] at v
  exact ⟨v,u⟩

end Signed
