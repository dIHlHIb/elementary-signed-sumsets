import AtomOverlap

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem Atom.group (h : Atom K A X d) (g : GroupSet K) (s : A ⊑ K) (z : X 0) :
    GroupSet X := by
  have inv : ∀ y, X y → X = move X y := fun y a =>
    h.overlap (h.shift g (h.ok.1 a)) g s a ⟨0,z,zero_add y⟩
  constructor
  · exact z
  · intro u v hu hv
    rw [inv v hv]
    exact ⟨u,hu,rfl⟩
  · intro u hu
    have e : move X u 0 := (inv u hu) ▸ z
    simpa using mem_move.mp e

end Signed
