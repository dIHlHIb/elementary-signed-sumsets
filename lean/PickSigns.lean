import Encode

namespace Signed
open Classical
variable {G : Type} [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem pick_signs (w : List (G × Int)) (d : (w.map Prod.fst).Nodup) :
    ∃ f : G → G, (∀ x, f x = x ∨ f x = -x) ∧ ∀ a z, (a,z) ∈ w → f a = signAt a z := by
  induction w with
  | nil => exact ⟨id,fun _ => .inl rfl,by simp⟩
  | cons b w ih =>
    obtain ⟨x,z⟩ := b
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp d
    obtain ⟨f,h,u⟩ := ih hw
    refine ⟨fun y => if y = x then signAt x z else f y,?_,?_⟩
    · intro y; dsimp only; split
      · subst y; cases z <;> simp [signAt]
      · exact h y
    · intro a k m
      rcases List.mem_cons.mp m with eq|v
      · cases eq; simp
      · have ne : a ≠ x := by
          rintro rfl
          exact hx (List.mem_map.mpr ⟨_,v,rfl⟩)
        simpa [ne] using u a k v

end Signed
