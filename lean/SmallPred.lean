import SlicesDefs

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

instance small_pred : Small (Sub G) := by
  obtain ⟨l,h⟩ := Small.cover (G := G)
  suffices ∀ t : List G, ∃ s : List (Sub G), ∀ P : Sub G, ∃ Q, Q ∈ s ∧
      ∀ x, Q x ↔ x ∈ t ∧ P x by
    obtain ⟨s,u⟩ := this l
    refine ⟨s,fun P => ?_⟩
    obtain ⟨Q,hq,e⟩ := u P
    have eq : Q = P := funext fun x => propext ((e x).trans (and_iff_right (h x)))
    exact eq ▸ hq
  intro t
  induction t with
  | nil => exact ⟨[fun _ => False],fun P => ⟨_, List.mem_cons_self,by simp⟩⟩
  | cons a t ih =>
    obtain ⟨s,u⟩ := ih
    refine ⟨s ++ s.map (fun Q => join (sing a) Q),fun P => ?_⟩
    obtain ⟨Q,hq,e⟩ := u P
    by_cases h : P a
    · refine ⟨join (sing a) Q,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨Q,hq,rfl⟩)),?_⟩
      intro x
      by_cases hx : x = a
      · subst x; simp [join,sing,h]
      · simp [join,sing,hx,e]
    · refine ⟨Q,List.mem_append.mpr (.inl hq),?_⟩
      intro x
      by_cases hx : x = a
      · subst x; simp [e,h]
      · simp [hx,e]

end Signed
