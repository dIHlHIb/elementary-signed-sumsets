import Small

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem enumerate [Small G] (A : Sub G) : ∃ l, Enum A l := by
  obtain ⟨l,hl⟩ := Small.cover (G := G)
  suffices ∀ s : List G, ∃ t : List G, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ s ∧ A x by
    obtain ⟨t,hn,h⟩ := this l
    exact ⟨t, hn, fun x => (h x).trans (and_iff_right (hl x))⟩
  intro s
  induction s with
  | nil => exact ⟨[], by simp⟩
  | cons a s ih =>
    obtain ⟨t,hn,h⟩ := ih
    by_cases ha : A a ∧ a ∉ s
    · refine ⟨a::t, List.nodup_cons.mpr ⟨fun e => ha.2 ((h a).mp e).1, hn⟩, ?_⟩
      intro x
      by_cases e : x = a
      · subst x; simp [ha.1]
      · simp [e,h]
    · refine ⟨t,hn,?_⟩
      intro x
      by_cases e : x = a
      · subst x; rw [h]; simp; exact fun ax => byCases id (fun w => False.elim (ha ⟨ax,w⟩))
      · simp [e,h]

end Signed
