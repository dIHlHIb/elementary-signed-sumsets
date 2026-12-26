import Enumerate

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem Enum.perm {l t : List G} (u : Enum A l) (v : Enum A t) : l.Perm t := by
  have ht : ∀ x, x ∈ l ↔ x ∈ t := fun x => (u.2 x).trans (v.2 x).symm
  have hn := u.1
  have hm := v.1
  clear u v
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons x t => simp at ht; exact False.elim (by simpa using ht x)
  | cons a l ih =>
    have mem := (ht a).mp (by simp)
    have ⟨ha,hl⟩ := List.nodup_cons.mp hn
    refine (List.Perm.cons a (ih (t := t.erase a) ?_ hl (hm.erase a))).trans
      (List.perm_cons_erase mem).symm
    intro x
    rw [hm.mem_erase_iff, ← ht, List.mem_cons]
    by_cases e : x = a
    · subst x; simp [ha]
    · simp [e]

end Signed
