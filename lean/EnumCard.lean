import EnumPerm

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem Enum.card_eq {l : List G} (u : Enum A l) : card A = l.length := by
  have h : ∃ n, Size A n := ⟨_,l,u.1,rfl,u.2⟩
  unfold card
  rw [dif_pos h]
  obtain ⟨t,hn,hl,ht⟩ := h.choose_spec
  exact hl.symm.trans (Enum.perm (l := t) ⟨hn,ht⟩ u).length_eq

end Signed
