import CardSing

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem card_mono [Small G] (h : A ⊑ B) : card A ≤ card B := by
  obtain ⟨l,u⟩ := enumerate B
  let t := l.filter (fun x => decide (A x))
  have v : Enum A t := by
    refine ⟨List.Nodup.sublist (List.filter_sublist) u.1, fun x => ?_⟩
    simp [t,u.2]
    exact fun ax => h ax
  rw [v.card_eq,u.card_eq]
  exact List.length_filter_le _ _

end Signed
