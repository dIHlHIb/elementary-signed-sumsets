import CardDiff

namespace Signed
open Classical
variable {G : Type} [Small G]

theorem eq_of_card {A B : Sub G} (h : A ⊑ B) (hn : card B ≤ card A) : A = B := by
  have := card_diff h
  funext x; apply propext
  refine ⟨fun a => h a, fun b => byContradiction fun a => ?_⟩
  have : 0 < card (diff B A) := card_pos.mpr ⟨x,b,a⟩
  omega

end Signed
