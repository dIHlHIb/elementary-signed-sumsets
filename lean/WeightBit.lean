import WeightSwap

namespace Signed
open Classical
variable {G H : Type} [Small G] [Small H] {A B : Sub G}

theorem weight_bit (A : Sub G) (P : Sub G) :
    weight A (fun x => bit (P x)) = card (fun x => A x ∧ P x) := by
  obtain ⟨hn,h⟩ := (enumerate A).choose_spec
  let l := (enumerate A).choose
  have u : Enum (fun x => A x ∧ P x) (l.filter (fun x => decide (P x))) :=
    ⟨List.Nodup.sublist List.filter_sublist hn, fun x => by simp [l,h]⟩
  rw [u.card_eq]
  suffices ∀ t : List G, (t.map (fun x => bit (P x))).sum =
      (t.filter (fun x => decide (P x))).length from this l
  intro t
  induction t with
  | nil => simp
  | cons a t ih => by_cases ha : P a <;> simp [List.filter,bit,ha,Nat.add_comm] at ih ⊢ <;> omega

end Signed
