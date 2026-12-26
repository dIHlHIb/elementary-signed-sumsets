import FinSmall

namespace Signed
open Classical
variable {p r : Nat}

theorem fin_card (p : Nat) : card (allOf (Fin p)) = p := by
  induction p with
  | zero =>
    exact Nat.eq_zero_of_not_pos fun h => by
      obtain ⟨x,_⟩ := card_pos.mp h
      exact Fin.elim0 x
  | succ p ih =>
    have e : allOf (Fin (p+1)) = join (sing 0) (img Fin.succ (allOf (Fin p))) := by
      funext x; apply propext
      refine ⟨fun _ => ?_,fun _ => trivial⟩
      cases x using Fin.cases with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i,trivial,rfl⟩
    rw [e,card_join,card_sing,card_img,ih,Nat.add_comm]
    · exact fun _ _ _ _ h => Fin.succ_inj.mp h
    · rintro _ rfl ⟨i,_,h⟩; exact Fin.succ_ne_zero i h

end Signed
