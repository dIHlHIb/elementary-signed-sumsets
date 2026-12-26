import VectorSmall

namespace Signed
open Classical
variable {p r : Nat}

theorem vector_card (p r : Nat) : card (allOf (V p r)) = p^r := by
  induction r with
  | zero =>
    have e : allOf (V p 0) = sing (fun i => Fin.elim0 i) := by
      funext x; apply propext
      exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ => trivial⟩
    rw [e,card_sing,Nat.pow_zero]
  | succ r ih =>
    let U := allOf (V p (r+1))
    let F := allOf (Fin p)
    have l : (fun x => card (fun v => U v ∧ v 0 = x)) = fun _ : Fin p => p^r := by
      funext x
      have e : (fun v => U v ∧ v 0 = x) = img (vc x) (allOf (V p r)) := by
        funext v; apply propext
        constructor
        · rintro ⟨_,rfl⟩; exact ⟨_,trivial,vc_eta v⟩
        · rintro ⟨w,_,rfl⟩; exact ⟨trivial,rfl⟩
      rw [e,card_img,ih]
      exact fun u v _ _ he => funext fun i => congrFun he i.succ
    have b : (fun v => card (fun x => F x ∧ v 0 = x)) = fun _ : V p (r+1) => 1 := by
      funext v
      have e : (fun x => F x ∧ v 0 = x) = sing (v 0) :=
        funext fun x => propext ⟨fun h => h.2.symm,fun h => ⟨trivial,Eq.symm h⟩⟩
      rw [e,card_sing]
    have a := double_count F U (fun x v => v 0 = x)
    rw [l,b,weight_const,weight_const,Nat.mul_one] at a
    unfold U F at a
    rw [fin_card,Nat.mul_comm] at a
    exact a.symm.trans (Nat.pow_succ ..).symm

end Signed
