import PencilSum

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem complement_line (hp : Prime p) (el : Elementary G p) (k : GroupSet K)
    (y : GroupSet Y) (s : Y ⊑ K) (size : card K = p*card Y) :
    ∃ X, GroupSet X ∧ card X = p ∧ independent X Y ∧ plus X Y = K := by
  have pp := hp.1
  have yp : 0 < card Y := card_pos.mpr ⟨0,y.zero⟩
  have lt : card Y < card K := by
    rw [size]; simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) yp
  obtain ⟨u,hu,nu⟩ := outside lt
  obtain ⟨X,g,n,_,_,i,j⟩ := extension hp el y k s hu nu
  exact ⟨X,g,n,i,eq_of_card j.2.2.1 (by simp [j.2.2.2,size])⟩

end Signed
