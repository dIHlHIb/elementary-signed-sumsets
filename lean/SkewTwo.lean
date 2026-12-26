import KeepDoubles

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem skew_two (hp : Prime p) (o : card (allOf G) = p^r) (hc : 1 ≤ c)
    (a : c*p^t < card A) (cp : 2*c+1 ≤ p) (s : skew A) :
    target p (p^t) c (card A) 2 ≤ card (signed 2 A) := by
  have pp := Nat.pow_pos (show 0 < p by omega) (n := t)
  have n := sym_card s
  have lo := Nat.le_mul_of_pos_left (p^t) hc
  have big : (c+1)*p^t < card (sym A) := by rw [Nat.succ_mul]; omega
  have l := growth hp o (by omega : 0 < c+1) big (B := sym A) (by omega)
  rw [Nat.succ_mul c] at l
  have v := card_mono (keep_doubles A)
  have j := card_val (signed 2 A) (sing 0)
  rw [card_sing] at j
  have r : card (sym A) ≤ card (twice (sym A)) := by
    obtain ⟨x,hx⟩ := (card_pos (A := sym A)).mp (by omega)
    exact plus_le hx
  unfold twice at r v
  unfold target
  by_cases e : 2*c+1 = p
  · have odd := odd_power (odd_prime hp (by omega)) (t+1)
    rw [Nat.pow_succ,Nat.mul_comm] at odd
    have cap : p*p^t = 2*(c*p^t)+p^t := by rw [← e,Nat.succ_mul,Nat.mul_assoc]
    rw [e]
    split <;> omega
  · have more := Nat.mul_le_mul_right (p^t) (show 2*c+1+1 ≤ p by omega)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc] at more
    rw [Nat.succ_mul (2*c),Nat.mul_assoc]
    split <;> omega

end Signed
