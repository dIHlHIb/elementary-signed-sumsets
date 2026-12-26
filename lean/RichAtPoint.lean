import SliceMove

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem rich_at_point (hp : Prime p) (el : Elementary G p) (o : card (allOf G) = p^r)
    (k : GroupSet K) (size : card K = p*p) (s : A ⊑ K)
    (a : c*p < card A) (hc : 1 ≤ c) (cp : 2*c+1 ≤ p)
    (bad : card (delta A) < (2*c+1)*p) (hx : A x) :
    p+1-c ≤ card (fun Y => pencil p K (sing 0) Y ∧ c < card (slice A Y x)) := by
  let P := pencil p K (sing (0 : G))
  let B := move A (-x)
  have sb : B ⊑ K := by
    rintro _ ⟨u,hu,rfl⟩; exact k.add (s hu) (k.neg (s hx))
  have n : card P = p+1 :=
    pencil_plane hp el group_zero k (by rintro _ rfl; exact k.zero) (by simpa)
  have w : weight P (fun Y => card (both B Y)) ≤
      weight P (fun Y => c + bit (c < card (slice A Y x))) := by
    apply weight_le; intro Y hy
    have e : both B Y = slice A Y x := by
      funext z; apply propext
      unfold both B slice
      rw [mem_move,neg_neg,Abel.comm z, and_comm]
    rw [e]
    have := short_lines hp el o k size s a hc cp hy bad x (s hx)
    unfold bit; split <;> omega
  have eq : weight P (fun Y => card (both B Y)) = card A + p := by
    rw [pencil_sum hp el k size sb ⟨x,hx,Abel.inv _⟩]; simp [B]
  rw [eq,weight_add,weight_const,weight_bit,n,Nat.succ_mul,Nat.mul_comm p] at w
  unfold P at w
  omega

end Signed
