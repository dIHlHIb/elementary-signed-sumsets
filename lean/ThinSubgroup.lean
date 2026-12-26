import ThinStep

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

/-- Grow H one dimension at a time. At each step choose the extension with the fewest points
of B, keeping the normalized nonzero count small. -/
theorem thin_subgroup (hp : Prime p) (el : Elementary G p) (k : GroupSet K)
    (b : B ⊑ K) (bz : B 0) (t : Nat) (le : p^t ≤ card K) :
    ∃ H, GroupSet H ∧ H ⊑ K ∧ card H = p^t ∧
      (card (both B H)-1)*card K ≤ (card B-1)*card H := by
  induction t with
  | zero =>
    have eq : both B (sing 0) = sing 0 :=
      funext fun x => propext ⟨And.right,by rintro rfl; exact ⟨bz,rfl⟩⟩
    exact ⟨_,group_zero,by rintro _ rfl; exact k.zero,card_sing _,by simp [eq]⟩
  | succ t ih =>
    have hpp := hp.1
    have lt := Nat.pow_lt_pow_succ (a := p) (n := t) (by omega)
    obtain ⟨H,g,s,n,bd⟩ := ih (by omega)
    obtain ⟨x,hx,nx⟩ := outside (A := H) (K := K) (by omega)
    obtain ⟨L,_,_,_,_,_,u⟩ := extension hp el g k s hx nx
    let P := pencil p K H
    have pos : 0 < card P := card_pos.mpr ⟨_,u⟩
    obtain ⟨Y,j,m⟩ := minimize P (fun W => card (both B W)) ⟨_,u⟩
    have av := weight_le (A := P) (f := fun _ => card (both B Y))
      (g := fun W => card (both B W)) m
    rw [weight_const] at av
    have e := pencil_mass hp el g k s b
    have cnt := pencil_size hp el g k s
    change card P * (p-1) * card H + card H = card K at cnt
    change weight P _ + _ = _ + card P * _ at e
    refine ⟨Y,j.1,j.2.2.1,by rw [j.2.2.2,n,Nat.mul_comm,Nat.pow_succ],?_⟩
    apply thin_step pos (card_pos.mpr ⟨0,bz,g.zero⟩) (card_pos.mpr ⟨0,bz,j.1.zero⟩)
      (card_pos.mpr ⟨0,bz⟩) (by omega) _ bd
    rw [j.2.2.2,← Nat.mul_assoc]
    have ep : p = (p-1)+1 := by omega
    conv => lhs; lhs; lhs; rhs; rw [ep]
    rw [Nat.mul_succ,Nat.add_mul]
    omega

end Signed
