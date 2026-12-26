import PencilMass

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem pencil_size (hp : Prime p) (el : Elementary G p) (g : GroupSet A)
    (k : GroupSet K) (s : A ⊑ K) :
    card (pencil p K A) * (p-1) * card A + card A = card K := by
  have e := pencil_mass hp el g k s (fun _ a => a : K ⊑ K)
  have eq : weight (pencil p K A) (fun L => card (both K L)) =
      weight (pencil p K A) (fun _ => p * card A) := by
    apply weight_eq; intro L h
    have u : both K L = L := funext fun x => propext ⟨And.right,fun v => ⟨h.2.2.1 v,v⟩⟩
    rw [u,h.2.2.2]
  have v : both K A = A := funext fun x => propext ⟨And.right,fun u => ⟨s u,u⟩⟩
  rw [eq,v,weight_const, ← Nat.mul_assoc] at e
  have := hp.1
  have ep : p = (p-1)+1 := by omega
  conv at e => lhs; lhs; lhs; rhs; rw [ep]
  rw [Nat.mul_succ,Nat.add_mul] at e
  omega

end Signed
