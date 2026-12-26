import PlaneMiddle

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem pencil_sum (hp : Prime p) (el : Elementary G p) (g : GroupSet K)
    (size : card K = p*p) (s : A ⊑ K) (a : A 0) :
    weight (pencil p K (sing 0)) (fun L => card (both A L)) = card A + p := by
  have z : sing 0 ⊑ K := by rintro _ rfl; exact g.zero
  have h := pencil_mass hp el group_zero g z s
  have u := pencil_plane hp el group_zero g z (by simpa)
  have eq : both A (sing 0) = sing 0 :=
    funext fun x => propext ⟨And.right, by rintro rfl; exact ⟨a,rfl⟩⟩
  rw [eq,card_sing,u,Nat.mul_one] at h
  omega

end Signed
