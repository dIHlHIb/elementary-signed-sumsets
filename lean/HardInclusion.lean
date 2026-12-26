import HardPad

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem Hard.inclusion (q : Hard A p r t c) (lo : 3 ≤ h) (hi : h < p) :
    sums (goodSet A) h ⊑ signed h A := by
  intro z hz
  obtain ⟨l,n,e,u⟩ := sum_word hz
  obtain ⟨w,m,i,j,k,b⟩ := reduce_word l
  have a := q.pad (fun _ t => u (k t)) b m (by omega) (by omega)
  rwa [j,e,i,n] at a

end Signed
