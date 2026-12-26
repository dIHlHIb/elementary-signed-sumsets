import BandCount

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem flag (hp : Prime p) (el : Elementary G p) (k : GroupSet K)
    (le : p^t ≤ card K) : ∃ H, GroupSet H ∧ H ⊑ K ∧ card H = p^t := by
  obtain ⟨H,g,s,n,_⟩ := thin_subgroup hp el k (fun _ a => a : K ⊑ K) k.zero t le
  exact ⟨H,g,s,n⟩

end Signed
