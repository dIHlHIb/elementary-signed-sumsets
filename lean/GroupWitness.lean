import BandWitness

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem group_witness (k : GroupSet K) (le : m ≤ card K) (h : Nat) :
    Witness G m h (card K) := by
  obtain ⟨A,s,u⟩ := trim le
  exact ⟨A,u,card_mono (neg_limit k s h)⟩

end Signed
