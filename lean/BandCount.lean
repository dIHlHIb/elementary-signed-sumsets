import SegmentCard

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem band_count (g : GroupSet X) (k : GroupSet K) (i : independent X K)
    (hx : X x) (c : Nat) : card (plus (sums (pair x) c) K) = card (sums (pair x) c) * card K := by
  have s : pair x ⊑ X := by rintro _ (rfl|rfl); exact hx; exact g.neg hx
  exact cross_card fun _ _ _ _ a b u v e =>
    direct_unique g k i (sum_in g s _ a) u (sum_in g s _ b) v e

end Signed
