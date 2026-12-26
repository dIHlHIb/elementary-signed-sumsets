import ManyPairs

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem exception_witness (hp : Prime p) (o : card (allOf G) = p^r) (p3 : 3 ≤ p)
    (k : GroupSet K) (le : 2*m < card K) : Witness G m 2 (card K - 1) := by
  obtain ⟨B,s,sk,n⟩ := many_pairs hp o p3 K
  obtain ⟨A,u,z⟩ := trim (A := B) (n := m) (by omega)
  have sub : signed 2 A ⊑ omitPt K 0 := by
    intro x hx
    exact ⟨neg_limit k (fun _ a => s (u a)) 2 hx,by rintro rfl; exact avoid_zero (sk.subset u) hx⟩
  have e := omit_card k.zero
  have := card_mono sub
  exact ⟨A,z,by omega⟩

end Signed
