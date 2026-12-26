import Flag

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem band_sym (k : GroupSet K) (x : G) (c : Nat) :
    ∀ y, plus (sums (pair x) c) K y → plus (sums (pair x) c) K (-y) := by
  have j : ∀ y, pair x y → pair x (-y) := by
    rintro _ (rfl|rfl)
    · exact .inr rfl
    · exact .inl (neg_neg _)
  rintro _ ⟨u,v,a,b,rfl⟩
  exact ⟨_,_,sum_neg j c u a,k.neg b,(inv_sum ..).symm⟩

end Signed
