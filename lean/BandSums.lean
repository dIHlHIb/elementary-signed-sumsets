import BandSym

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem band_sums (k : GroupSet K) (B : Sub G) (h c : Nat) :
    sums (plus (sums B c) K) h ⊑ plus (sums B (h*c)) K := by
  induction h with
  | zero =>
    rw [Nat.zero_mul]; rintro _ rfl
    exact ⟨0,0,rfl,k.zero,zero_add _⟩
  | succ h ih =>
    rw [Nat.succ_mul]
    rintro _ ⟨a,_,ha,⟨x,y,hx,hy,rfl⟩,rfl⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := ih ha
    refine ⟨_,_,sum_join hu hx,k.add hv hy,?_⟩
    rw [Abel.assoc u,← Abel.assoc x,Abel.comm x v,Abel.assoc v,Abel.assoc u]

end Signed
