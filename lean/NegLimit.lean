import SumNeg

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem neg_limit (k : GroupSet K) (s : A ⊑ K) (h : Nat) : signed h A ⊑ K :=
  fun _ u => sum_in k (show sym A ⊑ K from fun _ hx =>
    (mem_sym.mp hx).elim (fun e => s e) (fun e => by simpa using k.neg (s e))) h (signed_cap A h u)

end Signed
