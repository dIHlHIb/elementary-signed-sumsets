import ReduceWord

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem word_sums (u : letters l ⊑ A) : sums A l.length (val l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact ⟨val l,a,ih (fun _ h => u (List.mem_cons.mpr (.inr h))),
      u List.mem_cons_self, Abel.comm ..⟩

end Signed
