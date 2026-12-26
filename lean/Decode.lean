import SumTimes

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

theorem decode (w : List (G × Int)) (h : ∀ a z, (a,z) ∈ w → A (signAt a z)) :
    sums A (norm w) (linear w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨a,z⟩ := b
    exact sum_join (sum_times (h a z List.mem_cons_self) z.natAbs)
      (ih fun x k u => h x k (List.mem_cons.mpr (.inr u)))

end Signed
