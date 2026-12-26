import MinSubgroup

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem periodic_dvd (g : GroupSet K) (s : ∀ x y, A x → K y → A (x+y)) :
    card K ∣ card A := by
  have kp : 0 < card K := card_pos.mpr ⟨0,g.zero⟩
  generalize e : card A = n
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn]; exact Nat.dvd_zero _
    obtain ⟨a,ha⟩ := (card_pos (A := A)).mp (by omega)
    have sa : move K a ⊑ A := by
      rintro _ ⟨y,hy,rfl⟩
      change A (y+a); rw [Abel.comm]; exact s a y ha hy
    have eq := card_diff sa
    rw [move_card,e] at eq
    have st : ∀ x y, diff A (move K a) x → K y → diff A (move K a) (x+y) := by
      intro x y hx hy
      refine ⟨s x y hx.1 hy,fun h => hx.2 (mem_move.mpr ?_)⟩
      have t := g.add (g.neg hy) (mem_move.mp h)
      rw [← Abel.assoc, Abel.comm x y, ← Abel.assoc, neg_add, zero_add] at t
      exact t
    rw [← eq]
    exact Nat.dvd_add (ih _ (by omega) st rfl) (Nat.dvd_refl _)

end Signed
