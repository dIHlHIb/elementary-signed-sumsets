import ThreeRows

namespace Signed
theorem tot_le {a b : Nat → Nat} {m n : Nat} (mn : m ≤ n)
    (h : ∀ i, i < m → a i ≤ b i) : tot a m ≤ tot b n := by
  have aux : tot a m ≤ tot b m := by
    clear mn
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      rw [tot.eq_2 a, tot.eq_2 b]
      exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h m (by omega))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mn
  rw [tot_add]
  omega

end Signed
