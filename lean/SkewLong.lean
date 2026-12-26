import SymLower

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- Either a single orientation has enough double sums, or collisions allow exact-length
padding on the set of good letters. -/
theorem skew_long (hp : Prime p) (o : card (allOf G) = p^r)
    (hc : 1 ≤ c) (a : c*p^t < card A) (hh : 3 ≤ h) (cp : h*c < p)
    (large : p ≤ p^t) (s : skew A) :
    min (p*p^t) ((h*c+1)*p^t) ≤ card (signed h A) := by
  have hlt := Nat.le_mul_of_pos_right h hc
  have p5 : 5 ≤ p := by
    by_cases e : p = 4
    · rcases hp.2 2 ⟨2,e⟩ with z|z <;> omega
    · omega
  by_cases f : ∀ B, B ⊑ sym A → skew B → card B = card A →
      card (twice B) < (2*c+1)*p^t
  · have q : Hard A p r t c := ⟨hp,o,p5,large,hc,a,s,f⟩
    have := q.good_count
    have := Nat.le_mul_of_pos_left (p^t) hc
    have b : c*p^t < card (goodSet A) := by omega
    apply Nat.le_trans _ (card_mono (q.inclusion hh (by omega)))
    rw [Nat.succ_mul (h*c)]
    apply iterate_growth hp o hc b (k := 1) _ h (by omega)
    rw [one_sum,Nat.one_mul]
    omega
  · apply Nat.le_of_not_gt; intro small
    apply f
    intro B i j e
    apply Nat.lt_of_not_ge; intro u
    have est := after_two hp o hc (A := B) (by omega : c*p^t < card B) (by omega : 2 ≤ h) u
    exact Nat.not_le_of_gt small (Nat.le_trans est (card_mono (skew_legal i j h)))

end Signed
