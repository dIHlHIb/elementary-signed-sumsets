import CleanSkew

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- After cancellation, start from a varied word, replace one good letter, or start with a
legal zero of length four. Then restore two letters per step. -/
theorem Hard.pad (q : Hard A p r t c) (u : letters l ⊑ goodSet A) (cl : clean (letters l))
    (n : Nat) (sz : l.length+2*n < p) (lo : 3 ≤ l.length+2*n) :
    signed (l.length+2*n) A (val l) := by
  have s : letters l ⊑ sym A := fun _ h => (u h).1
  have sk := clean_skew q.askew s cl
  cases n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact skew_legal s sk _ (word_sums (fun _ h => h))
  | succ n =>
    by_cases v : varied l
    · exact q.run ⟨s,sk,v⟩ _ sz
    cases l with
    | nil =>
      have m := q.good_count
      have := q.many
      have := q.big
      have := q.five
      have := Nat.le_mul_of_pos_left (p^t) q.pos
      obtain ⟨x,hx⟩ := (card_pos (A := goodSet A)).mp (by omega)
      obtain ⟨w,le,e,r⟩ := zero_start hx
      simp only [List.length_nil,val] at lo sz ⊢
      have b := q.run r (n-1) (by omega)
      rwa [e,show w.length+2*(n-1) = 0+2*(n+1) by omega] at b
    | cons a l =>
      have ha : letters (a::l) a := List.mem_cons_self
      obtain ⟨B,i,j,k,fst,t⟩ := (u ha).2
      have f : fits A (letters (a::l)) a := by
        refine ⟨B,i,j,k,?_,t⟩
        intro y hy
        exact fst (show sing a y from byContradiction fun ne => v ⟨y,a,hy,ha,ne⟩)
      obtain ⟨w,le,e,r⟩ := replace_word ha f
      have b := q.run r n (by omega)
      rwa [e,show w.length+2*n = (a::l).length+2*(n+1) by omega] at b

end Signed
