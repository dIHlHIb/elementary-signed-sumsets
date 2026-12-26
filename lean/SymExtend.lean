import SubSkew

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem orient (s : skew A) (i : X ⊑ sym A) (h : skew X) :
    ∃ B, X ⊑ B ∧ skew B ∧ B ⊑ sym A ∧ card B = card A := by
  let B := join X (diff A (sym X))
  have sub : B ⊑ sym A := fun _ u => u.elim (fun a => i a) (fun a => .inl a.1)
  have sk : skew B := by
    rintro x (u|u) (v|v)
    · exact h u v
    · exact v.2 (sym_neg.mpr (.inl u))
    · exact u.2 (mem_sym.mpr (.inr v))
    · exact s u.1 v.1
  have eq : sym B = sym A := by
    funext x; apply propext
    have f : ∀ y, A y → sym B y := by
      intro y a
      by_cases v : sym X y
      · rcases mem_sym.mp v with u|u
        · exact .inl (.inl u)
        · exact mem_sym.mpr (.inr (.inl u))
      · exact .inl (.inr ⟨a,v⟩)
    constructor
    · intro hx; exact (mem_sym.mp hx).elim (fun u => sub u) (fun v => sym_neg.mp (sub v))
    · intro hx; exact (mem_sym.mp hx).elim (f x) (fun u => sym_neg.mp (f _ u))
  refine ⟨B,fun _ u => .inl u,sk,sub,?_⟩
  have a := sym_card sk
  rw [eq,sym_card s] at a
  omega

end Signed
