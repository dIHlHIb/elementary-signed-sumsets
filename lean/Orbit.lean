import ImageLe

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem orbit (hp : Prime p) (o : card (allOf G) = p^r)
    (h : times x p = 0) (ne : x ≠ 0) :
    ∃ L, GroupSet L ∧ L x ∧ card L = p := by
  let L := img (fun i : Fin p => times x i.val) (allOf (Fin p))
  have mem : ∀ i, L (times x i) := fun i =>
    ⟨⟨i%p,Nat.mod_lt _ (by have := hp.1; omega)⟩,trivial,(times_mod h i).symm⟩
  have g : GroupSet L := by
    constructor
    · exact mem 0
    · rintro _ _ ⟨u,_,rfl⟩ ⟨v,_,rfl⟩
      simpa only [times_add] using mem (u.val+v.val)
    · rintro _ ⟨i,_,rfl⟩
      have eq : times x (p-i.val) = -times x i.val := by
        apply cancel (z := times x i.val)
        rw [← times_add,Nat.sub_add_cancel (Nat.le_of_lt i.isLt),h,neg_add]
      exact eq ▸ mem (p-i.val)
  have l : L x := by simpa [times] using mem 1
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  have hi : card L ≤ p := by
    have := image_le (fun i : Fin p => times x i.val) (allOf (Fin p))
    rw [fin_card] at this; exact this
  have dv := group_order g
  rw [o] at dv
  have low := strict_card (show sing 0 ⊑ L by rintro _ rfl; exact g.zero) l ne
  rw [card_sing] at low
  exact ⟨L,g,l,by
    rcases power_split hp dv 0 with u|u
    · have := Nat.eq_one_of_dvd_one u; omega
    · simp only [Nat.pow_zero,Nat.mul_one] at u; omega⟩

end Signed
