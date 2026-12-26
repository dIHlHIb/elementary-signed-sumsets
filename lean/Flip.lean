import OmitCard

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem flip (s : skew A) (a : A x) :
    skew (join (omitPt A x) (sing (-x))) ∧
    card (join (omitPt A x) (sing (-x))) = card A := by
  have u : ¬ A (-x) := s a
  constructor
  · rintro y (v|v) (w|w)
    · exact s v.1 w.1
    · have e : y = x := by simpa using congrArg Neg.neg (show -y = -x from w)
      exact v.2 e
    · change y = -x at v; subst y
      exact w.2 (neg_neg _)
    · change y = -x at v; subst y
      exact u (by rw [← (show - -x = -x from w),neg_neg]; exact a)
  · rw [card_join,card_sing,omit_card a]
    rintro _ h rfl; exact u h.1

end Signed
