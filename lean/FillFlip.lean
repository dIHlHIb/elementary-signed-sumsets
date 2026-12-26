import FillStart

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem Filling.flipped (f : Filling A X Y) (a : Y x) :
    Filling A X (join (omitPt Y x) (sing (-x))) := by
  have hx : join X Y x := .inr a
  have sk := (flip f.sk hx).1
  have sub : join X (join (omitPt Y x) (sing (-x))) ⊑
      join (omitPt (join X Y) x) (sing (-x)) := by
    rintro y (v|v|v)
    · exact .inl ⟨.inl v,by rintro rfl; exact f.sep _ v a⟩
    · exact .inl ⟨.inr v.1,v.2⟩
    · exact .inr v
  refine ⟨?_,sk.subset sub,?_,?_⟩
  · rintro y h (u|u)
    · exact f.sep _ h u.1
    · change y = -x at u; subst y; exact f.sk hx (.inl h)
  · intro z v
    rcases sub v with w|w
    · exact f.sub w.1
    · change z = -x at w; subst z; exact sym_neg.mpr (f.sub hx)
  · rw [(flip (f.sk.subset (show Y ⊑ join X Y from fun _ t => .inr t)) a).2,f.size]

end Signed
