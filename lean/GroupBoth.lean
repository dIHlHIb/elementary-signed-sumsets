import GroupJoin

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem group_both (g : GroupSet A) (h : GroupSet B) : GroupSet (both A B) :=
  ⟨⟨g.zero,h.zero⟩,fun _ _ a b => ⟨g.add a.1 b.1,h.add a.2 b.2⟩,
    fun _ a => ⟨g.neg a.1,h.neg a.2⟩⟩

end Signed
