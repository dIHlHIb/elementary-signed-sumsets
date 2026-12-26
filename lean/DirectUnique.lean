import SubgroupDvd

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem direct_unique (g : GroupSet A) (h : GroupSet B) (i : independent A B)
    {u v : G} (hx : A x) (hy : B y) (hu : A u) (hv : B v) (e : x+y = u+v) : x = u := by
  have eq : x + -u = v + -y := by
    apply cancel (z := y)
    rw [redo, Abel.assoc, Abel.comm (-u), ← Abel.assoc,e, Abel.comm u,undo]
  have f : x + -u = 0 := i (g.add hx (g.neg hu)) (eq.symm ▸ h.add hv (h.neg hy))
  exact cancel (z := -u) (f.trans (Abel.inv u).symm)

end Signed
