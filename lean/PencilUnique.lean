import Gap

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem pencil_unique (hp : Prime p) (g : GroupSet A) (u : pencil p K A X)
    (v : pencil p K A Y) (hx : X x) (hy : Y x) (e : ¬ A x) : X = Y := by
  have f := group_both u.1 v.1
  have ax : A ⊑ both X Y := fun _ a => ⟨u.2.1 a,v.2.1 a⟩
  have bx : both X Y ⊑ X := fun _ h => h.1
  have byy : both X Y ⊑ Y := fun _ h => h.2
  have d := subgroup_dvd f u.1 bx
  rw [u.2.2.2] at d
  have eq := order_gap hp (subgroup_dvd g f ax) d (strict_card ax ⟨hx,hy⟩ e)
  exact (eq_of_card bx (by simp [eq,u.2.2.2])).symm.trans (eq_of_card byy (by simp [eq,v.2.2.2]))

end Signed
