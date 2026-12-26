import GroupAll

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem subgroup_dvd (g : GroupSet A) (h : GroupSet B) (s : A ⊑ B) : card A ∣ card B :=
  periodic_dvd g fun _ _ x y => h.add x (s y)

end Signed
