import PeriodicDvd

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem group_order (g : GroupSet K) : card K ∣ card (allOf G) :=
  periodic_dvd g fun _ _ _ _ => trivial

end Signed
