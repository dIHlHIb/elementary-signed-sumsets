import VectorCard

namespace Signed
open Classical
variable {p r : Nat}

instance vector_abel [NeZero p] : Abel (V p r) where
  assoc x y z := by
    funext i; apply Fin.ext
    change (((x i).val+(y i).val)%p + (z i).val)%p =
      ((x i).val+((y i).val+(z i).val)%p)%p
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  comm x y := by
    funext i; apply Fin.ext
    change ((x i).val+(y i).val)%p = ((y i).val+(x i).val)%p
    rw [Nat.add_comm]
  zero x := by
    funext i; apply Fin.ext
    change ((x i).val+0)%p = (x i).val
    exact Nat.mod_eq_of_lt (x i).isLt
  inv x := by
    funext i; apply Fin.ext
    change ((x i).val + ((p-(x i).val)+0)%p)%p = 0
    rw [Nat.add_zero,Nat.add_mod_mod,Nat.add_sub_of_le (Nat.le_of_lt (x i).isLt),Nat.mod_self]

end Signed
