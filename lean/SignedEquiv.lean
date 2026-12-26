import Decode

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}
variable {l : List G} {m n h : Nat}

/-- Equivalence of the integer and fixed-sign definitions, including zero coefficients and
collisions of signed images. -/
theorem signed_equiv (n : Nat) : integerSums (G := G) n = signed n := by
  funext A y; apply propext
  constructor
  · rintro ⟨w,e,rfl,rfl⟩
    obtain ⟨f,h,u⟩ := pick_signs w e.1
    exact ⟨f,fun x _ => h x,decode w (fun a z v =>
      ⟨a,(e.2 a).mp (List.mem_map.mpr ⟨_,v,rfl⟩),u a z v⟩)⟩
  · rintro ⟨f,s,v⟩
    obtain ⟨l,e⟩ := enumerate A
    have eq : letters l = A := funext fun x => propext (e.2 x)
    have m : sums (img f (letters l)) n y := by rw [eq]; exact v
    obtain ⟨w,h,b,d⟩ := encode f (fun x hx => s x ((e.2 x).mp hx)) m
    exact ⟨w,by rw [h]; exact e,b,d⟩

end Signed
