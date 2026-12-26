import VectorEta

namespace Signed
open Classical
variable {p r : Nat}

instance vector_small : Small (V p r) := by
  constructor
  induction r with
  | zero =>
    exact ⟨[fun i => Fin.elim0 i],fun x => List.mem_singleton.mpr
      (funext fun i => Fin.elim0 i)⟩
  | succ r ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨t,u⟩ := Small.cover (G := Fin p)
    exact ⟨t.flatMap (fun x => l.map (vc x)),fun v => List.mem_flatMap.mpr
      ⟨v 0,u _,List.mem_map.mpr ⟨_,h _,vc_eta v⟩⟩⟩

end Signed
