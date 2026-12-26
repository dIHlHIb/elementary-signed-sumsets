import PlusMove

namespace Signed
open Classical
variable {G : Type} [Zero G] [Add G] [Neg G]

theorem plus_comm [Abel G] (A B : Sub G) : plus A B = plus B A := by
  funext z; apply propext
  constructor <;> rintro ⟨u,v,hu,hv,rfl⟩ <;> exact ⟨v,u,hv,hu,Abel.comm ..⟩

end Signed
