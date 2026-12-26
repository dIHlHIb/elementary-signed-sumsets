import AtomMove

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K : Sub G} {x y z : G}
variable {X Y : Sub G} {d : Nat}

/-- Negate the exterior of a fragment to get a second fragment. -/
theorem Atom.half (h : Atom K A X d) (g : GroupSet K) (s : A ⊑ K) :
    card X + card (plus A X) ≤ card K := by
  let T := diff K (plus A X)
  have ⟨hs,hp,hc⟩ := h.ok
  have ct : card T + card (plus A X) = card K := card_diff (plus_in g s hs)
  have rt : card (rev T) = card T := rev_card _
  have sub : rev T ⊑ K := by
    rintro _ ⟨t,ht,rfl⟩
    exact g.neg ht.1
  have bd : plus A (rev T) ⊑ diff K (rev X) := by
    intro z hz
    refine ⟨plus_in g s sub hz, ?_⟩
    rcases hz with ⟨u,_,hu,⟨t,ht,rfl⟩,rfl⟩
    rintro ⟨v,hv,he⟩
    apply ht.2
    refine ⟨u,v,hu,hv,?_⟩
    change -v = u + -t at he
    have eu : u = -v + t := by rw [he,redo]
    rw [eu,Abel.comm (-v),Abel.assoc,neg_add,Abel.zero]
  have rx : rev X ⊑ K := by
    rintro _ ⟨u,hu,rfl⟩
    exact g.neg (hs hu)
  have eq := card_diff rx
  rw [rev_card] at eq
  have := card_mono bd
  have hh := h.size
  have := h.least (rev T) ⟨sub,by omega,by omega⟩ (by omega)
  omega

end Signed
