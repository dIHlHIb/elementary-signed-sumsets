import CodimTwo

namespace Signed
open Classical
variable {G : Type} [Small G] [Zero G] [Add G] [Neg G] [Abel G]
variable {A B C K X Y : Sub G} {x y z : G} {p r t c d : Nat}

theorem complement_plane (hp : Prime p) (el : Elementary G p)
    (k : GroupSet K) (g : GroupSet Y) (s : Y ⊑ K) (size : card K = p*p*card Y) :
    ∃ X, GroupSet X ∧ card X = p*p ∧ independent X Y ∧ plus X Y = K := by
  have py : 0 < card Y := card_pos.mpr ⟨0,g.zero⟩
  have pp := hp.1
  have hpp : 1 < p*p := Nat.lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_left _ (by omega))
  have lt : card Y < card K := by
    rw [size]; simpa using Nat.mul_lt_mul_of_pos_right hpp py
  obtain ⟨u,hu,nu⟩ := outside lt
  obtain ⟨L,l,n,_,_,i,j⟩ := extension hp el g k s hu nu
  obtain ⟨W,w,m,v,e⟩ := complement_line hp el k j.1 j.2.2.1
    (by rw [size,j.2.2.2,Nat.mul_assoc])
  have wl : independent W L := fun x a b => v a ⟨x,0,b,g.zero,Abel.zero _⟩
  have ind : independent (plus W L) Y := by
    rintro _ ⟨x,y,hx,hy,rfl⟩ h
    have f : x = 0 := v hx ⟨-y,x+y,l.neg hy,h,by rw [Abel.comm,undo]⟩
    rw [f,zero_add] at h ⊢
    exact i hy h
  refine ⟨_,group_plus w l,by rw [direct_card w l wl,m,n],ind,?_⟩
  have a : plus (plus W L) Y ⊑ K :=
    plus_in k (plus_in k (fun x hx => by rw [← e]; exact ⟨x,0,hx,j.1.zero,Abel.zero _⟩)
      (fun x hx => j.2.2.1 ⟨x,0,hx,g.zero,Abel.zero _⟩)) s
  exact eq_of_card a (by rw [direct_card (group_plus w l) g ind,direct_card w l wl,m,n,size]
                         exact Nat.le_refl _)

end Signed
