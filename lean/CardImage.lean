import CardTrim

namespace Signed
open Classical
variable {G H : Type} {A B : Sub G}

theorem card_img [Small G] (f : G → H) (h : ∀ x y, A x → A y → f x = f y → x = y) :
    card (img f A) = card A := by
  obtain ⟨l,u⟩ := enumerate A
  have e : Enum (img f A) (l.map f) := by
    refine ⟨?_, fun x => by simp [img,u.2]⟩
    have hn := u.1
    have hs : ∀ x, x ∈ l → A x := fun x => (u.2 x).mp
    clear u
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons,List.nodup_cons,List.mem_map]
      refine ⟨?_, ih hl (fun x hx => hs x (by simp [hx]))⟩
      rintro ⟨x,hx,he⟩
      have := h x a (hs x (by simp [hx])) (hs a (by simp)) he
      exact ha (this ▸ hx)
  rw [e.card_eq,u.card_eq,List.length_map]

end Signed
