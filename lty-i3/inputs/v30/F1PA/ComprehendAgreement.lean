import F1PA.ComprehendTests
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}

variable [IsPA M] {i : M}

theorem Laws.agree (L : Laws K E) {P : Formula Y X Z 0} (t : Test E P)
    (hi : lt i K.last) (r : Y → X) (h : ∀ y, A.below (r y) (K.y i))
    (p : Z) (e : E.good (K.y i) p) :
    P r Fin.elim0 (K.y i) p ↔ P r Fin.elim0 (K.y (S i)) p := by
  obtain ⟨l,a⟩ := t.slots
  let Q := fun v : X × X => fun s q => E.good v.1 q →
    (P s Fin.elim0 v.1 q ↔ P s Fin.elim0 v.2 q)
  have d : Sensitive E Two l Q := by
    intro J Δ v s u m
    exact Local.arr (.valid (u _ .fst)) (.iff
      (a s (fun _ => Fin.elim0) _ m (fun j => j.elim0) (u _ .fst))
      (a s (fun _ => Fin.elim0) _ m (fun j => j.elim0) (u _ .snd)))
  have d' := d.seal Two.fst
  refine L.induct d' ?_ hi p r (fun y _ => h y) e
  intro q s hs eq
  let Δ : Slots X X := fun f => f = id ∨ ∃ y ∈ l, f = fun _ => s y
  have w := a (Γ:=Δ) (fun _ => s) (fun _ => Fin.elim0) id
    (fun y hy => Or.inr ⟨y,hy,rfl⟩) (fun j => j.elim0) (Or.inl rfl)
  have k : ∀ f, Δ f → A.h (f (K.y (num 0))) = f (K.y (S (num 0))) := by
    rintro f (rfl|⟨y,hy,rfl⟩)
    · exact K.next _ (lt_of_le_of_lt (zero_le _) hi)
    exact K.fix _ (hs y hy)
  have z := L.shift w _ _ k q
  rw [L.fixed q eq] at z
  exact z
end Cut
end
end F1PA.Labels
