import F1PA.ComprehendRelativize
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


theorem Sensitive.sealAny {l : List Y} {P : I → (Y → X) → Z → Prop}
    {c : I → X} (d : Sensitive E Γ l P) (v : Γ c) :
    Local E Γ (fun i p => ∀ s, P i s p) := by
  classical
  induction l generalizing I with
  | nil =>
    have e := d (Δ:=Γ) id (fun i _ => c i) (fun _ h => h) (by simp)
    apply e.change
    intro i p
    refine ⟨?_,fun h => h _⟩
    intro q s
    have t := d (Δ:=fun f => ∀ a b, f a = f b) (fun _ : Y → X => i) id
      (by intro x g a b; rfl) (by simp)
    exact (t.congr (fun _ => c i) s (fun _ k => k _ _) p).mp q
  | cons y l ih =>
    let Q := fun (t : I × X) (s : Y → X) p => P t.1 (fun u => if u = y then t.2 else s u) p
    have g : Sensitive E (Up Γ) l Q := by
      intro J Δ a s u m
      apply d (fun j => (a j).1) (fun j w => if w = y then (a j).2 else s j w)
      · exact fun _ h => u _ (.prev h)
      intro z h
      by_cases b : z = y
      · simp only [b,ite_true]
        exact u _ .here
      simp only [b,ite_false]
      exact m _ ((List.mem_cons.mp h).resolve_left b)
    have q := ih g (Up.prev v)
    have w : Local E Γ (fun i p => ∀ x, ∀ s, Q (i,x) s p) := by
      apply Local.all
      exact q
    apply w.change
    intro i p
    constructor
    · intro e s
      have same : (fun u => if u = y then s y else s u) = s := by
        funext u
        split <;> grind
      have a := e (s y) s
      unfold Q at a
      rwa [same] at a
    intro e x s
    exact e _


variable [IsPA M] {i : M}

/-- The parameters of the predicate defining a subrow need not lie in
the old cut. At the first step only the bounding row is fixed. -/
theorem Laws.rows (L : Laws K E) (hi : lt i K.last)
    {P : X → X → X → (Y → X) → Z → Prop} {l : List Y}
    (d : ∀ {I : Type} {Γ : Slots I X} (c s t : I → X) (r : I → Y → X),
      Γ c → Γ s → Γ t → Uses l Γ r → Local E Γ (fun j => P (c j) (s j) (t j) (r j)))
    (b : ∀ s, A.below s (K.y (num 0)) → ∀ t r p, P (K.y (S (num 0))) s t r p)
    (s : X) (hs : A.below s (K.y i)) (t : X) (r : Y → X) (p : Z) :
    P (K.y i) s t r p := by
  have a : ∀ {I : Type} {Γ : Slots I X} (c s : I → X), Γ c → Γ s →
      Local E Γ (fun j p => ∀ t r, P (c j) (s j) t r p) := by
    intro I Γ c s u v
    apply Local.all
    let R := fun j : I × X => fun r p => P (c j.1) (s j.1) j.2 r p
    have q : Sensitive E (Up Γ) l R := by
      intro J Δ f w h m
      exact d _ _ _ w (h _ (.prev u)) (h _ (.prev v)) (h _ .here) m
    exact q.sealAny Up.here
  have e : Local E Two (fun j p => ∀ s, A.below s j.1 → ∀ t r, P j.1 s t r p) := by
    apply Local.all
    exact (Local.low .here (.prev Two.fst)).arr (a _ _ (.prev Two.fst) .here)
  refine L.induct e ?_ hi p s hs t r
  intro q x hx
  have w : ∀ (f : X × X → X), Two f →
      A.h (f (K.y (num 0),x)) = f (K.y (S (num 0)),x) := by
    intro f u
    cases u with
    | fst => exact K.next _ (lt_of_le_of_lt (zero_le _) hi)
    | snd => exact K.fix _ hx
  exact (L.shift (a _ _ Two.fst Two.snd) _ _ w q).mpr (fun t r => b x hx t r _)

end Cut
end
end F1PA.Labels
