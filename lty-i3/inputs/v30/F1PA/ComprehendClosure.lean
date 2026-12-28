import F1PA.ComprehendSpace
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


theorem Local.congr {P : I → Z → Prop} (v : Local E Γ P) (i j : I)
    (h : ∀ x, Γ x → x i = x j) (p : Z) : P i p ↔ P j p := by
  induction v with
  | eq x y | mem x y | low x y => dsimp only; rw [h _ x,h _ y]
  | tri x y z => dsimp only; rw [h _ x,h _ y,h _ z]
  | valid c => dsimp only; rw [h _ c]
  | extra c x y => dsimp only; rw [h _ c,h _ x,h _ y]
  | neg _ d => exact not_congr (d _ _ h)
  | both _ _ d e => exact and_congr (d _ _ h) (e _ _ h)
  | either _ _ d e => exact or_congr (d _ _ h) (e _ _ h)
  | arr _ _ d e => exact imp_congr (d _ _ h) (e _ _ h)
  | iff _ _ d e => exact iff_congr (d _ _ h) (e _ _ h)
  | ex _ d =>
    apply exists_congr
    intro x
    apply d (i,x) (j,x)
    intro y v
    cases v with
    | here => rfl
    | prev v => exact h _ v
  | all _ d =>
    apply forall_congr'
    intro x
    apply d (i,x) (j,x)
    intro y v
    cases v with
    | here => rfl
    | prev v => exact h _ v

theorem Laws.induct (L : Laws K E) [IsPA M] {P : X × X → Z → Prop}
    (v : Local E Two P) (b : ∀ p, P (K.y (num 0),K.y (S (num 0))) p)
    {i : M} (h : lt i K.last) : ∀ p, P (K.y i,K.y (S i)) p := by
  let R := fun j => lt j K.last → ∀ p, P (K.y j,K.y (S j)) p
  have d : Definable R := dp_imp (dp_lt (dt_var 0) (dt_const K.last)) (L.definable v)
  suffices R i from this h
  apply induction_on i d
  · exact fun _ => b
  intro j e z
  have a := lt_trans (lt_succ_self _) z
  have w := L.shiftBlock v _ _ (e a)
  rwa [K.next _ a,K.next _ z] at w

def Sensitive (E : Block A Z) (Γ : Slots I X) (l : List Y)
    (P : I → (Y → X) → Z → Prop) :=
  ∀ {J : Type} {Δ : Slots J X} (a : J → I) (s : J → Y → X), (∀ x, Γ x → Δ (fun j => x (a j))) →
    (∀ y ∈ l, Δ (fun j => s j y)) → Local E Δ (fun j => P (a j) (s j))

theorem Sensitive.seal {l : List Y} {P : I → (Y → X) → Z → Prop}
    {c : I → X} (d : Sensitive E Γ l P) (v : Γ c) :
    Local E Γ (fun i p => ∀ s, (∀ y ∈ l, A.below (s y) (c i)) → P i s p) := by
  classical
  induction l generalizing I with
  | nil =>
    have e := d (Δ:=Γ) id (fun i _ => c i) (fun _ h => h) (by simp)
    apply e.change
    intro i p
    refine ⟨?_,fun h => h _ (by simp)⟩
    intro q s _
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
    have w : Local E Γ (fun i p => ∀ x, A.below x (c i) →
        ∀ s, (∀ z ∈ l, A.below (s z) (c i)) → Q (i,x) s p) := by
      apply Local.all
      exact (Local.low .here (.prev v)).arr q
    apply w.change
    intro i p
    constructor
    · intro e s z
      have same : (fun u => if u = y then s y else s u) = s := by
        funext u
        split <;> grind
      have a := e (s y) (z y (by simp)) s (fun u h => z _ (List.mem_cons_of_mem y h))
      unfold Q at a
      rwa [same] at a
    intro e x hx s b
    apply e
    intro u m
    by_cases a : u = y
    · simp [a,hx]
    simpa [a] using b _ ((List.mem_cons.mp m).resolve_left a)

end Cut
end
end F1PA.Labels
