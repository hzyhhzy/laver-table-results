import F1PA.TraceSystem
import F1PA.DyadicSize

/-! First-order definitions with mixed set and arithmetic variables.
A predicate consumes only finitely many parameters. It must translate
uniformly across *all* evaluations, including the bound variables. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

abbrev Scope (I X : Type) := (I → X) → Prop

inductive More (Γ : Scope I X) (b : J → X) : (I × J → X) → Prop where
  | this : More Γ b (fun t => b t.2)
  | prev {f : I → X} (h : Γ f) : More Γ b (fun t => f t.1)

def Fits (i : T) (s : I → Nat → X) (f : I → X) := ∃ t, ∀ a, Slot i (s a) t (f a)
def Supplies (i : T) (s : I → Nat → X) (Γ : Scope I X) := ∀ f, Γ f → Fits i s f
def Provides (i : T) (s : I → Nat → X) (L : List X) :=
  ∀ a ∈ L, Fits i s (fun _ => a)

def Local (r : X → X → Prop) (Γ : Scope I X) (P : I → Prop) :=
  ∃ L : List X, ∀ (i : T) (s : I → Nat → X), Supplies i s Γ → Provides i s L →
    ∃ φ : Z, ∀ a, View r i (s a) φ (P a)

def Var (Γ : Scope I X) (f : I → X) :=
  Γ f ∨ ∃ x, f = fun _ => x

variable {i : T} {s : I → Nat → X} {L K : List X}

theorem Provides.left (h : Provides i s (L ++ K)) : Provides i s L :=
  fun a k => h a (List.mem_append_left _ k)
theorem Provides.right (h : Provides i s (L ++ K)) : Provides i s K :=
  fun a k => h a (List.mem_append_right _ k)

theorem Provides.raise (h : Provides i s L) (b : J → X) :
    Provides (LaverReflection.inc i) (fun t : I × J => put (s t.1) i (b t.2)) L := by
  intro a u
  obtain ⟨v,p⟩ := h a u
  exact ⟨v,fun t => (p t.1).wk⟩
theorem Supplies.raise (h : Supplies i s Γ) (b : J → X) :
    Supplies (LaverReflection.inc i) (fun t : I × J => put (s t.1) i (b t.2)) (More Γ b) := by
  intro f v
  cases v with
  | this => exact ⟨i,fun _ => Slot.top⟩
  | prev u =>
    obtain ⟨t,p⟩ := h _ u
    exact ⟨t,fun e => (p e.1).wk⟩

namespace Var
theorem use {f : I → X} (h : Γ f) : Var Γ f := .inl h
theorem const (x : X) : Var Γ (fun _ => x) := .inr ⟨x,rfl⟩
theorem expose {f : I → X} (h : Var Γ f) :
    ∃ L : List X, ∀ (i : T) (s : I → Nat → X), Supplies i s Γ → Provides i s L → Fits i s f := by
  rcases h with u|⟨x,rfl⟩
  · exact ⟨[],fun _ _ k _ => k _ u⟩
  · exact ⟨[x],fun _ _ _ p => p x (by simp)⟩
theorem wk {f : I → X} (h : Var Γ f) {b : J → X} : Var (More Γ b) (fun e => f e.1) := by
  rcases h with u|⟨x,rfl⟩
  · exact use (More.prev u)
  · exact const _
theorem top (b : J → X) : Var (More Γ b) (fun e => b e.2) := use .this
end Var

namespace Local
theorem change (d : Local r Γ P) (h : ∀ i, P i ↔ Q i) : Local r Γ Q := by
  obtain ⟨L,f⟩ := d
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,g⟩ := f i s u p
  exact ⟨φ,fun a => (g a).changeProp (h a)⟩
theorem neg (h : Local r Γ P) : Local r Γ (fun e => ¬ P e) := by
  obtain ⟨L,f⟩ := h
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,g⟩ := f i s u p
  exact ⟨_,fun e => (g e).neg⟩
theorem both (h : Local r Γ P) (q : Local r Γ Q) :
    Local r Γ (fun e => P e ∧ Q e) := by
  obtain ⟨L,f⟩ := h; obtain ⟨K,g⟩ := q
  refine ⟨L ++ K,fun i s u p => ?_⟩
  obtain ⟨φ,d⟩ := f i s u p.left; obtain ⟨ψ,t⟩ := g i s u p.right
  exact ⟨_,fun e => (d e).both (t e)⟩
theorem imp (h : Local r Γ P) (q : Local r Γ Q) :
    Local r Γ (fun e => P e → Q e) := by
  obtain ⟨L,f⟩ := h; obtain ⟨K,g⟩ := q
  refine ⟨L ++ K,fun i s u p => ?_⟩
  obtain ⟨φ,d⟩ := f i s u p.left; obtain ⟨ψ,t⟩ := g i s u p.right
  exact ⟨_,fun e => (d e).imp (t e)⟩
theorem iff (h : Local r Γ P) (q : Local r Γ Q) :
    Local r Γ (fun e => P e ↔ Q e) := by
  obtain ⟨L,f⟩ := h; obtain ⟨K,g⟩ := q
  refine ⟨L ++ K,fun i s u p => ?_⟩
  obtain ⟨φ,d⟩ := f i s u p.left; obtain ⟨ψ,t⟩ := g i s u p.right
  exact ⟨_,fun e => (d e).iff (t e)⟩
theorem either (h : Local r Γ P) (q : Local r Γ Q) :
    Local r Γ (fun e => P e ∨ Q e) := by
  obtain ⟨L,f⟩ := h; obtain ⟨K,g⟩ := q
  refine ⟨L ++ K,fun i s u p => ?_⟩
  obtain ⟨φ,d⟩ := f i s u p.left; obtain ⟨ψ,t⟩ := g i s u p.right
  exact ⟨_,fun e => (d e).either (t e)⟩

theorem all {R : I → X → Prop}
    (d : Local r (More Γ id) (fun e => R e.1 e.2)) : Local r Γ (fun e => ∀ x, R e x) := by
  obtain ⟨L,f⟩ := d
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,h⟩ := f _ _ (u.raise id) (p.raise id)
  exact ⟨allZ (fun _ => φ),fun a => View.all (fun x => h (a,x))⟩
theorem ex {R : I → X → Prop}
    (d : Local r (More Γ id) (fun e => R e.1 e.2)) : Local r Γ (fun e => ∃ x, R e x) := by
  obtain ⟨L,f⟩ := d
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,h⟩ := f _ _ (u.raise id) (p.raise id)
  exact ⟨exZ (fun _ => φ),fun a => View.ex (fun x => h (a,x))⟩

variable [Ops M] (A : Presentation r w M)
theorem forallM {R : I → M → Prop}
    (d : Local r (More Γ A.bar) (fun e => R e.1 e.2)) : Local r Γ (fun e => ∀ x, R e x) := by
  obtain ⟨L,f⟩ := d
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,h⟩ := f _ _ (u.raise A.bar) (p.raise A.bar)
  exact ⟨allZ (fun a => LaverReflection.joinZ LaverReflection.impS (LaverReflection.natZ a) φ),
    fun a => A.universal (t:=fun _ => φ) (fun x => h (a,x))⟩
theorem existsM {R : I → M → Prop}
    (d : Local r (More Γ A.bar) (fun e => R e.1 e.2)) : Local r Γ (fun e => ∃ x, R e x) := by
  obtain ⟨L,f⟩ := d
  refine ⟨L,fun i s u p => ?_⟩
  obtain ⟨φ,h⟩ := f _ _ (u.raise A.bar) (p.raise A.bar)
  exact ⟨Presentation.someNat (fun _ => φ),fun a => A.existential (t:=fun _ => φ) (fun x => h (a,x))⟩
end Local
end
end F1PA.Sets

