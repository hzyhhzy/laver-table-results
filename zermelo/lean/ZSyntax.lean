import ZCertify
import Evaluation
import ZDigit
/-! One first-order domain. Numbers are projected by coord and are included
    as exactly the bottom-cell objects. Cells are represented by occupants. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {P Q : Dom}

inductive Rel where
  | line | earlier | base | eqN | ltN | field (f : Field)
def plain {w : Frame} (r : Rel) (x y : Obj w) : Prop :=
  match r with
  | .line => cell x = cell y
  | .earlier => Under (cell x) (cell y)
  | .base => cell x = []
  | .eqN => coord x = coord y
  | .ltN => coord x < coord y
  | .field f => f.has (coord x) (coord y)

theorem plain_move {w : Frame} (r : Rel) (x y : Obj w) (j : w.s.M) :
    plain r (send j x) (send j y) ↔ plain r x y := by
  cases r with
  | line => exact ⟨shift_inj j,congrArg (shift j)⟩
  | earlier => exact ⟨under_reflect j,fun h => h.act j⟩
  | base => exact ⟨shift_inj (c:=cell x) (d:=[]) j,congrArg (shift j)⟩
  | eqN | ltN | field => rfl

theorem plain_same {w : Frame} (r : Rel) {x y z u : Obj w} (h : LEq x y) (k : LEq z u) :
    plain r x z ↔ plain r y u := by
  unfold plain
  rw [h.cellEq,k.cellEq,h.coordEq,k.coordEq]

def basic (r : Rel) : Signs (Lab ⋄ Lab) :=
  ⟨pureT (fun _ v => plain r v.1 v.2) (fun _ j v => plain_move r v.1 v.2 j),
   pureT (fun _ v => ¬ plain r v.1 v.2) (fun _ j v => not_congr (plain_move r v.1 v.2 j))⟩

inductive Syn where
  | rel (r : Rel) (x y : Nat)
  | edge (x y : Nat)
  | flip (a : Syn)
  | both (a b : Syn)
  | some (a : Syn)

def push {α : Type _} (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | i+1 => v i
def raise (ρ : Nat → Nat) := push 0 (fun i => ρ i+1)
def Syn.rename (ρ : Nat → Nat) : Syn → Syn
  | .rel r x y => .rel r (ρ x) (ρ y)
  | .edge x y => .edge (ρ x) (ρ y)
  | .flip a => .flip (a.rename ρ)
  | .both a b => .both (a.rename ρ) (b.rename ρ)
  | .some a => .some (a.rename (raise ρ))

def plug (i : Nat) := push i id

def Syn.depth : Syn → Nat
  | .rel .. | .edge .. => 0
  | .flip a | .some a => a.depth+1
  | .both a b => max a.depth b.depth+1
def Syn.width : Syn → Nat
  | .rel _ x y | .edge x y => max x y+1
  | .flip a => a.width
  | .both a b => max a.width b.width
  | .some a => a.width-1
@[simp] theorem Syn.depth_rename (a : Syn) (ρ : Nat → Nat) : (a.rename ρ).depth = a.depth := by
  induction a generalizing ρ <;> simp_all [depth,rename]

abbrev Assign (P : Dom) := Nat → Map P Lab
def expand (v : Assign P) : Assign (P ⋄ Lab) :=
  push (snd P Lab) (fun i => (v i).comp (fst P Lab))
def evalS : {P : Dom} → Syn → Assign P → Signs P
  | _,.rel r x y,v => (basic r).sub ((v x).pair (v y))
  | _,.edge x y,v => edgeSides.sub ((v x).pair (v y))
  | _,.flip a,v => (evalS a v).flip
  | _,.both a b,v => (evalS a v).meet (evalS b v)
  | _,.some a,v => (evalS a (expand v)).some guardTy

theorem eval_ren (a : Syn) (ρ : Nat → Nat) (v : Assign P) (u : Assign Q)
    (f : Map Q P) (eq : ∀ i, i < a.width → ∀ w p, (u (ρ i)).f w p = (v i).f w (f.f w p)) :
    evalS (a.rename ρ) u = (evalS a v).sub f := by
  induction a generalizing P Q ρ with
  | rel r i k | edge i k =>
    simp only [Syn.width] at eq
    simp only [Syn.rename,evalS,Signs.sub]
    congr 1 <;> refine Ty.extensional rfl ?_ <;> intro w p t <;>
      simp only [Ty.sub,Map.pair,eq i (by omega),eq k (by omega)] <;> rfl
  | flip a ih =>
    simp only [Syn.rename,evalS,ih ρ v u f eq]; rfl
  | both a b l r =>
    simp only [Syn.width] at eq
    rw [Syn.rename,evalS,evalS,
      l ρ v u f (fun i h => eq i (by omega)),r ρ v u f (fun i h => eq i (by omega)),
      Signs.sub_meet]
  | some a ih =>
    rw [Syn.rename,evalS,evalS,Signs.sub_some]
    rw [ih (raise ρ) (expand v) (expand u) (f.lift Lab)]
    intro i hi w p
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Syn.width] at eq
      exact eq i (by omega) w p.1

@[simp] theorem Syn.ren_id (a : Syn) : a.rename id = a := by
  have h : raise id = id := by funext i;cases i <;> rfl
  induction a <;> simp_all only [rename,id]

theorem eval_sub (a : Syn) (v : Assign P) (u : Assign Q) (f : Map Q P)
    (eq : ∀ i, i < a.width → ∀ w p, (u i).f w p = (v i).f w (f.f w p)) :
    evalS a u = (evalS a v).sub f := by
  have h := eval_ren a id v u f eq
  rwa [Syn.ren_id] at h

def Adequate (G : Ty P) (v : Assign P) : Prop :=
  ∀ i w p t, G.holds w p t → guardTy.holds w ((v i).f w p) t
theorem Adequate.expandA {G : Ty P} {v : Assign P} (a : Adequate G v) :
    Adequate (guarded G guardTy) (expand v) := by
  rintro (_|i) w p t d
  · exact d.2
  · exact a i w _ _ d.1

theorem eval_good {G : Ty P} (v : Assign P) (ok : Adequate G v) (a : Syn) :
    Signs.Good G (evalS a v) := by
  induction a generalizing P with
  | rel r x y =>
    constructor
    · intro h
      obtain ⟨w,_,Y,p,_,hc,_⟩ := h 0
      exact hc.2.2 hc.2.1
    · intro h
      apply h.clash 2
      intro w hw p t _ _ d
      by_cases u : plain r ((v x).f w p) ((v y).f w p)
      · exact ⟨_,hw,Ty.close (A:=(evalS (.rel r x y) v).a) d.2.1 u⟩
      · exact ⟨_,hw,Ty.close (A:=(evalS (.rel r x y) v).b) d.2.2 u⟩
  | edge x y =>
    exact edgeGood (v x) (v y) (fun w p t h => ⟨ok x w p t h,(ok y w p t h).2⟩)
  | flip _ ih => exact (ih v ok).flip
  | both _ _ l r => exact (l v ok).meet (r v ok)
  | some _ ih => exact (ih (expand v) ok.expandA).some

def Relate (v : Assign P) (w : Frame) (p q : El P w) :=
  ∀ i, LEq ((v i).f w p) ((v i).f w q)
variable {w : Frame} {p q : El P w} {v : Assign P}
theorem Relate.go (h : Relate v w p q) (j : w.s.M) :
    Relate v w ((P w).go j p) ((P w).go j q) := by
  intro i
  rw [Map.act,Map.act]
  exact (h i).act j
theorem Relate.push (h : Relate v w p q) {x y : Obj w} (l : LEq x y) :
    Relate (expand v) w (p,x) (q,y) := by
  intro i; cases i
  · exact l
  · exact h _
def Positive (v : Assign P) (T : Ty P) :=
  ∀ w p q t, Relate v w p q → T.holds w p t → T.holds w q t

theorem eval_pos (a : Syn) (v : Assign P) :
    Positive v (evalS a v).a ∧ Positive v (evalS a v).b := by
  induction a generalizing P with
  | rel r i k =>
    exact ⟨fun _ _ _ _ h => (plain_same r (h i) (h k)).mp,
      fun _ _ _ _ h => (not_congr (plain_same r (h i) (h k))).mp⟩
  | edge i k =>
    have h (b) : Positive v ((atom b).sub ((v i).pair (v k))) :=
      fun _ _ _ _ a u => (a i).read (Read.mono u (a k))
    exact ⟨h true,h false⟩
  | flip _ ih => exact ⟨(ih v).2,(ih v).1⟩
  | both _ _ ia ib =>
    constructor
    · intro w p q t h hv j k
      apply hv j
      intro l pair
      have h' := (h.go j).go l
      exact k l ⟨(ia v).1 _ _ _ _ h' pair.1,(ib v).1 _ _ _ _ h' pair.2⟩
    · intro w p q t h hv j k
      exact hv j ⟨fun l u => k.1 l ((ia v).2 _ _ _ _ ((h.go j).go l) u),
                    fun l u => k.2 l ((ib v).2 _ _ _ _ ((h.go j).go l) u)⟩
  | some _ ih =>
    constructor
    · intro w p q t h hv j k
      apply hv j
      intro l x hx r
      exact k l x hx ⟨r.1,(ih (expand v)).1 _ _ _ _ (((h.go j).go l).push (LEq.refl x)) r.2⟩
    · intro w p q t h hv j x hx r
      apply hv j x hx
      exact ⟨r.1,fun l b => r.2 l ((ih (expand v)).2 _ _ _ _
        (((h.go j).push (LEq.refl x)).go l) b)⟩

theorem formula_varies (a : Syn) (v : Assign P) : Varies (evalS a (expand v)) := by
  intro b w p x y t h
  have e : Relate (expand v) w (p,x) (p,y) :=
    Relate.push (v:=v) (fun i => LEq.refl _) h
  cases b
  · exact (eval_pos a (expand v)).2 w _ _ t e
  · exact (eval_pos a (expand v)).1 w _ _ t e
end Zerm
