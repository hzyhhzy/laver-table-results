import F1PA.RenderTape

/-! Syntax and satisfaction for a template whose binders have already
been assigned individual variable indices. -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {M : Type} [Ops M] {n h : Nat}
open LaverReflection (T N inc exS andS impS negS allS equal member natZ
  addZ mulZ powZ finiteZ)
open LTF.HUGE.Standard.Template
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open F1PA.Sets hiding empty
variable {X : Type} {r : X → X → Prop} {s : Nat → X}
variable {p q i j : T} {P Q : Prop}

def Shows (r : X → X → Prop) (s : Nat → X) (p : T) (P : Prop) :=
  ∃ A : Fm, A.code = ix p ∧ (Holds r s A ↔ P)

namespace Shows

theorem atCode (a : Shows r s p P) {A : Fm} (e : A.code = ix p) :
    Holds r s A ↔ P := by
  obtain ⟨B,c,h⟩ := a
  rw [Fm.code_inj.mp (e.trans c.symm)]
  exact h

theorem change (a : Shows r s p P) (e : P ↔ Q) : Shows r s p Q := by
  obtain ⟨B,c,h⟩ := a
  exact ⟨B,c,h.trans e⟩
theorem neg (a : Shows r s p P) : Shows r s (negS p) (¬P) := by
  obtain ⟨B,c,h⟩ := a
  exact ⟨.neg B,by rw [Fm.code,c]; rfl,not_congr h⟩
theorem imp (a : Shows r s p P) (b : Shows r s q Q) : Shows r s (impS p q) (P → Q) := by
  obtain ⟨B,c,h⟩ := a; obtain ⟨D,d,e⟩ := b
  exact ⟨.imp B D,by rw [Fm.code,c,d]; rfl,imp_congr h e⟩
theorem both (a : Shows r s p P) (b : Shows r s q Q) : Shows r s (andS p q) (P ∧ Q) :=
  (a.imp b.neg).neg.change (by grind)
theorem eq (i j : T) : Shows r s (equal i j) (s (ix i) = s (ix j)) := ⟨.eq _ _,rfl,Iff.rfl⟩
theorem mem (i j : T) : Shows r s (member i j) (r (s (ix i)) (s (ix j))) :=
  ⟨.mem _ _,rfl,Iff.rfl⟩
theorem all {R : X → Prop} (a : ∀ x, Shows r (setAt s (ix i) x) p (R x)) :
    Shows r s (allS i p) (∀ x, R x) := by
  obtain ⟨B,c,_⟩ := a (s 0)
  exact ⟨.all (ix i) B,by rw [Fm.code,c]; rfl,forall_congr' fun x => (a x).atCode c⟩
theorem ex {R : X → Prop} (a : ∀ x, Shows r (setAt s (ix i) x) p (R x)) :
    Shows r s (exS i p) (∃ x, R x) :=
  (all (i:=i) (R:=fun x => ¬R x) (fun x => (a x).neg)).neg.change (by grind)

end Shows

def Built (p : T) := ∃ A : Fm, A.code = ix p
namespace Built
theorem read {t : LaverReflection.Z} (a : View r i s t P) : Built (t i) := by
  obtain ⟨A,c,_⟩ := a; exact ⟨A,c⟩
theorem eq (i j : T) : Built (equal i j) := ⟨.eq _ _,rfl⟩
theorem mem (i j : T) : Built (member i j) := ⟨.mem _ _,rfl⟩
theorem neg (a : Built p) : Built (negS p) := by
  obtain ⟨A,c⟩ := a; exact ⟨.neg A,by rw [Fm.code,c]; rfl⟩
theorem imp (a : Built p) (b : Built q) : Built (impS p q) := by
  obtain ⟨A,c⟩ := a; obtain ⟨B,d⟩ := b; exact ⟨.imp A B,by rw [Fm.code,c,d]; rfl⟩
theorem both (a : Built p) (b : Built q) : Built (andS p q) := (a.imp b.neg).neg
theorem all (i : T) (a : Built p) : Built (allS i p) := by
  obtain ⟨A,c⟩ := a; exact ⟨.all (ix i) A,by rw [Fm.code,c]; rfl⟩
theorem ex (i : T) (a : Built p) : Built (exS i p) := (a.neg.all i).neg
theorem fromSyntax {t : LaverReflection.Z} (a : Syntax.Built i t) : Built (t i) := by
  obtain ⟨_,h⟩ := a; exact read h
theorem nat (i : T) : Built (natZ i (inc i)) :=
  read (view_NatSet (r:=Syntax.R) (s:=Syntax.trivial) (tx:=i) Syntax.top)
theorem guarded (h : Nat) : Built (guard h) := by
  apply both _ (mem _ _)
  exact read (view_NatSet (r:=Syntax.R) (s:=Syntax.trivial) (tx:=N h) Syntax.top.wk)
theorem term (h z : Nat) (t : Term n) : Built (tm h z t) := by
  induction t generalizing z with
  | var j => exact eq _ _
  | num k => exact fromSyntax (Syntax.finite k (a:=N z) Syntax.top)
  | add a b l u =>
    rw [tm,bin]
    apply ex
    apply ex
    apply both (l (z+1))
    apply both (u (z+2))
    exact read (view_Sum (r:=Syntax.R) (s:=Syntax.trivial)
        (i:=inc (inc (inc (N z)))) (tx:=inc (N z)) (ty:=inc (inc (N z))) (tz:=N z) Syntax.top.wk Syntax.top Syntax.top.wk.wk)
  | mul a b l u =>
    rw [tm,bin]
    apply ex
    apply ex
    apply both (l (z+1))
    apply both (u (z+2))
    exact read (view_Times (r:=Syntax.R) (s:=Syntax.trivial)
        (i:=inc (inc (inc (N z)))) (tx:=inc (N z)) (ty:=inc (inc (N z))) (tz:=N z) Syntax.top.wk Syntax.top Syntax.top.wk.wk)
  | pow a b l u =>
    rw [tm,bin]
    apply ex
    apply ex
    apply both (l (z+1))
    apply both (u (z+2))
    exact read (view_Exponent (r:=Syntax.R) (s:=Syntax.trivial)
        (i:=inc (inc (inc (N z)))) (tx:=inc (N z)) (ty:=inc (inc (N z))) (tz:=N z) Syntax.top.wk Syntax.top Syntax.top.wk.wk)

theorem matrix (h : Nat) (p : Matrix n) : Built (mat h p) := by
  induction p generalizing h with
  | eq t u => exact ex _ (ex _ ((term h h t).both ((term h (h+1) u).both (eq _ _))))
  | lt t u => exact ex _ (ex _ ((term h h t).both ((term h (h+1) u).both (mem _ _))))
  | both _ _ a b => exact (a h).both (b h)
  | either _ _ a b => exact ((a h).imp (neg (all _ (eq _ _)))).imp (b h)
  | every t _ a => exact ex _ ((term h (h+1) t).both (all _ ((guarded h).imp (a (h+1)))))
  | some t _ a => exact ex _ ((term h (h+1) t).both (ex _ ((guarded h).both (a (h+1)))))

theorem upper : Built (impS (extra .seg (N 0) (N 1)) shifted) := by
  have h : Syntax.Var (N 1) (N 0) := ⟨by decide,rfl⟩
  exact (read (view_HasSeg (r:=Syntax.R) h)).imp (ex _ ((eq _ _).both
    (ex _ ((nat (N 0)).both (all _ ((guarded 1).imp (matrix 2 inner)))))))

end Built
end
end F1PA.Span
