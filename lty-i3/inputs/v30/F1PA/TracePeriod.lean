import F1PA.HighDiagonal
import F1PA.Glue

/-! The exact multiples lemma at a lower cut. No definability in the
outer PA model is necessary. A return set inside ZF suffices. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.A.Model (add mul mul_zero mul_succ mul_one add_comm lt_trichotomy add_left_cancel
  mul_comm le_mul_of_pos_right zero_or_succ lt_asymm lt_add_of_pos_left lt_iff_add zero_lt_succ)
open Machine (Valid)
open LaverReflection (mulZ)

namespace Presentation

theorem return_subset (U : PureZF r) (d o R : X) :
    ∃ D, ∀ u, r u D ↔ r u d ∧ u ≠ o ∧ r u R := by
  apply cut U d (i:=N 3) (s:=setAt (fun _ => o) 2 R)
    (φ:=notZ (eqZ (N 0) (N 1)) ∧ₛ memZ (N 0) (N 2))
  intro x
  exact (View.eq ⟨by decide,rfl⟩ ⟨by decide,rfl⟩).neg.both
    (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)

theorem mismatch (U : PureZF r) (w a R : X) :
    ∃ D, ∀ u, r u D ↔ r u w ∧ ¬ (r u R ↔ ∃ v, r v w ∧ Times r a v u) := by
  let f := inSet (N 1) fun i => mulZ (N 2) i (N 0)
  let m := memZ (N 0) (N 3)
  apply cut U w (i:=N 4) (s:=setAt (setAt (fun _ => w) 2 a) 3 R)
    (φ:=notZ ((m →ₛ f) ∧ₛ (f →ₛ m)))
  intro u
  apply View.neg
  refine View.changeProp ?_ iff_def.symm
  apply View.both
  · apply View.imp (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
    apply View.ex; intro v
    exact (View.mem Slot.top ⟨by decide,rfl⟩).both
      (view_Times ⟨by decide,rfl⟩ Slot.top ⟨by decide,rfl⟩)
  · apply View.imp _ (View.mem ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
    apply View.ex; intro v
    exact (View.mem Slot.top ⟨by decide,rfl⟩).both
      (view_Times ⟨by decide,rfl⟩ Slot.top ⟨by decide,rfl⟩)

variable (A : Presentation r w M) [IsPA M]

omit [IsPA M] in
theorem below_bar {n : M} (x : X) (d : r x (A.bar n)) :
    ∃ t, x = A.bar t ∧ lt t n := by
  have xw := (nice A.U A.omega ((A.omega _).mp (A.mem n))).2.1 _ d
  obtain ⟨t,rfl⟩ := A.full _ xw
  exact ⟨t,rfl,(A.order _ _).mp d⟩

theorem least_positive (R : X) (m : M) (h : ∃ i, Valid m i ∧ r (A.bar i) R) :
    ∃ i, Valid m i ∧ r (A.bar i) R ∧ ∀ b, Valid m b → lt b i → ¬r (A.bar b) R := by
  obtain ⟨D,F⟩ := return_subset A.U (A.bar (S m)) (A.bar (num 0)) R
  have mem (i : M) (u : Valid m i) (g : r (A.bar i) R) : r (A.bar i) D :=
    (F _).mpr ⟨(A.order _ _).mpr (lt_succ.mpr u.2),
      fun e => lt_irrefl _ ((A.inj e) ▸ u.1 : lt (num 0) (num 0 : M)),g⟩
  obtain ⟨j,u,t⟩ := h
  obtain ⟨x,q,small⟩ := foundation A.U (mem _ u t)
  obtain ⟨xw,no,xR⟩ := (F x).mp q
  obtain ⟨i,rfl,b⟩ := A.below_bar _ xw
  have pi : lt (num 0) i := (zero_le i).resolve_right (fun e => no (congrArg A.bar e.symm))
  exact ⟨i,⟨pi,lt_succ.mp b⟩,xR,fun y v l a => small _ ((A.order _ _).mpr l) (mem y v a)⟩

omit [IsPA M] in
theorem mismatch_test {R D : X} {d : M}
    (H : ∀ u, r u D ↔ r u w ∧ ¬ (r u R ↔ ∃ v, r v w ∧ Times r (A.bar d) v u))
    (a : M) : r (A.bar a) D ↔ ¬ (r (A.bar a) R ↔ ∃ q, mul d q = a) := by
  rw [H,and_iff_right (A.mem _)]
  apply not_congr; apply iff_congr Iff.rfl
  constructor
  · rintro ⟨v,vw,q⟩
    obtain ⟨t,rfl⟩ := A.full v vw
    exact ⟨t,A.inj ((A.times _ _ _).mp q).symm⟩
  rintro ⟨q,rfl⟩
  exact ⟨_,A.mem q,(A.times ..).mpr rfl⟩

end Presentation

def ReturnCut (A : Presentation r w M) (m : M) (P : M → Prop) :=
  (∃ R, ∀ a, Valid m a → (r (A.bar a) R ↔ P a)) ∧
  ∀ d a, lt (num 0) d → lt (num 0) a → le (add d a) m → P d → (P (add d a) ↔ P a)

variable [IsPA M]
theorem multiple_step {d a : M} (pd : lt (num 0) d) :
    (∃ q, mul d q = add d a) ↔ ∃ q, mul d q = a := by
  constructor
  · rintro ⟨q,h⟩
    rcases zero_or_succ q with e|⟨t,e⟩
    · rw [e,mul_zero] at h
      have l := lt_of_lt_of_le pd (LTF.A.Model.le_add_right d a)
      rw [←h] at l; exact (lt_irrefl _ l).elim
    · rw [e,mul_succ,add_comm] at h
      exact ⟨_,add_left_cancel h⟩
  rintro ⟨q,rfl⟩
  exact ⟨S q,by rw [mul_succ,add_comm]⟩

theorem ReturnCut.multiples {A : Presentation r w M} {m : M} {P : M → Prop}
    (H : ReturnCut A m P) (p : lt (num 0) m) (top : P m) :
    ∃ d, ∀ a, Valid m a → (P a ↔ ∃ q, mul d q = a) := by
  obtain ⟨⟨R,F⟩,step⟩ := H
  have vm := Valid.top p
  obtain ⟨d,vd,dp,first⟩ := A.least_positive R m ⟨m,vm,(F m vm).mpr top⟩
  have pd := (F _ vd).mp dp
  obtain ⟨B,BF⟩ := Presentation.mismatch A.U w (A.bar d) R
  have bad (a : M) (va : Valid m a) :
      r (A.bar a) B ↔ ¬ (P a ↔ ∃ q, mul d q = a) := by
    rw [A.mismatch_test BF,F _ va]
  refine ⟨d,?_⟩
  intro a va
  apply Classical.byContradiction
  intro h
  obtain ⟨x,vx,bx,minimal⟩ := A.least_positive B m ⟨a,va,(bad a va).mpr h⟩
  apply (bad x vx).mp bx
  rcases lt_trichotomy x d with l|e|l
  · constructor
    · exact fun y => (first _ vx l ((F _ vx).mpr y)).elim
    rintro ⟨q,rfl⟩
    rcases zero_le q with g|g
    · exact (not_lt_of_le (le_mul_of_pos_right _ g) l).elim
    · rw [←g,mul_zero] at l
      have u := vx.1
      rw [←g,mul_zero] at u
      exact (lt_irrefl _ u).elim
  · subst x; exact ⟨fun _ => ⟨_,mul_one _⟩,fun _ => pd⟩
  · obtain ⟨t,e⟩ := lt_iff_add.mp l
    have tx : lt (S t) x := by rw [e]; exact lt_add_of_pos_left vd.1 _
    have vt : Valid m (S t) := ⟨zero_lt_succ _,le_trans (le_of_lt tx) vx.2⟩
    have ih := Classical.byContradiction (fun g => minimal _ vt tx ((bad _ vt).mpr g))
    rw [e,step _ _ vd.1 vt.1 (e ▸ vx.2) pd,multiple_step vd.1]
    exact ih

end
end F1PA.Sets

