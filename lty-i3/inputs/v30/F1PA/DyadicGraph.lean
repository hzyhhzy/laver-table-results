import F1PA.TraceGenerator

/-! Extract the entries at 1,2,4,... from any coded list of critical
points by a single set-theoretic formula. The same formula works at
every height, including nonstandard widths. -/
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

open LTF.A.Model (two_pow_pos pow_lt_pow_two pow_le_pow_two lt_trichotomy zero_lt_succ)
open Machine (size Valid Power Look)
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LaverReflection (powZ iffS)
variable {d q R W θ U : X}

def PowerEntry (r : X → X → Prop) (q d R e : X) :=
  ∃ i, r i d ∧ ∃ y, OP r q i y ∧ ∃ a, Exponent r e i a ∧ At r R a y
def PowerGraph (r : X → X → Prop) (g d R e : X) :=
  ∀ q, r q g ↔ PowerEntry r q d R e
def Selected (r : X → X → Prop) (g W e : X) :=
  ∃ d R, At r W d R ∧ PowerGraph r g d R e

def powerEntryZ (q d R e : T) : Z :=
  inSet d fun i => exZ fun y => LaverReflection.ordered q i y ∧ₛ
    exZ fun a => powZ e i a ∧ₛ atZ R a y
def selectedZ (g W e : T) : Z :=
  exZ fun d => exZ fun R => atZ W d R ∧ₛ
    allZ fun q => joinZ iffS (memZ q g) (powerEntryZ q d R e)

theorem view_powerEntry {i tq td tR te : T} (hq : Slot i s tq q)
    (hd : Slot i s td d) (hR : Slot i s tR R) (he : Slot i s te e) :
    View r i s (powerEntryZ tq td tR te) (PowerEntry r q d R e) := by
  apply View.ex; intro a
  apply View.both (View.mem Slot.top hd.wk)
  apply View.ex; intro y
  apply View.both (view_OP hq.wk.wk Slot.top.wk Slot.top)
  apply View.ex; intro z
  exact (view_Exponent he.wk.wk.wk Slot.top.wk.wk Slot.top).both
    (view_At hR.wk.wk.wk Slot.top Slot.top.wk)

theorem selected_def (r : X → X → Prop) (W e : X) :
    ∃ (φ : Fm) (ρ : Nat → X), ∀ g, Holds r (setAt ρ 0 g) φ ↔ Selected r g W e := by
  let ρ := setAt (fun _ => W) 2 e
  have v (g : X) : View r (N 3) (setAt ρ 0 g)
      (selectedZ (N 0) (N 1) (N 2)) (Selected r g W e) := by
    apply View.ex; intro d; apply View.ex; intro R
    apply View.both (view_At ⟨by decide,rfl⟩ Slot.top.wk Slot.top)
    apply View.all; intro q
    apply View.iff (View.mem Slot.top ⟨by decide,rfl⟩)
    exact view_powerEntry Slot.top Slot.top.wk.wk Slot.top.wk ⟨by decide,rfl⟩
  obtain ⟨φ,c,_⟩ := v W
  exact ⟨φ,ρ,fun g => (v g).atForm c⟩

structure Points (A : Presentation r w M) (n : M) (R : X) (cp : M → X) : Prop where
  read : ∀ a, Valid (size n) a → ∀ y, At r R (A.bar a) y ↔ y = cp a

namespace Points
variable {A : Presentation r w M} {n : M} {cp : M → X} [IsPA M]
    (D : Points A n R cp)
include D

theorem entry (q : X) :
    PowerEntry r q (A.bar n) R (A.bar (num 2)) ↔
      ∃ i, lt i n ∧ OP r q (A.bar i) (cp (size i)) := by
  constructor
  · rintro ⟨a,an,y,op,b,p,s⟩
    obtain ⟨i,rfl,u⟩ := A.below_bar _ an
    have h := (A.power _ _ _).mp p
    subst b
    have t := (D.read (size i) ⟨two_pow_pos _,pow_le_pow_two (le_of_lt u)⟩ y).mp s
    subst y
    exact ⟨i,u,op⟩
  · rintro ⟨i,u,op⟩
    exact ⟨_,(A.order _ _).mpr u,_,op,_,(A.power (num 2) i _).mpr rfl,
      (D.read (size i) ⟨two_pow_pos _,pow_le_pow_two (le_of_lt u)⟩ _).mpr rfl⟩

theorem collect (l : X) (wl : r w l) (tr : Trans r l) (inside : ∀ i, lt i n → r (cp (size i)) l) :
    ∃ g, PowerGraph r g (A.bar n) R (A.bar (num 2)) := by
  obtain ⟨B,P⟩ := pair_space A.U l
  obtain ⟨g,G⟩ := cut A.U B (i:=N 4)
    (s:=setAt (setAt (fun _ => A.bar n) 2 R) 3 (A.bar (num 2)))
    (P:=fun q => PowerEntry r q (A.bar n) R (A.bar (num 2)))
    (φ:=powerEntryZ (N 0) (N 1) (N 2) (N 3))
    (fun _ => view_powerEntry ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
  refine ⟨g,fun q => (G q).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨i,u,op⟩ := (D.entry _).mp h
  exact P _ _ _ (tr _ wl _ (A.mem i)) (inside i u) op

theorem at_power (G : PowerGraph r g (A.bar n) R (A.bar (num 2))) {i : M} (u : lt i n) :
    At r g (A.bar i) (cp (size i)) := by
  obtain ⟨q,p⟩ := ordered A.U (A.bar i) (cp (size i))
  exact ⟨_,(G _).mpr ((D.entry _).mpr ⟨i,u,p⟩),p⟩

theorem function (G : PowerGraph r g (A.bar n) R (A.bar (num 2))) : Fn r g (A.bar n) := by
  constructor
  · intro q h
    obtain ⟨i,u,op⟩ := (D.entry _).mp ((G q).mp h)
    exact ⟨_,(A.order _ _).mpr u,_,op⟩
  · intro x h
    obtain ⟨i,rfl,u⟩ := A.below_bar _ h
    refine ⟨_,D.at_power G u,?_⟩
    rintro y ⟨q,hq,op⟩
    obtain ⟨b,v,p⟩ := (D.entry _).mp ((G _).mp hq)
    obtain ⟨e,d⟩ := p.inj op
    have t := A.inj e
    subst b
    exact d

omit [IsPA M] in
theorem return_set (b : X) :
    ∃ B, ∀ a, Valid (size n) a → (r (A.bar a) B ↔ ¬ r (cp a) b) := by
  obtain ⟨B,H⟩ := cut A.U w (i:=N 3) (s:=setAt (fun _ => R) 2 b)
    (P:=fun x => ∃ y, At r R x y ∧ ¬r y b)
    (φ:=exZ fun y => atZ (N 1) (N 0) y ∧ₛ notZ (memZ y (N 2)))
    (by
      intro x; apply View.ex; intro y
      exact (view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top).both
        (View.mem Slot.top ⟨by decide,rfl⟩).neg)
  refine ⟨B,fun a va => ?_⟩
  simp only [H,and_iff_right (A.mem a),D.read a va,exists_eq_left]

end Points
end
end F1PA.Sets

