import F1PA.SetIteration

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w : X}

open LaverReflection (inSet addZ mulZ powZ)

theorem induction_set (U : PureZF r) (W : Omega r w) {P : X → Prop}
    (existsSet : ∃ d, ∀ y, r y d ↔ r y w ∧ P y)
    (initial : ∀ o, Empty r o → P o)
    (step : ∀ m n, r m w → Succ r m n → P m → P n) (h : r y w) : P y := by
  obtain ⟨d,hd⟩ := existsSet
  have ind : Ind r d := by
    constructor
    · obtain ⟨o,ho⟩ := empty U w
      exact ⟨_,(hd _).mpr ⟨W.zero U ho,initial _ ho⟩,ho⟩
    · intro m hm
      obtain ⟨mw,pm⟩ := (hd m).mp hm
      obtain ⟨n,s⟩ := succ U m
      exact ⟨_,(hd _).mpr ⟨W.next U mw s,step _ _ mw s pm⟩,s⟩
  exact ((hd _).mp (((W _).mp h) d ind)).2

theorem RecGraph.total (U : PureZF r) (W : Omega r w) {B : X → Prop} {F : X → X → Prop}
    (x : X) (R : T → T → T → Z)
    (v : ∀ {i : T} {s : Nat → X} {a b c : T} {y z : X}, Slot i s a x → Slot i s b y →
      Slot i s c z → View r i s (R a b c) (RecGraph r B F y z))
    (init : ∃ e, r e w ∧ B e)
    (step : ∀ a, r a w → ∃ b, r b w ∧ F a b) (h : r m w) :
    ∃ y, r y w ∧ RecGraph r B F m y := by
  refine induction_set U W (P := fun t => ∃ y, r y w ∧ RecGraph r B F t y) ?_ ?_ ?_ h
  · apply cut U w (s := setAt (fun _ => x) 2 w) (i := N 3)
      (φ := inSet (N 2) (fun z => R (N 1) (N 0) z))
    intro t
    apply View.ex
    intro z
    have ha : Slot (N 3) (setAt (setAt (fun _ => x) 2 w) 0 t) (N 1) x := ⟨by decide,rfl⟩
    have hb : Slot (N 3) (setAt (setAt (fun _ => x) 2 w) 0 t) (N 0) t := ⟨by decide,rfl⟩
    have hc : Slot (N 3) (setAt (setAt (fun _ => x) 2 w) 0 t) (N 2) w := ⟨by decide,rfl⟩
    exact (View.mem Slot.top hc.wk).both (v ha.wk hb.wk Slot.top)
  · intro o ho
    obtain ⟨e,ew,be⟩ := init
    exact ⟨e,ew,RecGraph.start U ho be⟩
  · rintro a b _ s ⟨z,zw,t⟩
    obtain ⟨y,yw,f⟩ := step z zw
    exact ⟨y,yw,t.next U s f⟩

theorem plus_total (U : PureZF r) (W : Omega r w) (hx : r x w) (hy : r y w) :
    ∃ z, r z w ∧ Sum r x y z := by
  apply RecGraph.total U W (B := fun b => x = b) (F := Succ r) x addZ _ ⟨x,hx,rfl⟩ _ hy
  · exact fun ha hb hc => view_Sum ha hb hc
  · intro a aw
    obtain ⟨b,s⟩ := succ U a
    exact ⟨b,W.next U aw s,s⟩

theorem times_total (U : PureZF r) (W : Omega r w) (hx : r x w) (hy : r y w) :
    ∃ z, r z w ∧ Times r x y z := by
  obtain ⟨o,ho⟩ := empty U w
  apply RecGraph.total U W (B := Empty r) (F := fun u v => Sum r u x v) x mulZ _
    ⟨o,W.zero U ho,ho⟩ _ hy
  · exact fun ha hb hc => view_Times ha hb hc
  · exact fun a aw => plus_total U W aw hx

def UnitSet (r : X → X → Prop) (b : X) := ∃ o, Empty r o ∧ Succ r o b

theorem power_total (U : PureZF r) (W : Omega r w) (hx : r x w) (hy : r y w) :
    ∃ z, r z w ∧ Exponent r x y z := by
  obtain ⟨o,ho⟩ := empty U w
  obtain ⟨b,hb⟩ := succ U o
  apply RecGraph.total U W (B := UnitSet r) (F := fun u v => Times r u x v) x powZ _
    ⟨b,W.next U (W.zero U ho) hb,o,ho,hb⟩ _ hy
  · exact fun ha hb hc => view_Exponent ha hb hc
  · exact fun a aw => times_total U W aw hx

theorem Times.unique (U : PureZF r) (W : Omega r w) (hx : r x w) (hy : r y w)
    (h : Times r x y a) (k : Times r x y b) : a = b := by
  refine RecGraph.unique U W ((W _).mp hy) (B := Empty r) (F := fun u v => Sum r u x v)
    (fun _ _ u v => ⟨u.unique U v,W.zero U u⟩) ?_ h k
  intro t u v tw hu hv
  obtain ⟨z,zw,hz⟩ := plus_total U W tw hx
  have eq := hz.unique U W ((W _).mp hx) hu
  exact ⟨hu.unique U W ((W _).mp hx) hv,eq ▸ zw⟩

theorem Exponent.unique (U : PureZF r) (W : Omega r w) (hx : r x w) (hy : r y w)
    (h : Exponent r x y a) (k : Exponent r x y b) : a = b := by
  refine RecGraph.unique U W ((W _).mp hy) (B := UnitSet r) (F := fun u v => Times r u x v)
    ?_ ?_ h k
  · rintro u v ⟨e,he,eu⟩ ⟨f,hf,fv⟩
    have ef := he.unique U hf
    subst f
    exact ⟨eu.unique U fv,W.next U (W.zero U he) eu⟩
  · intro t u v tw hu hv
    obtain ⟨z,zw,hz⟩ := times_total U W tw hx
    have eq := hz.unique U W tw hx hu
    exact ⟨hu.unique U W tw hx hv,eq ▸ zw⟩

end
end F1PA.Sets

