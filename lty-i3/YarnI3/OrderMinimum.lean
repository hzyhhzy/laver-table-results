import YarnI3.DefiniteRecursion
import F1PA.CutOmega

/-! The internal least-element and no-infinite-descent definitions of a well-order on a subdomain of omega agree, in pure ZF. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Absoluteness
open LTF.A.Model (Ops IsPA num S lt le)
variable {I : Type} {Γ : Scope I X} {u v t : I → X}
  {D : YarnI3.Presentation} {w d b c x y z f g h p q a : X}

def Minimum (D : YarnI3.Presentation) (r : X → X → Prop) : Prop :=
  ∀ d, (∀ x, r x d → D.Dom r x) → (∃ x, r x d) →
    ∃ y, r y d ∧ ∀ z, r z d → ¬ D.Less r z y

def Pick (D : YarnI3.Presentation) (r : X → X → Prop) (d x y : X) : Prop :=
  r y d ∧ D.Less r y x ∧ ∀ z, r z y → r z d → ¬D.Less r z x

theorem pick_def (D : YarnI3.Presentation) (d : X) : Binary r (Pick D r d) := by
  intro I Γ x y a b
  unfold Pick
  apply Local.both (Local.mem b (.const _))
  apply Local.both (loc_less D b a)
  apply Local.all
  apply Local.imp (Local.mem (Var.top id) b.wk)
  exact (Local.mem (Var.top id) (Var.const d)).imp (loc_less D (Var.top id) a.wk).neg

theorem pick_unique (U : PureZF r) (W : Omega r w) (m : ∀ x, r x d → D.Dom r x)
    (p : Pick D r d x y) (q : Pick D r d x z) : y = z := by
  have o := F1PA.Labels.Arena.Interpretation.Full.omega_ord U W
  rcases o.2.2 y ((W _).mpr (m _ p.1).1) z ((W _).mpr (m _ q.1).1) with h|h|h
  · exact (q.2.2 y h p.1 p.2.1).elim
  · exact h
  exact (p.2.2 z h q.1 q.2.1).elim

theorem pick_exists (U : PureZF r) (m : ∃ z, r z d ∧ D.Less r z x) :
    ∃ y, Pick D r d x y := by
  have l : Local r (Root id) (fun z => D.Less r z x) :=
    loc_less D (Var.root id) (Var.const x)
  obtain ⟨b,h⟩ := l.set U d
  obtain ⟨z,q⟩ := m
  obtain ⟨y,t,f⟩ := foundation U ((h _).mpr q)
  obtain ⟨p,k⟩ := (h _).mp t
  exact ⟨y,p,k,fun z a g u => f z a ((h z).mpr ⟨g,u⟩)⟩

theorem minimum (U : PureZF r) (p : D.WellOrderedIn r) : Minimum D r := by
  rintro d m ⟨x,h⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨w,W⟩ := omega_exists U x
  have step (y) (t : r y d) : ∃ z, Pick D r d y z ∧ ∀ u, Pick D r d y u → u = z := by
    obtain ⟨z,a⟩ := pick_exists (D:=D) (d:=d) (x:=y) U (by
      apply Classical.byContradiction
      intro e
      exact bad ⟨y,t,fun v c q => e ⟨v,c,q⟩⟩)
    exact ⟨z,a,fun _ b => pick_unique U W m b a⟩
  obtain ⟨f,F,g⟩ := Binary.trajectory (pick_def D d) U W h step (fun _ _ _ q => q.1)
  apply p.2
  refine ⟨w,f,W,⟨F.1,fun i y q => (W _).mpr (m _ (F.2 i y q)).1⟩,?_⟩
  intro i q
  obtain ⟨k,x,y,s,t,r,l⟩ := g i q
  exact ⟨k,x,y,s,t,r,m _ (F.2 _ _ t),m _ l.1,l.2.1⟩

theorem of_minimum (U : PureZF r) (p : D.LinearIn r) (q : Minimum D r) :
    D.WellOrderedIn r := by
  refine ⟨p,?_⟩
  rintro ⟨w,f,W,F,g⟩
  have l : Local r (Root id) (fun x => ∃ i, At r f i x) := by
    apply Local.ex
    exact Local.at_ (.const f) (Var.top id) (Var.root id).wk
  obtain ⟨d,t⟩ := l.set U w
  have mem {i x} (e : At r f i x) : r x d := (t _).mpr ⟨F.2 _ _ e,i,e⟩
  have dom (x) (h : r x d) : D.Dom r x := by
    obtain ⟨_,i,a⟩ := (t _).mp h
    obtain ⟨k,y,z,_,b,_,s,_⟩ := g i (F.1.dom a)
    exact (F.1.unique b a) ▸ s
  obtain ⟨o,e⟩ := F1PA.Sets.empty U w
  obtain ⟨x,a⟩ := F.1.get (W.zero U e)
  obtain ⟨y,h,u⟩ := q d dom ⟨x,mem a⟩
  obtain ⟨_,i,v⟩ := (t _).mp h
  obtain ⟨k,x,z,_,b,c,_,_,s⟩ := g i (F.1.dom v)
  exact u z (mem c) ((F.1.unique b v) ▸ s)

theorem well_iff (U : PureZF r) :
    D.WellOrderedIn r ↔ D.LinearIn r ∧ Minimum D r :=
  ⟨fun h => ⟨h.1,minimum U h⟩,fun h => of_minimum U h.1 h.2⟩

end Absoluteness

end
end YarnI3
