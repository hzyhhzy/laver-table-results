import YarnI3.OrderMinimum

/-! A partial rank computation needs only a downward closed graph. Uniqueness of all outputs is a theorem of internal well-founded induction. -/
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

def Pred (D : YarnI3.Presentation) (r : X → X → Prop) (y x : X) :=
  D.Dom r y ∧ D.Less r y x

def Computation (D : YarnI3.Presentation) (r : X → X → Prop) (f : X) :=
  ∀ x a, At r f x a →
    (∀ y, Pred D r y x → ∃ b, At r f y b) ∧
    (∀ b, r b a ↔ ∃ y, Pred D r y x ∧ At r f y b)

def Label (D : YarnI3.Presentation) (r : X → X → Prop) (x a : X) :=
  ∃ f, Computation D r f ∧ At r f x a

theorem pred_def (D : YarnI3.Presentation) : Binary r (Pred D r) := by
  intro I Γ x y a b
  exact (loc_dom D a).both (loc_less D a b)

theorem computation_def (D : YarnI3.Presentation) (v : Var Γ u) :
    Local r Γ (fun e => Computation D r (u e)) := by
  unfold Computation
  apply Local.all; apply Local.all
  apply Local.imp (Local.at_ v.wk.wk (Var.top id).wk (Var.top id))
  apply Local.both
  · apply Local.all
    apply Local.imp (pred_def D (Var.top id) (Var.top id).wk.wk)
    apply Local.ex
    exact Local.at_ v.wk.wk.wk.wk (Var.top id).wk (Var.top id)
  apply Local.all
  apply Local.iff (Local.mem (Var.top id) (Var.top id).wk)
  apply Local.ex
  exact (pred_def D (Var.top id) (Var.top id).wk.wk.wk).both
    (Local.at_ v.wk.wk.wk.wk (Var.top id) (Var.top id).wk)

theorem label_def (D : YarnI3.Presentation) : Binary r (Label D r) := by
  intro I Γ x y a b
  unfold Label
  apply Local.ex
  exact (computation_def D (Var.top id)).both (Local.at_ (Var.top id) a.wk b.wk)

theorem Minimum.induct (q : Minimum D r) (U : PureZF r) (W : Omega r w) {P : X → Prop}
    (e : Local r (Root id) P)
    (h : ∀ x, D.Dom r x → (∀ y, Pred D r y x → P y) → P x) (x) (p : D.Dom r x) : P x := by
  obtain ⟨d,c⟩ := ((loc_dom D (Var.root id)).both e.neg).set U w
  apply Classical.byContradiction
  intro n
  have m (y) (t : r y d) := ((c y).mp t).2.1
  obtain ⟨y,t,g⟩ := q d m ⟨x,(c _).mpr ⟨(W x).mpr p.1,p,n⟩⟩
  apply ((c _).mp t).2.2
  refine h y (m y t) ?_
  rintro z ⟨p,l⟩
  exact Classical.byContradiction fun bad => g z ((c _).mpr ⟨(W _).mpr p.1,p,bad⟩) l

def UniqueAt (D : YarnI3.Presentation) (r : X → X → Prop) (x : X) :=
  ∀ a b, Label D r x a → Label D r x b → a = b

theorem loc_unique : Local r (Root id) (UniqueAt D r) := by
  unfold UniqueAt
  apply Local.all; apply Local.all
  apply Local.imp (label_def D (Var.root id).wk.wk (Var.top id).wk)
  apply Local.imp (label_def D (Var.root id).wk.wk (Var.top id))
  exact Local.eq (Var.top id).wk (Var.top id)

theorem included (p : Computation D r f) (s : At r f x a)
    (q : Computation D r g) (t : At r g x b)
    (h : ∀ y, Pred D r y x → UniqueAt D r y) : F1PA.Sets.Sub r a b := by
  intro z m
  obtain ⟨y,j,v⟩ := ((p _ _ s).2 z).mp m
  obtain ⟨c,k⟩ := (q _ _ t).1 y j
  have e := h y j z c ⟨f,p,v⟩ ⟨g,q,k⟩
  exact ((q _ _ t).2 z).mpr ⟨y,j,e.symm ▸ k⟩

theorem Minimum.unique (q : Minimum D r) (U : PureZF r) (W : Omega r w) :
    ∀ x, D.Dom r x → UniqueAt D r x := by
  apply q.induct U W loc_unique
  rintro x _ h a b ⟨f,g,s⟩ ⟨t,v,p⟩
  exact F1PA.Sets.ext U fun z => ⟨included g s v p h z,included v p g s h z⟩

def Values (D : YarnI3.Presentation) (r : X → X → Prop) (x a : X) :=
  ∀ b, r b a ↔ ∃ y, Pred D r y x ∧ Label D r y b

theorem Label.values (p : Label D r x a) (q : ∀ y, D.Dom r y → UniqueAt D r y) :
    Values D r x a := by
  obtain ⟨f,g,h⟩ := p
  intro b
  rw [(g _ _ h).2]
  constructor
  · exact fun ⟨y,t,s⟩ => ⟨y,t,f,g,s⟩
  rintro ⟨y,t,s⟩
  obtain ⟨z,u⟩ := (g _ _ h).1 y t
  exact ⟨y,t,(q _ t.1 _ _ ⟨f,g,u⟩ s) ▸ u⟩

end Absoluteness

end
end YarnI3
