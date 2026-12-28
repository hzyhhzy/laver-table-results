import YarnI3.TraceThread

/-! Minimize a marked ordinal and then the finite waiting time. This rules out serial families internally in ZF, without making infinitely many choices. -/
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

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

namespace Thread
variable {G : Surface r θ V} (T : Thread A G)

variable {P : M → M → M → Prop}

def Fiber (P : M → M → M → Prop) (x : X) (e : M) :=
  ∃ i b, P i b e ∧ T.point i b = x

theorem local_fiber (h : Upper.LocalFamily A P) {q : I → X} {e : I → M}
    (v : Var Γ q) (u : Var Γ (fun t => A.bar (e t))) :
    Local r Γ (fun t => T.Fiber P (q t) (e t)) := by
  unfold Fiber
  apply Local.existsM A; apply Local.existsM A
  exact (h (Var.top _).wk (Var.top _) u.wk.wk).both
    (T.locate (Var.top _).wk (Var.top _) v.wk.wk)

theorem no_continuing (h : Upper.LocalFamily A P) (room : le m (T.charts (num 0)).n) :
    ¬ Upper.Continuing P m := by
  intro s
  have d : Local r (Root id) (fun x => ∃ e, T.Fiber P x e) := by
    apply Local.existsM A
    exact T.local_fiber h (Var.root id).wk (Var.top _)
  obtain ⟨B,k⟩ := Local.set A.U θ d
  obtain ⟨b,e,l,p⟩ := s.1
  have a := (T.available (num 0) b).mpr (lt_of_lt_of_le l room)
  obtain ⟨x,g,low⟩ := foundation A.U ((k _).mpr ⟨a,e,_,_,p,rfl⟩)
  obtain ⟨u,e,w⟩ := (k _).mp g
  have t : Local r (Root A.bar) (T.Fiber P x) := T.local_fiber h (.const _) (Var.root _)
  obtain ⟨e,⟨i,b,p,q⟩,first⟩ := A.first t w
  subst x
  obtain ⟨t,z,r',eqt⟩ := T.turn u
  obtain ⟨c,d,hc,t',z',l'⟩ := s.2 i b e p
  have w := LTF.A.Model.succ_inj (z'.unique z)
  subst t'
  rcases l' with lt'|⟨rfl,v⟩
  · apply low (T.point (S i) c)
    · rw [eqt]; exact (T.charts _).grow lt' r'
    exact (k _).mpr ⟨(T.available _ _).mpr (lt_trans lt' r'),d,_,_,hc,rfl⟩
  exact first d v ⟨_,_,hc,eqt.symm⟩

theorem width (k : Nat) (h : (T.charts (num 0)).letter (num k) ≠ G.D.one) :
    le (num (k+1)) (T.charts (num 0)).n := by
  rw [LTF.A.Model.numeral]
  exact succ_le_of_lt ((T.charts (num 0)).floor _ h)

end Thread

end Traces

end
end YarnI3
