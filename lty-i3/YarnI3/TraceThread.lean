import YarnI3.TraceRoom

/-! A chain of traces in one set model. The marks can be defined by a single local formula even when the table size is allowed to depend on the stage. -/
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

structure Thread (A : F1PA.Sets.Presentation r w M) (G : Surface r θ V) where
  seq : X
  term : M → X
  read : ∀ i x, At r seq (A.bar i) x ↔ term i = x
  charts : ∀ i, Chart A G (term i)
  link : ∀ i, G.D.op ((charts (S i)).letter i) (term (S i)) = term i

namespace Thread
variable {G : Surface r θ V} (T : Thread A G)

def point (i b : M) := (T.charts i).point b

theorem available (i b : M) : r (T.point i b) θ ↔ lt b (T.charts i).n := by
  refine ⟨fun p => ((T.charts i).live_iff _).mp (fun h => ?_),(T.charts i).small⟩
  unfold point Chart.point Chart.cp at p
  rw [h,G.geo.cap A.U] at p
  exact irreflexive A.U _ p

theorem turn (h : r (T.point i b) θ) :
    ∃ t, First i b (S t) ∧ lt t (T.charts (S i)).n ∧ T.point i b = T.point (S i) t :=
  (T.charts i).transported _ i (T.link i) ((T.available _ _).mp h)

omit [IsPA M] in
theorem size_local {a b : I → M} (u : Var Γ (fun e => A.bar (a e)))
    (v : Var Γ (fun e => A.bar (b e))) : Local r Γ (fun e => size (a e) = b e) :=
  Local.arith₃ A (P:=fun x y z => pow x y = z)
    (LTF.A.Model.dp_eq (LTF.A.Model.dt_pow (LTF.A.Model.dt_var 0)
      (LTF.A.Model.dt_var 1)) (LTF.A.Model.dt_var 2)) (Var.const (A.bar (num 2))) u v

theorem locate {a b : I → M} {p : I → X} (u : Var Γ (fun e => A.bar (a e)))
    (v : Var Γ (fun e => A.bar (b e))) (d : Var Γ p) :
    Local r Γ (fun e => T.point (a e) (b e) = p e) := by
  apply Local.change (P:=fun e => ∃ n, size (b e) = n ∧ ∃ g x,
    At r T.seq (A.bar (a e)) g ∧ Walk r θ V g (A.bar n) x ∧ Mark r θ x (p e))
  · apply Local.existsM A
    apply Local.both (size_local v.wk (Var.top _))
    apply Local.ex; apply Local.ex
    apply Local.both (Local.at_ (.const _) u.wk.wk.wk (Var.top _).wk)
    exact (Local.walk (.const _) (.const _) (Var.top _).wk (Var.top _).wk.wk (Var.top _)).both
      (Local.mark (.const _) (Var.top _) d.wk.wk.wk)
  intro e
  let C := T.charts (a e)
  constructor
  · rintro ⟨_,rfl,g,x,q,l,t⟩
    have eqg := (T.read _ _).mp q
    subst g
    have eqx := (C.L.walk_iff G.geo.toOnLevel _ _).mp l
    subst x
    exact (C.mark _).unique G.geo.lim.1 t
  intro h
  exact ⟨_,rfl,_,_,(T.read _ _).mpr rfl,C.L.walk G.geo.toOnLevel _,
    h ▸ (C.mark (size (b e)))⟩

end Thread

end Traces

end
end YarnI3
