import YarnI3.KBJumps
import F1PA.Restriction
import F1PA.RayCut

/-! A single algebra for an entire trace chain, with a separate finite table for each generator. The return bound comes from lowering target ranks. -/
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

structure Surface (r : X → X → Prop) (θ V : X) where
  D : Algebra r
  geo : Geometry D θ V
  finite : ∀ x, r x D.carrier → D.Descent x

structure Chart (A : F1PA.Sets.Presentation r w M) (G : Surface r θ V) (g : X) where
  L : PowerSequence A G.D g
  n : M
  fst : L.First (size n)

variable {G : Surface r θ V}

def Surface.chart (A : F1PA.Sets.Presentation r w M) (G : Surface r θ V)
    (hg : r g G.D.carrier) : Chart A G g :=
  let L := PowerSequence.build A G.D hg
  ⟨L,Classical.choose (L.finite (G.finite _ hg)), Classical.choose_spec (L.finite (G.finite _ hg))⟩

namespace Chart
variable (C : Chart A G g)

def cp (a : M) := G.geo.point A.U (C.L.val a)
def point (b : M) := C.cp (size b)

omit [IsPA M] in
theorem cap : C.cp (size C.n) = θ := by
  unfold cp
  rw [C.fst.2.1,G.geo.cap A.U]

omit [IsPA M] in
theorem mark (a : M) : Mark r θ (C.L.val a) (C.cp a) := G.geo.spec A.U _

omit [IsPA M] in
theorem diagonal (p : lt (num 0) a) (k : lt a (size C.n)) :
    FirstDiagonal r θ (C.L.val a) (C.cp a) :=
  G.geo.first A.U (C.L.valid _) (C.fst.2.2 _ p k) (C.mark _)

theorem small (k : lt i C.n) : r (C.point i) θ :=
  (C.diagonal (two_pow_pos _) (pow_lt_pow_two k)).1

theorem table (q : Look (size C.n) a b c) :
    G.D.op (C.L.val a) (C.L.val b) = C.L.val c :=
  C.L.table C.fst.2.1 q

theorem moves (p : lt a (size C.n)) (q : Look (size C.n) a a c) : r (C.cp a) (C.cp c) := by
  have d := C.diagonal q.left.1 p
  have m : Mark r θ (G.D.op (C.L.val a) (C.L.val a)) (C.cp c) := by
    rw [C.table q]
    exact C.mark _
  exact (G.geo.image (C.L.valid _) (C.L.valid _) d m _ d.1).mp d.2.1

theorem cutoff (b : M) :
    ReturnCut A (size C.n) (fun a => ¬ r (C.cp a) (C.cp b)) := by
  refine ⟨?_,fun a t _ _ _ => C.L.reset_point G.geo a t b⟩
  have q : Local r (Root A.bar) (fun a => ¬ r (C.cp a) (C.cp b)) := by
    apply Local.neg
    apply Local.change (P:=fun a => ∃ x y, C.L.val a = x ∧ Mark r θ x y ∧ r y (C.cp b))
    · apply Local.ex; apply Local.ex
      exact (C.L.value (Var.root _).wk.wk (Var.top _).wk).both
        ((Local.mark (.const _) (Var.top _).wk (Var.top _)).both (Local.mem (Var.top _) (.const _)))
    intro t
    exact ⟨fun ⟨_,_,eq',m,k⟩ => ((eq' ▸ C.mark t : Mark r θ _ _).unique G.geo.lim.1 m).symm ▸ k,
      fun k => ⟨_,_,rfl,C.mark t,k⟩⟩
  obtain ⟨R,z⟩ := A.local_cut q
  refine ⟨R,fun a _ => ?_⟩
  rw [z,and_iff_right (A.mem a)]
  exact ⟨fun ⟨_,e,k⟩ => (A.inj e).symm ▸ k,fun k => ⟨a,rfl,k⟩⟩

end Chart

end Traces

end
end YarnI3
