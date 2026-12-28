import YarnI3.TraceK

/-! Exact saturation at and above the dyadic return. Left translation in the trace algebra commutes with every internally finite left power. -/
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

namespace Chart
variable {G : Surface r θ V} (C : Chart A G g)

open LTF.A.Model (dt_mul dt_var dp_eq mul_succ mul_zero add_comm)
open F1PA.Machine.Ray (sat_iff small)

omit [IsPA M] in
theorem times_local {a b c : I → M} (x : Var Γ (fun e => A.bar (a e)))
    (y : Var Γ (fun e => A.bar (b e))) (z : Var Γ (fun e => A.bar (c e))) :
    Local r Γ (fun e => mul (a e) (b e) = c e) :=
  Local.arith₃ A (P:=fun x y z => mul x y = z)
    (dp_eq (dt_mul (dt_var 0) (dt_var 1)) (dt_var 2)) x y z

theorem multiple (a : M) : C.L.val (mul (size C.n) a) = G.D.one := by
  let P := fun i => ∃ t, mul (size C.n) i = t ∧ C.L.val t = G.D.one
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.existsM A
    exact (times_local (.const _) (Var.root _).wk (Var.top _)).both (C.L.value (Var.top _) (.const _))
  suffices P a by obtain ⟨_,rfl,g⟩ := this; exact g
  apply A.induct d
  · exact ⟨_,mul_zero _,C.L.zero⟩
  rintro i ⟨_,rfl,h⟩
  refine ⟨_,rfl,?_⟩
  rw [mul_succ,add_comm,C.L.restart C.fst.2.1]
  exact h

theorem live_iff (b : M) : C.L.val (size b) ≠ G.D.one ↔ lt b C.n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    obtain ⟨a,q⟩ := Multiple.size_mul (le_of_not_lt k)
    exact h (q.symm ▸ C.multiple a)
  exact fun l => C.fst.2.2 _ (two_pow_pos _) (pow_lt_pow_two l)

theorem letter_live (i : M) : C.letter i ≠ G.D.one ↔ lt (height (K C.n i)) C.n := by
  rw [F1PA.Machine.Ray.small (vk C.n i)]
  constructor
  · intro h
    exact (vk C.n i).2.resolve_right (fun e => h ((congrArg C.L.val e).trans C.fst.2.1))
  exact fun l => C.fst.2.2 _ (vk C.n i).1 l

omit [IsPA M] in
theorem translate (L : Chart A G f) (h : r x G.D.carrier) (e : G.D.op x f = g) (a : M) :
    G.D.op x (L.L.val a) = C.L.val a := by
  let P := fun a => ∃ u v, L.L.val a = u ∧ C.L.val a = v ∧ ProductAt r G.D.code x u v
  have d : Local r (Root A.bar) P := by
    unfold P
    apply Local.ex; apply Local.ex
    exact (L.L.value (Var.root _).wk.wk (Var.top _).wk).both
      ((C.L.value (Var.root _).wk.wk (Var.top _)).both
        (Local.prodAt (.const _) (.const _) (Var.top _).wk (Var.top _)))
  have q (a) : P a ↔ G.D.op x (L.L.val a) = C.L.val a :=
    ⟨fun ⟨_,_,u,v,t⟩ => (G.D.read h (L.L.valid _) _).mp (u.symm ▸ v.symm ▸ t),
      fun k => ⟨_,_,rfl,rfl,(G.D.read h (L.L.valid _) _).mpr k⟩⟩
  apply A.induct (d.change q)
  · rw [L.L.zero,C.L.zero,G.D.absorb h]
  intro i ih
  rw [L.L.step,C.L.step,G.D.ld h (L.L.valid _) L.L.seed,ih,e]

end Chart

end Traces

end
end YarnI3
