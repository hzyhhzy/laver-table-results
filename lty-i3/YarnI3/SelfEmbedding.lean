import YarnI3.NumericChallenge
import YarnI3.Thresholds
import F1PA.RankFix
import F1PA.FixedSyntax
import F1PA.CriticalSupremum
import F1PA.Restriction
import F1PA.CutOmega

/-! Critical point and fixed omega for a nonidentity rank self-map. No external well-foundedness or standardness of the model is used. -/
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

namespace Normal
open LTF.A.Model (Ops IsPA num S lt le)
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X}
  {w l v j a b x y z k d u f : X} {A : F1PA.Sets.Presentation r w M} {i : M}

structure Emb (A : F1PA.Sets.Presentation r w M) (l v j : X) : Prop where
  height : Limit r l
  rank : Level r l v
  elem : Elem r j v v

structure First (r : X → X → Prop) (l j a : X) : Prop where
  below : r a l
  moved : ¬At r j a a
  fixes : ∀ x, r x a → At r j x x

namespace Emb
variable (J : Emb A l v j)
include J

omit [IsPA M] in
theorem frame : Frame r v := ⟨A.U,l,J.height,J.rank⟩

omit [IsPA M] in
theorem contains : F1PA.Sets.Sub r l v := J.rank.contains A.U J.height.1.1

theorem fixed (h : ∀ x, r x l → At r j x x) (z) (m : r z v) : At r j z z :=
  A.fixed_rank J.height J.rank J.frame.trans J.elem J.height.1 (fun _ t => t) J.rank h z m

theorem moves_iff : (∃ a, r a l ∧ ¬ At r j a a) ↔ ∃ x, r x v ∧ ¬ At r j x x := by
  refine ⟨fun ⟨a,p,q⟩ => ⟨a,J.contains _ p,q⟩,?_⟩
  rintro ⟨x,m,n⟩
  exact Classical.byContradiction fun bad =>
    n (J.fixed (fun i e => Classical.byContradiction fun k => bad ⟨i,e,k⟩) x m)

theorem move_ord (h : r x l) (t : At r j x y) : r y l :=
  J.rank.ord_height A.U J.height.1
    (A.carry_ordinal J.frame.trans J.frame.trans J.elem t (J.height.1.lower h))
    (J.elem.1.2 _ _ t)

theorem index (i : M) : At r j (A.bar i) (A.bar i) :=
  (show RankMap r j v v from ⟨J.frame,J.frame,J.elem⟩).fixes_index A i

theorem above (h : r a l) (m : ¬At r j a a) : r w l := by
  have o := F1PA.Labels.Arena.Interpretation.Full.omega_ord A.U A.omega
  rcases o.compare A.U (J.height.1.lower h) with t|rfl|t
  · exact J.height.1.1 _ h _ t
  · exact h
  obtain ⟨i,rfl⟩ := A.full _ t
  exact (m (J.index i)).elim

theorem omega_fixed (h : r w l) : At r j w w := by
  have wv := J.contains _ h
  obtain ⟨w',t⟩ := J.elem.1.1.get wv
  let a : InSet r v := ⟨w,wv⟩
  let b : InSet r v := ⟨w',J.elem.1.2 _ _ t⟩
  have p : Omega (Rel r v) a ↔ Omega (Rel r v) b :=
    A.carry_view J.elem (s:=fun _ => a) (t:=fun _ => b) (i:=N 1) (fun _ => t)
      (view_Omega (tw:=N 0) ⟨by decide,rfl⟩) (view_Omega ⟨by decide,rfl⟩)
  have s := Numeric.lower_omega J.frame A.omega wv
  have q := p.mp s
  have e : w = w' := congrArg Subtype.val
    ((Numeric.basic J.frame A.omega wv).ext a b (fun i => (s i).trans (q i).symm))
  exact e.symm ▸ t

end Emb

theorem first (U : PureZF r) (o : Ordinal r l)
    (h : ∃ a, r a l ∧ ¬ At r j a a) : ∃ a, First r l j a := by
  have e : Local r (Root id) (fun x => ¬At r j x x) :=
    (Local.at_ (.const _) (Var.root id) (Var.root id)).neg
  obtain ⟨d,q⟩ := e.set U l
  obtain ⟨x,p,t⟩ := h
  obtain ⟨a,s,k⟩ := foundation U ((q _).mpr ⟨p,t⟩)
  obtain ⟨m,n⟩ := (q _).mp s
  exact ⟨a,m,n,fun y h => Classical.byContradiction fun no =>
    k y h ((q _).mpr ⟨o.1 _ m _ h,no⟩)⟩

theorem First.less (p : First r l j a) (J : Emb A l v j) (h : At r j a b) : r a b := by
  have t := J.height.1.lower p.below
  have u := J.height.1.lower (J.move_ord p.below h)
  have s : F1PA.Sets.Sub r a b := fun x q => J.elem.preserves A.U (p.fixes x q) h q
  exact (Ordinal.subset A.U t.1 u s).resolve_right (fun e => p.moved (e.symm ▸ h))

end Normal

end
end YarnI3
