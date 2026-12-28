import YarnBridge.AlignedSteps

/-! Identify the literal inclusion with Hu's stabilized projection. Equality of initial embeddings requires evaluating every name, including in externally ill-founded models. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

open scoped F1PA.Sets.World
attribute [local instance] World.pa
variable {A : World X} (C : Witness A)

open LTF.A.Model (num S le lt le_refl zero_le lt_succ_self)

open LTF.CHOICE.Syntax Lift
open YarnI3.DescentModel (countable)

open YarnChoice Collapse.Valuation

theorem over_names {P L : Poset r} {π ψ : Projection P.order L.order}
    {a : X} {B : Base r} {G : L.Cond → Prop} {J : P.Context (π.project G)} {E : L.Context G}
    {f : J.Universe → E.Universe} (k : Over J B E f)
    (t : Prefix a π) (u : Prefix a ψ) (l : Literal ψ) (e : Inclusion B J E) :
    e.fn = f := by
  obtain ⟨F,h,v⟩ := k.filter
  obtain ⟨T,b⟩ := E.checkedFilter B
  obtain ⟨D,d,z⟩ := l.filter B E (Prefix.same B u t G) (U:=T) b
  have eq : F = D := (E.base B).ext _ _ (fun x => (h x).trans (d x).symm)
  subst F
  funext x
  obtain ⟨w,rfl⟩ := J.rep x
  rw [e.names,v,Collapse.Trim.trimEval (E.base B) z,
    ← Collapse.Trim.cleanUp (E.initial B) B (E.base B)]
  exact (selfValue E B b _).symm

namespace Extension
theorem stable {q t₀ : C.Ground} (U : Build C.mem q t₀) (v : U.Valid (groundBase C))
    {H : U.L.Cond → Prop} (E : U.L.Context H) {a : Sites C.mem U.D.tail}
    (m : C.mem a.val U.D.direct) {P : Poset C.mem} (eq : P = U.F.side a)
    {π : Projection P.order U.L.order} (t : Prefix a.val π) (l : Literal π)
    {G : P.Cond → Prop} (J : P.Context G) (pr : π.project H = G)
    (e : Inclusion (groundBase C) J E) :
    e.fn ((J.base (groundBase C)).stage (J.check (groundBase C) a.val)) =
      (E.base (groundBase C)).stage (E.check (groundBase C) a.val) := by
  subst P
  have u : Prefix a.val (U.F.atCut U.limits a) := U.F.toFamily.trimmed a
  have g := (Prefix.same (groundBase C) u t H).trans pr
  clear pr
  subst G
  have k := U.F.atIncSpec U.limits (groundBase C) E a
  rw [over_names k u t l e]
  exact projection C U E m v
end Extension

end
end YarnBridge
