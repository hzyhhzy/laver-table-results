import YarnBridge.FromBase
import YarnBridge.RankSyntax
import YarnHu.LTF.CHOICE.ArithmeticImage

/-! Transitive inclusions from a ground into a forcing extension preserve every number of the internal presentation, not just the external numerals. -/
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

open LTF.A.Model (Ops IsPA num S le lt le_refl add mul pow)
variable {M : Type} [Ops M] [IsPA M] {w D f : X} {j : X → Y}
namespace Preserve
open YarnI3.Numeric (omega_ind)

variable (V : F1PA.Sets.Presentation r w M) (J : LTF.G.Initial r s j)

include J in
theorem omega (B : Base r) (D : Base s) (P : PureZF r) (h : Omega r w) : Omega s (j w) := by
  have t : LTF.G.InductiveSet r w := omega_ind P h
  intro y
  change s y (j w) ↔ Arithmetic.Natural s y
  rw [Arithmetic.omegaTrace J B D t]
  constructor
  · intro u
    obtain ⟨x,rfl⟩ := J.down _ _ u
    exact ⟨x,(h x).mp ((J.edge _ _).mpr u),rfl⟩
  exact fun ⟨x,q,e⟩ => e ▸ (J.edge _ _).mp ((h x).mpr q)

include V J in
def up (B : Base r) (D : Base s) : F1PA.Sets.Presentation s (j w) M :=
  let t := omega J B D V.U V.omega
  let P := pure D ⟨j w,Arithmetic.sendInductive J (omega_ind V.U V.omega)⟩
  let low := fun a => (J.edge _ _).mp (V.mem a)
  { bar := fun a => j (V.bar a)
    U := P
    omega := t
    mem := low
    full := by
      intro x m
      obtain ⟨y,rfl⟩ := J.down _ _ m
      obtain ⟨a,h⟩ := V.full y ((J.edge _ _).mpr m)
      exact ⟨a,congrArg j h⟩
    inj := fun h => V.inj (J.inject _ _ h)
    numeral := V.numeral
    zero := Arithmetic.sendEmpty J V.zero
    next := fun a => Arithmetic.sendNext J (V.next a)
    order := fun a b => (J.edge _ _).symm.trans (V.order a b)
    plus := by
      intro a b z
      have h : Sum s (j (V.bar a)) (j (V.bar b)) (j (V.bar (add a b))) :=
        Arithmetic.sendPlus J ((V.plus a b _).mpr rfl)
      exact ⟨fun q => q.unique P t ((t _).mp (low b)) h,fun e => e.symm ▸ h⟩
    times := by
      intro a b z
      have h : Times s (j (V.bar a)) (j (V.bar b)) (j (V.bar (mul a b))) :=
        Arithmetic.sendTimes J ((V.times a b _).mpr rfl)
      exact ⟨fun q => q.unique P t (low a) (low b) h,fun e => e.symm ▸ h⟩
    power := by
      intro a b z
      have h : Exponent s (j (V.bar a)) (j (V.bar b)) (j (V.bar (pow a b))) :=
        Arithmetic.sendPower J ((V.power a b _).mpr rfl)
      exact ⟨fun q => q.unique P t (low a) (low b) h,fun e => e.symm ▸ h⟩ }

include J in
theorem map {a b : X} (g : Maps r f a b) : Maps s (j f) (j a) (j b) := by
  refine ⟨Arithmetic.sendFunction J g.1,?_⟩
  intro x y q
  obtain ⟨u,v,rfl,rfl,t⟩ := Arithmetic.oldRead J q
  exact (J.edge _ _).mp (g.2 _ _ t)

end Preserve

end
end YarnBridge
