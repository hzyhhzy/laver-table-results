import YarnI3.TraceCrossing

/-! First-order content of the first trace-chain scheme. Index k denotes width k+1. At stage i the trace is K_i of the next generator applied to that generator. -/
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

def ChainOf (r : X → X → Prop) (w θ V η s : X) :=
  Fn r s w ∧
  (∀ i, r i w → ∀ g, At r s i g → Allowed r θ V η g) ∧
  ∀ i, r i w → ∃ j g f x, Succ r i j ∧ At r s i g ∧ At r s j f ∧
    RightPower r θ V f i x ∧ Compose r θ V x f g

def Begins (r : X → X → Prop) (θ V s k : X) :=
  ∃ o g y, Empty r o ∧ At r s o g ∧ RightPower r θ V g k y ∧ ¬ IdTrace r V y

def AxiomAt (r : X → X → Prop) (k : X) :=
  ∃ w θ V η W s, Omega r w ∧ r w θ ∧ Ranks r θ V η W ∧
    ChainOf r w θ V η s ∧ Begins r θ V s k

def HoldsAt (A : World X) (k : Nat) : Prop := AxiomAt A.rel (num k : A.NatIn).val

theorem interpret (A : F1PA.Sets.Presentation r w M) (k : M)
    (h : AxiomAt r (A.bar k)) :
    ∃ θ V, ∃ (G : Surface r θ V) (T : Thread A G),
      (T.charts (num 0)).letter k ≠ G.D.one := by
  obtain ⟨w',θ,V,η,W,s,hw,_,H,⟨fn,p,link⟩,o,g,y,z,u,d,n⟩ := h
  have e := F1PA.Sets.ext A.U fun x => (hw x).trans (A.omega x).symm
  subst w'
  obtain ⟨G,f⟩ := surface (A:=A) H
  let term (i : M) := Classical.choose (fn.get (A.mem i))
  have get (i) : At r s (A.bar i) (term i) := Classical.choose_spec (fn.get (A.mem i))
  have read (i x) : At r s (A.bar i) x ↔ term i = x :=
    ⟨fun v => fn.unique (get i) v,fun q => q ▸ get i⟩
  have mem (i) : r (term i) G.D.carrier := (f _).mpr
    (allowed_target A H.1 H.2.1 (p _ (A.mem i) _ (get i)))
  let charts := fun i => G.chart A (mem i)
  have step (i) : G.D.op ((charts (S i)).letter i) (term (S i)) = term i := by
    obtain ⟨j,g,b,x,v,m,t,q,r'⟩ := link _ (A.mem i)
    have ej := v.unique A.U (A.next i)
    subst j
    have eg := (read _ _).mp m
    have eb := (read _ _).mp t
    subst g b
    have ex := ((charts (S i)).right_iff _ _).mp q
    subst x
    exact (G.geo.law ((charts (S i)).L.valid _) (mem (S i))).unique A.U G.geo.lim G.geo.rank r'
  refine ⟨θ,V,G,⟨s,term,read,charts,step⟩,?_⟩
  have eo := z.unique A.U A.zero
  subst o
  have eg := (read _ _).mp u
  subst g
  have ep := ((charts (num 0)).right_iff _ _).mp d
  exact fun l => n ((ep.symm.trans l).symm ▸ G.geo.id)

end Traces

end
end YarnI3
