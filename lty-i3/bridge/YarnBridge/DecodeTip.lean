import YarnBridge.PairCover

/-! An internal test for a vertex uses only the lower and upper heights and a set of pairs. The test recovers exactly the intended lift when the generic filter is aligned. -/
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

namespace Iteration
variable {C} (I : Iteration C)

open Extension
open LTF.A.Model (zero_lt_succ)
variable {I} {j : A.NatIn}
  {H : (I.Q (S (S j))).Cond → Prop} {E : (I.Q (S (S j))).Context H}

def Found (r : X → X → Prop) (a b t p : X) :=
  ∃ V W f, Level r a V ∧ Level r b W ∧ Elem r f V W ∧ Sub r f t ∧ Tree.Node r p a b f

theorem Tip.found {p} (u : I.Tip j E p) :
    ∃ n, CleanPairs C (I.Q (S j)).base n ∧
      Found E.mem (Extension.d C E j) (Extension.d C E (S j)) (E.eval n) p := by
  let J := I.prior (S j) E
  let L := I.fromPrior (S j) E
  obtain ⟨M,f,s,t⟩ := u
  obtain ⟨a,h⟩ := Collapse.nameCover J (V C J j)
  obtain ⟨n,b,k⟩ := I.covers (S j) E a
  refine ⟨n,b,_,_,f,rank C E _,rank C E _,s.elem,?_,t⟩
  intro z mz
  obtain ⟨x,mx,y,o⟩ := s.elem.1.1.1 z mz
  rw [← L.earlier (.inl (lt_succ_self j))] at mx
  obtain ⟨w,mw,rfl⟩ := (Collapse.initialTrace L.inc.initial _ _).mp mx
  have e := s.elem.1.1.unique ((o.entry (extensionPA C E).U f).mp mz) (s.read _ mw)
  subst y
  apply (o.entry (extensionPA C E).U _).mpr
  obtain ⟨l,ml,rfl⟩ := h w mw
  rw [L.inc.names,M.names]
  exact k l ml

theorem tip_of_found {x} (g : I.Good (S j) x) (m : H x) {n : C.Ground}
    (b : CleanPairs C (I.Q (S j)).base n) {p}
    (u : Found E.mem (Extension.d C E j) (Extension.d C E (S j)) (E.eval n) p) :
    I.Tip j E p := by
  let L := I.fromPrior (S j) E
  obtain ⟨M⟩ := L.jExists g m
  obtain ⟨V₀,W,f,d,e,k,a,t⟩ := u
  have h := d.unique (extensionPA C E).U (lim C E _).1.1 (rank C E _)
  have l := e.unique (extensionPA C E).U (lim C E _).1.1 (rank C E _)
  subst V₀ W
  refine ⟨M,f,⟨k,?_⟩,t⟩
  intro y my
  have v := (L.inc.initial.edge _ _).mp my
  rw [L.earlier (.inl (lt_succ_self j))] at v
  obtain ⟨w,z,mz,o⟩ := k.1.1.get v
  obtain ⟨u,q,vq,hit,rfl⟩ := (E.entries _ n).mp (a _ mz)
  obtain ⟨l,r⟩ := b _ _ hit
  have o' : OP E.mem (E.eval u) (L.inc.fn ((I.prior _ E).eval l)) (M.f.fn ((I.prior _ E).eval l)) := by
    rw [L.inc.names,M.names]
    exact r.eval E vq
  obtain ⟨e,q⟩ := o.inj o'
  have eq := L.inc.initial.inject _ _ e
  subst y w
  exact ⟨_,mz,o'⟩

end Iteration

end
end YarnBridge
