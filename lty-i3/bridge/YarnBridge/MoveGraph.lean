import YarnBridge.Adjacent
import YarnHu.LTF.CHOICE.CollapseRestrict
import YarnHu.LTF.CHOICE.CollapseNames

/-! Each lifted map has a graph in the target on any specified old set. The name bound comes from the chosen source set and need not be well-founded externally. -/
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

open YarnChoice Extension
variable {I} {i : A.NatIn} {G : (I.Q i).Cond → Prop} {H : (I.Q (S i)).Cond → Prop}
  {J : (I.Q i).Context G} {E : (I.Q (S i)).Context H}


open Collapse

theorem nameGraph (C : Witness A) (k : A.NatIn) (a z : C.Ground) :
    ∃ f, ∀ u w, LTF.G.Reads C.mem f u w ↔
      ∃ x, C.mem x z ∧ Trim.clean (groundBase C) a x = u ∧ C.act k x = w := by
  let B := groundBase C
  obtain ⟨W,b⟩ := B.collect (fun x y => Trim.clean B a x = y) (Trim.cleanDef B a) z
  obtain ⟨g,_,t⟩ := C.graph_ground k z
  let R := fun u w => ∃ x, C.mem x z ∧ Trim.clean B a x = u ∧ LTF.G.Reads C.mem g x w
  have dp : Formula C.mem R := by
    intro Γ instScope u w hu hw
    unfold R
    apply TypedPure.ex
    exact .both (.mem .top (.param z))
      (.both (Trim.cleanDef B a .top (.wk hu)) (TypedPure.reads (.param g) .top (.wk hw)))
  obtain ⟨f,_,read⟩ := B.toSets.pack dp W (C.act k z)
  refine ⟨f,fun x y => (read _ _).trans ?_⟩
  constructor
  · rintro ⟨_,_,u,m,e,p⟩
    exact ⟨u,m,e,((t _ _).mp p).2⟩
  rintro ⟨u,m,rfl,rfl⟩
  obtain ⟨_,l,rfl⟩ := b u m ⟨_,rfl⟩
  exact ⟨l,((C.move k).mem _ _).mp m,u,m,rfl,(t _ _).mpr ⟨m,rfl⟩⟩

theorem Link.graph (L : Link I i J E) {k : A.NatIn} (M : Move I i J E k)
    (D : J.Universe) : ∃ g, Maps E.mem g (L.inc.fn D) (M.f.fn D) ∧
      ∀ x, J.mem x D → At E.mem g (L.inc.fn x) (M.f.fn x) := by
  obtain ⟨z,h⟩ := nameCover J D
  obtain ⟨f,r⟩ := nameGraph C k (I.Q i).base z
  have total (x) (m : J.mem x D) :
      ∃ a b, LTF.G.Reads C.mem f a b ∧ E.eval a = L.inc.fn x := by
    obtain ⟨a,n,rfl⟩ := h x m
    exact ⟨_,_,(r _ _).mpr ⟨a,n,rfl,rfl⟩,(L.inc.names a).symm⟩
  have image (a b) (p : LTF.G.Reads C.mem f a b) (x) (_ : J.mem x D)
      (hit : E.eval a = L.inc.fn x) : E.eval b = M.f.fn x := by
    obtain ⟨u,_,rfl,rfl⟩ := (r _ _).mp p
    have eq := L.inc.initial.inject _ _ ((L.inc.names _).trans hit)
    exact (M.names u).symm.trans (congrArg _ eq)
  obtain ⟨g,b,q⟩ := E.restrictImage (groundBase C).toSets L.inc.initial
    (move:=M.f.fn) (fun x m => (M.f.mem _ _).mp m) total image
  exact ⟨g,maps.mpr b,q⟩

end Iteration

end
end YarnBridge
