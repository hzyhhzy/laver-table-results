import YarnI3.TraceEquality

/-! Downward closure of the width parameter, including at internal indices. One numerical axiom at the largest width suffices for every finite proof. -/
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

open LTF.HUGE.Rows (TheoremAt plain)

theorem axiom_down (A : F1PA.Sets.Presentation r w M) (l : le i j)
    (p : AxiomAt r (A.bar j)) : AxiomAt r (A.bar i) := by
  obtain ⟨w',θ,V,η,W,s,hw,t,H,u,o,g,y,z,v,d,e⟩ := p
  have eq := F1PA.Sets.ext A.U fun x => (hw x).trans (A.omega x).symm
  subst w'
  obtain ⟨G,f⟩ := surface (A:=A) H
  have mem := (f g).mpr (allowed_target A H.1 H.2.1 (u.2.1 _ (u.1.dom v) _ v))
  let C := G.chart A mem
  have live : C.letter j ≠ G.D.one := by
    intro b
    have t : y = G.D.one := ((C.right_iff _ _).mp d).symm.trans b
    exact e (t.symm ▸ G.geo.id)
  have a := lt_of_le_of_lt (F1PA.Machine.Ray.K_mono C.n l) ((C.letter_live j).mp live)
  exact ⟨w,θ,V,η,W,s,hw,t,H,u,o,g,_,z,v,C.right i,
    fun id => (C.letter_live i).mpr a (id.unique A.U G.geo.id)⟩

theorem holds_down (A : World X) {j k : Nat} (l : j ≤ k) (p : HoldsAt A k) : HoldsAt A j := by
  apply axiom_down A.presentation _ p
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact le_of_lt (num_lt.mpr h)
  exact le_refl _

def AtWidth (k : Nat) (D : YarnI3.Presentation) :=
  TheoremAt plain (ix (withAxioms [k] D.woZ (N 0)))

theorem width_iff (k : Nat) (D : YarnI3.Presentation) : AtWidth k D ↔
    ∀ {X : Type} (A : World X), HoldsAt A k → D.WellOrderedIn A.rel := by
  rw [AtWidth,entails]
  constructor
  · intro p X A h
    exact p A (by simpa using h)
  intro p X A h
  exact p A (h k (by simp))

theorem AtWidth.mono {j k : Nat} {D : YarnI3.Presentation} (p : AtWidth j D) (l : j ≤ k) :
    AtWidth k D :=
  (width_iff ..).mpr fun A h => (width_iff ..).mp p A (holds_down A l h)

theorem AtWidth.proves {k : Nat} {D : YarnI3.Presentation} (p : AtWidth k D) :
    Proves D := ⟨[k],p⟩

theorem one_width (D : YarnI3.Presentation) : Proves D ↔ ∃ k : Nat, AtWidth k D := by
  constructor
  · intro p
    obtain ⟨ns,q⟩ := (proves_iff D).mp p
    obtain ⟨k,h⟩ := ArrayRows.Model.trace_fragment ns
    exact ⟨k,(width_iff k D).mpr fun A t => q A fun j m => holds_down A (h j m) t⟩
  exact fun ⟨_,q⟩ => q.proves

theorem reliable_by_width : Reliable ↔ ∀ k, Plain.LogicalSound (AtWidth k) := by
  constructor
  · exact fun R _ D p => R D p.proves
  intro s D p
  obtain ⟨k,h⟩ := (one_width D).mp p
  exact s k D h

def fragment (R : Reliable) (k : Nat) := WO.sup (Plain.family (reliable_by_width.mp R k))

theorem fragment_mono (R : Reliable) {j k : Nat} (l : j ≤ k) : fragment R j ≤ fragment R k :=
  WO.type_le.mp (Plain.compare _ _ (fun _ h => AtWidth.mono h l))

theorem union_ordinal (R : Reliable) : PTO₁ R = WO.typeOf (WO.sup (fragment R)) := by
  apply WO.type_eq.mpr
  constructor
  · apply WO.sup_le
    rintro ⟨D,h⟩
    obtain ⟨k,p⟩ := (one_width D).mp h
    exact WO.le_trans (WO.le_sup (Plain.family (reliable_by_width.mp R k)) ⟨D,p⟩)
      (WO.le_sup (fragment R) k)
  apply WO.sup_le
  intro k
  exact WO.type_le.mp (Plain.compare _ _ (fun _ h => AtWidth.proves h))

end Traces

end
end YarnI3
