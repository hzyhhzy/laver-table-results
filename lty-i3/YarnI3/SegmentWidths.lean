import YarnI3.SentenceBound
import YarnI3.SegmentEquality

/-! Downward closure for segment widths. In a given orbit a larger width permits more descending runs, so ruling them out also handles every smaller positive width. -/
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

open LTF.HUGE.Rows (TheoremAt plain)
open LTF.A.Model (S)
open YarnI3.Universal YarnI3.Dyadic
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa
namespace SegmentTheory
open LTF.A.Model (Ops IsPA num lt le add add_lt_add_left lt_irrefl num_lt)

theorem seg_down {M : Type} [Ops M] [IsPA M] {w : X}
    (A : F1PA.Sets.Presentation r w M) {m n : M} (pos : lt (num 0) m)
    (sm : le m n) (p : HasSeg r (A.bar n)) : HasSeg r (A.bar m) := by
  rcases sm with q|rfl
  · obtain ⟨_,_,v,l,V,j,k,f,h,no⟩ := p
    have e : v = w := F1PA.Sets.ext A.U fun x => (h.1 x).trans (A.omega x).symm
    subst v
    refine ⟨(A.omega _).mp (A.mem _),?_,w,l,V,j,k,f,h,?_⟩
    · intro empty
      have s := A.inj (empty.unique A.U A.zero)
      exact lt_irrefl _ (s ▸ pos)
    rintro ⟨a,t,u⟩
    apply no
    refine ⟨a,t,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := A.full x hx
    obtain ⟨y,b,c,g,d,z,r₁,r₂,r₃,r₄,bnd,p,r₅,r₆⟩ := u _ hx
    obtain ⟨d',s⟩ := h.orbit.1.1.get (A.mem (add i n))
    have e := h.increasing A (add_lt_add_left q i) ((Upper.bound_iff (A:=A) ..).mp bnd) s
    exact ⟨y,b,c,g,d',z,r₁,r₂,r₃,r₄,(Upper.bound_iff (A:=A) ..).mpr s,
      h.2.1.1.2.1 _ (h.orbit.1.2 _ _ s) _ e _ p,r₅,r₆⟩
  exact p

theorem holds_down (A : World X) {j k : Nat} (p : 0 < j) (l : j ≤ k) (h : HoldsAt A k) :
    HoldsAt A j :=
  seg_down A.presentation (num_lt.mpr p)
    ((Nat.lt_or_eq_of_le l).imp num_lt.mpr (congrArg num)) h

/-- This index is zero based, just as for Traces.AtWidth. -/
def AtWidth (k : Nat) (D : YarnI3.Presentation) :=
  TheoremAt plain (ix (withAxioms [k+1] D.woZ (N 0)))

theorem width_iff (k : Nat) (D : YarnI3.Presentation) : AtWidth k D ↔
    ∀ {X : Type} (A : World X), HoldsAt A (k+1) → D.WellOrderedIn A.rel := by
  rw [AtWidth,Plain.segment_iff]
  constructor
  · intro p X A h
    exact p A (by simpa using h)
  intro p X A h
  exact p A (h (k+1) (by simp))

theorem AtWidth.mono {j k : Nat} {D : YarnI3.Presentation} (p : AtWidth j D) (l : j ≤ k) :
    AtWidth k D :=
  (width_iff ..).mpr fun A h =>
    (width_iff ..).mp p A (holds_down A (Nat.succ_pos j) (Nat.succ_le_succ l) h)

theorem AtWidth.proves {k : Nat} {D : YarnI3.Presentation} (p : AtWidth k D) :
    Proves D := ⟨[k+1],by simp,p⟩

theorem one_width (D : YarnI3.Presentation) : Proves D ↔ ∃ k : Nat, AtWidth k D := by
  constructor
  · intro p
    obtain ⟨ns,a,q⟩ := (Plain.segment_proof D).mp p
    obtain ⟨k,h⟩ := ArrayRows.Model.trace_fragment ns
    exact ⟨k,(width_iff k D).mpr fun A t =>
      q A fun j m => holds_down A (a j m) (Nat.le_succ_of_le (h j m)) t⟩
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

theorem union_ordinal (R : Reliable) : PTOseg R = WO.typeOf (WO.sup (fragment R)) := by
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

end SegmentTheory

end
end YarnI3
