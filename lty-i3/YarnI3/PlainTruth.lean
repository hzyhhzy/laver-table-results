import YarnI3.PlainData

/-! Soundness and completeness for the pure numerical proof checker, including the finite segment hypotheses and the exact AC and I3 formulas used in the comparison. -/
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

namespace Plain
open F1PA.Reading
open LTF.HUGE.Standard (Valid TrueIn Proved)
open LTF.HUGE.Rows (TheoremAt plain)
open LTF.B.FromTape.Source (equal member negS impS allS)
open LTF.A.Model (num)
open scoped LTF.HUGE.Finite F1PA.Sets.World
attribute [local instance] World.pa

theorem induction (A : World X) : Universal.TapeInduction (natural A) := by
  intro B l c P h i
  exact Nat.strongRecOn (motive:=P) i fun j ih => h j ih

theorem sound {p : Fm} (h : Proved p) : Valid p := by
  intro X r U s
  obtain ⟨w,t⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,t⟩
  have g := Universal.theorem_sound (natural A) (data A) (induction A) h s trivial
  change Holds r s (Plain.parse p.code) at g
  rwa [parse_code'] at g

theorem proved_iff (p : Fm) : Proved p ↔ Valid p :=
  ⟨sound,LTF.HUGE.Standard.completeness⟩

def Entails (D : YarnI3.Presentation) (ns : List Nat) :=
  ∀ {X : Type} (A : World X), (∀ m ∈ ns, SegmentTheory.HoldsAt A m) → D.WellOrderedIn A.rel

theorem segment_iff (D : YarnI3.Presentation) (ns : List Nat) :
    TheoremAt plain (ix (SegmentTheory.withAxioms ns D.woZ (N 0))) ↔ Entails D ns := by
  obtain ⟨p,a,c,_⟩ := SegmentTheory.axioms_built D ns (i:=N 0)
  rw [← c]
  constructor
  · intro h X A s
    exact ((SegmentTheory.view_axioms A (s:=fun _ => A.w) D ns).atForm c).mp
      (sound h _ _ A.U _) s
  intro h
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  obtain ⟨w,t⟩ := omega_exists U (s 0)
  let A : World X := ⟨r,w,U,t⟩
  exact ((SegmentTheory.view_axioms A (s:=s) D ns).atForm c).mpr (h A)

theorem segment_proof (D : YarnI3.Presentation) :
    SegmentTheory.Proves D ↔
      ∃ ns : List Nat, (∀ i ∈ ns, 0 < i) ∧ Entails D ns := by
  unfold SegmentTheory.Proves
  simp only [segment_iff]

def Consequence (D : YarnI3.Presentation) :=
  ∀ {X : Type} (A : World X), ChoiceIn A.rel → I3 A.rel → D.WellOrderedIn A.rel

theorem i3_iff (D : YarnI3.Presentation) : TheoremAt plain D.targetCode ↔ Consequence D := by
  obtain ⟨p,c,_⟩ := D.decoded (fun _ : Nat => ()) (fun _ _ : Unit => False)
  have tr {X : Type} (r : X → X → Prop) (s : Nat → X) :
      Holds r s p ↔ (ChoiceIn r → I3 r → D.WellOrderedIn r) := by
    obtain ⟨q,d,u⟩ := D.decoded s r
    exact Fm.code_inj.mp (d.trans c.symm) ▸ u
  rw [← c]
  constructor
  · intro h X A
    exact (tr A.rel (fun _ => A.w)).mp (sound h _ _ A.U _)
  intro h
  apply LTF.HUGE.Standard.completeness
  intro X r U s
  obtain ⟨w,t⟩ := omega_exists U (s 0)
  exact (tr _ _).mpr (h (X:=X) ⟨r,w,U,t⟩)

theorem from_checker {D : YarnI3.Presentation} {d : Nat} (h : D.Proves d) :
    Consequence D := fun A => check_in_pure h A.U

end Plain

end
end YarnI3
