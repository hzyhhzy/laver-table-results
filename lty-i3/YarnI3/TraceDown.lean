import YarnI3.ArithmeticDown

/-! Restrict the stream to a smaller omega. Existence of every needed output is reflected as an existential set formula with the real as a parameter. -/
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

namespace DescentModel
open scoped F1PA.Sets.World
open LTF.A.Model (num S sat)
open Universal PlainTest ArrayRows.Model
attribute [local instance] World.pa
variable {A : World X} {B : World Y} (J : SemanticMap A.rel B.rel)

def Entries (A : World X) (d : X) (i x : A.NatIn) := At A.rel d i.val x.val

theorem entries {d : X} {i x : A.NatIn} :
    Entries A d i x ↔ Entries B (J.fn d) (liftN J i) (liftN J x) :=
  J.atPair ..

theorem value (d : X) (i : A.NatIn) :
    (∃ x, Entries A d i x) ↔ ∃ y, Entries B (J.fn d) (liftN J i) y := by
  apply J.by_template (i:=N 2) (a:=SemanticMap.vec d i.val)
    (φ:=F1PA.Sets.Presentation.someNat (fun x => LaverReflection.atZ (N 0) (N 1) x))
  · apply A.presentation.existential
    intro x
    exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top
  apply B.presentation.existential
  intro y
  exact view_At ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ Slot.top

theorem lift_inj {i j : A.NatIn} (h : liftN J i = liftN J j) : i = j :=
  Subtype.ext (J.injective (congrArg Subtype.val h))

theorem restrict_good {d : X} (h : Good (Entries B (J.fn d))) :
    Good (Entries A d) where
  total i := (value J d i).mpr (h.total _)
  single _ _ _ u v := lift_inj J (h.single _ _ _ ((entries J).mp u) ((entries J).mp v))
  ok _ _ t := (check J _).mpr (h.ok _ _ ((entries J).mp t))
  same _ _ _ _ u v := (same J _ _).mpr (h.same _ _ _ _ ((entries J).mp u) ((entries J).mp v))
  link i x y u v := by
    have t := (entries J).mp v
    rw [succ J] at t
    exact (link J _ _).mpr (h.link _ _ _ ((entries J).mp u) t)

theorem real_good (h : BadReal A) : ∃ d, Good (Entries A d) := by
  obtain ⟨R,⟨d,t⟩,g⟩ := h
  exact ⟨d,(show Entries A d = R by exact funext fun i => funext fun j => propext (t i j)).symm ▸ g⟩

theorem real_bad {d : X} (g : Good (Entries A d)) : BadReal A :=
  ⟨Entries A d,⟨d,fun _ _ => Iff.rfl⟩,g⟩

def countable (X : Type) := ∃ e : Nat → X, ∀ x, ∃ n, e n = x

theorem small (s : SegOne A) (g : BadReal A) :
    ∃ (Y : Type) (B : World Y), countable Y ∧ SegOne B ∧ BadReal B := by
  obtain ⟨d,u⟩ := real_good g
  let Y₀ := Hull.Carrier A.rel A.w d
  let ω : Y₀ := ⟨A.w,0,Hull.zero _ _ _⟩
  let q : Y₀ := ⟨d,1,Hull.one _ _ _⟩
  let J₀ := Hull.inclusion A.rel A.w d
  let B₀ : World Y₀ := ⟨Hull.rel A.rel A.w d,ω,Hull.pure _ _ _ A.U,(J₀.omegaSet ω).mpr A.W⟩
  have t : Good (Entries A (J₀.fn q)) := u
  exact ⟨Y₀,B₀,⟨_,Hull.onto _ _ _⟩,(segment (A:=B₀) (B:=A) J₀).mpr s,
    real_bad (restrict_good (A:=B₀) (B:=A) J₀ (d:=q) t)⟩

def CountableExclusion :=
  ∀ {X : Type} (A : World X), countable X → SegOne A → ¬BadReal A

theorem reduce (e : CountableExclusion) : ExcludeReal := by
  intro X A s b
  obtain ⟨_,B,t,k,l⟩ := small s b
  exact e B t k l

theorem target {H : Dyadic.Periods} (wf : WellFounded (Dyadic.yarn H).lt)
    (e : CountableExclusion) : Target := target_of_segment wf (reduce e)

end DescentModel

end
end YarnI3
