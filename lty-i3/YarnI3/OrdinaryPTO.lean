import YarnI3.OrdinaryPR
import YarnI3.LeastFormula

/-! The ordinal from ordinary primitive recursion, the minimum principle and any of the equivalent I3 conventions. Proof codes in the two definitions need not be the same. -/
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

namespace Ordinary
open Normal
variable (D : Ordinary)

def member (x : Nat) := D.domain.eval (cons x Fin.elim0) = 0
def before (x y : Nat) := D.compare.eval (cons x (cons y Fin.elim0)) = 0
abbrev Elem := {x // D.member x}
def lt (x y : D.Elem) := D.before x.val y.val
def sound := Linear D.lt ∧ WellFounded D.lt
def order (h : D.sound) : WO := ⟨D.Elem,D.lt,h.1,h.2⟩

theorem member_eq : D.compile.member = D.member := by
  funext x
  simp only [compile,Presentation.member,member,Scheme.eval_compile]

theorem before_eq : D.compile.before = D.before := by
  funext x y
  simp only [compile,Presentation.before,before,Scheme.eval_compile]

theorem sound_iff : D.compile.sound ↔ D.sound := by
  unfold Presentation.sound Presentation.lt Presentation.Elem
  rw [member_eq,before_eq]
  rfl

def raw (m : Nat → Prop) (b : Nat → Nat → Prop) (t :
    Linear (fun x y : {x // m x} => b x.val y.val) ∧
    WellFounded (fun x y : {x // m x} => b x.val y.val)) : WO := ⟨_,_,t.1,t.2⟩

theorem same_order (h : D.sound) (g : D.compile.sound) :
    D.order h = D.compile.order g := by
  revert g
  change ∀ g, D.order h = raw D.compile.member D.compile.before g
  rw [member_eq,before_eq]
  intro g
  rfl

def Pr (C : Convention) (D : Ordinary) := C.HasProof D.compile
def Reliable (C : Convention) := ∀ D : Ordinary, Pr C D → D.sound
variable {C : Convention}

theorem proof_iff : Pr C D ↔ ∃ d, D.compile.Proves d :=
  (C.proof_iff D.compile).trans (Hilbert.consequence_iff D.compile).symm

theorem of_sound (C : Convention) (S : Sound) : Reliable C := by
  intro d h
  obtain ⟨t,p⟩ := d.proof_iff.mp h
  exact d.sound_iff.mp (S ⟨_,t,p⟩)

theorem of_reliable (s : Reliable C) : Sound := by
  rintro ⟨D,d,p⟩
  change D.sound
  have q : Pr C D.expand := D.expand.proof_iff.mpr (by rw [Presentation.compile_expand]; exact ⟨d,p⟩)
  have a := D.expand.sound_iff.mpr (s _ q)
  rwa [Presentation.compile_expand] at a

def orders (s : Reliable C) (d : {D : Ordinary // Pr C D}) : WO :=
  d.val.order (s _ d.property)

def ordinal (s : Reliable C) := WO.typeOf (WO.sup (orders s))

theorem ordinal_eq (s : Reliable C) (S : Sound) : ordinal s = PTO S := by
  apply WO.type_eq.mpr
  constructor
  · apply WO.sup_le
    rintro ⟨D,h⟩
    obtain ⟨d,p⟩ := D.proof_iff.mp h
    let t : Checked := ⟨_,d,p⟩
    change D.order (s _ h) ≤ _
    rw [D.same_order _ (S t)]
    exact WO.le_sup (YarnI3.orders S) t
  apply WO.sup_le
  rintro ⟨D,d,p⟩
  have q : Pr C D.expand := D.expand.proof_iff.mpr (by rw [Presentation.compile_expand]; exact ⟨d,p⟩)
  have h := WO.le_sup (orders s) ⟨D.expand,q⟩
  change D.expand.order (s _ q) ≤ _ at h
  rw [D.expand.same_order _ (D.expand.sound_iff.mpr (s _ q))] at h
  have e : ∀ u : D.expand.compile.sound, D.expand.compile.order u ≤ WO.sup (orders s) :=
    fun _ => h
  rw [Presentation.compile_expand] at e
  exact e _

end Ordinary

end
end YarnI3
