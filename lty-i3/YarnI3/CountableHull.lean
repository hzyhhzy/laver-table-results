import YarnI3.SkolemNumbers

/-! Direct Tarski–Vaught argument in the pure membership language. The countable hull reflects all standard set formulas, including the entire pure ZF schemes. -/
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

namespace Hull
open LTF.B.ZFHelpers (span above)
open scoped Classical
variable (r : X → X → Prop) (x y : X)

def Contains (a : X) := ∃ n, term r x y n = a
abbrev Carrier := {a // Contains r x y a}
def rel (a b : Carrier r x y) := r a.val b.val
def point (n : Nat) : Carrier r x y := ⟨_,n,rfl⟩

theorem onto (a : Carrier r x y) : ∃ n, point r x y n = a := by
  obtain ⟨i,h⟩ := a.property
  exact ⟨_,Subtype.ext h⟩

theorem witness (p : Fm) (i : Nat) (a : Nat → Carrier r x y)
    (k : ∃ b, ¬ Holds r (setAt (fun j => (a j).val) i b) p) :
    ∃ c : Carrier r x y, ¬ Holds r (setAt (fun j => (a j).val) i c.val) p := by
  obtain ⟨z,d⟩ := encode (fun j => (a j).property.choose) (span p)
  let b := fun j => term r x y (digit z j)
  have eq (u) : Holds r (setAt b i u) p ↔ Holds r (setAt (fun j => (a j).val) i u) p := by
    apply holds_congr
    intro l f
    have v : l < span p := Nat.lt_of_not_le (fun t => by rw [above t] at f; contradiction)
    by_cases h : l = i
    · simp [setAt,h]
    simp only [setAt,h,↓reduceIte,b,d l v]
    exact (a l).property.choose_spec
  obtain ⟨u,v⟩ := k
  have t := pick r x (a:=b) (i:=i) (p:=p) ⟨u,fun g => v ((eq u).mp g)⟩
  exact ⟨⟨_,_,apply_term r x y p i z⟩,fun g => t ((eq _).mpr g)⟩

theorem holds (p : Fm) (a : Nat → Carrier r x y) :
    Holds (rel r x y) a p ↔ Holds r (fun j => (a j).val) p := by
  induction p generalizing a with
  | eq i j => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | mem i j => rfl
  | neg p ih => exact not_congr (ih a)
  | imp p q g h => exact imp_congr (g a) (h a)
  | all i p ih =>
    have e (u : Carrier r x y) : (fun j => (setAt a i u j).val) =
        setAt (fun j => (a j).val) i u.val := by
      funext j
      by_cases z : j = i <;> simp [setAt,z]
    simp only [Holds,ih,e]
    refine ⟨?_,fun t u => t u.val⟩
    intro h v
    apply Classical.byContradiction
    intro no
    obtain ⟨z,k⟩ := witness r x y p i a ⟨v,no⟩
    exact k (h z)

def inclusion : SemanticMap (rel r x y) r := ⟨Subtype.val,holds r x y⟩

theorem pure (U : PureZF r) : PureZF (rel r x y) :=
  ⟨fun p h a => (holds r x y p a).mpr (U.fixed p h _),
    fun p a => (holds r x y _ a).mpr (U.separationFor p _),
    fun p a => (holds r x y _ a).mpr (U.replacementFor p _)⟩

end Hull

end
end YarnI3
