import Mathlib.SetTheory.Cardinal.Regular
import ThreeHuge.Finite

/-! Raw data with no validity predicates yet. The trees have a large ambient
type. Only the accepted ones will need small cardinal bounds. -/
noncomputable section
open Cardinal
open scoped Classical
set_option linter.unusedSectionVars false
namespace ThreeHuge
universe u
variable {O : Type u}

structure Face (O : Type u) where
  d : O
  c : O
  f : O → O

variable [LinearOrder O] [OrderTop O] [OrderBot O]

def Face.one : Face O := ⟨⊤,⊤,id⟩

structure Face.Fits (p : Face O) (t : O) : Prop where
  cd : p.c ≤ p.d
  dt : p.d < t
  into : ∀ i, i < p.d → p.f i < t
  stop : ∀ i, p.d ≤ i → p.f i = ⊤
  fixed : ∀ i, i < p.c → p.f i = i
  mono : ∀ i j, i < j → j < p.d → p.f i < p.f j
  crosses : ∀ z, p.c < z → z ≤ p.d → ∃ i, i < z ∧ z ≤ p.f i

inductive Tree (O : Type u) : Type u where
  | unit
  | mk (level : O) (face : Face O) (key val view : O → Tree O)

namespace Tree
abbrev E : Tree O := .unit
instance : Inhabited (Tree O) := ⟨E⟩

def level : Tree O → O
  | .unit => ⊥
  | .mk t _ _ _ _ => t

def face : Tree O → Face O
  | .unit => Face.one
  | .mk _ p _ _ _ => p

abbrev dom (a : Tree O) := a.face.d
abbrev crit (a : Tree O) := a.face.c
abbrev act (a : Tree O) := a.face.f

def cut (z : O) : Tree O → Tree O
  | .unit => E
  | .mk t p key val view => if z < t then view z else .mk t p key val view

/-- The lookup is deliberately a total function. Only keys from the
specified domain will ever be queried by a well-formed product. -/
def getKey (key : O → Tree O) (b : Tree O) : O :=
  if h : ∃ i, key i = b then h.choose else ⊥

def tab : Tree O → Tree O → Tree O
  | .unit, b => b
  | .mk _ _ key val _, b => val (getKey key b)

def op (a b : Tree O) := a.tab (cut a.dom b)

@[simp] theorem unit_level : (E : Tree O).level = ⊥ := rfl
@[simp] theorem unit_dom : (E : Tree O).dom = ⊤ := rfl
@[simp] theorem unit_crit : (E : Tree O).crit = ⊤ := rfl
@[simp] theorem unit_act (i : O) : (E : Tree O).act i = i := rfl
@[simp] theorem cut_unit (z : O) : cut z E = E := rfl
@[simp] theorem tab_unit_left (b : Tree O) : (E : Tree O).tab b = b := rfl

theorem cut_of_le {z : O} {a : Tree O} (h : a.level ≤ z) : cut z a = a := by
  cases a with
  | unit => rfl
  | mk t p k v r => exact if_neg (not_lt.mpr h)

@[simp] theorem op_unit_left (b : Tree O) : (E : Tree O).op b = b := by
  rw [op,tab_unit_left,unit_dom,cut_of_le le_top]

theorem op_small {a b : Tree O} (h : b.level ≤ a.dom) : a.op b = a.tab b := by
  rw [op,cut_of_le h]

/-- A non-unit left factor always produces one of its actual children. -/
def Child (b a : Tree O) : Prop := a ≠ E ∧ ∃ x, b = a.tab x

theorem child_wf : WellFounded (Child (O:=O)) := by
  constructor
  intro x
  induction x with
  | unit => exact Acc.intro _ (fun _ h => (h.1 rfl).elim)
  | mk t p k v r _ ih _ =>
    refine Acc.intro _ ?_
    rintro b ⟨_,x,rfl⟩
    exact ih (getKey k x)

theorem op_wf : WellFounded (fun b a : Tree O => a ≠ E ∧ ∃ x, b = a.op x) :=
  Subrelation.wf (@fun a b h => by
    obtain ⟨hn,x,hx⟩ := h
    exact ⟨hn,cut b.dom x,hx⟩) child_wf

/-- Fix a canonical list of keys. Outside of actual small nonempty sets
the arbitrary default will never be used to infer a lookup equation. -/
def keys (D : Set (Tree O)) : O → Tree O :=
  if h : ∃ k : O → Tree O, Set.range k = D then h.choose else fun _ => E

theorem keys_ok {D : Set (Tree O)} (he : E ∈ D) (h : #D ≤ #O) :
    Set.range (keys D) = D := by
  have en : ∃ k : O → Tree O, Set.range k = D := by
    letI : Nonempty D := ⟨⟨E,he⟩⟩
    obtain ⟨j⟩ := h
    obtain ⟨g,hg⟩ := Function.Injective.hasLeftInverse j.injective
    refine ⟨fun i => (g i).val,Set.ext fun b => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩; exact (g i).property
    · intro hb
      refine ⟨j ⟨b,hb⟩,?_⟩
      exact congrArg Subtype.val (hg ⟨b,hb⟩)
  rw [keys,dif_pos en]
  exact en.choose_spec

def pack (t : O) (p : Face O) (D : Set (Tree O))
    (g : Tree O → Tree O) (r : O → Tree O) : Tree O :=
  .mk t p (keys D) (fun i => g (keys D i)) (fun z => if z < t then r z else E)

theorem pack_ne (t : O) (p : Face O) (D : Set (Tree O))
    (g : Tree O → Tree O) (r : O → Tree O) : pack t p D g r ≠ E := by
  intro h; cases h

theorem pack_tab {t : O} {p : Face O} {D : Set (Tree O)}
    {g : Tree O → Tree O} {r : O → Tree O} (he : E ∈ D) (h : #D ≤ #O)
    (b : Tree O) (hb : b ∈ D) : (pack t p D g r).tab b = g b := by
  change g (keys D (getKey (keys D) b)) = g b
  have ex : ∃ i, keys D i = b := by
    change b ∈ Set.range (keys D)
    rw [keys_ok he h]; exact hb
  rw [getKey, dif_pos ex, ex.choose_spec]

theorem pack_cut {t : O} {p : Face O} {D : Set (Tree O)}
    {g : Tree O → Tree O} {r : O → Tree O} {z : O} (h : z < t) :
    cut z (pack t p D g r) = r z := by simp [pack,cut,h]

theorem pack_congr {t : O} {p : Face O} {D : Set (Tree O)}
    {g g' : Tree O → Tree O} {r r' : O → Tree O}
    (he : E ∈ D) (h : #D ≤ #O)
    (hg : ∀ b ∈ D, g b = g' b) (hr : ∀ z, z < t → r z = r' z) :
    pack t p D g r = pack t p D g' r' := by
  unfold pack
  congr 1
  · funext i
    apply hg
    have hmem : keys D i ∈ Set.range (keys D) := Set.mem_range_self i
    rwa [keys_ok he h] at hmem
  · funext z
    split
    · exact hr _ ‹_›
    · rfl

end Tree
end ThreeHuge
