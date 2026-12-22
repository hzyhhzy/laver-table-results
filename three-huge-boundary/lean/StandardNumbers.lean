import AxiomReading
import Mathlib.SetTheory.ZFC.Basic

/-!
# Numerical symbols in the actual membership structure

This check of the object language is independent of the bounded reflection
argument. All the quantifiers below range over actual sets in the indicated
Lean universe. The unused unary symbol of the signature is interpreted as
the identity.
-/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 VonNeumannArithmetic WholenessProof
open SetArithmetic (Form Holds)
open AxiomReading (InductiveSet)
open private LaverWA0.VonNeumannArithmetic.eval_iff from Q5Bounds.Theory.VonNeumannArithmetic
universe u

def V : Structure.{0,0,0,u+1} lang where
  Carrier _ := ZFSet.{u}
  nonempty _ := ⟨∅⟩
  funcInterp | (), .cons x .nil => x
  relInterp | (), .cons x (.cons y .nil) => x ∈ y

def mem (x y : ZFSet.{u}) := x ∈ y
def num : Nat → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (num n) (num n)

theorem in_num {x : ZFSet.{u}} {n : Nat} : x ∈ num n ↔ ∃ i < n, num i = x := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨i,h,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,h,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with a|b
      · exact .inl (by rw [a])
      · exact .inr ⟨i,b,rfl⟩

theorem num_injective : Function.Injective num.{u} := by
  intro x y e
  rcases lt_trichotomy x y with h|h|h
  · exact (ZFSet.mem_irrefl (num.{u} y) (in_num.mpr ⟨x,h,e⟩)).elim
  · exact h
  · exact (ZFSet.mem_irrefl (num.{u} x) (in_num.mpr ⟨y,h,e.symm⟩)).elim

theorem mem_num {i j : Nat} : mem.{u} (num i) (num j) ↔ i < j := by
  rw [mem,in_num]
  exact ⟨fun ⟨_,h,e⟩ => num_injective e ▸ h, fun h => ⟨i,h,rfl⟩⟩

theorem isEmpty (x : ZFSet.{u}) : Empty mem x ↔ x = ∅ := by
  constructor
  · exact fun h => ZFSet.ext fun z => iff_of_false (h z) (ZFSet.notMem_empty z)
  · rintro rfl z
    exact ZFSet.notMem_empty z

theorem succ_iff {x y : ZFSet.{u}} :
    (∀ z, mem z y ↔ mem z x ∨ z = x) ↔ y = insert x x := by
  constructor
  · intro h
    exact ZFSet.ext fun z => (h z).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
  · rintro rfl z
    exact ZFSet.mem_insert_iff.trans or_comm

theorem number_iff {n : Nat} (i : Fin n) (s : Fin n → ZFSet.{u}) :
    Holds mem (number i) s ↔ ∃ k, s i = num k := by
  rw [AxiomReading.readNumber]
  constructor
  · intro h
    have ind : InductiveSet mem (ZFSet.range num.{u}) := by
      refine ⟨⟨∅,(isEmpty _).mpr rfl,ZFSet.mem_range.mpr ⟨0,rfl⟩⟩,?_⟩
      intro x hx
      obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨num (k+1),succ_iff.mpr rfl,ZFSet.mem_range.mpr ⟨k+1,rfl⟩⟩
    obtain ⟨k,a⟩ := ZFSet.mem_range.mp (h _ ind)
    exact ⟨k,a.symm⟩
  · rintro ⟨k,hk⟩ a ha
    rw [hk]
    clear hk
    induction k with
    | zero =>
      obtain ⟨x,e,h⟩ := ha.1
      rw [(isEmpty x).mp e] at h
      exact h
    | succ k ih =>
      obtain ⟨y,e,h⟩ := ha.2 _ ih
      rw [succ_iff.mp e] at h
      exact h

theorem successor_iff {n : Nat} (x y : Fin n) (s : Fin n → ZFSet.{u}) :
    Holds mem (successor x y) s ↔ s y = insert (s x) (s x) := by
  rw [← succ_iff]
  simp only [successor,eval_all,LaverWA0.VonNeumannArithmetic.eval_iff,
    eval_mem,eval_or,eval_eq]
  rfl

theorem doubleton_iff (x y p : ZFSet.{u}) : Doubleton mem x y p ↔ p = {x,y} := by
  constructor
  · exact fun h => ZFSet.ext fun z => (h z).trans ZFSet.mem_pair.symm
  · rintro rfl z
    exact ZFSet.mem_pair

theorem ordered_iff (x y p : ZFSet.{u}) : Ordered mem x y p ↔ p = ZFSet.pair x y := by
  have h : ({x,x} : ZFSet) = {x} := by
    apply ZFSet.ext
    intro a
    rw [ZFSet.mem_pair,ZFSet.mem_singleton]
    exact ⟨fun e => e.elim id id,Or.inl⟩
  simp only [Ordered,doubleton_iff,h,ZFSet.pair]
  constructor
  · rintro ⟨s,t,rfl,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨{x},{x,y},rfl,rfl,rfl⟩

theorem entry_iff (g x y : ZFSet.{u}) : Entry mem g x y ↔ ZFSet.pair x y ∈ g := by
  unfold Entry
  simp only [ordered_iff,exists_eq_left]
  rfl

def sequence (f : Nat → ZFSet.{u}) := ZFSet.range fun i => ZFSet.pair (num i) (f i)

theorem sequence_entry {f : Nat → ZFSet.{u}} {x y : ZFSet.{u}} :
    Entry mem (sequence f) x y ↔ ∃ i, num i = x ∧ f i = y := by
  rw [entry_iff,sequence,ZFSet.mem_range]
  simp only [ZFSet.pair_inj]

theorem at_sequence {f : Nat → ZFSet.{u}} {i : Nat} :
    Entry mem (sequence f) (num i) (f i) := sequence_entry.mpr ⟨i,rfl,rfl⟩

def Functional (g : ZFSet.{u}) : Prop :=
  ∀ x y z, Entry mem g x y → Entry mem g x z → y = z

theorem seq_functional (f : Nat → ZFSet.{u}) : Functional (sequence f) := by
  intro x y z h k
  obtain ⟨i,rfl,rfl⟩ := sequence_entry.mp h
  obtain ⟨j,e,rfl⟩ := sequence_entry.mp k
  exact congrArg f (num_injective e.symm)

#print axioms number_iff
#print axioms seq_functional
end Q5Bounds.StandardReading
end
