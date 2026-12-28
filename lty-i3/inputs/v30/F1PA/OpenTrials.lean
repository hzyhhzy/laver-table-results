import F1PA.Packets
/-! A trial is a code in the outer model. Its height and tail-length
requirements are combined into one lower bound. A condition is exactly a
binary set of facts. No external finiteness assumption on the bit set. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open Packet (Sub)
structure Trials (M : Type) [Ops M] where
  large : M → M → Prop
  satisfies : M → M → Prop
  largeDef : Definable₂ large
  satDef : Definable₂ satisfies
  smaller : ∀ w i j, le i j → large w j → large w i
  supply : ∀ i, ∃ w, large w i

namespace Trials
variable (T : Trials M)

def meets (w c : M) := ∀ a, bit c a → T.satisfies w a
def atSize (c n : M) := ∃ w, T.large w n ∧ T.meets w c
def viable (c : M) := ∀ n, T.atSize c n
def compatible (c d : M) :=
  ∀ n, ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d

theorem meets_def : Definable₂ T.meets := by
  have h := T.satDef
  have r := Packet.bit_def (M:=M)
  unfold meets
  definable
theorem size_def : Definable₂ T.atSize := by
  have h := T.satDef
  have u := T.largeDef
  unfold atSize
  definable
theorem viable_def : Definable T.viable := by
  have h := T.satDef
  have t := T.largeDef
  unfold viable
  definable
theorem comp_def : Definable₂ T.compatible := by
  have h := T.satDef
  have u := T.largeDef
  unfold compatible
  definable

theorem restrict {w : M} (p : T.meets w d) (s : Sub c d) : T.meets w c :=
  fun a f => p a (s a f)

theorem weaken (o : T.viable d) (s : Sub c d) : T.viable c := by
  intro n
  obtain ⟨w,r,h⟩ := o n
  exact ⟨_,r,T.restrict h s⟩

variable [IsPA M]
theorem empty : T.viable (num 0) := by
  intro n
  obtain ⟨w,h⟩ := T.supply n
  exact ⟨_,h,fun _ b => (not_lt_zero _ (Packet.below b)).elim⟩

theorem join (h : T.compatible c d) :
    ∃ e, Sub c e ∧ Sub d e ∧ T.viable e := by
  obtain ⟨e,m⟩ := Packet.union c d
  refine ⟨_,fun a p => (m a).mpr (.inl p),fun a p => (m a).mpr (.inr p),?_⟩
  intro n
  obtain ⟨w,g,u,v⟩ := h n
  exact ⟨_,g,fun a p => ((m a).mp p).elim (u a) (v a)⟩

theorem join_iff : T.compatible c d ↔ ∃ e, Sub c e ∧ Sub d e ∧ T.viable e := by
  refine ⟨T.join,?_⟩
  rintro ⟨e,a,b,o⟩ n
  obtain ⟨w,l,s⟩ := o n
  exact ⟨_,l,T.restrict s a,T.restrict s b⟩

/-- The witness may vary with the trial. Its tuple of names has to come
from a bounded set of codes once the condition and request are fixed. -/
theorem uniform {A : M → Prop} (D : Definable A)
    (u : ∀ n, ∃ d, lt d b ∧ A d ∧ ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d) :
    ∃ d, lt d b ∧ A d ∧ T.compatible c d := by
  let R := fun d n => A d ∧ ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d
  have df : Definable₂ R := by
    have t := T.largeDef
    have m := T.satDef
    unfold R
    definable
  have f : ∀ i l j, lt j l → R i l → R i j := by
    rintro i l j p ⟨a,w,v,k,r⟩
    exact ⟨a,w,T.smaller _ _ _ (le_of_lt p) v,k,r⟩
  obtain ⟨d,v,m⟩ := Packet.uniform df f u
  exact ⟨d,v,(m (num 0)).1,fun n => (m n).2⟩

/-- In particular, failure to find any compatible answer below the
bound gives one threshold excluding all these answers simultaneously. -/
theorem blocked {A : M → Prop} (D : Definable A)
    (none : ∀ d, lt d b → A d → ¬ T.compatible c d) :
    ∃ n, ∀ w, T.large w n → T.meets w c → ∀ d, lt d b → A d → ¬ T.meets w d := by
  apply Classical.byContradiction
  intro h
  have u : ∀ n, ∃ d, lt d b ∧ A d ∧ ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d := by
    intro n
    apply Classical.byContradiction
    exact fun m => h ⟨n,fun w l g d k z v => m ⟨_,k,z,_,l,g,v⟩⟩
  obtain ⟨_,v,a,t⟩ := T.uniform D u
  exact none _ v a t

end Trials

end
end F1PA.Reading

