import F1PA.HistoryTape
/-! A cofinal pairing schedule. At time pair(q,n) visit request q.
Every request is visited after every given time. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

theorem first_satisfying [IsPA M] {P : M → Prop} (D : Definable P) (p : P x) :
    ∃ y, P y ∧ ∀ z, lt z y → ¬ P z := by
  let Q := fun v => P v → ∃ y, P y ∧ ∀ z, lt z y → ¬ P z
  have f : Definable Q := by unfold Q; definable
  suffices Q x from this p
  apply strong_induction_on x f
  intro y ih k
  by_cases h : ∃ z, lt z y ∧ P z
  · obtain ⟨z,m,a⟩ := h
    exact ih z m a
  exact ⟨y,k,fun z l a => h ⟨z,l,a⟩⟩

structure Process (M : Type) [Ops M] where
  start : M
  has : M → M → Prop
  ready : M → M → Prop
  done : M → M → Prop
  viable : M → Prop
  hasDef : Definable₂ has
  readyDef : Definable₂ ready
  doneDef : Definable₂ done
  viableDef : Definable viable
  initial : viable start
  later : ∀ q c d, (∀ a, has c a → has d a) → ready q c → ready q d
  dense : ∀ q c, viable c → ready q c → ¬done q c →
    ∃ d, (∀ a, has c a → has d a) ∧ viable d ∧ done q d

namespace Process
variable (P : Process M)
def Ext (c d : M) := ∀ a, P.has c a → P.has d a
def Candidate (i c d : M) := P.Ext c d ∧ P.viable d ∧
  ∀ q n, i = pair q n → P.ready q c → P.done q d
def First (i c d : M) := P.Candidate i c d ∧ ∀ e, lt e d → ¬P.Candidate i c e
def Next (x d : M) := ∃ i c, x = pair i c ∧ P.First i c d

theorem ext_def : Definable₂ P.Ext := by
  have h := P.hasDef
  unfold Ext
  definable

theorem candidate_def (i c : M) : Definable (P.Candidate i c) := by
  have x := P.hasDef
  have h := P.viableDef
  have g := P.readyDef
  have t := P.doneDef
  unfold Candidate Ext
  definable

theorem next_def : Definable₂ P.Next := by
  have x := P.hasDef
  have h := P.viableDef
  have g := P.readyDef
  have t := P.doneDef
  unfold Next First Candidate Ext
  definable

def update : Update M := ⟨P.start,P.Next,P.next_def⟩
def Stage : M → M → Prop := P.update.Stage

variable [IsPA M]
theorem next_iff : P.Next (pair i c) d ↔ P.First i c d := by
  refine ⟨?_,fun v => ⟨_,_,rfl,v⟩⟩
  rintro ⟨a,b,h,t⟩
  obtain ⟨rfl,rfl⟩ := pair_inj h
  exact t

theorem next_exists (i : M) (o : P.viable c) : ∃ d, P.First i c d := by
  by_cases h : ∃ q n, i = pair q n ∧ P.ready q c ∧ ¬ P.done q c
  · obtain ⟨q,n,e,r,t⟩ := h
    obtain ⟨d,k,v,m⟩ := P.dense q c o r t
    apply first_satisfying (P.candidate_def i c) (x:=d)
    refine ⟨k,v,?_⟩
    intro q' n' l _
    exact (pair_inj (e.symm.trans l)).1 ▸ m
  apply first_satisfying (P.candidate_def i c) (x:=c)
  exact ⟨fun _ a => a,o,fun q n m a => Classical.byContradiction (fun t => h ⟨q,n,m,a,t⟩)⟩

theorem unique (b : P.First i c d) (t : P.First i c e) : d = e :=
  le_antisymm (le_of_not_lt (fun p => b.2 _ p t.1)) (le_of_not_lt (fun p => t.2 _ p b.1))

theorem initial_stage : P.Stage (num 0) P.start := P.update.initial

theorem advance (a : P.Stage i c) (u : P.First i c d) : P.Stage (S i) d :=
  P.update.advance a (P.next_iff.mpr u)

theorem pred (u : P.Stage (S i) d) : ∃ c, P.Stage i c ∧ P.First i c d := by
  obtain ⟨c,h,k⟩ := P.update.pred u
  exact ⟨_,h,P.next_iff.mp k⟩

end Process
end
end F1PA.Reading
