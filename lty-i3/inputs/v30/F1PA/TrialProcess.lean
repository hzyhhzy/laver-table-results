import F1PA.OpenTrials
/-! From finite realization problems to a fair process. Answers are
packets of positive facts, so old decisions survive combining packets. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open Packet (Sub)

structure Agenda (M : Type) [Ops M] where
  active : M → M → Prop
  offer : M → M → Prop
  activeDef : Definable₂ active
  offerDef : Definable₂ offer
  later : ∀ q c d, Sub c d → active q c → active q d

namespace Agenda
variable (A : Agenda M) (T : Trials M)

def done (q c : M) := ∃ d, A.offer q d ∧ Sub d c
theorem done_def : Definable₂ A.done := by
  have h := Packet.bit_def (M:=M)
  have k := A.offerDef
  unfold done Packet.Sub
  definable

/-- For any requested residual height/length n there is an answer from
one bounded alphabet and a *single* trial for it and all the old facts. -/
def Finite (q c : M) := ∃ b, ∀ n, ∃ d, lt d b ∧ A.offer q d ∧
  ∃ w, T.large w n ∧ T.meets w c ∧ T.meets w d

def Feasible := ∀ q c, T.viable c → A.active q c → A.Finite T q c

theorem advance {b : M}
    (o : T.viable c) (lift : ∀ n, ∃ l, ∀ w, T.large w l → T.meets w c →
      ∃ d, lt d b ∧ A.offer q d ∧ ∃ w', T.large w' n ∧ T.meets w' c ∧ T.meets w' d) :
    A.Finite T q c := by
  refine ⟨b,fun n => ?_⟩
  obtain ⟨l,h⟩ := lift n
  obtain ⟨_,a,k⟩ := o l
  exact h _ a k

theorem single [IsPA M] (o : T.viable c) (v : A.offer q d)
    (lift : ∀ n, ∃ l, ∀ w, T.large w l → T.meets w c →
      ∃ w', T.large w' n ∧ T.meets w' c ∧ T.meets w' d) :
    A.Finite T q c :=
  A.advance T (b:=S d) o fun n => by
    obtain ⟨l,k⟩ := lift n
    exact ⟨l,fun w t s => ⟨d,lt_succ_self d,v,k w t s⟩⟩

variable [IsPA M]
theorem extend (h : A.Finite T q c) : ∃ d, Sub c d ∧ T.viable d ∧ A.done q d := by
  obtain ⟨b,u⟩ := h
  have D : Definable (A.offer q) := app₂ A.offerDef (dt_const _) (dt_var 0)
  obtain ⟨r,_,a,s⟩ := T.uniform D u
  obtain ⟨d,k,v,o⟩ := T.join s
  exact ⟨d,k,o,_,a,v⟩

def process (F : A.Feasible T) : Process M where
  start := num 0
  has := bit
  ready := A.active
  done := A.done
  viable := T.viable
  hasDef := Packet.bit_def
  readyDef := A.activeDef
  doneDef := A.done_def
  viableDef := T.viable_def
  initial := T.empty
  later := A.later
  dense := fun q c o h _ => A.extend T (F q c o h)

variable {T A} (F : A.Feasible T)

theorem answer (r : ∃ i c, (A.process T F).Stage i c ∧ A.active q c) :
    ∃ d, A.offer q d ∧ ∀ a, bit d a → (A.process T F).Selected a := by
  obtain ⟨i,c,t,w⟩ := r
  obtain ⟨e,p,d,h,g⟩ := (A.process T F).fair t w
  exact ⟨d,h,fun a v => ⟨_,_,p,g _ v⟩⟩

theorem together {P : M → Prop} (D : Definable P) (u : ∃ n, ∀ x, P x → lt x n)
    (r : ∀ x, P x → (A.process T F).Selected x) (n : M) :
    ∃ w, T.large w n ∧ ∀ x, P x → T.satisfies w x := by
  obtain ⟨c,t,h⟩ := (A.process T F).realize D u r
  obtain ⟨w,g,z⟩ := (show T.viable c from t) n
  exact ⟨_,g,fun x p => z _ (h _ p)⟩

theorem together₂ (u : (A.process T F).Selected a) (v : (A.process T F).Selected b)
    (n : M) : ∃ w, T.large w n ∧ T.satisfies w a ∧ T.satisfies w b := by
  obtain ⟨i,c,p,h⟩ := u
  obtain ⟨j,d,s,g⟩ := v
  obtain ⟨_,e,t,k,l⟩ := (A.process T F).joins p s
  obtain ⟨w,r,m⟩ := (show T.viable e from (A.process T F).viable_at t) n
  exact ⟨_,r,m _ (k _ h),m _ (l _ g)⟩

end Agenda

end
end F1PA.Reading

