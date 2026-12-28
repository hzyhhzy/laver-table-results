import F1PA.Semantics
import F1PA.Reduction
import F1Segments.Digits
import F1Segments.Segment

/-! Interpretation of the *closed PA formula*, all the way down to the
five tape rules. No bounded search for individual inputs is used. -/
namespace F1PA.StdN
open F1.Tape Laver.Arith LaverReflection
noncomputable section

def context (x d B l c i r : Nat) : Env 7 :=
  push (push (push (push (push (push (push empty x) d) B) l) c) i) r

def prev : Prior := fun k xs => someLt (slot 5) fun j =>
  digit (slot 2) (slot 4) j (LaverReflection.tag k xs)

variable (x d B l c i r : Nat)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem look_ok : sat (context x d B l c i r) (lookRule prev (slot 6) 7) ↔
    ∃ u a b t, r = encode (.look u a b t) ∧ step (seen B c i) (.look u a b t) := by
  simp only [lookRule,prev,row₄,two,three,four,someLt,someF,eqn,both,less,sat_and,sat_ex,
    sat_or,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  simp only [step,seen,F1.Tape.read,Nat.lt_succ_iff]
  exact Iff.rfl
theorem power_ok : sat (context x d B l c i r) (powerRule prev (slot 6) 7) ↔
    ∃ u a b, r = encode (.power u a b) ∧ step (seen B c i) (.power u a b) := by
  simp only [powerRule,prev,row₃,two,three,someLt,someF,eqn,both,less,sat_and,sat_ex,
    sat_or,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  simp only [step,seen,F1.Tape.read,Nat.lt_succ_iff]
  exact Iff.rfl
theorem query_ok : sat (context x d B l c i r) (queryRule prev (slot 6) 7) ↔
    ∃ u a b t, r = encode (.query u a b t) ∧ step (seen B c i) (.query u a b t) := by
  simp only [queryRule,prev,row₄,two,three,four,someLt,someF,eqn,both,less,sat_and,sat_ex,
    sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  simp only [step,seen,F1.Tape.read,Nat.lt_succ_iff]
  exact Iff.rfl
theorem skip_ok : sat (context x d B l c i r) (skipRule prev (slot 6) 7) ↔
    ∃ u a b, r = encode (.skip u a b) ∧ step (seen B c i) (.skip u a b) := by
  simp only [skipRule,prev,row₃,two,three,someLt,someF,eqn,both,less,sat_and,sat_ex,
    sat_or,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  simp only [step,seen,F1.Tape.read,Nat.lt_succ_iff]
  exact Iff.rfl
theorem halt_ok : sat (context x d B l c i r) (haltRule prev (slot 6) 7) ↔
    ∃ u a, r = encode (.halt u a) ∧ step (seen B c i) (.halt u a) := by
  simp only [haltRule,prev,row₂,two,three,someLt,someF,eqn,both,less,sat_and,sat_ex,
    sat_or,sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  simp only [step,seen,F1.Tape.read,Nat.lt_succ_iff]
  exact Iff.rfl
theorem rule_ok : sat (context x d B l c i r) (f1Rule prev (slot 6) 7) ↔
    ∃ a, r = encode a ∧ step (seen B c i) a := by
  simp only [f1Rule,sat_or,look_ok,power_ok,query_ok,skip_ok,halt_ok]
  constructor
  · rintro (⟨u,a,b,t,w⟩|⟨u,a,b,w⟩|⟨u,a,b,t,w⟩|⟨u,a,b,w⟩|⟨u,a,w⟩)
    · exact ⟨.look u a b t,w⟩
    · exact ⟨.power u a b,w⟩
    · exact ⟨.query u a b t,w⟩
    · exact ⟨.skip u a b,w⟩
    · exact ⟨.halt u a,w⟩
  · rintro ⟨a,w⟩
    cases a with
    | look => exact .inl ⟨_,_,_,_,w⟩
    | power => exact .inr (.inl ⟨_,_,_,w⟩)
    | query => exact .inr (.inr (.inl ⟨_,_,_,_,w⟩))
    | skip => exact .inr (.inr (.inr (.inl ⟨_,_,_,w⟩)))
    | halt => exact .inr (.inr (.inr (.inr ⟨_,_,w⟩)))

def actualLines (x d B c l : Nat) :=
  ∀ i, i < l → ∃ r, r < B ∧ F1.Tape.read B c i r ∧
    sat (context x d B l c i r) (f1Rule prev (slot 6) 7)

theorem lines_ok : actualLines x d B c l ↔ lines B c l := by
  unfold actualLines lines
  simp only [rule_ok]
  constructor
  · intro f i hi
    obtain ⟨_,_,h,a,rfl,g⟩ := f i hi
    exact ⟨a,h,g⟩
  · intro f i hi
    obtain ⟨a,h,g⟩ := f i hi
    exact ⟨_,h.1,h,a,rfl,g⟩

theorem tape_ok : sat (push (push empty x) d)
    (tape f1Rule (slot 1) (LaverReflection.tag 4 [N 0,slot 0]) 2) ↔
    ∃ B l c, d = pair B (pair l c) ∧ 1 < B ∧ c < B^l ∧
      (∃ i, i < l ∧ i+1 = l ∧ F1.Tape.read B c i (encode (.halt 0 x))) ∧ lines B c l := by
  simp only [← lines_ok x d]
  simp only [tape,two,three,someLt,everyLt,someF,each,eqn,both,less,arr,sat_and,sat_ex,
    sat,LaverReflection.tag,List.foldr,cons,digit,N,inc,plus,power,times,val]
  exact Iff.rfl

theorem halts_ok : sat (push empty x) (halts (slot 0) 1) ↔ F1.Tape.packed (.halt 0 x) := by
  change sat (push empty x) (.ex (tape f1Rule (slot 1) (LaverReflection.tag 4 [N 0,slot 0]) 2)) ↔ _
  rw [sat_ex]
  simp only [tape_ok]
  constructor
  · rintro ⟨_,B,l,c,_,h⟩; exact ⟨B,l,c,h⟩
  · rintro ⟨B,l,c,h⟩; exact ⟨_,B,l,c,rfl,h⟩

theorem halt_iff_run : sat (push empty x) F1PA.Halt ↔ ∃ v, F1.Value x v :=
  (halts_ok x).trans (packed_halt _ _)

/-- The closed PA sentence does express exactly the intended totality
predicate in the standard model. -/
theorem tot_correct : sat empty Tot ↔ F1.Total := by
  change (∀ x, sat (push empty x) F1PA.Halt) ↔ ∀ x, ∃ v, F1.Value x v
  exact forall_congr' halt_iff_run

theorem segment_record {O : Type} [LT O] (T : F1.Trace O) {m : Nat}
    (seg : F1.NoDesc T.kappa T.jmap m) (lt : x < m) :
    sat (push empty x) F1PA.Halt :=
  (halt_iff_run x).mpr (T.segment_halts seg lt)

end
end F1PA.StdN
