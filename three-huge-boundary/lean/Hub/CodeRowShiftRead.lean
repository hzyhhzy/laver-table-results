import Hub.TermVector
import Hub.CodeRowShiftValue
import Hub.CodeRowReportAssemble
import Hub.CodeRowMPTagInjective
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowTrailEnter
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowBinderAlignPush
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicSpecialSlots
import Hub.CodeRowLogicMultipleConflict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead
section




/-! # Reading a strengthening comparison at depth zero

The two assignments need only agree at the free slots. There is no
bound slot below zero, and the discarded free variable need not match
any new bound variable.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap)
open MP.Witness.Reach (Base)
open MP (sat satDepth satMap)
open Propositional (law)
open Recognize (site)
open Rejection.Trail (Fits done)
open Alignment (oldFree freeMap matching matchingAt matchingSize matchingUse emptyBand takeBoth)

variable {n : Nat} {Γ : List (HF.Formula n)} {U T D N z b y τ x : Fin n}

abbrev compare (formula : Bool) (U T D N z b y : Fin n) :=
  matching false formula U T D N z b y

def AtZero (Γ : List (HF.Formula n)) (U T D N b y : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Pf Δ (number z) 0 → Pf Δ (empty z) 0 →
    Pf Δ (compare true (f U) (f T) (f D) (f N) z (f b) (f y)) (2^239)

theorem atDepthZero (e : Pf Γ (empty z) 0)
    (rows : Pf Γ (compare true U T D N z b y) (2^239))
    (live : Pf Γ (.mem x U) 8192) (source : Pf Γ (.mem τ U) 24)
    (m : Pf Γ (oldFree T τ x N) 24)
    (p : Pf Γ (sat U D b τ) 512) : Pf Γ (sat U D y x) (2^240) := by
  have ok : Fits Γ (.imp .bot .bot) 2 :=
    (done (get (Γ:=HF.Formula.bot :: Γ) (d:=0) List.mem_cons_self)).imp
  have both : Pf Γ (matchingAt false U T N z τ x) 8240 :=
    (done source).and ((done live).and ((done m).and ((done (emptyBand e T τ x)).and ok)))
      ((matchingSize false U T N z τ x).trans (by decide : 850 ≤ 2^245))
  have u := matchingUse rows both
  change Pf Γ (law (sat U D b τ) (sat U D y x)) _ at u
  exact pad (ap (u.left (fit (by simp only [depth_and,depth,satDepth]; decide))) p) (by decide)

theorem transfer (A : Base Γ) (rows : AtZero Γ U T D N b y) : Shift Γ U T D N b y x := by
  intro m Δ f j t live source h v
  have k := (DecoderArithmetic.Values.zero (A.map j).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=sat (f U) (f D) (f y) (f x)) (d:=2^240)
    k (of_decide_eq_true rfl) (by rw [satDepth]; decide) ?_) (by decide)
  intro Θ l nz ez
  have g := carry l h
  rw [freeMap] at g
  have w := carry l v
  rw [satMap] at w
  rw [satMap]
  exact atDepthZero ez (rows (Force.comp j l) 0 nz ez) (carry l live) (carry l source) g w

theorem fromRows
    (rows : ∀ Δ, Force.extend id hypotheses Δ →
      Rejection.Probe.Tester MatrixEval.RejectPath.Unary.bad Δ loc →
      AtZero Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10)) :
    FromAll (opened (initial 1) 4) (shifted id) 0 := by
  refine UnderTest.read ?_ assignment
  intro Δ e test
  exact transfer (Rejection.lookupBase.map (Force.comp toRow e)) (rows Δ e test)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNumbers
section



/-! # Reading the weakening and substitution tags on actual unary proof rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf get pad extra ap)
open private Line.rename_num from Hub.ClassCost

theorem tagAt30 : Pf (Unary.initial 1) (numeralF 5 30) (2^224) := by
  have w := Recognize.numbers (rowOf registered)
  have j := Recognize.nextNumeral (by decide) w.base w.ab
  have k := Recognize.nextNumeral (k:=29) (by decide) j (w.bc.enlarge le_rfl (by decide))
  have m := Input.membership (Unary.data 1).1.eq
  have e : Pf (Unary.initial 1) (.eq 5 1) 168 := get (.tail _ List.mem_cons_self)
  exact pad (Recognize.moveNumber (i:=30) (by decide) (pad m (by decide)) e
    (extra _ (extra _ k))) (by decide)

theorem tagAt31 : Pf (Unary.initial 0) (numeralF 5 31) (2^224) := by
  have w := (Recognize.numbers (rowOf registered)).bound
  have e : Pf (Unary.initial 0) (.eq 5 0) 0 := get (.tail _ List.mem_cons_self)
  have E := (Unary.data 0).1.eq
  have a : Order.AtRank.Agree Strong.K (Unary.initial 0)
      (fun _ : Fin 1 => 0) (fun _ => 5) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have b := Probe.literalSize (0 : Fin 1)
  have q := Order.AtRank.congr E (numeralF 0 31) (by unfold Strong.K;omega)
    _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at q
  exact pad (ap q (extra _ (extra _ w))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNumbers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks
section





/-! # Reading the three unary tests at the actual line -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0
open MP.Witness (fork into)
open Recognize (site)
open Row.Rejection (funding additional tableOf registered)
open Rejection.Probe (Tester)
open Rejection.Probe.Logic (Paid)
open private renameId from Hub.CodeSetBlock

open Strong (Pf get pad carry)
open MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_num from Hub.ClassCost

namespace Weaken

def Rows : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ → Force.extend loc Rejection.seeded Δ → Paid Δ additional →
    Tester MatrixEval.RejectPath.Unary.bad Δ loc →
    AtZero Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10)

theorem Rows.read (p : Rows) : FromAll (opened (initial 1) 4) (shifted id) 0 := by
  refine fromRows ?_
  intro Δ e test
  have i := Force.comp toRow e
  intro m Θ f j
  exact p Δ e i (fees.map e) test j

end Weaken

namespace Subst
abbrev loc : Fin 17 → Fin 23 := shifted subMap
abbrev hypotheses := atAll loc 0 :: opened substitution 0
abbrev tag := numeralF (loc 5) 31

theorem here : Force.extend loc (initial 0) hypotheses := by
  have e := Force.comp (into (initial 0) 4) (into substitution 0)
  have i := Force.comp e (into (fork substitution 0) 1)
  have v := Force.comp i (Force.addContext (opened substitution 0) (atAll loc 0))
  exact v

theorem toRow : Force.extend loc Rejection.seeded hypotheses :=
  by
    have i := Force.comp (seed 0) here
    exact i

theorem fees : Paid hypotheses additional := funding.map (Force.comp (start 0) here)

theorem label : Pf hypotheses tag (2^224) := by
  have e := carry here Rejection.tagAt31
  rw [Line.rename_num] at e
  exact e

def Rows : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ → Force.extend loc Rejection.seeded Δ →
    Paid Δ additional → Tester MatrixEval.RejectPath.Unary.bad Δ loc → Pf Δ tag 0 →
    Pf Δ (reassign (loc (site 2)) (loc (site 3)) (loc 8) 0 (loc 10) (loc 9)) (2^241)

theorem Rows.read (p : Rows) : FromAll (opened substitution 0) (shifted subMap) 0 := by
  have old : Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
    have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
    rw [atAll,Children.answer,MP.satAt] at h
    exact h
  unfold FromAll
  rw [conclusion,Children.answer,MP.satAt]
  refine pad (Rejection.Probe.TestLaw.withUnary (d:=2^242)
    (q:=sat (loc (site 2)) (loc (site 3)) (loc 10) (loc 9)) toRow
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e test
  have ext := Force.addContext Δ tag
  have u : Force.extend id hypotheses (tag :: Δ) := Force.comp e ext
  have i := Force.comp toRow u
  have a := p _ u i (fees.map u) (test.map ext) (get List.mem_cons_self)
  have h := carry u old
  have l := carry e label
  rw [renameId] at h l
  exact pad ((useAssignment h a).inlineProof l) (by decide)
end Subst

structure Comparisons : Prop where
  generalize : Generalization.Rows
  weaken : Weaken.Rows
  substitute : Subst.Rows

theorem Comparisons.transfers (p : Comparisons) : Transfers :=
  ⟨p.generalize.checked,p.weaken.read,p.substitute.read⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterTables
section



/-! # The common finite-table obligation for generalization and weakening

Keep the source and target in the scanner's order. Both operations
give a successor equation for the premise arity. In strengthening
the scanner stores the new arity in its extra field instead.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Recognize (site)
open Row.Rejection (additional)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One.Counter (Missing)
open Strong (Pf)

def Countertables : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y a r N : Fin n},
    Force.extend f Rejection.seeded Γ → Paid Γ additional →
    Pf Γ (numeralF (f 5) (if head then 29 else 30)) 0 →
    Pf Γ (number v) 0 → Pf Γ (empty v) 0 →
    Pf Γ (number c) 512 → Pf Γ (number d) 512 →
    Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ (successor c N) 0 → d = (if head then N else c) → (head = false → a = N) →
    Pf Γ ((scanned head true (f (site 2)) (f (site 4)) (f (site 3)) N v x y).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g a) (g r) s →
      Pf Δ .bot (2^238+4096+4096)) →
    Pf Γ .bot (2^238+2^237)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReady
section





/-! # Recovering the comparison table at the actual scan

The record travels with both comparison formulas, the child arity and
the assignment used for Separation. In particular the denial concerns
the same zero as the first guard of the scan.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {head : Bool}
  {c d v x y N R l C M w s a r : Fin n}

structure Record (Γ : List (HF.Formula n)) (head : Bool) (f : Fin 17 → Fin n)
    (c d v x y N R l C M w : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  label : AddSeed.Pf Γ (numeralF (f 5) (if head then 29 else 30)) 0
  parent : Pf Γ (number c) 512
  next : AddSeed.Pf Γ (successor c N) 0
  arity : d = (if head then N else c)
  length : Length Γ R l
  range : ∃ i j, Wide Γ R v i j x y v d
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number w) 0
  value : AddSeed.Pf Γ (number C) 0
  succ : AddSeed.Pf Γ (successor w C) 0
  data : Compressed Γ head (f (site 2)) (f (site 4)) (f (site 3)) N l M w
  denied : Pf Γ ((scanned head true (f (site 2)) (f (site 4)) (f (site 3)) N v x y).imp .bot) 0

theorem Record.map (u : Record Γ head f c d v x y N R l C M w) (j : Force.extend g Γ Δ) :
    Record Δ head (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g N) (g R) (g l) (g C) (g M) (g w) := by
  have t := Strong.carry j u.denied
  rw [rename,scannedMap,rename] at t
  have z := carry j u.label
  rw [Line.rename_num] at z
  obtain ⟨i,h,p⟩ := u.range
  exact ⟨Force.comp u.scope j,u.paid.map j,z,MP.numMap j u.parent,succMap j u.next,
    by rw [u.arity,apply_ite g],u.length.map j,⟨g i,g h,p.map j⟩,num j u.size,
    num j u.factor,num j u.prod,num j u.value,succMap j u.succ,u.data.map j,t⟩

/-- The actual scan only needs closure, the auxiliary rows and the
failure of the requested comparison. -/
def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y N R l C M w : Fin n},
    Record Γ head f c d v x y N R l C M w →
    ∀ L Z l₀ D M₀ a r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound ∧
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.closeCheck) bound ∧
    Fits Γ (check.view σ fails) bound

theorem Record.missing (u : Record Γ head f c d v x y N R l C M w)
    (t : Checks) (p : Packet Γ s R l C M) : Missing Γ f c d v x y a r s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ bounds H
  obtain ⟨i,h,pref⟩ := u.range
  obtain ⟨s₁,s₂,s₃,s₄⟩ := p.access j A bounds.nl H
  have guards := (pref.map j).tests (L:=L) (Z:=Z) (X:=g (f 12)) (l₀:=l₀) (D:=D) (M₀:=M₀)
    (j:=g (f 11)) (h:=g (f 6)) (k:=g (f 5)) (u:=g (f 4)) (c:=g c)
    (t:=g a) (r:=g r) (l:=g l) (C:=g C) (M:=g M) A
  exact ⟨guards.1,guards.2.1,guards.2.2,t (u.map j) L Z l₀ D M₀ (g a) (g r)
    bounds s₁ s₂ s₃ s₄⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReady

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTables
section


/-! # Choosing a unary countertable before the search limit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Hub.ClassCost

theorem tables (checks : Checks) : Countertables := by
  intro n Γ f head c d v x y a r N e paid tag nv zero nc nd nx ny next arity _ denied run
  have A := lookupBase.map e
  have z : AddSeed.Pf Γ (numeralF v 0) 24 := by
    rw [numeralF]
    exact zero.arithmetic
  refine pad (withWide (e:=2^238+100000) A nv.arithmetic z nx ny nv.arithmetic nd ?_) (by decide)
  intro m Δ g i R u b nr sp
  have j := Force.comp e i
  refine pad (withLength (d:=2^238+85000) j nr ?_) (by decide)
  intro k Θ h j₀ len nl cap
  have tr := Force.comp i j₀
  have scp := Force.comp e tr
  refine pad (build (head:=head) (q:=.bot) (d:=2^238+4096+4096)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map tr) (num j₀ nr) nl
    (h (g (f (site 4)))) (h (g (f (site 3)))) (h (g N)) (of_decide_eq_true rfl) ?_) (by decide)
  intro k₁ Φ t j₁ s M w C packet nm nw nC succ data
  have total := Force.comp tr j₁
  have span := (sp.map j₀).map j₁
  have no := Strong.carry total denied
  rw [rename,scannedMap,rename] at no
  have tag' := Strong.carry total tag
  rw [Line.rename_num] at tag'
  let F := t ∘ h ∘ g
  have eq : F d = (if head then F N else F c) := by rw [arity]; split <;> rfl
  have record : Record Φ head (F ∘ f) (F c) (F d) (F v) (F x) (F y) (F N)
      (t (h R)) (t len) C M w :=
    ⟨Force.comp e total,paid.map total,tag'.arithmetic,MP.numMap total nc,
      succMap total next.arithmetic,eq,cap.map j₁,⟨t (h u),t (h b),span⟩,num j₁ nl,
      nm,nw,nC,succ,data,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryDeny
section




/-! # Excluding the denied row of a unary table

Build the literal one from the very zero used for depth. If register
lookup succeeded, the quotient and the index check would give the
denied semantic formula comparison, after the same renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {head : Bool}
  {c d v x y N R l C M w s a r : Fin n}

open Logic.Special.Counter (locate Coordinate)
open Row.Rejection.Flag (Register)
open GraphKit (depth depth_rename)
open Strong (get ap)
open private Line.rename_comp from Hub.ClassCost

private theorem withOne {e : Nat} (A : Base Γ) (nz : AddSeed.Pf Γ (number v) 512)
    (zero : AddSeed.Pf Γ (numeralF v 0) 24)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (number o) 0 →
      AddSeed.Pf Δ (numeralF o 1) 0 → Pf Δ .bot e) :
    Pf Γ .bot (e+2000) := by
  let P := number v
  have j := Force.addContext Γ P
  have b : Pf (P::Γ) .bot (e+1060) := by
    refine Trail.nextNumber (x:=v) (d:=e+60) (Q:=.bot) (A.map j)
      (AddSeed.get List.mem_cons_self) (of_decide_eq_true rfl) ?_
    intro m Δ g k o no succ
    have h := Force.comp j k
    have t := carry h zero
    rw [Line.rename_num,numeralF] at t
    have unit : AddSeed.Pf Δ (numeralF o 1) 60 := by
      rw [numeralF,numeralF]
      exact Deriv.exI (g v) (t.andI (AddSeed.pad succ (show 0 ≤ 24 by decide)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)
    have u := Force.addContext Δ (numeralF o 1)
    have out := use (Force.comp h u) o (num u no) (AddSeed.get List.mem_cons_self)
    exact pad (out.inlineProof (unit.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
      (by omega)
  exact pad (b.inlineProof (nz.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

theorem Record.absent {σ : Fin 21 → Fin n}
    (u : Record Γ head f c d v x y N R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C)
    (rm : Register check σ 4 M) (rx : Register check σ 13 x) (ry : Register check σ 21 y) :
    Fits Γ (check.view σ (Logic.Special.Counter.absent 1)) (2^233) := by
  let A := lookupBase.map u.scope
  let V := MatrixEval.Table.row 1 (.lit 0) (.var 13) (.var 21)
  let P := check.view σ V
  change Fits Γ (P.imp .bot) _
  intro size
  have sm : depth P ≤ 2^245 := by rw [depth] at size;omega
  obtain ⟨p,q,wid⟩ := u.range
  have h := Force.addContext Γ P
  have step : Pf (P::Γ) .bot (2^232+200+15200+2000) := by
    refine withOne (e:=2^232+200+15200) (A.map h) (wid.map h).span.nz
      (wid.map h).span.zero ?_
    intro m Δ g j o no lit
    have i := Force.comp h j
    have sp := (wid.map i).span
    refine locate (d:=2^232+200) (A.map i)
      (AddSeed.pad (num i u.factor) (by decide)) (AddSeed.pad no (by decide))
      (AddSeed.pad lit (by decide)) sp.nz sp.nx sp.ny ?_
    intro n' Θ t k index d' y' s u' B addr md
    let F := t ∘ g
    have e := Force.comp j k
    have K := Force.comp h e
    have src : Pf Θ (check.view (F ∘ σ) V) 0 := by
      have st := Strong.carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P Trail.Stage.view at st
      rw [Line.rename_comp] at st
      exact st
    have small : depth (check.view (F ∘ σ) V) ≤ 2^245 := by
      unfold P Trail.Stage.view at sm
      rw [depth_rename] at sm
      rw [Trail.Stage.view,depth_rename]
      exact sm
    have hit := readEntry (st:=check) (form:=true) (f:=F ∘ σ) (A.map K) (u.data.map K)
      (succMap K u.succ) addr md (rl.map F) (rc.map F) (rm.map F)
      (Coordinate.lit (j:=0) ((wid.map K).span.zero.enlarge (by decide) le_rfl) (by decide))
      (Coordinate.reg (rx.map F) (by decide)) (Coordinate.reg (ry.map F) (by decide))
      src small
    exact pad (ap (u.map K).denied hit) (by decide)
  apply step.impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K;omega)

theorem Record.fails (u : Record Γ head f c d v x y N R l C M w)
    (L Z l₀ D M₀ a r : Fin n) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Fits Γ (check.view σ One.Counter.fails) bound := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
  have v := u.absent (σ:=σ)
    ⟨(.there (.there .here)),rfl,rfl⟩ ⟨(.there .here),rfl,rfl⟩ ⟨.here,rfl,rfl⟩ ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
  let alt := MatrixEval.P.both (.eq (.var 7) (.lit 31))
    (.neg (MatrixEval.Table.row 4 (.var 10) (.var 12) (.lit 0)))
  exact (Fits.left (check.view σ alt) v).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryClosure
section


/-! # Closure alone suffices for the two nonsubstitution comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open Row.Unary.Alignment (Countertables)
open Trail (Fits Small)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 21 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y N R l C M w : Fin n},
    Record Γ head f c d v x y N R l C M w →
    ∀ L Z l₀ D M₀ a r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    test Γ L σ

def ChecksFor (test : MatrixEval.P) : Prop :=
  Need fun Γ _ σ => Fits Γ (check.view σ test) bound

theorem fromClosures
    (auxiliary : ChecksFor MatrixEval.RejectPath.Unary.extraCheck)
    (closed : ChecksFor MatrixEval.RejectPath.Unary.closeCheck) : Countertables := by
  apply tables
  intro n Γ f head c d v x y N R l C M w recd L Z l₀ D M₀ a r bounded bR bl bC bM
  exact ⟨auxiliary recd L Z l₀ D M₀ a r bounded bR bl bC bM,
    closed recd L Z l₀ D M₀ a r bounded bR bl bC bM,recd.fails L Z l₀ D M₀ a r⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryClosure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraFrame
section




/-! # Entering the four auxiliary checks of a unary scan

Opening the four bounded quantifiers preserves the original table
registers. The comparison at depth zero supplies the literal and the
strict radius bound used by the auxiliary rows.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Logic.Special.Counter (Output)
open Row.Unary.Alignment.Finite (Compressed)
open Recognize (site)

variable {n m : Nat} {B : SortContext sig}

structure ExtraFrame (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (L R a b x y : Fin n) : Prop where
  out : ∃ l M c v N U T D head, Output Γ t f L R l M c v ∧ MP.Context Γ U ∧
    Compressed Γ head U T D N l M v
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  ta : Tree Γ t.slots f t.reg (.var 16) a 3
  tb : Tree Γ t.slots f t.reg (.var 17) b 3
  tx : Tree Γ t.slots f t.reg (.var 18) x 3
  ty : Tree Γ t.slots f t.reg (.var 19) y 3
  nz : ∃ z, Tree Γ t.slots f t.reg (.lit 0) z 3 ∧ Strong.Pf Γ (.mem z R) (2^231)

def Extra (p : P) : Prop :=
  ∀ {n m : Nat} {B : SortContext sig} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {L R a b x y : Fin n},
    ExtraFrame Γ t f L R a b x y → Fits Γ (t.view f p) (2^232+2^226)

theorem fromExtra (p : P) (run : Extra p) : ChecksFor (Stage.loop4 p) := by
  intro n Γ f head c d v i k N R l C M w u L Z l₀ D M₀ a₀ r bounded _ _ small _
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v i k a₀ r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have w := ((((((h.push c 9).push d 10).push v 12).push i 13).push k 21).push a₀ 22).push r 23
    exact (((w.push R 14).push l 2).push C 3).push M 4
  refine Fits.pad (Stage.fourChecks (d:=2^232+2^226) lim ?_) (by decide)
  intro m Δ g j a b x y ha hb hx hy
  have recd := u.map j
  have A := lookupBase.map recd.scope
  have G := decoderGround.map recd.scope
  have ctx : MP.Context Δ (g (f (site 2))) :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),Strong.pad G.site.region (by decide),
     fun q h => A.closed q (.tail _ h)⟩
  obtain ⟨_,_,wide⟩ := recd.range
  let ρ := Stage.args4 (g ∘ σ) a b x y
  have out : Output Δ check.four ρ (g L) (g R) (g l) (g M) (g C) (g w) :=
    ⟨A,((((lim.map g).push a 16).push b 17).push x 18).push y 19,
      ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩,⟨(.there (.there (.there (.there (.there .here))))),rfl,rfl⟩,⟨(.there (.there (.there (.there .here)))),rfl,rfl⟩,
      AddSeed.pad recd.size (by decide),AddSeed.pad recd.factor (by decide),
      AddSeed.pad recd.value (by decide),AddSeed.pad (bounded.map j).nl (by decide),
      small.map j,recd.succ,recd.length⟩
  exact run (t:=check.four) (f:=ρ) (L:=g L) (R:=g R) (a:=a) (b:=b) (x:=x) (y:=y)
    ⟨⟨g l,g M,g C,g w,g N,g (f (site 2)),g (f (site 4)),g (f (site 3)),head,
       out,ctx,recd.data⟩,
     .reg ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ wide.span.nr,
     .reg ⟨(.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic,
     .reg ⟨(.there (.there .here)),rfl,rfl⟩ hb.num.arithmetic,
     .reg ⟨(.there .here),rfl,rfl⟩ hx.num.arithmetic,
     .reg ⟨.here,rfl,rfl⟩ hy.num.arithmetic,
     ⟨g v,.lit wide.span.nz (by decide) wide.span.zero,wide.term.enlarge (by decide) (by decide)⟩⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraBound
section


/-! # The left operand of the inner pair is below the enclosing bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get pad extra)
open MatrixEval (Coding)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
variable {B : SortContext sig} {n m j k l : Nat} {Γ : List (HF.Formula n)}
  {f : Fin m → Fin n} {t : Trail.Stage B m} {x y a z R w : Fin n}

private theorem uniqueReg (s : Tree Γ t.slots f t.reg (.var j) x k)
    (h : Tree Γ t.slots f t.reg (.var j) a l) : x = a := by
  cases s with
  | reg u _ =>
    cases h with
    | reg v _ =>
      obtain ⟨i,u,rfl⟩ := u
      obtain ⟨j,v,rfl⟩ := v
      have eq := u.symm.trans v
      cases eq
      rfl

private theorem fromPairs (A : Base Γ)
    (nR : Pf Γ (number R) 512) (nz : Pf Γ (number z) 512)
    (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (outer : Pf Γ (pairF x w z) 48) (inner : Pf Γ (pairF a y w) 48)
    (small : Strong.Pf Γ (.mem z R) (2^231)) :
    Strong.Pf Γ (.mem a R) (2^231 + 2^225) := by
  let p := HF.Formula.mem z R
  have G := A.facts.map (Force.addContext Γ p)
  have l := (Commutative.pair G (extra p nw) (extra p outer)).2
  have r := (Commutative.pair G (extra p ny) (extra p inner)).1
  have s := MP.Strict.weakStrict G (extra p nz) (extra p nR) l (get (d:=0) List.mem_cons_self)
  have h := MP.Strict.weakStrict G (extra p nw) (extra p nR) r s
  exact (h.enlarge (by decide) (show _ ≤ 2^225 by decide)).inlineProof small

theorem Tree.firstLess (A : Base Γ)
    (tree : Tree Γ t.slots f t.reg (Coding.pair (.lit 1) (Coding.pair (.var 16) (.var 17))) z 3)
    (ta : Tree Γ t.slots f t.reg (.var 16) a 3)
    (nR : Pf Γ (number R) 512) (small : Strong.Pf Γ (.mem z R) (2^231)) :
    Strong.Pf Γ (.mem a R) (2^231 + 2^225) := by
  cases tree with
  | binary nz outer _ u =>
    cases u with
    | binary nw inner left right =>
      have eq := uniqueReg left ta
      subst a
      cases right with
      | reg _ ny => exact fromPairs A nR nz nw ny outer inner small

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraCells
section





/-! # The auxiliary scanner writes every row whose fields fit

Only labels zero and one test formula or term agreement in a
nonsubstitution table. All other labels can be written as soon as
the address fits. Each entry below remembers the expression used to
compute its coordinate and the bound on that coordinate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

theorem ExtraFrame.map (F : ExtraFrame Γ t f L R a b x y) (i : Force.extend g Γ Δ) :
    ExtraFrame Δ t (g ∘ f) (g L) (g R) (g a) (g b) (g x) (g y) := by
  obtain ⟨l,M,c,v,N,U,T,D,head,out,C,data⟩ := F.out
  obtain ⟨z,tree,hz⟩ := F.nz
  exact ⟨⟨g l,g M,g c,g v,g N,g U,g T,g D,head,out.map i,C.map i,data.map i⟩,
    F.radius.map i,F.ta.map i,F.tb.map i,F.tx.map i,F.ty.map i,⟨g z,tree.map i,Strong.carry i hz⟩⟩

theorem ExtraFrame.base (F : ExtraFrame Γ t f L R a b x y) : Base Γ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_⟩ := F.out
  exact out.A

structure Field (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (R : Fin n) (α : E) (z : Fin n) : Prop where
  tree : Tree Γ t.slots f t.reg α z 3
  below : Pf Γ (.mem z R) (2^231+2^225)
  free : avoids 11 α

theorem Field.map (v : Field Γ t f R α z) (i : Force.extend g Γ Δ) :
    Field Δ t (g ∘ f) (g R) α (g z) :=
  ⟨v.tree.map i,Strong.carry i v.below,v.free⟩

theorem ExtraFrame.empty (F : ExtraFrame Γ t f L R a b x y) :
    ∃ z, Field Γ t f R (.lit 0) z := by
  obtain ⟨z,u,h⟩ := F.nz
  exact ⟨z,u,pad h (by decide), trivial⟩

theorem ExtraFrame.write (F : ExtraFrame Γ t f L R a b x y)
    (lo : 2 ≤ j) (hi : j ≤ 4) {w v : Fin n}
    (p : Field Γ t f R α z) (q : Field Γ t f R β w) (r : Field Γ t f R γ v) :
    Fits Γ (t.view f (row j α β γ)) (2^231+2^229) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,C,data⟩ := F.out
  exact out.extra lo hi p.tree q.tree r.tree p.free q.free r.free p.below q.below r.below C data

def consExpr := pair (.lit 1 : E) (pair (.var 16) (.var 17))
def succExpr := plus (.var 18) (.lit 1)
def freeExpr := pair (.lit 1 : E) (.var 16)
def appExpr := pair (.lit 2 : E) (pair (.var 16) (.lit 0))

theorem ExtraFrame.cons (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f consExpr 2 (2^225+(2^225+0+0)+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.pairing (Compute.reg F.ta) (Compute.reg F.tb))

theorem ExtraFrame.next (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f succExpr 1 (2^225+2^225+0) :=
  Compute.adding (Compute.reg F.tx) (Compute.lit (by decide))

theorem ExtraFrame.fr (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f freeExpr 1 (2^225+0+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.reg F.ta)

theorem ExtraFrame.app (F : ExtraFrame Γ t f L R a b x y) :
    Compute Γ t f appExpr 2 (2^225+(2^225+2^225+0)+2^225) :=
  Compute.pairing (Compute.lit (by decide)) (Compute.pairing (Compute.reg F.ta) (Compute.lit (by decide)))

theorem skipPremise (p : P) (h : Fits Γ (t.view f q) d) :
    Fits Γ (t.view f (.imp p q)) (d+2) :=
  Stage.arrow (fun size => Strong.extra _ (h size))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraCells

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause
section


/-! # Shared clauses of the instantiation and unary tests

The two tests agree at bound variables and at every constructor
above variables. Only their variable and substitution rules differ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Strong (Pf K get pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {L : Fin n}
  {p q : P}

namespace Clause
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)

def check (i : Nat) (x y : E) := row i (.var 15) x y
def hit (i : Nat) (x y : E) :=
  P.imp (.lt (plus (plus (.var 15) x) y) (.var 14)) (check i x y)

def bnd (x : E) := pair (.lit 0) x
def free (x : E) := pair (.lit 1) x
def app (x : E) := pair (.lit 2) (pair x (.lit 0))
def rel (x y : E) := pair (.lit 2) (pair x (pair y (.lit 0)))
def eq (x y : E) := pair (.lit 3) (pair x y)

def term1 (p : P) := P.imp (check 0 (.var 16) (.var 18)) p
def term2 (p : P) := term1 (.imp (check 0 (.var 17) (.var 19)) p)
def form1 (p : P) := P.imp (check 1 (.var 16) (.var 18)) p
def form2 (p : P) := form1 (.imp (check 1 (.var 17) (.var 19)) p)
def range (lo hi : Nat) (p : P) :=
  P.imp (.lt (.lit lo) (.var 20)) (.imp (.lt (.var 20) (.lit hi)) p)

def bound := P.imp (.lt (.var 16) (.var 15)) (hit 0 (bnd (.var 16)) (bnd (.var 16)))
def application := term1 (hit 0 (app (.var 16)) (app (.var 18)))
def bottom := hit 1 (bnd (.lit 0)) (bnd (.lit 0))
def top := hit 1 (free (.lit 0)) (free (.lit 0))
def relation := term2 (hit 1 (rel (.var 16) (.var 17)) (rel (.var 18) (.var 19)))
def equality := term2 (hit 1 (eq (.var 16) (.var 17)) (eq (.var 18) (.var 19)))
def negation := form1 (hit 1 (pair (.lit 4) (.var 16)) (pair (.lit 4) (.var 18)))
def binary := range 4 9 (form2 (hit 1 (pair (.var 20) (pair (.var 16) (.var 17)))
    (pair (.var 20) (pair (.var 18) (.var 19)))))
def binder := range 8 11 (.imp (row 1 (plus (.var 15) (.lit 1)) (.var 16) (.var 18))
    (hit 1 (pair (.var 20) (.var 16)) (pair (.var 20) (.var 18))))

def insert := P.imp (.neg (.eq (.var 12) (.lit 0))) (hit 0 (bnd (.var 15)) (.var 12))
def fixed := P.imp (.lt (.var 16) (.var 9)) (hit 0 (free (.var 16)) (free (.var 16)))

def atTag (k : Nat) (x : E) (p : P) :=
  P.imp (.eq (.var 7) (.lit k)) (.imp (.lt x (.var 10)) p)
def head := atTag 29 (.lit 0) (hit 0 (free (.lit 0)) (bnd (.var 15)))
def skip := atTag 29 (plus (.var 16) (.lit 1))
    (hit 0 (free (plus (.var 16) (.lit 1))) (free (.var 16)))
def shift := atTag 30 (.var 16) (hit 0 (free (.var 16)) (free (plus (.var 16) (.lit 1))))
def replace := atTag 31 (.var 16) (.imp (row 2 (.var 12) (.var 16) (.var 19))
    (hit 0 (free (.var 16)) (.var 19)))

def all (p q : P) := P.both bound <| .both p <| .both q <|
  .both application <| .both bottom <| .both top <| .both relation <| .both equality <|
  .both negation <| .both binary binder
theorem inst : Inst.closeCheck = loop6 (all insert fixed) := rfl
theorem unary : Unary.closeCheck = loop6 (all (.both head skip) (.both shift replace)) := rfl
end Clause

def Test (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (L : Fin n)
    (p : P) (d : Nat) : Prop :=
  ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
    Force.extend g Γ Δ → ∀ h a b x y k,
    Small Δ (g L) h 0 → Small Δ (g L) a 0 → Small Δ (g L) b 0 →
    Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) k 0 →
      Fits Δ (t.six.view (args6 (g ∘ f) h a b x y k) p) d

theorem Test.both (u : Test Γ t f L p d) (v : Test Γ t f L q e) :
    Test Γ t f L (.both p q) (max d e + 24) := by
  intro _ _ _ i h a b x y k hh ha hb hx hy hk
  exact Stage.both (u i h a b x y k hh ha hb hx hy hk) (v i h a b x y k hh ha hb hx hy hk)

structure Shared (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (L : Fin n)
    (d : Nat) : Prop where
  bound : Test Γ t f L Clause.bound d
  application : Test Γ t f L Clause.application d
  bottom : Test Γ t f L Clause.bottom d
  top : Test Γ t f L Clause.top d
  relation : Test Γ t f L Clause.relation d
  equality : Test Γ t f L Clause.equality d
  negation : Test Γ t f L Clause.negation d
  binary : Test Γ t f L Clause.binary d
  binder : Test Γ t f L Clause.binder d

theorem Shared.close (w : Shared Γ t f L d) (lim : t.Limit f L)
    (u : Test Γ t f L p e) (v : Test Γ t f L q e) :
    Fits Γ (t.view f (loop6 (Clause.all p q))) (max d e+288) := by
  exact (sixChecks lim (Test.both w.bound (Test.both u (Test.both v (Test.both w.application (Test.both w.bottom
    (Test.both w.top (Test.both w.relation (Test.both w.equality (Test.both w.negation (Test.both w.binary w.binder))))))))))).pad (by omega)

theorem Shared.inst (w : Shared Γ t f L d) (lim : t.Limit f L)
    (u : Test Γ t f L Clause.insert d) (v : Test Γ t f L Clause.fixed d) :
    Fits Γ (t.view f Inst.closeCheck) (d+288) := by
  rw [Clause.inst]
  exact (w.close lim u v).pad (by omega)

theorem Shared.unary (w : Shared Γ t f L d) (lim : t.Limit f L)
    (hd : Test Γ t f L Clause.head d) (sk : Test Γ t f L Clause.skip d)
    (sh : Test Γ t f L Clause.shift d) (r : Test Γ t f L Clause.replace d) :
    Fits Γ (t.view f Unary.closeCheck) (d+312) := by
  rw [Clause.unary]
  exact (w.close lim (Test.both hd sk) (Test.both sh r)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCounter
section



/-! # A closed countertable would be rejected by the live line tester

The bound on the search is selected after the arithmetic code for the
countertable is known. The proof must therefore provide missing rows for
every sufficiently large search bound, in any further context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MatrixEval.RejectPath
variable {ps : List (HF.Formula 5)}

def Countertables (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f 0 x x x → Query Γ f k x a b →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) k (g x) (g a) (g b) s → Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^223)

theorem certify (fail : Countertables ps) : CertifiedRows ps := by
  intro n Γ f e paid test k x a b z q p nx na nb nz zero
  let R := row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b
  let N := R.imp .bot
  have i := Force.addContext Γ N
  have bot : Pf (N::Γ) .bot (transferCost - 2^223) := by
    have e' := Force.comp e i
    refine fail e' (paid.map i) (test.map i)
      (z:=z) (q.map i) (p.map i) (extra N nx) (extra N na) (extra N nb)
      (extra N nz) (extra N zero) (get List.mem_cons_self) ?_
    intro m Δ g j s ns h
    have w := Force.comp i j
    exact (p.map w).reject (Force.comp e w) (test.map w) ns h
  apply bot.impI.classical.enlarge _ (by decide)
  have s : depth R ≤ 197 := rowSize ..
  change max (max Strong.K (price (N.imp .bot))) (price R) ≤ Strong.K
  simp only [N,price,depth,Strong.K]
  omega

theorem fromCounter (fail : Countertables ps) : Substitute ps := by
  intro n Γ f e paid test x a b v s q p nx na nb val head stack live
  exact fromRows (certify fail) e paid test x a b v s q p nx na nb val head stack live

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCounter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingChecks
section




/-! # Reading a countertable at the scanner's actual bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

structure Record (Γ : List (HF.Formula n)) (k : Nat) (f : Fin 17 → Fin n)
    (x z a b r l c M v : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  kind : k ≤ 1
  term : Pf Γ (number x) 512
  stationary : Alignment.Stationary Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x
  length : Length Γ r l
  span : ∃ i j, Span Γ r z i j a b
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number v) 0
  value : AddSeed.Pf Γ (number c) 0
  succ : AddSeed.Pf Γ (successor v c) 0
  table : Compressed Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x l M v
  denied : Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4))
    (f (site 3)) x z a b).imp .bot) 0

theorem Record.map (u : Record Γ k f x z a b r l c M v) (j : Force.extend g Γ Δ) :
    Record Δ k (g ∘ f) (g x) (g z) (g a) (g b) (g r) (g l) (g c) (g M) (g v) := by
  have t := Strong.carry j u.denied
  rw [rename, rowMap, rename] at t
  obtain ⟨i,h,p⟩ := u.span
  exact ⟨Force.comp u.scope j,u.paid.map j,u.kind,MP.numMap j u.term,
    u.stationary.map j,u.length.map j,
    ⟨g i,g h,p.map j⟩,num j u.size,num j u.factor,num j u.prod,num j u.value,
    succMap j u.succ,u.table.map j,t⟩

/-- Only two tests inside the four bounded quantifiers remain. The range
guard and all seven bounds on registers are supplied by the caller. -/
def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {k : Nat} {x z a b r l c M v : Fin n},
    Record Γ k f x z a b r l c M v →
    ∀ L Z l₀ D M₀ h o p q u w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) →
    AddSeed.Pf Γ (number o) 0 → AddSeed.Pf Γ (numeralF o k) 0 →
    Room Γ L (if k = 0 then o else x) o a b p q u w →
    Small Γ L r (2^230) → Small Γ L l (2^230) → Small Γ L c (2^230) → Small Γ L M (2^230) →
    let σ := slots (querySlots f L Z l₀ D M₀ h (if k = 0 then o else x)
      o a b p q u w) r l c M
    Fits Γ (stage.view σ Inst.closeCheck) priceLimit ∧ Fits Γ (stage.view σ (absent k)) priceLimit

theorem Record.missing (u : Record Γ k f x z a b r l c M v)
    (t : Checks) (p : Packet Γ s r l c M) : Missing Γ f k x a b s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ h o a₀ b₀ z₀ w bounds head H no lit room
  obtain ⟨i,h',pref⟩ := u.span
  refine ⟨(pref.map j).check A,?_⟩
  exact t (u.map j) L Z l₀ D M₀ h o a₀ b₀ z₀ w bounds head no lit room
    (p.radius.access j A p.index bounds.nl H) (p.length.access j A p.index bounds.nl H)
    (p.value.access j A p.index bounds.nl H) (p.modulus.access j A p.index bounds.nl H)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableStationary
section


/-! # The prior term query in the substitution test

The term comparison never needs stability under an additional binder.
Its own tester therefore proves the depth-zero row without the later
formula comparison. Cut that row into the formula test so that every
new binder can use it directly, including after renaming the stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath
open Strong (Pf pad get extra ap)
open GraphKit (depth)
open Recognize (site)
open Alignment (row rowSize Stationary)

def Anchored : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ additional →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f k x a b →
    Stationary Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) k (g x) (g a) (g b) s → Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^224 + 61000)

theorem prior (use : Anchored) : Alignment.Countertables additional := by
  intro n Γ f e paid test k x a b z first next nx na nb nz ez denied run
  by_cases insert : (k == 1) = true
  · let R := row false false (f (site 2)) (f (site 4)) (f (site 3)) x z x x
    let N := R.imp .bot
    have i := Force.addContext Γ N
    have j := Force.addContext Γ R
    have bad : Pf (N::Γ) .bot (transferCost - 2^224 + 61000) := by
      refine use (Force.comp e i) (paid.map i) (z:=z) (first.map i) (by intro h; contradiction)
        (extra N nx) (extra N nx) (extra N nx) (extra N nz) (extra N ez)
        (get List.mem_cons_self) ?_
      intro m Δ g u s ns miss
      have w := Force.comp i u
      exact (first.map w).reject (Force.comp e w) (test.map w) ns miss
    have stationary : Stationary (R::Γ) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x :=
      fun _ => ⟨z,extra R ez,extra R nx,get List.mem_cons_self⟩
    have close : Pf (R::Γ) .bot (transferCost - 2^224 + 61000) := by
      refine use (Force.comp e j) (paid.map j) (z:=z) (next.map j) stationary
        (extra R nx) (extra R na) (extra R nb) (extra R nz) (extra R ez) (extra R denied) ?_
      intro m Δ g u s ns miss
      exact run (Force.comp j u) s ns miss
    have s : depth R ≤ 197 := rowSize ..
    have neg : Pf Γ N (transferCost - 2^224 + 61002) := by
      apply close.impI.enlarge _ (by decide)
      simp only [Strong.K,price,depth]
      omega
    exact pad (ap (bad.impI.enlarge (by
      simp only [Strong.K,price,N,depth]
      omega) (show _ ≤ transferCost - 2^224 + 61010 by decide)) neg) (by decide)
  · exact pad (use e paid next (fun h => False.elim (insert h))
      nx na nb nz ez denied run) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableStationary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingTables
section



/-! # Instantiating the decoder on an arbitrary denied substitution

First select a radius, then the capacity for all addresses in that
radius. The product and its successor determine the table code before
the search is invoked. No value depends on the later search bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

theorem tables (checks : Checks) : Alignment.Countertables additional := by
  apply prior
  intro n Γ f e paid k x a b z q stationary nx na nb nz ez denied run
  let P := number a
  let Q := number b
  have j : Force.extend id Γ (Q::P::Γ) := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have A := lookupBase.map (Force.comp e j)
  have p : AddSeed.Pf (Q :: P :: Γ) P 512 := AddSeed.get (.tail _ List.mem_cons_self)
  have v : AddSeed.Pf (Q :: P :: Γ) Q 512 := AddSeed.get List.mem_cons_self
  have z₀ := Strong.carry j nz
  have z₁ := Strong.carry j ez
  rw [renameId] at z₀ z₁
  have zz : AddSeed.Pf (Q :: P :: Γ) (numeralF z 0) 24 := by
    rw [numeralF]
    exact z₁.arithmetic
  suffices h : Pf (Q :: P :: Γ) .bot (transferCost - 2^224+59000) by
    exact pad ((h.inlineProof (extra P nb)).inlineProof na) (by decide)
  refine pad (withSpan (d:=transferCost - 2^224+48000) A z₀.arithmetic zz p v ?_) (by decide)
  intro m Δ g i r u w nr span
  have step := Force.comp j i
  have ctx := Force.comp e step
  refine pad (withLength (d:=transferCost - 2^224+36000) ctx nr ?_) (by decide)
  intro k₀ Θ l j₀ len nl capacity
  have tr := Force.comp step j₀
  have scp := Force.comp e tr
  refine pad (build (insert:=(k == 1)) (q:=.bot) (d:=transferCost - 2^224)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map tr) (num j₀ nr) nl
    (l (g (f (site 4)))) (l (g (f (site 3)))) (l (g x)) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro k₁ Φ h j₁ s M y c packet nm ny nc succ table
  have total := Force.comp tr j₁
  have sp := (span.map j₀).map j₁
  have no := Strong.carry total denied
  rw [rename,rowMap,rename] at no
  have finalCtx := Force.comp e total
  have nx' := MP.numMap total nx
  have record : Record Φ k (h ∘ l ∘ g ∘ f) (h (l (g x))) (h (l (g z)))
      (h (l (g a))) (h (l (g b))) (h (l r)) (h len) c M y :=
    ⟨finalCtx,paid.map total,q.large,nx',stationary.map total,
      capacity.map j₁,⟨h (l u),h (l w),sp⟩,num j₁ nl,nm,ny,nc,succ,table,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingDeny
section




/-! # A failed semantic comparison refutes the arithmetic lookup

The label, depth and two operands are read before opening the putative
quotient. The proof of the semantic comparison obtained by decoding that
quotient is incompatible with the original denial, transported through
the same extensions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Compressed code)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

open Row.Rejection.Flag (Register)
open Alignment (Directory entry)
open Strong (ap)
variable {erase form : Bool} {p₀ p₁ o : Fin n}

theorem refuteLookup {σ : Fin 24 → Fin n}
    (A : Base Γ) (dir : Directory Γ erase insert U T D x p₀ p₁ l M v)
    (succ : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (no : AddSeed.Pf Γ (number o) 0)
    (lit : AddSeed.Pf Γ (numeralF o (if form then 1 else 0)) 0)
    (sp : Span Γ r z i y a b)
    (rl : Register stage σ 2 l) (rc : Register stage σ 3 c)
    (rm : Register stage σ 4 M) (rx : Register stage σ 13 a) (ry : Register stage σ 21 b)
    (deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ →
      Pf Δ (entry erase insert form (g U) (g T) (g D) (g x) (g p₀) (g p₁)
        (g z) (g a) (g b)) (2^232) → Pf Δ .bot (2^232+200)) :
    Fits Γ (stage.view σ (absent (if form then 1 else 0))) priceLimit := by
  let V := MatrixEval.Table.row (if form then 1 else 0) (.lit 0) (.var 13) (.var 21)
  let P := stage.view σ V
  change Fits Γ (P.imp .bot) priceLimit
  intro size
  have sm : depth P ≤ 2^245 := by rw [depth] at size; omega
  have h := Force.addContext Γ P
  have step : Pf (P::Γ) .bot (2^232+200+15200) := by
    refine locate (d:=2^232+200) (A.map h)
      (AddSeed.extra P (AddSeed.pad nm (by decide))) (AddSeed.extra P (AddSeed.pad no (by decide)))
      (AddSeed.extra P (AddSeed.pad lit (by decide))) (AddSeed.extra P sp.nz)
      (AddSeed.extra P sp.nx) (AddSeed.extra P sp.ny) ?_
    intro m Δ g e j p w s u F addr md
    have v := Force.comp h e
    have src : Pf Δ (stage.view (g ∘ σ) V) 0 := by
      have l := Strong.carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P Trail.Stage.view at l
      rw [Line.rename_comp] at l
      exact l
    have bound : depth (stage.view (g ∘ σ) V) ≤ 2^245 := by
      unfold P Trail.Stage.view at sm
      rw [depth_rename] at sm
      rw [Trail.Stage.view,depth_rename]
      exact sm
    have hit := readEntry (st:=stage) (form:=form) (f:=g ∘ σ) (A.map v) (dir.map v)
      (succMap v succ) addr md (rl.map g) (rc.map g) (rm.map g)
      (Coordinate.lit (j:=0) ((sp.map v).zero.enlarge (by decide) le_rfl) (by decide))
      (Coordinate.reg (j:=13) (rx.map g) (by decide)) (Coordinate.reg (j:=21) (ry.map g) (by decide))
      src bound
    exact deny v hit
  apply step.impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacWith
section


/-! # Separating the two tests before the bounded arithmetic construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

private theorem separate (R : HF.Formula 5) (hR : depth R ≤ 1000)
    (pay : Order.closed n (RawSeparate.sepF R) ∈ Γ)
    (l a b c x : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (Strong.law R (f l) J (four (f a) (f b) (f c) (f x))) 0 →
        Pf Δ (rename f q) d) :
    Pf Γ q (max d 10 + 48) := by
  let σ := four a b c x
  let P := Strong.law R l.succ 0 (Fin.succ ∘ σ)
  have i := Strong.bind Γ P
  have y := Strong.separate pay hR l σ
  have t : Pf (P :: Γ.map (rename Fin.succ))
      (Strong.law R l.succ 0 (four a.succ b.succ c.succ x.succ)) 0 := by
    unfold P σ
    rw [four_map]
    exact get List.mem_cons_self
  exact pad (y.exE (p:=P) (q:=q) (body i 0 t)
    (room ((Strong.subsetSize hR l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem withFiltered (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF (code false)) ∈ Γ)
    (pay₄ : Order.closed n (RawSeparate.sepF acceptCode) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D e p c : Fin n)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Filtered Δ (f U) (f T) (f D) (f e) (f p) (f c) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  refine pad (separate (d:=max (max d (2^232+2^230)+10000) 10 +48)
    (code false) ((codeSize false).trans (by decide)) pay₃ l U T D e sq ?_) (by omega)
  intro m Δ f i J first
  refine separate (d:=max d (2^232+2^230)+10000)
    acceptCode (acceptCodeSize.trans (by decide)) (closedMap i pay₄)
    J (f e) (f p) (f c) (f e) (by rw [depth_rename]; exact sq) ?_
  intro l' Θ g j H second
  have s := Force.comp i j
  refine Finite.build (d:=d) (A.map s) (G.map s) (closedMap s pay₁)
    (closedMap s pay₂) (DecoderArithmetic.Values.num s nl) H
    (by rw [depth_rename,depth_rename]; exact sq) ?_
  intro k Ξ h r M v nm nv st
  have t := carry (Force.comp j r) first
  have u := carry r second
  rw [Strong.renameLaw,four_map] at t u
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp i (Force.comp j r)) M v nm nv ⟨h (g J),h H,t,u,st⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacWith

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFilter
section



/-! # Sending the filtered table through the common scanner packet -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet withPacket)
open DecoderArithmetic.Values (num)
open private renameId from Hub.CodeSetBlock

theorem filter (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D e p c : Fin n) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v b, Packet Δ s (g r) (g l) b M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number b) 0 → AddSeed.Pf Δ (successor v b) 0 →
      Filtered Δ (g U) (g T) (g D) (g e) (g p) (g c) (g l) M v →
        Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  refine withFiltered (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (AddSeed.pad nl (by decide)) T D e p c sz ?_
  intro m Δ f j M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map j) nv sz' ?_
  intro k Θ g i b nb sb
  have u := Force.comp j i
  refine withPacket (A.map u) (num u nr) (num u nl) nb (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have sb' := DecoderArithmetic.Values.carry h sb
  rw [renameId] at sb'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have out := use (Force.comp u h) s (g M) (g v) b packet nm nv' (num h nb) sb' ((H.map i).map h)
  rw [Line.rename_comp]
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacQuery
section



/-! # Requesting the original formula at substitution depth zero

The first alternative in the substitution scanner applies to every
logical tag. Both operands of this comparison are the given formula
code. The index zero lies below the search limit because the limit
already contains the label of the line.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Trail (Fits Stage Small)
open Calc (Tree)
open MatrixEval.RejectPath
open Special (Query queryStage querySlots)
open private Equal.tail Equal.same from Hub.CodeRowLogicSpecialSlots
open DecoderArithmetic
variable {L Z l M c o : Fin n}

private theorem zeroSmall (A : Base Γ)
    (nl : AddSeed.Pf Γ (number L) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (ez : AddSeed.Pf Γ (empty z) 0)
    (nt : AddSeed.Pf Γ (number t) 0) (mark : AddSeed.Pf Γ (.mem t L) 0) :
    Small Γ L z (2^230) := by
  let P := plus t z t
  have w := Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nt (by decide))
    (AddSeed.pad ez (by decide))
  have B := (A.map (Force.addContext Γ P)).facts
  have b := Commutative.secondSum (x:=t) (y:=z) (z:=t) B.data B.compare B.left
    B.addInd B.ind B.difference (AddSeed.get List.mem_cons_self)
  have r := MP.Strict.weakStrict A.facts (AddSeed.pad nt (by decide)) (AddSeed.pad nl (by decide))
    (b.inlineProof w) mark
  exact smallOf A nl nz.arithmetic r (by decide)

private theorem ask (A : Base Γ)
    (np : AddSeed.Pf Γ (number (f 10)) 48)
    (nz : AddSeed.Pf Γ (number z) 0) (ez : AddSeed.Pf Γ (empty z) 0)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 1) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c z o (f 10) (f 10) o o o o)
      Inst.ask) (2^231) := by
  let s := querySlots f L Z l D M c z o (f 10) (f 10) o o o o
  have kind : Fits Γ (queryStage.view s (.eq (.var 22) (.lit 1))) (2^230) :=
    Special.kindAt A (by decide) no.arithmetic lit.arithmetic
  have e : AddSeed.Pf Γ (numeralF z 0) 24 := by rw [numeralF];exact ez.arithmetic
  have zero : Fits Γ (queryStage.view s (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
      nz.arithmetic (.lit nz.arithmetic (by decide) e) (by decide)
  have code : ∃ i, queryStage.reg 10 = .bvar i ∧ s (queryStage.slots.bound i) = f 10 :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
  have a := Equal.same (j:=13) A
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ code np
  have b := Equal.same (j:=21) A
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ code np
  exact (Stage.left (Equal.tail Inst.ask)
    (Stage.both kind (Stage.both zero (Stage.both a b)))).pad (by decide)

theorem wholeQuery (lo : 1 ≤ k) (hi : k ≤ 31)
    (tag : Pf Γ (numeralF (f 5) k) 0) (nz : Pf Γ (number z) 0)
    (ez : Pf Γ (empty z) 0) : Query Γ f 1 z (f 10) (f 10) := by
  refine ⟨by decide, ⟨k,lo,hi,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o b line head no lit so
  have n : AddSeed.Pf Δ (number (g z)) 0 := (MP.numMap e nz).arithmetic
  have a : AddSeed.Pf Δ (empty (g z)) 0 := (carry e ez).arithmetic
  have sz := zeroSmall A b.nl n a line.label b.label
  have bound := (head.below A b.nl line.head.arithmetic b.head).2
  have s := smallOf A b.nl head.right bound (by decide)
  exact ⟨o,o,o,o,⟨sz,so,s,s,so,so,so,so⟩,
    ask (f:=g ∘ f) A head.right n a no lit⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacQuery
