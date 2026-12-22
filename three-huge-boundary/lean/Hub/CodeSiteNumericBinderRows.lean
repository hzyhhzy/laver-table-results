import Hub.CodeSiteNumericTailRead
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowLogicVacuous
import Hub.CodeSiteSelectorStageAssignment
import Hub.CodeSiteRankOmegaRules
import Hub.CodeSiteRankCollectionListedNames
import Two.Theory
import Hub.CodeSiteMeasureMovesRead
import Hub.CodeSiteMeasureGraphTwice
import Hub.CodeSiteMeasureRegressionRows
import Hub.CodeSiteMeasureGraphBounds
import Hub.CodeSiteRankCollectionLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRows
section


/-! # Constructing the two quantified rows from the shared numerical table

The guarded computation creates the code of the variable, its comparison
with the bound, and the signed connective. Both computations use the same
layout. The existential case reuses the tag 10 for the outer quantifier,
so its rule drops one unused slot from this layout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

namespace Quantifier

def link (every : Bool) : Fin 11 := if every then 7 else 5
def outer (every : Bool) : Fin 30 := if every then 19 else 18
def tag (every : Bool) : Nat := if every then 9 else 10

def guards (every : Bool) : List (Guard 30) :=
  [.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 (link every), .lit 19 9, .lit 18 10,
    .pair 24 23 17] ++ orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair (outer every) 1 0]

private def dropSlot (ρ : Fin 30 → Fin n) (i : Fin 29) :=
  if i.val < 19 then ρ i.castSucc else ρ i.succ

private def someGuards : List (Guard 29) :=
  [.lit 23 0, .lit 22 1, .lit 21 2, .lit 20 3, .lit 19 5, .lit 18 10, .pair 23 22 17] ++
    orderTree 17 27 23 22 21 20 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 26 3, .pair 19 3 2, .pair 23 2 1, .pair 18 1 0]

private theorem specialise {m : Nat} (every : Bool) (gs : List (Guard (1+m)))
    (u x y a b z w i : Fin (1+m)) (ρ : Fin (1+m) → Fin n)
    (old : ∀ j, ρ (shiftSlots 1 m j) = W) (small : gs.length + m ≤ 54)
    (s : depth (universals 1 m (guard gs
      ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))) ≤ 282)
    (ok : Pf Γ (accepts (universals 1 m (guard gs
      ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))) W) 2048)
    (data : supplied Γ ρ gs) :
    Pf Γ ((entryF 1 (ρ u) (ρ i) (ρ a) (ρ b)).imp
      (bindResult every (ρ u) (ρ x) (ρ y) (ρ a) (ρ b) (ρ z) (ρ w))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=m) (ρ:=fun _ => W)
    (p:=guard gs ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))
    ok ρ old (by
      rw [universalsDepth] at s
      unfold price K
      omega)
  have p := discharge H data
  rw [rename,entryMap,bindMap] at p
  exact pad p (by omega)

private theorem useSome {ρ : Fin 30 → Fin n} (ok : Pf Γ (accepts someLaw (ρ 29)) 2048)
    (data : supplied Γ ρ (guards false)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult false (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 := by
  have needed : supplied Γ (dropSlot ρ) someGuards := by
    simp only [guards,List.cons_append,supplied] at data
    obtain ⟨a,b,c,d,e,_,r⟩ := data
    exact ⟨a,b,c,d,e,r⟩
  exact specialise (m:=28) false someGuards 28 27 26 25 24 23 22 0
    (dropSlot ρ) (Fin.cases rfl fun i => i.elim0) (by decide) someSize ok needed

private theorem useAll {ρ : Fin 30 → Fin n} (ok : Pf Γ (accepts allLaw (ρ 29)) 2048)
    (data : supplied Γ ρ (guards true)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult true (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 :=
  specialise (m:=29) true (guards true) 29 28 27 26 25 24 23 0
    ρ (Fin.cases rfl fun i => i.elim0) (by decide) allSize ok data

private theorem read {ρ : Fin 30 → Fin n} (every : Bool)
    (B : Frame Γ (combined rest) (ρ 29) L l M v c t f)
    (data : supplied Γ ρ (guards every)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult every (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 := by
  cases every
  · exact useSome (clause (p:=someLaw) (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))) B.ready.valid) data
  · exact useAll (clause (p:=allLaw) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self))))) B.ready.valid) data

def code (every : Bool) : E :=
  MatrixEval.quant (tag every) (MatrixEval.op (link every).val
    (MatrixEval.ltCode (MatrixEval.bvar (.lit 1)) (.var 5)) (.var 6))

theorem checked (emit : EmitBinder) (every : Bool) :
    Check (combined rest) (MatrixEval.Table.two (Quantifier.goal every (code every))) (2^242) := by
  refine guarded (k:=25) (gs:=guards every) (by cases every <;> decide) (by rfl) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := read every B S
  change supplied Γ ρ (guards every) at S
  simp only [guards,orderTree,List.cons_append,List.nil_append,supplied] at S
  obtain ⟨zero,one',two,three',op',nine,ten,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,
    p7,p6,p5,p4,p3,p2,p1,p0,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 28) 8 :=
    .reg rx (AddSeed.pad (ns 28 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 27) 13 :=
    .reg ry (AddSeed.pad (ns 27 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=0) (ns 24 (by decide) (by decide)) zero (by decide)
  have to' := litTree (st:=t) (ρ:=f) (d:=2) (ns 23 (by decide) (by decide)) one' (by decide)
  have ttwo := litTree (st:=t) (ρ:=f) (d:=3) (ns 22 (by decide) (by decide)) two (by decide)
  have tthree := litTree (st:=t) (ρ:=f) (d:=10) (ns 21 (by decide) (by decide)) three' (by decide)
  have tten := litTree (st:=t) (ρ:=f) (d:=12) (ns 18 (by decide) (by decide)) ten (by decide)
  have top' := litTree (st:=t) (ρ:=f) (d:=14) (ns 20 (by decide) (by decide)) op'
    (show (link every).val ≤ 31 by omega)
  have outerTag : Tree Γ t.slots f t.reg (.lit (tag every)) (ρ (outer every)) 16 := by
    have tn := litTree (st:=t) (ρ:=f) (d:=16) (ns 19 (by decide) (by decide)) nine (by decide)
    cases every
    · exact tten.raise (by decide)
    · exact tn
  have tb := node ns 17 (by decide) p17 (tz.raise (by decide : 0 ≤ 2)) to'
  have th := node ns 16 (by decide) p16 tz tz
  have ti := node ns 15 (by decide) p15 th (tz.raise (by decide : 0 ≤ 1))
  have tj := node ns 14 (by decide) p14 to' ti
  have tk := node ns 13 (by decide) p13 ttwo tj
  have tl := node ns 12 (by decide) p12 tk (tz.raise (by decide : 0 ≤ 4))
  have tm := node ns 11 (by decide) p11 (tb.raise (by decide : 3 ≤ 5)) tl
  have tp := node ns 10 (by decide) p10 (ttwo.raise (by decide : 3 ≤ 6)) tm
  have tq := node ns 9 (by decide) p9 (ttwo.raise (by decide : 3 ≤ 7)) tp
  have tr := node ns 8 (by decide) p8 tq tx
  have ts := node ns 7 (by decide) p7 (tz.raise (by decide : 0 ≤ 9)) tr
  have tt := node ns 6 (by decide) p6 tthree ts
  have tu := node ns 5 (by decide) p5 (tz.raise (by decide : 0 ≤ 11)) tt
  have tv := node ns 4 (by decide) p4 tten tu
  have pair' := node ns 3 (by decide) p3 tv ty
  have op := node ns 2 (by decide) p2 top' pair'
  have arg := node ns 1 (by decide) p1 (tz.raise (by decide : 0 ≤ 15)) op
  have root := node ns 0 (by decide) p0 outerTag arg
  have safe : Probe.Calc.avoids 11 (code every) := by
    exact ⟨trivial,trivial,trivial,⟨trivial,trivial,trivial,trivial,
      ⟨trivial,trivial,⟨trivial,trivial⟩,⟨trivial,trivial,⟨trivial,trivial⟩,trivial⟩,trivial⟩,
      (by decide : 5 ≠ 11)⟩,(by decide : 6 ≠ 11)⟩
  exact issue emit every B rx ry ra rb
    (ns 28 (by decide) (by decide)) (ns 27 (by decide) (by decide))
    (ns 26 (by decide) (by decide)) (ns 25 (by decide) (by decide))
    (ns 24 (by decide) (by decide)) zero (ns 23 (by decide) (by decide)) one'
    root safe law

end Quantifier

theorem coreChecks (emit : EmitBinder) : CoreChecks (combined rest) :=
  checksOfBinders (Quantifier.checked emit false) (Quantifier.checked emit true)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEmit
section


/-! # The numerical witness and signed child calls for a bounded quantifier -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Strong (fit get)
open GraphKit (depth_ex depth_and)
open MatrixEval.Coding (pair)
open MatrixEval.Table (one)

def EmitSigns : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c y a b z w u : Fin n} (every : Bool),
    Frame Γ good W L l M v c t f →
    Register t f 6 y → Register t f 7 a → Register t f 8 b → Register t f 9 u →
    AddSeed.Pf Γ (number y) 0 → AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number b) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    AddSeed.Pf Γ (number w) 0 → AddSeed.Pf Γ (numeralF w 1) 0 →
    AddSeed.Pf Γ (number u) 0 → Small Γ L u (2^227) →
    Pf Γ (signs every W y a b z w u) 24 →
    Fits Γ (t.view f (.both (.imp (MatrixEval.Table.yes (.var 8)) (binderBranch every one))
      (.imp (.neg (MatrixEval.Table.yes (.var 8))) (binderBranch (!every) (.lit 0))))) (2^236)

namespace Quantifier

theorem finish (emit : EmitSigns) {u : Fin n} (every : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one' : AddSeed.Pf Γ (numeralF w 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (p : AddSeed.Pf Γ (pairF z a i) 0)
    (nj : AddSeed.Pf Γ (number j) 0) (q : AddSeed.Pf Γ (pairF z i j) 0)
    (H : Pf Γ (andF (entryF 0 W x j u) (signs every W y a b z w u)) 0) :
    Fits Γ (t.view f (binderResult every)) (2^236+2^230) := by
  have sz := entrySize (k:=0) (by decide) W x j u
  have zs := signsSize every W y a b z w u
  have h := fit (p:=andF (entryF 0 W x j u) (signs every W y a b z w u))
    (by rw [depth_and];omega)
  let R := entryF 0 W x j u
  let Θ := R :: Γ
  let Ξ := number u :: Θ
  have extend := Force.addContext Γ R
  have step := Force.addContext Θ (number u)
  have e := Force.comp extend step
  have su : Small Θ L u (2^227) :=
    (B.map extend).smallOutput (by decide : 0 ≤ 1)
      ((num extend nx).enlarge (by decide) (by decide))
      ((num extend nj).enlarge (by decide) (by decide)) (get (d:=0) List.mem_cons_self)
  have nu : AddSeed.Pf Ξ (number u) 0 := AddSeed.get List.mem_cons_self
  have valid := carry e (H.right h)
  change Pf Ξ (rename id (signs every W y a b z w u)) 24 at valid
  rw [renameId] at valid
  have B' := (B.map e).push u (show 4 < 9 by decide)
  let t' := t.push 9
  let f' : Fin (m+1) → Fin n := fun i => Fin.cases u f i
  have ru : Register t' f' 9 u := ⟨.here,rfl,rfl⟩
  have branch := emit every B' (ry.push u (by decide)) (ra.push u (by decide))
    (rb.push u (by decide)) ru (num e ny) (num e na) (num e nb) (num e nz)
    (Index.liftNum e zero) (num e nw) (Index.liftNum e one') nu (su.map step) valid
  have tz := litTree (st:=t') (ρ:=f') (d:=14) (num e nz) (Index.liftNum e zero) (by decide)
  have ta : Tree Ξ t'.slots f' t'.reg (.var 7) a 14 :=
    .reg (ra.push u (by decide)) (AddSeed.pad (num e na) (by decide))
  have pp := DecoderArithmetic.Values.carry e p
  have qq := DecoderArithmetic.Values.carry e q
  rw [Line.rename_pair] at pp qq
  have first := Tree.node (AddSeed.pad (num e ni) (by decide)) (AddSeed.pad pp (by decide)) tz ta
  have stack := Tree.node (AddSeed.pad (num e nj) (by decide)) (AddSeed.pad qq (by decide))
    (tz.raise (by decide : 14 ≤ 15)) first
  have head := B'.write (by decide : 0 ≤ 1)
    (.reg (rx.push u (by decide : 5 ≠ 9)) (AddSeed.pad (num e nx) (by decide))) stack
    (.reg ru (AddSeed.pad nu (by decide))) (by decide : 5 ≠ 11)
    ⟨trivial,trivial,(by decide : 7 ≠ 11)⟩ (by decide : 9 ≠ 11)
    (get (d:=0) (.tail _ List.mem_cons_self))
  have out := Stage.pick (j:=9) B.lim (su.map step) (Stage.both head branch)
  intro small
  exact pad (((out small).inlineProof su.num).inlineProof (H.left h)) (by decide)

end Quantifier
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead
section




/-! # Reading the numerical answers below a bounded quantifier

The all-child test specialises its law under the scanner's actual bound.
The one-child test uses transitivity to place the selected witness inside
the same window. Each writes a row at the stack code carried by the law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair Line.rename_number from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

open Strong (fit get extra)
open GraphKit (depth_ex depth_and depth_rename)
open Prepared.Tag.Scheme (mapped)
variable {p : P} {d e k : Nat} {u : Fin n}

theorem openWitness {A : HF.Formula (n+1)} (src : Pf Γ (ex A) e)
    (small : depth (ex A) ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ → Pf Δ A 0 →
      Fits Δ (t.view (Fin.succ ∘ f) p) d) :
    Fits Γ (t.view f p) (max e d+48) := by
  intro size
  have body := go (Strong.bind Γ A) (get List.mem_cons_self)
  exact src.exE (q:=t.view f p) (mapped (ρ:=f) (g:=Fin.succ) body size)
    (Strong.room small) (by unfold price Strong.K;omega)

theorem parts {A Q : HF.Formula n} (src : Pf Γ (andF A Q) 0)
    (small : depth (andF A Q) ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ A 0 →
      Pf Δ Q 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f p) (d+48) := by
  intro size
  have j := Force.comp (Force.addContext Γ A) (Force.addContext _ Q)
  have h := go j (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (((h size).inlineProof (extra A (src.right (fit small)))).inlineProof
    (src.left (fit small))) (by omega)

theorem openPair {Q : HF.Formula n}
    (src : Pf Γ (andF (pairF x y i) Q) 0) (small : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (pairF x y i) 0 →
      Pf Δ Q 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f p) (d+3000) := by
  refine Fits.pad (parts (d:=2048+d) src (by rw [depth_and,Row.MP.Tag.size];omega) ?_) (by omega)
  intro Δ e graph rest size
  have n := Row.MP.Witness.Reach.Grow.outputGuard graph.arithmetic
  have h := go (Force.comp e (Force.addContext Δ (number i))) (AddSeed.get List.mem_cons_self)
    (extra _ graph).arithmetic (extra _ rest)
  exact (h size).inlineProof (n.enlarge (by decide) le_rfl)

theorem childMap {o} (g : Fin n → Fin o) (W y a i w : Fin n) :
    rename g (child W y a i w) = child (g W) (g y) (g a) (g i) (g w) := by
  rw [child,Line.rename_ex,Line.rename_and,Line.rename_pair,entryMap]
  rfl

theorem writeChild (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ri : Register t f 10 i)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (child W y a i w) e) :
    Fits Γ (t.view f (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k)))
      (max e (2^232+3000)+48) := by
  refine openWitness (d:=2^232+3000) src ((childSize ..).trans (by decide)) ?_
  intro Δ q left
  refine openPair (d:=2^232) left ((entrySize (by decide) ..).trans (by decide)) ?_
  intro Θ j ns g h
  have r := Force.comp q j
  let f' := Fin.succ ∘ f
  have ai : Tree Θ t.slots f' t.reg (.var 10) i.succ 15 :=
    .reg (ri.map Fin.succ) (num r (AddSeed.pad ni (by decide)))
  have aa : Tree Θ t.slots f' t.reg (.var 7) a.succ 15 :=
    .reg (ra.map Fin.succ) (num r (AddSeed.pad na (by decide)))
  have stack := Tree.node (AddSeed.pad ns (by decide)) (AddSeed.pad g (by decide)) ai aa
  have ans := (B.map r).write (by decide : 1 ≤ 1)
    (.reg (ry.map Fin.succ) (num r (AddSeed.pad ny (by decide)))) stack
    (litTree (num r nw) (Index.liftNum r lab) (by omega))
    (by decide : 6 ≠ 11) ⟨(by decide : 10 ≠ 11),(by decide : 7 ≠ 11)⟩ trivial h
  exact ans

theorem below (B : Frame Γ good W L l M v c t f)
    (ni : AddSeed.Pf Γ (number i) 0) (nu : AddSeed.Pf Γ (number u) 0)
    (su : Small Γ L u (2^227)) (low : Pf Γ (.mem i u) 0) :
    Small Γ L i (2^228) := by
  let R := Probe.ltAt u L
  let V := HF.Formula.mem u L
  let H := HF.Formula.mem i L
  have lt := Probe.ltTo (x:=u) (y:=L) (B.base.facts.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have up := (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof su.lt
  have f' := B.base.facts.map (Force.addContext Γ V)
  have mid := DecoderArithmetic.Difference.trans (x:=i) f'.data f'.difference
    (AddSeed.extra V (AddSeed.pad nu (by decide))) (AddSeed.extra V (AddSeed.pad B.nL (by decide)))
    (extra V low).arithmetic (AddSeed.get List.mem_cons_self)
  have edge := (mid.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof up
  have ok := Small.mkFrom (B.base.facts.map (Force.addContext Γ H))
    (AddSeed.extra H (AddSeed.pad ni (by decide))) (AddSeed.extra H (AddSeed.pad B.nL (by decide)))
    (AddSeed.get List.mem_cons_self)
  exact ⟨ni.enlarge (by decide) (by decide),pad (ok.lt.inlineProof edge) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderFinal
section



/-! # Completing both binder rows from the two signed branches -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open GraphKit (depth_ex depth_and)

/-- Use both stack equations at the very addresses obtained when
opening the binder, preserving the two labels for both signed tests. -/
theorem emitOfSigns (emit : EmitSigns) : EmitBinder := by
  intro n m Γ C t f good W L l M v c x y a b z w every B rx ry ra rb nx ny na nb
    nz zero nw one' src
  have s := bindSize every W x y a b z w
  unfold bindResult at src s
  refine Fits.pad (openWitness (d:=2^236+2^231+100) src (s.trans (by decide)) ?_) (by decide)
  intro Γ₁ e₁ H₁
  rw [depth_ex] at s
  refine Fits.pad (openWitness (d:=2^236+2^231+50) H₁ (by omega) ?_) (by decide)
  intro Γ₂ e₂ H₂
  rw [depth_ex] at s
  refine Fits.pad (openWitness (d:=2^236+2^231) H₂ (by omega) ?_) (by decide)
  intro Γ₃ e₃ H₃
  rw [depth_ex,depth_and] at s
  refine Fits.pad (openPair (d:=2^236+2^230+3000) H₃ (by omega) ?_) (by decide)
  intro Γ₄ e₄ ni first H₄
  rw [depth_and] at s
  refine openPair (d:=2^236+2^230) H₄ (by omega) ?_
  intro Γ₅ e₅ nj second H₅
  have e := Force.comp e₁ (Force.comp e₂ (Force.comp e₃ (Force.comp e₄ e₅)))
  let g := fun i : Fin n => i.succ.succ.succ
  have moved := DecoderArithmetic.Values.carry e₅ first
  rw [Line.rename_pair] at moved
  exact Quantifier.finish emit every (B.map e) (rx.map g) (ry.map g) (ra.map g) (rb.map g)
    (num e nx) (num e ny) (num e na) (num e nb)
    (num e nz) (Index.liftNum e zero) (num e nw) (Index.liftNum e one')
    (num e₅ ni) moved nj second H₅

theorem checksOfSigns (emit : EmitSigns) : CoreChecks (combined rest) :=
  coreChecks (emitOfSigns emit)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderFinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEvery
section


/-! # Emitting the universal branch of a bounded numerical quantifier

Register 10 ranges over the entire table bound. The strict comparison
supplies the additional membership proof needed to specialise the
answer table at that same number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Stage Fits)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_number from Hub.ClassCost
variable {n m k : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a y u w i : Fin n}

private theorem emitEveryAt (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ri : Register t f 10 i)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (ni : AddSeed.Pf Γ (number i) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (.imp (.mem i u) (child W y a i w)) (2^234+1003)) :
    Fits Γ (t.view f (.imp (.lt (.var 10) (.var 9))
      (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k)))) (2^234+1100) := by
  intro size
  let H := t.view f (.lt (.var 10) (.var 9))
  let J := t.view f (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k))
  change depth (H.imp J) ≤ 2^245 at size
  have small : depth H ≤ 2^245 := by rw [depth] at size; omega
  have e := Force.addContext Γ H
  have lt := Tree.readLess (t:=t) (B.base.map e)
    (.reg ri (num e ni).arithmetic) (.reg ru (num e nu).arithmetic)
    (Strong.get List.mem_cons_self) small
  have ans := ap (Strong.extra H src) lt
  have out := writeChild (B.map e) ry ra ri (num e ny) (num e na) (num e ni) (num e nw)
    hk (Index.liftNum e lab) ans
  exact pad (Fits.imp (a:=H) (b:=J) out size) (by decide)

theorem emitEvery (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (children true W y a u w) (2^234+1000)) :
    Fits Γ (t.view f (MatrixEval.Table.allChildren (.lit k))) (2^235) := by
  refine Fits.pad (Stage.bounded (j:=10) (d:=2^234+1100)
    (p:=.imp (.lt (.var 10) (.var 9))
      (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k))) B.lim ?_) (by decide)
  intro o Δ g e i si
  have row := carry e src
  have cost : price (children true W y a u w) ≤ K := by
    have s := childrenSize true W y a u w
    unfold price K
    omega
  simp only [children, if_true] at row cost
  have h := row.specialise i cost
  rw [rename,Line.rename_number,rename,rename,childMap] at h
  have ans : Pf Δ (.imp (.mem i (g u)) (child (g W) (g y) (g a) i (g w))) (2^234+1003) :=
    ap h si.num
  let B' := (B.map e).push i (show 4 < 10 by decide)
  exact emitEveryAt B' ((ry.map g).push i (by decide)) ((ra.map g).push i (by decide))
    ((ru.map g).push i (by decide)) ⟨.here,rfl,rfl⟩ (num e ny) (num e na)
    (num e nu) si.num.arithmetic (num e nw) hk (Index.liftNum e lab) ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEvery

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSome
section


/-! # Emitting one witness for a bounded existential row

The comparison with the term bound also proves the witness fits
the scanner. Install it in register 10 and use the same child entry
at the extended assignment. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry)
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m k : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a y w i u : Fin n}

private theorem atIndex (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0) (su : Small Γ L u (2^227))
    (ni : AddSeed.Pf Γ (number i) 0) (low : Pf Γ (.mem i u) 0)
    (hit : Pf Γ (child W y a i w) 0) :
    Fits Γ (t.view f (MatrixEval.Table.someChild (.lit k))) (2^233) := by
  have si := below B ni nu su low
  have U := B.push i (show 4 < 10 by decide)
  have ri : Register (t.push 10) (Fin.cases i f) 10 i := ⟨.here,rfl,rfl⟩
  have ti : Tree Γ (t.push 10).slots (Fin.cases i f) (t.push 10).reg (.var 10) i 0 :=
    .reg ri (AddSeed.pad ni (by decide))
  have tu : Tree Γ (t.push 10).slots (Fin.cases i f) (t.push 10).reg (.var 9) u 0 :=
    .reg (ru.push i (by decide : 9 ≠ 10)) (AddSeed.pad nu (by decide))
  have left := Tree.checkLess (t:=t.push 10) B.base ti tu low.arithmetic
    (by decide) (by decide)
  have right := writeChild U (ry.push i (by decide)) (ra.push i (by decide)) ri
    ny na ni nw hk lab hit
  exact (Stage.pick (j:=10) B.lim si (Stage.both left right)).pad (by decide)

theorem emitSome (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0) (su : Small Γ L u (2^227))
    (src : Pf Γ (children false W y a u w) (2^234+1000)) :
    Fits Γ (t.view f (MatrixEval.Table.someChild (.lit k))) (2^235) := by
  simp only [children,Bool.false_eq_true,if_false] at src
  have h := childrenSize false W y a u w
  simp only [children,Bool.false_eq_true,if_false] at h
  refine Fits.pad (openWitness (d:=2^233+96) src (h.trans (by decide)) ?_) (by decide)
  intro Θ e pair
  rw [depth_ex] at h
  refine parts (d:=2^233+48) pair (by omega) ?_
  intro Δ j ni rest
  rw [depth_and] at h
  refine parts (d:=2^233) rest (by omega) ?_
  intro Ξ r low hit
  have g := Force.comp (Force.comp e j) r
  exact atIndex (i:=0) (B.map g) (ry.map Fin.succ) (ra.map Fin.succ) (ru.map Fin.succ)
    (num g ny) (num g na) (num g nu) (num g nw) hk (Index.liftNum g lab) (su.map g)
    (num r ni.arithmetic) low hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSome

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSigns
section




/-! # The two signs of a bounded quantifier

Only the small comparison b=1 is converted between semantic and compiled
formulas. Its result selects a proof of the appropriate child law in
the same context. The child's own scanner then consumes that proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

open Strong (fit get extra)
open GraphKit (depth_ex depth_and depth_rename)
open Prepared.Tag.Scheme (mapped)
variable {p : P} {d e k : Nat} {u : Fin n}

private theorem selected {Q : HF.Formula n}
    (every : Bool) (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (su : Small Γ L u (2^227))
    (read : Reads Γ Q (t.view f p) d) (cost : d ≤ 2^234+6) (tiny : depth Q ≤ 128)
    (src : Pf Γ (Q.imp (children every W y a u w)) 48) :
    Fits Γ (t.view f (.imp p (binderBranch every (.lit k)))) (2^235+2) := by
  let H := t.view f p
  let R := t.view f (binderBranch every (.lit k))
  change Fits Γ (H.imp R) _
  intro size
  have s := size
  rw [depth] at s
  have r := (read (by change depth H ≤ _;omega)).push H
  have guard : Pf (H::Γ) Q (max d 0+1) :=
    r.symm.use (get List.mem_cons_self) (by change price (H.imp Q) ≤ _;rw [price,depth];unfold K;omega)
  have proof := pad (ap (extra H src) guard) (show max 48 (max d 0+1)+1 ≤ 2^234+1000 by omega)
  have e := Force.addContext Γ H
  have body : Fits (H::Γ) R (2^235) := by
    cases every
    · exact emitSome (B.map e) ry ra ru (num e ny) (num e na) (num e nu) (num e nw)
        hk (Index.liftNum e lab) (su.map e) proof
    · exact emitEvery (B.map e) ry ra ru (num e ny) (num e na) (num e nu) (num e nw)
        hk (Index.liftNum e lab) proof
  exact body.imp size

theorem emitSigns : EmitSigns := by
  intro n m Γ C t f good W L l M v c y a b z w u every B ry ra rb ru ny na nb nz zero nw pos nu su src
  have yes := readYes B.base rb (AddSeed.pad nb (by decide)) nw pos
  have s := signsSize every W y a b z w u
  have price := fit (p:=signs every W y a b z w u) (s.trans (by decide))
  unfold signs at src price
  have left := selected (k:=1) every B ry ra ru ny na nu nw (by decide) pos su
    yes (by decide) (of_decide_eq_true rfl) (src.left price)
  have right := selected (k:=0) (p:=.neg (MatrixEval.Table.yes (.var 8))) (!every) B
    ry ra ru ny na nu nz (by decide) zero su yes.neg (by decide) (of_decide_eq_true rfl) (src.right price)
  exact (Stage.both left right).pad (by decide)

theorem verifiedCore : CoreChecks (combined rest) := checksOfSigns emitSigns

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSigns

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageFirst
section


/-! # Firstness at a refinement of the original cut

Any possible hit below the refined cut is possible below the original
cut, with the same assignment. This lets the projected winning hit and
the minimal index obtained before projection be used in a single row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.single from Hub.CodeSiteRankPowerEntry
open private actual from Hub.CodeSiteRankChoiceSpec
open private Listing.lower Listing.basis from Hub.CodeSiteBuildRows
open Prepared.Bearing.HeadSite (expanded)
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Source.Forcing.Realize.Selector (hitF possibleF indexDepth selectorDepth)
open Atoms.EqLogic (memAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

private theorem possibleSize (C R σ S p X i : Fin n) :
    depth (possibleF C R σ S p X i) ≤ 160 := by
  rw [←actual,BoundedName.Test.atRow,depth_rename]
  exact indexDepth

theorem firstAtSize (C R σ S p X i : Fin n) :
    depth (firstAt C R σ S p X i) ≤ 165 := by
  have t := possibleSize C.succ R.succ σ.succ S.succ p.succ X.succ 0
  simp only [firstAt,depth]
  omega

theorem possibleIntro (vh : Pf Γ (Force.valid w h) d)
    (hp : Pf Γ (edge w h p) d) (ys : Pf Γ (.mem y S) d)
    (hit : Pf Γ (hitF w.carrier w.order σ h i y X) d) :
    Pf Γ (possibleF w.carrier w.order σ S p X i) (d+96) := by
  have g : Goal Γ (possibleF w.carrier w.order σ S p X i) (d+96) := by
    unfold possibleF
    refine Goal.witness (d:=d+84) h ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) y ?_
    simp only [Line.rename_and,rename,hitMap]
    exact ((done vh).leftRight ((done hp).leftRight ((done ys).leftRight (done hit)))).raise
      (by omega)
  exact g (small (possibleSize ..))

theorem possibleOpen {Q : HF.Formula n} (s : depth Q ≤ 430)
    (t : Hit Γ (possibleF w.carrier w.order σ S p X i) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h y, Pf Δ (Force.valid (w.map f) h) 24 → Pf Δ (edge (w.map f) h (f p)) 48 →
        Pf Δ (.mem y (f S)) 72 →
        Hit Δ (hitF (f w.carrier) (f w.order) (f σ) h (f i) y (f X)) 72 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (d+144) := by
  unfold possibleF at t
  refine pad (Union.single (d:=d+64) t (Order.room s) ?_) (by omega)
  intro Θ k a s'
  refine pad (Union.single (d:=d) a s' ?_) (by omega)
  intro Ξ l b _
  rw [Line.rename_comp]
  exact go (comp k l) 1 0 b.left.pf b.right.left.pf b.right.right.left.pf b.right.right.right

private theorem possibleEarlier (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (t : Pf Γ (possibleF w.carrier w.order σ S r X i) 0) :
    Pf Γ (possibleF w.carrier w.order σ S p X i) (2^240) := by
  refine pad (possibleOpen (w:=w) (d:=2^239+128)
    (Q:=possibleF w.carrier w.order σ S p X i) (small (possibleSize ..))
    ⟨pad t (by decide),small (possibleSize ..)⟩ ?_) (by decide)
  intro m Δ f e h y vh hr ys hit
  have link := ap (ap (ap (ap (ap ((o.map e).trans (f p) (f r) h)
    (carryValid e vp)) (carryValid e vr)) vh) hr) (carryEdge e rp)
  rw [possibleMap]
  exact pad (possibleIntro (w:=w.map f) (d:=2^239+1)
    (pad vh (by decide)) link (pad ys (by decide)) (pad hit.pf (by decide))) (by decide)

theorem firstDown (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (a : Pf Γ (firstAt w.carrier w.order σ S p X i) 256) :
    Pf Γ (firstAt w.carrier w.order σ S r X i) (2^241) := by
  let P := possibleF w.carrier.succ w.order.succ σ.succ S.succ r.succ X.succ 0
  let Q := HF.Formula.mem 0 i.succ
  let Ξ := P :: Q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Ξ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have b := possibleEarlier (i:=0) (X:=X.succ) (σ:=σ.succ) (S:=S.succ)
    (o.map e) (carryValid e vp) (carryValid e vr) (carryEdge e rp) (get List.mem_cons_self)
  have h := Hit.mk a (small (firstAtSize ..))
  have l : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have bad := ap (ap ((h.fresh.under Q).under P).pf l) b
  exact pad ((done bad).imp.imp.all (small (firstAtSize w.carrier w.order σ S r X i))) (by decide)

open Q5Bounds.Choice.SetForcing.Atomic (mapFive)

set_option maxHeartbeats 200000 in
theorem rowIntro (vr : Pf Γ (Force.valid w r) d) (ys : Pf Γ (.mem y S) d)
    (index : Pf Γ (.mem i σ) d) (xs : Pf Γ (.mem X S) d)
    (mem : Pf Γ (memAt w r X B) d)
    (hit : Pf Γ (hitF w.carrier w.order σ r i y X) d)
    (first : Pf Γ (firstAt w.carrier w.order σ S r X i) d) :
    Pf Γ (row (selectionSlots B S σ w.carrier w.order) y r) (d+192) := by
  have a : Goal Γ (row (selectionSlots B S σ w.carrier w.order) y r) (d+192) := by
    unfold row criteria
    rw [Line.rename_and,Line.rename_and,Line.rename_ex]
    refine Goal.raise (d:=max d (max d (d+120)+24)+24) ?_ (by omega)
    refine (done vr).leftRight ((done ys).leftRight ?_)
    refine Goal.witness (d:=d+108) i ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+96) X ?_
    simp only [Line.rename_and,Line.rename_comp,mapFive,hitMap,possibleMap,rename]
    refine Goal.raise (d:=max d (max d (max d (max d d+24)+24)+24)+24) ?_ (by omega)
    refine (done index).leftRight ?_
    refine (done xs).leftRight ?_
    refine (done mem).leftRight ?_
    refine (done hit).leftRight ?_
    exact done first
  have s := selectorDepth
  rw [selectorShape] at s
  simp only [depth_ex,parts,depth_and,row,depth_rename] at s
  apply a
  rw [row,depth_rename]
  omega

/-- Given reflection of the one membership atom across the cut, all
other fields of the selector row follow in the actual window. -/
theorem Window.lowRow (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hi : CheckRank.Frame Γ (α 11) M)
    (cut : LowTag.Cut Γ h c J r)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (lp : Pf Γ (.mem p J) 512)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (hp : Pf Γ (edge (targetSite α) h p) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (ys : Pf Γ (.mem y S) 72) (xs : Pf Γ (.mem X S) 512) (ix : Pf Γ (.mem i σ) 51)
    (xb : Pf Γ (memAt (targetSite α) p X B) (2^245))
    (hit : Hit Γ (hitF (α 14) (α 15) σ h i y X) 72)
    (first : Pf Γ (firstAt (α 14) (α 15) σ S p X i) 256)
    (project : Pf Γ (memAt (targetSite α) h y X) 96 →
      Pf Γ (memAt (targetSite α) r y X) (2^245)) :
    Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246) := by
  have rel : Activity.Compare Γ (targetSite α) J h r :=
    cut.compare (w:=targetSite α) hi a.stage.below a.stage.order a.stage.pair
  have rp := rel (Force.sameContext Γ) p vp lp hp
  have op := Union.preorderAt e
  have f := firstDown op vp vr rp first
  obtain ⟨yx,post⟩ := hitParts (w:=targetSite α) hit
  have placed := a.compressHit hi op cut vh (pad post (by decide)) (project yx)
  have moved := Listing.lower (Listing.basis e) vp vr rp xb
  exact pad (rowIntro (w:=targetSite α) (B:=B) (X:=X) (d:=2^245+24)
    (i:=i) (y:=y) (S:=S) (σ:=σ) (r:=r)
    (pad vr (by decide)) (pad ys (by decide)) (pad ix (by decide)) (pad xs (by decide))
    (pad moved (by decide)) placed (pad f (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteAfterPowers
section






/-! # The remaining tests on the concrete upper level and numerical predicate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T checkAt tr)
variable {ps : List (HF.Formula 5)}

attribute [local irreducible] Force.tr Force.checkAt

/-- A local target for the superhuge assertion. The six live names and
their five full power laws are available at a single pin. -/
def AfterPowers (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ →
    ∀ {B W M}, Universe Γ α B W M →
    ∀ L H, Universe Γ (Upper.index α L) H W M →
    ∀ t : Fin 6 → Fin n, Pf Γ (checkAt (t 0) (α 8)) 0 → Upper.Chain Γ α L t →
      Pf Γ (tr (targetSite α) (α 13) (fun _ => B) Measure.inRank) (320*T+2^242)

open private Line.Ground.depth_bound from Hub.ClassCost

theorem AfterPowers.test (branch : AfterPowers ps)
    (decision : Upper.AtHead (Funded.inputs ps)) : Test (Funded.inputs ps) Measure.inRank := by
  intro n Γ α e B W M un
  let q := tr (targetSite α) (α 13) (fun _ => B) Measure.inRank
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have no : Pf (r::Γ) r 0 := Force.get List.mem_cons_self
  have out : Pf (r::Γ) .bot (max (320*T+2^242+1) T + 2^145) := by
    refine Upper.five (ps:=ps) (Force.comp e j) (un.map j) decision ?_
    intro m Δ f i L H high t check chain
    have yes := branch (Force.comp (Force.comp e j) i) ((un.map j).map i) L H high t check chain
    have denied := Force.carry i no
    unfold r q at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact Force.ap denied yes
  apply out.impI.classical.enlarge _ (by decide)
  have h : depth q ≤ 86 + 4 * depth Measure.inRank := by
    unfold q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  simp only [r,price,Force.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing

namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower LaverWA0 CodeInduction
open Prepared.Comparison.Root
variable {ps : List (HF.Formula 5)}

/-- On this predicate the singleton and all seventeen tests have
already been checked. The scanner must use that very predicate. -/
theorem ofScan
    (scan : ScanTables (adjoinF :: extra ps) Prepared.Tag.rankF (Proof.combined Proof.Rest.rest)) :
    Positive ps :=
  ⟨Proof.Rest.rest,Proof.Rest.small.trans (by decide),
    fun f => BindingLaw.head (Proof.Initial.forBook f.toBook),scan,Proof.Rest.verifiedCore⟩

theorem ofWindow
    (lower : Listing.Power.Recode.AtHead (inputs ps))
    (upper : Listing.Upper.AtHead (inputs ps))
    (coll : Listing.Test (inputs ps) Prepared.Tag.collectionF)
    (sel : Listing.Transversal.WindowChecks (inputs ps))
    (powers : Listing.AfterPowers ps) : Listing.Remaining (inputs ps) :=
  ⟨lower,coll,selectorOfWindow sel,powers.test upper⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteAfterPowers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFinish
section






/-! # From the graph tests to the pinned rank conclusion

Choose the check of κ in the upper listing and retain the given check
of λ. Freeze the trace, the seed and the restriction. Cut the three
liveness deductions into the context so both selections see the original
names at small cost. The checked cardinal test and the rank obstruction
then discharge the remaining premises of atPowers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Measure (down cut low first next)
open Measure.Seed (defines hit reflects enumerates regression transferRegression fiber slice)
open Measure.Seed.Support (test)
open Measure.Seed.Support.Pick (Selections assign afterHeight ordinals ordinalCuts)
open Superhuge (uncountableCardinal subset bijective)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)
open private Line.Ground.depth_bound from Hub.ClassCost

private theorem firstNames {l} (a : Head ps Γ α W M L H t B k)
    (nl : Pf Γ (named (targetSite α) l) 512) :
    ∀ i, Pf Γ (named (targetSite α) (slots B k l B B i)) 512 := by
  have b := pad a.un.name (show 0 ≤ 512 by decide)
  exact Fin.cases b (Fin.cases (pad a.left.live (by decide))
    (Fin.cases nl (Fin.cases b (Fin.cases b
    (Fin.cases b (Fin.cases b (fun i => i.elim0)))))))

theorem Moves.ofLift (jump : Checked.Card.Lift (Funded.inputs ps)) : Moves ps := by
  intro n Γ α W M L H t B k a l f nl
  exact Checked.Card.movesAt (ρ:=slots B k l B B) jump a.origin a.un a.high
    a.cl a.chain (pad a.right.live (by decide)) f (firstNames a nl) (pad a.ck (by decide))

theorem Moves.ofAction (act : Collection.Action (Funded.inputs ps))
    (test : Checked.Card.Bijection (Funded.inputs ps)) : Moves ps :=
  Moves.ofLift (Checked.Card.ofAction act test)

theorem Head.card (a : Head ps Γ α W M L H t B k) (move : Moves ps)
    (nj : Pf Γ (named (targetSite α) J) 512) (ns : Pf Γ (named (targetSite α) s) 512) :
    Pf Γ (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1)) (319*T) := by
  let P := (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1)).imp .bot
  have i := Force.addContext Γ P
  have no : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have bad : Pf (P :: Γ) .bot (max (318*T+12201) T + 2^121) := by
    refine (a.map i).firstCheck ?_
    intro m Δ f e l first live
    have first := first.first
    have y := comp i e
    have b := a.map y
    have nl := pad live.live (show 0 ≤ 512 by decide)
    have h := move b l first nl
    obtain ⟨θ,_,kl,_,ck⟩ := first
    have c := Checked.cardAt (ρ:=slots (f B) (f k) l (f B) (f B)) b.origin b.un
      (firstNames b nl) (pad b.ck (by decide)) kl ck h
    have neg : Pf Δ ((tr (targetSite (f ∘ α)) (f (α 13)) (f ∘ slots B k (t 0) J s)
        (uncountableCardinal 1)).imp .bot) 0 := by
      have r := carry e no
      change Pf Δ ((rename f (tr (targetSite α) (α 13) (slots B k (t 0) J s)
        (uncountableCardinal 1))).imp .bot) 0 at r
      rw [tr,Line.Ground.renameTranslate] at r
      rw [tr]
      exact r
    rw [show uncountableCardinal (1 : Fin 7) =
      rename (two 0 1) (uncountableCardinal 1) from rfl,Force.trRename,SetArithmetic.two_map] at c neg
    exact Force.ap neg c
  have sm : depth (uncountableCardinal (1 : Fin 7)) ≤ 1000 := by decide +kernel
  have d : depth (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1))
      ≤ 86 + 4 * depth (uncountableCardinal (1 : Fin 7)) := by
    unfold tr
    exact Line.Ground.depth_bound ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Force.K,P,depth]
  omega

private theorem rank (a : Head ps Γ α W M L H t B k) (move : Moves ps)
    (nJ : Pf Γ (named (targetSite α) J) 512) (ns : Pf Γ (named (targetSite α) s) 512)
    (nj : Pf Γ (named (targetSite α) j) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z D, Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t)
        (assign (f ∘ slots B k (t 0) J s) Z D) (f j) →
        Tests Δ (f ∘ α) (assign (f ∘ slots B k (t 0) J s) Z D) (f j)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => B) Measure.inRank) (320*T+12000) := by
  let σ := slots B k (t 0) J s
  have names := a.names nJ ns
  have card := a.card move nJ ns
  have ck := pad a.ck (show 0 ≤ 512 by decide)
  have cl := pad a.cl (show 0 ≤ 318*T by decide)
  obtain ⟨lower,height⟩ := Checked.ordinalsAt (ρ:=σ) a.origin Funded.checkLowPaid
    Funded.comparisonPaid a.un names ck cl card a.fixed
  refine atPowers (ρ:=σ) a.origin a.un a.chain rfl names ck cl card a.fixed ?_
  intro m Δ f i Z D sel ready
  let τ := assign (f ∘ σ) Z D
  have c : Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) τ (f j) := by
    refine ⟨a.map i,rfl,carry i nJ,carry i ns,carry i nj,sel,ready,?_,?_,?_⟩
    · have y := Force.carryTr i card
      rw [show uncountableCardinal (1 : Fin 7) =
        rename (two 0 1) (uncountableCardinal 1) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
    · have y := Force.carryTr i lower
      rw [show transitiveFormula (0 : Fin 7) =
        rename (two 0 1) (transitiveFormula 0) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
    · have y := Force.carryTr i height
      rw [show ordinals (0 : Fin 7) 1 =
        rename (two 0 1) (ordinals 0 1) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
  exact (go i Z D c).bundle c

private theorem labels (nJ : Pf Γ (named (targetSite α) J) (320*T))
    (ns : Pf Γ (named (targetSite α) s) (320*T))
    (nj : Pf Γ (named (targetSite α) j) (320*T))
    (go : ∀ {Δ}, Force.extend id Γ Δ →
      Pf Δ (named (targetSite α) J) 512 → Pf Δ (named (targetSite α) s) 512 →
      Pf Δ (named (targetSite α) j) 512 → Pf Δ .bot (320*T+12001)) :
    Pf Γ .bot (320*T+12010) := by
  let P := named (targetSite α) J
  let Q := named (targetSite α) s
  let R := named (targetSite α) j
  have i : Force.extend id Γ (R::Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ p => .tail _ (.tail _ (.tail _ p))
  have bad := go i (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (nJ.cut ((Order.extra P ns).cut ((Order.extra Q (Order.extra P nj)).cut bad))).enlarge
    _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  omega

theorem Trace.afterPowers (trace : Trace ps) (move : Moves ps) : AfterPowers ps := by
  intro n Γ α e B W M un L H high t check chain
  let q := tr (targetSite α) (α 13) (fun _ => B) Measure.inRank
  let P := q.imp .bot
  have i := Force.addContext Γ P
  have no : Pf (P::Γ) P 0 := get List.mem_cons_self
  have bad : Pf (P::Γ) .bot (max (320*T+2^241) T + 2^121) := by
    refine withHead (d:=320*T+2^241) (comp e i) (un.map i) (Upper.move high i)
      (Decide.carryCheck i check) (Checked.Card.mapChain chain i) ?_
    intro m Δ f b k a
    refine trace a ?_
    intro l Ξ g h J s j nJ ns nj tests
    refine labels (α:=g ∘ f ∘ α) nJ ns nj ?_
    intro Θ u p r w
    have v := comp h u
    have yes := rank (a.map v) move p r w (fun ext => tests (comp u ext))
    have denied := carry (comp b v) no
    unfold P q at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact Force.ap denied yes
  apply bad.impI.classical.enlarge _ (by decide)
  have dep : depth q ≤ 86 + 4 * depth Measure.inRank := by
    unfold q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  simp only [P,price,Force.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish
section







/-! # Seed tests in the chosen frame

Both dense image arguments use the same action on the same graph.
Every remaining proof receives the frame with its actual two selections,
ordinal checks, graph, restriction and seed. A single signed computation
also supplies the cardinal test for the smaller ordinal.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

def Required (ps : List (HF.Formula 5)) (P : HF.Formula 7) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u →
    Pf Γ (tr (targetSite α) (α 13) ρ P) (320*T+11840)

structure Outstanding (ps : List (HF.Formula 5)) : Prop where
  fiber : Required ps (Measure.Seed.fiber 4 5 6 2)
  support : Required ps (Measure.Seed.Support.test 1 3 4 5 6)
  card : Required ps (Superhuge.uncountableCardinal 2)
  down : Required ps (Measure.down 0)
  first : Required ps (Measure.first 1 2)
  next : Required ps (Measure.next 1 2)
  slice : ∀ z, Required ps (Measure.Seed.slice z 4 5 6 2)

theorem Outstanding.bundle (a : Outstanding ps) (c : TraceFrame ps Γ α W M L H t ρ j S u) :
    Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840) := by
  refine ⟨fun P h => ?_⟩
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.fiber c
  · exact a.support c
  · exact a.card c
  · exact a.down c
  · exact a.first c
  · exact a.next c
  · exact a.slice .meet c
  · exact a.slice .complement c
  · exact a.slice .cone c

theorem Outstanding.remaining (a : Outstanding ps) (tools : Transport ps) : Remaining ps := by
  intro n Γ α W M L H t ρ j S u c
  exact ⟨c.denseImages tools,c.denseRegression tools.run tools.rooms tools.paid,a.bundle c⟩

open Collection.Cross (WithScope runOfPoints graphAction graphBijection)
open Measure.Pinned.Signed.Calc (PointTransfer)

theorem Transport.ofPoints (run : PointTransfer) (scope : WithScope (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) (order : OrderUp) : Transport ps :=
  ⟨runOfPoints run,WithScope.rooms scope paid,paid,WithScope.boxes scope,order⟩

theorem Outstanding.afterPowers (a : Outstanding ps)
    (filters : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (run : PointTransfer) (scope : WithScope (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) (order : OrderUp) : AfterPowers ps := by
  have tools := Transport.ofPoints run scope paid order
  have trace : Trace ps := Trace.fromSigned filters edge tools.run tools.rooms tools.paid (a.remaining tools)
  intro n Γ α e
  exact Trace.afterPowers trace (Moves.ofAction (graphAction run paid scope)
    (graphBijection run paid scope)) e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnHigh
section


/-! An extended state carrying the actual upper listing and its common decision procedure. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

def High (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n) : Prop :=
  ∃ ps W M L H, Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ ∧
    Universe Γ (Upper.index α L) H W M ∧ Upper.AtHead (Funded.inputs ps) ∧
    Domain Γ α W M L S

namespace High

structure State (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (D S : Fin n) : Prop
    extends Cross.State Γ α D S where
  high : High Γ α S

theorem State.map (s : State Γ α D S) (i : Force.extend f Γ Δ) :
    State Δ (f ∘ α) (f D) (f S) := by
  obtain ⟨ps,W,M,L,H,e,u,run,t⟩ := s.high
  exact ⟨s.toState.map i,ps,f W,f M,f L,f H,comp e i,Upper.move u i,run,t.map i⟩

open Atoms.EqLogic (memAt eqAt)
attribute [local irreducible] memAt eqAt

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

/-- If the guard holds, the new slot has a representative in the old
domain at a refinement. Use the representative by refutation. -/
def Guard (G : HF.Formula (r+1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n} {σ : Fin r → Fin n}
    {k : Nat}, 80*T ≤ k → State Γ α D S → Names Γ S σ →
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (named (targetSite α) x) 512 →
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) (T+5) →
        Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
        Pf Δ .bot k) → Pf Γ .bot (k+3*T)

theorem liftUp (a : Cross.Up A d) : Up A d := by
  intro n Γ α D S p c σ s
  exact a s.toState

theorem liftDown (a : Cross.Down A d) : Down A d := by
  intro n Γ α D S p c σ s
  exact a s.toState

theorem liftGuard {G : HF.Formula (r+1)} (a : Cross.Guard G) : Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  exact pad (a (le_trans (by decide) hk) s.toState ns v nx yes go) (by unfold T; omega)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnHigh

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnLogic
section


/-! Implication and quantification retain the upper listing in the suspended state. -/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Order.Compose.Joint.Ordinals
open Force (Pf T tr N)
open Measure.Pinned (targetSite sourceSite)

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross.High

private def view : StateFamily := ⟨@State, fun s => s.toState, fun s i => s.map i⟩

theorem Up.take (a : Up A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := StateFamily.Up.take view a sz s pt hσ yes

theorem Down.take (a : Down A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := StateFamily.Down.take view a sz s pt hσ yes

theorem upBot : Up (.bot : HF.Formula r) 512 := liftUp Cross.upBot
theorem downBot : Down (.bot : HF.Formula r) 512 := liftDown Cross.downBot
theorem upMem (i j : Fin r) : Up (.mem i j) (3*T) := liftUp (Cross.upMem i j)
theorem downMem (i j : Fin r) : Down (.mem i j) (3*T) := liftDown (Cross.downMem i j)

theorem upImp (a : Down A d) (b : Up B h) (sm : depth (A.imp B) ≤ 1000) :
    Up (A.imp B) (max (max d h) (3*T)+200) := StateFamily.upImp view a b sm

theorem downImp (a : Up A d) (b' : Down B h) (sm : depth (A.imp B) ≤ 1000) :
    Down (A.imp B) (max (max d h) (8*T)+82000) := StateFamily.downImp view a b' sm

theorem downAll {A : HF.Formula (r+1)} (a : Down A d) (sz : depth (.all A) ≤ 1000) :
    Down (.all A) (max d (5*T) + 12) := StateFamily.downAll view a sz

theorem Up.raise (a : Up A d) (l : d ≤ h) : Up A h := StateFamily.Up.raise view a l

theorem Down.raise (a : Down A d) (l : d ≤ h) : Down A h := StateFamily.Down.raise view a l

theorem upNot (a : Down A d) (sm : depth (N A) ≤ 1000) :
    Up (N A) (max d (3*T)+200) := StateFamily.upNot view a sm

theorem downNot (a : Up A d) (sm : depth (N A) ≤ 1000) :
    Down (N A) (max d (8*T)+82000) := StateFamily.downNot view a sm

theorem upAnd (a : Up A d) (b : Up B h) (sm : depth (andF A B) ≤ 1000) :
    Up (andF A B) (max (max d h) (8*T)+165000) := StateFamily.upAnd view a b sm

theorem downAnd (a : Down A d) (b : Down B h) (sm : depth (andF A B) ≤ 1000) :
    Down (andF A B) (max (max d h) (8*T)+165000) := StateFamily.downAnd view a b sm

theorem upEx {A : HF.Formula (r+1)} (a : Up A d) (sm : depth (ex A) ≤ 1000) :
    Up (ex A) (max d (8*T)+83000) := StateFamily.upEx view a sm

end Cross.High

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
section


/-! A guarded binder may now pay for a fresh upper-stage power set. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

namespace High
open Atoms.EqLogic (eqAt)
open private Union.botAt from Hub.CodeSiteRankPowerEntry

variable {G H : HF.Formula (r+1)}
theorem overAll (a : Up G d) (sm : depth (.all G) ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ (.all G)) 512) :
    Over Γ α S p σ G (max d T+6) := by
  intro m Δ f i y l
  have t := Force.allE (x:=y) (sm.trans (by decide)) (carryTr i yes) l
  exact pad (a.take (by rw [depth] at sm;omega) (s.map i) (pt.map i)
    ((ns.map i).add l) t) (by unfold T;omega)

private theorem solveGuard (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (g : Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T))
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N H)) 512) :
    Pf Γ .bot (max d (80*T)+3*T+70000) := by
  refine pad (guard (k:=max d (80*T)+60000) (by omega) s ns vp nx g ?_) (by omega)
  intro m Δ f i q y vq qp ny eq
  have h : Over Δ (f ∘ α) (f S) q (f ∘ σ) (G.imp H) (max d T+10000) := z.lower sm s.toState (pad vp (by decide)) i vq qp
  have l : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) (G.imp H))
      (max d T+10000) :=
    h (Force.sameContext Δ) y ny
  have t := changed (s.map i).toState (ns.map i) vq (carry i nx) ny eq sm l
  have x' := carryTr i g
  have no' := carryTr i no
  rw [insertMap] at x' no'
  have arg := Force.down (s.map i).last.order (a:=G) (by rw [depth] at sm; unfold Force.B; omega)
    (pad (carryValid i vp) (by decide)) (pad vq (by decide)) qp x'
  have self := Force.self (s.map i).last.order (pad vq (by decide))
  rw [depth] at sm
  have y' := Force.mp (a:=G) (b:=H) (e:=3*T) (by rw [depth]; unfold Force.B; omega)
    t (pad vq (by decide)) (pad self (by decide)) (pad arg (by unfold T;omega))
  exact pad (contradict (by omega) vq qp no' y') (by unfold T; omega)

theorem overImp (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) T) :
    Pf Γ (tr (targetSite α) p σ (.all (G.imp H))) (max d (80*T)+3*T+175000) := by
  have a : depth G ≤ 1000 := by rw [depth] at sm; omega
  have b : depth H ≤ 1000 := by rw [depth] at sm; omega
  refine pad (forallI (d:=max d (80*T)+3*T+174000)
    (by rw [depth]; unfold Force.B;omega) ?_) (by omega)
  intro m Δ f i x nx
  refine pad (belowI (d:=max d (80*T)+3*T+173000) (sm.trans (by decide)) ?_) (by omega)
  intro k Ξ g j q vq qp arg
  have c := comp i j
  have t : Over Ξ (g ∘ f ∘ α) (g (f S)) q ((g ∘ f) ∘ σ) (G.imp H) (max d T+10000) :=
    z.lower sm s.toState vp c vq (pad qp (by decide))
  rw [insertMap] at arg ⊢
  refine pad (smallStable (s.map c).last.order vq b
    (belowI (d:=max d (80*T)+3*T+91000) (by simp only [depth,Force.B]; omega) ?_))
    (by unfold T; omega)
  intro l Θ h o u vu uq no
  have t' : Over Θ (h ∘ g ∘ f ∘ α) (h (g (f S))) u (h ∘ (g ∘ f) ∘ σ)
      (G.imp H) (max (max d T+10000) T+10000) :=
    t.lower sm (s.map c).toState (pad vq (by decide)) o vu (pad uq (by decide))
  have z' := Force.down (s.map (comp c o)).last.order (a.trans (by decide))
    (pad (carryValid o vq) (by decide)) (pad vu (by decide))
    (pad uq (by decide)) (carryTr o arg)
  rw [insertMap] at z' no
  rw [Union.botAt]
  exact pad (solveGuard t' sm guard (s.map (comp c o)) (ns.map (comp c o)) vu
    (carry (comp j o) nx) (pad z' (by unfold T;omega)) no) (by unfold T;omega)

theorem upGuard (guard : Guard G) (a : Down G d) (b : Up H h)
    (sm : depth (.all (G.imp H)) ≤ 1000) :
    Up (.all (G.imp H)) (max (max d h) (80*T)+3*T+176000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (G.imp H) ≤ 1000 := by rw [depth] at sm; omega
  exact pad (overImp (overAll (upImp a b q) sm s pt ns yes)
    q guard s ns pt.live) (by unfold T;omega)

theorem downEx (guard : Guard G) (a : Down G d) (sm : depth (ex G) ≤ 1000) :
    Down (ex G) (max d (80*T)+3*T+260000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (N (.all (N G))) ≤ 1000 := sm
  simp only [depth] at q
  exact pad (downNot (upGuard guard a upBot (by simp only [depth]; omega))
    sm s pt ns yes) (by unfold T;omega)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnOrder
section




/-! # Descent of the assertion that two membership orders are isomorphic

The guard on the bijection supplies a source name for the isomorphism.
The two entry hypotheses in the order law then ascend, so its four
universal quantifiers can be handled by ordinary descent. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Force (T pad)
open private orderSize from Hub.CodeSiteRankCollectionLogic
variable {r : Nat}

private def preserves (g : Fin r) : HF.Formula r :=
  .all (.all (.all (.all (.imp (entry g.succ.succ.succ.succ 3 1)
    (.imp (entry g.succ.succ.succ.succ 2 0)
      (Superhuge.both (.mem 3 2) (.mem 1 0)))))))

private theorem downPreserves (g : Fin r) : Down (preserves g) (42*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ.succ
  have both : Down (Superhuge.both (.mem (3 : Fin (r+4)) 2) (.mem 1 0)) (10*T) := by
    intro n₁ Γ₁ β D₁ S₁ q z τ a b d k
    exact pad (downAnd
      (downImp (upMem 3 2) (downMem 1 0) (of_decide_eq_true rfl))
      (downImp (upMem 1 0) (downMem 3 2) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) a b d k) (by decide)
  exact pad (downAll (downAll (downAll (downAll
    (downImp (upEntry g' 3 1)
      (downImp (upEntry g' 2 0) both (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

open private firstShows from Hub.CodeSiteMeasureGraphBounds
namespace High

theorem downOrderType (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m) (Q : HF.Formula (m+1)), depth Q ≤ 500 →
      Guard (andF (Superhuge.bijective 0 a.succ b.succ) Q)) :
    Down (Superhuge.orderType i j) (180*T) := by
  have sz := orderSize i j
  have sm : depth (andF (Superhuge.bijective 0 j.succ i.succ) (preserves 0)) ≤ 1000 := by
    unfold Superhuge.orderType at sz
    rw [GraphKit.depth_ex] at sz
    exact (Nat.le_add_right _ _).trans sz
  have g : Guard (andF (Superhuge.bijective 0 j.succ i.succ) (preserves 0)) :=
    guard j i (preserves 0) (of_decide_eq_true rfl)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx g (downAnd (liftDown (downBijection 0 j.succ i.succ))
    (liftDown (downPreserves 0)) sm) sz s pt ns yes) (by decide)

/-- The outer witness is guarded by membership in the set, the inner one
by the bounded graph of its bijection. -/
theorem downPointed (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m) (Q : HF.Formula (m+1)), depth Q ≤ 500 →
      Guard (andF (Superhuge.bijective 0 a.succ b.succ) Q)) :
    Down (Two.orderType i j) (180*T) := by
  let P := andF (preserves (0 : Fin (r+2))) (twoStep 0 j.succ.succ 1)
  let Q := andF (Superhuge.bijective 0 1 i.succ.succ) P
  have h₁ : depth P ≤ 100 := pointedPairSize r j
  have h₂ : depth Q ≤ 200 := by
    have b := bijectiveSize (0 : Fin (r+2)) 1 i.succ.succ
    unfold Q
    rw [GraphKit.depth_and]
    omega
  have h₃ : depth (ex Q) ≤ 300 := by rw [GraphKit.depth_ex];omega
  have h₄ : depth (andF (.mem 0 i.succ) (ex Q)) ≤ 400 := by rw [GraphKit.depth_and,depth];omega
  have h₅ : depth (ex (andF (.mem 0 i.succ) (ex Q))) ≤ 1000 := by
    rw [GraphKit.depth_ex];omega
  have g : Guard Q := guard 0 i.succ P (h₁.trans (by decide))
  have e : Guard (andF (.mem 0 i.succ) (ex Q)) :=
    liftGuard (guardShows (j:=i) (firstShows (B:=ex Q) 0 i.succ
      (h₃.trans (by decide))) (by decide))
  change Down (ex (andF (.mem 0 i.succ) (ex Q))) (180*T)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx e
    (downAnd (downMem 0 i.succ)
      (downEx g (downAnd (liftDown (downBijection 0 1 i.succ.succ))
        (downAnd (liftDown (downPreserves (0 : Fin (r+2))))
          (liftDown (Cross.downEx (guardPair 0 j.succ.succ 1)
            (Cross.downAnd (Cross.downEntry 1 j.succ.succ.succ 0)
              (Cross.downEntry 1 0 2) (of_decide_eq_true rfl))
            (of_decide_eq_true rfl))) (h₁.trans (by decide)))
          (h₂.trans (by decide)))
        (h₃.trans (by decide)))
      (h₄.trans (by decide)))
    h₅ s pt ns yes) (by decide)

end High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnOrder
