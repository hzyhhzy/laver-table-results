import Hub.CodeSiteNumericEmitRequests
import Hub.CodeSiteNumericEmitInitial
import Hub.CodeSitePositiveProofTail
import Hub.CodeSiteNumericEmptyBase
import Hub.CodeSiteNumericEmitPush
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericProject
import Hub.CodeSiteNumericPurePush
import Hub.CodeSiteMeasureFiber
import Hub.CodeSiteNumericPureCases
import Hub.CodeSiteNumericProjectInput
import Hub.CodeRowShiftValue
import Hub.CodeRowUnaryCounter29
import Hub.CodeRowLogicOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessBound
section




/-! # Reading strict order at the original and shifted assignments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)}
  {u v w w' t i x y z o N H R p c σ τ z' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Row.MP (sat satMap satDepth)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and)
open GuardRewrite (Bi)
open Row.Propositional (law)

/-- The auxiliary binder in the arithmetic translation of x < y is
interpreted by the very same equality row at every numerical head. -/
private theorem lessAtShort (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (code : LessCode Γ x y c) (zero : Pf Γ (numeralF z 0) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p σ) (.mem u v) K (2^238+2^234) := by
  obtain ⟨z',o,two,three,ten,h,i,pair₁,k,l,m,q,r,d,b,t,w₀,z0,o1,t2,t3,t10,
    a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := code
  let P := law (sat (s 2) (s 3) p σ) (.mem u v)
  let X := P.imp .bot
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  let e := Force.addContext Γ X
  have fail : Pf (X::Γ) .bot (2^238+200000) := by

    refine pad (Index.Emit.quant (d:=2^238+120000) (B.basis.map e) (fixed.map e) false
      (extra X t10) (extra X zero) (extra X a13) (extra X a12) (extra X row) ?_) (by decide)
    intro o' Θ g f η value _ row' test eq
    let j := Force.comp e f
    let C := B.map j
    have left' := carry j left
    have right' := carry j right
    rw [emissionMap] at left' right'
    have sem := quantStatus (η:=η) false C add (carry j live) test eq
    have succ : SuccCode Γ h k z' o two i pair₁ := ⟨z0,o1,t2,a2,a3,a4⟩
    have db : DoubleCode Γ false x k r z' two two l m q := ⟨z0,t2,t2,a5,a6,a7,a8⟩
    have check : Rebase.Checks Θ (g (s 2)) (g (s 3)) (g σ) (η 18) (g u) (g v) :=
      Rebase.rowLaw C add paid (fixed.map j) fees (carry j live)
        (Row.MP.numMap j nN) (Row.MP.numMap j nu) (mapLit j one) (mapLit j one')
        left' right' (mapPair j a1) (succ.map j) (db.map j)
        (mapLit j t3) (mapPair j a11) (mapPair j a10) (mapPair j a9) row'
    have yes := Rebase.quantify (p:=η 18) C.basis C.ground (carry j live) (Row.MP.numMap j nu)
      (Row.MP.numMap j nv) check
    have result := Tag.bridge sem yes (by rw [satDepth];decide)
      ((quantifiedSize ..).trans (by decide)) (by rw [depth];decide)
    have no := carry f (get (Γ:=X::Γ) (p:=X) (d:=0) List.mem_cons_self)
    simp only [P,X,law,rename,Line.rename_and,satMap] at no
    exact pad (ap no (Tag.fromBi result (by rw [satDepth];decide)
      (by rw [depth];decide))) (by decide)
  have law : Pf Γ P (2^238+200020) :=
    fail.impI.classical.enlarge (by simp only [price,K,depth,X];omega) (by decide)
  exact (Tag.toBi law (by rw [satDepth];decide) (by rw [depth];decide)).pad (by decide)

theorem lessAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (nN : Pf Γ (number N) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF w 1) 0) (one' : Pf Γ (numeralF w' 1) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' y v) 0)
    (code : LessCode Γ x y c) (zero : Pf Γ (numeralF z 0) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p σ) (.mem u v) K (2^238+2^235) := by
  exact (lessAtShort B add paid fixed fees live nN nu nv one one' left right code zero row).pad (by decide)

/-- A bounded binder starts with a term computed two slots ahead. Moving to an
actual head consumes the first displacement. The comparison itself consumes
the second, so both generated variables are now tested at the right index. -/
theorem lessBound (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (ni : Pf Γ (number i) 0)
    (nu : Pf Γ (number u) 0) (two : Pf Γ (numeralF t 2) 0)
    (term : Pf Γ (emission H (s 2) (s 4) (s 3) σ N t x u) 0)
    (zero : Pf Γ (numeralF z' 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (var₁ : Pf Γ (pairF z' o w) 0) (zeroRow : Pf Γ (numeralF z 0) 0)
    (code : LessCode Γ w x c) (row : Pf Γ (entryF 1 H z c p) 0) :
    Bi Γ (sat (s 2) (s 3) p τ) (.mem i u) K (2^238+2^235) := by
  let P := law (sat (s 2) (s 3) p τ) (.mem i u)
  have sp : depth P ≤ 2000 := by simp only [P,law,depth_and,depth,satDepth];decide
  refine (Tag.toBi (d:=2^238+2^234+2500) ?_ (by rw [satDepth];decide)
    (by rw [depth];decide)).pad (by decide)
  refine pad (withSuccAt (Q:=P) (d:=2^238+2^234+1200) B.basis nN sp ?_) (by decide)
  intro Δ a nN' sn
  let C := B.map a
  have h := carry a ord
  rw [Order.renameOrdered] at h
  have t' := carry a term
  rw [emissionMap] at t'

  have l := Rebase.headEmission C add (fixed.map a) (carry a live) (carry a arg)
    h (carry a fresh) (Row.MP.numMap a nN) sn (by decide)
    (mapLit a zero) (mapLit a one) (mapPair a var₁)
  have r := Rebase.rebaseLit C add (carry a live) h (carry a fresh) (Row.MP.numMap a nN) sn
    (by decide) (mapLit a one) (mapLit a two) t'
  have source := carry a row
  rw [entryMap] at source
  let L := emission H.succ (s 2).succ (s 4).succ (s 3).succ τ.succ 0 o.succ w.succ i.succ
  let Y := emission H.succ (s 2).succ (s 4).succ (s 3).succ τ.succ 0 o.succ x.succ u.succ
  let j := Force.comp a (Force.comp (Force.addContext Δ L) (Force.addContext _ Y))
  have b := lessAtShort (B.map j) add paid (fixed.map j) fees
    (carry j fresh) (extra Y (extra L nN')) (Row.MP.numMap j ni) (Row.MP.numMap j nu)
    (mapLit j one) (mapLit j one) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (code.map j) (mapLit j zeroRow) (extra Y (extra L source))
  have b₀ : Pf (Y::L::Δ) (rename Fin.succ P) (2^238+2^234+24) := by
    simp only [P,law,rename,Line.rename_and,satMap]
    exact Tag.fromBi b (by rw [satDepth]; decide) (by rw [depth]; decide)
  have sq : depth (rename Fin.succ P) ≤ 2000 := by rw [depth_rename]; exact sp
  have c₀ := Rebase.cut (extra L r) ((emissionSize ..).trans (by decide)) sq b₀
  exact pad (Rebase.cut l ((emissionSize ..).trans (by decide)) sq c₀) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssemble
section




/-! # Both filters for the concrete numerical comparison

The only closure proof used here is for the syntax constructors. The
emission rules, choice of both sets, and the truth-bit readback are
derived in the scope in which the sets actually occur.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf)
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

attribute [local irreducible] combined Rest.rest

def Closed (Λ : List (HF.Formula 0)) (G : HF.Formula 1) :=
  SyntaxRules Λ G (combined Rest.rest) Index.Emit.operator (Truth.term (combined Rest.rest))

theorem ofGrammar (b : Registered Λ) (rules : Closed Λ G) :
    ScanTables Λ G (combined Rest.rest) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  intro n Γ s h
  exact tables sg b.filters (fun A G d h => Index.Emit.closure A G d h) rules h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWrite
section




/-! # Writing the grammar set at a numerical address

Both tests quantify over all decodings of an address. Cancel the three
pairs once, then use equality substitution in the whole clause. In
particular a term address owes no answer for a formula and vice versa.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Row.Rejection.Probe.Logic.Special.Alignment (withAddress)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

variable {k' : Nat} {l v c : Fin n} {Q : HF.Formula n}

private def fill (x y z : Fin n) : Fin (n+3) → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases z id))

private theorem agree {v' : Fin m} (B : Base Δ)
    (p : Fields Δ (g h) (g x) (g y) (g z) v' (g a) (g b) (g c) d) (i : Fin (n+3)) :
    Pf Δ (.eq ((g ∘ fill x y z) i) ((g ∘ fill a b c) i)) (d+5) ∧
    Pf Δ (.eq ((g ∘ fill a b c) i) ((g ∘ fill x y z) i)) (d+5) := by
  have one {x y : Fin m} (t : Pf Δ (.eq x y) d) :
      Pf Δ (.eq x y) (d+5) ∧ Pf Δ (.eq y x) (d+5) :=
    ⟨pad t (by omega),Order.AtRank.symm (by decide) B.eq t⟩
  refine Fin.cases (one p.code) (Fin.cases (one p.stack) (Fin.cases (one p.value) ?_)) i
  intro j
  have r := Order.AtRank.refl (k:=K) (by decide) B.eq (g j)
  exact ⟨pad r (by omega),pad r (by omega)⟩

private theorem atAddress {P : HF.Formula (n+3)} {Q : HF.Formula n}
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1) (hj : k' ≤ 1)
    (sz : depth P ≤ 1300)
    (eq : rename (fill a b c) P = (index k' i a b c).imp Q)
    (body : k' = k → Pf Γ (rename (fill x y z) P) d) :
    Pf Γ (rename (fill a b c) P) (max d (2^229)+300) := by
  let I := index k' i a b c
  have szq : depth (I.imp Q) ≤ 1300 := by rw [← eq,depth_rename]; exact sz
  have sq : depth Q ≤ 2000 := by rw [depth] at szq; omega
  have e := Force.addContext Γ I
  have t : Pf (I :: Γ) I 0 := get List.mem_cons_self
  rw [eq]
  apply Deriv.enlarge (Deriv.impI (p:=I) (k:=K) (d:=max d (2^229)+210) ?_)
    (max_le le_rfl (fit (szq.trans (by decide)))) (by omega)
  refine pad (withAddress (d:=max d (2^229)+10) t hj sq ?_) (by omega)
  intro m Δ f j u v l alt
  have E := Force.comp e j
  have A' := B.map E
  have src := addr.map E
  have fields := project A' (Order.AtRank.refl (by decide) A'.eq _) src alt

  by_cases same : k' = k
  · have flow := Order.AtRank.congr A'.eq P (k:=K) (d:=2+2^227+5) (by unfold K; omega)
      (f ∘ fill x y z) (f ∘ fill a b c) (agree (g:=f) (h:=h) A' fields) (by decide)
    rw [← Line.rename_comp,← Line.rename_comp,eq,rename] at flow
    exact pad (ap (ap flow (carry E (body same))) (carry j t)) (by omega)
  have no := distinct A' (hj.trans (by decide)) (hk.trans (by decide)) (Ne.symm same)
    alt.label src.label fields.kind
  apply (extra ((rename f Q).imp .bot) no).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

private theorem openEach {ρ : Fin m → Fin n} {u : Fin m} {p : HF.Formula (m+1)}
    (h : depth (each u p) ≤ 3000)
    (next : ∀ {l} {Δ : List (HF.Formula l)} {f : Fin n → Fin l}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f (ρ u))) 0 →
      Pf Δ (rename (Fin.cases v (f ∘ ρ)) p) d) :
    Pf Γ (rename ρ (each u p)) (d+6) := by
  have q := next (Strong.bind Γ (.mem 0 (ρ u).succ)) 0 (get List.mem_cons_self)
  have s : depth (rename ρ (each u p)) ≤ 3000 := by rw [depth_rename]; exact h
  rw [each,rename,rename,rename] at s ⊢
  exact q.impI.allI.enlarge (max_le (max_le le_rfl (fit (by simp only [depth] at s ⊢; omega)))
    (fit (s.trans (by decide)))) le_rfl

/-- Prove the instantiated clause for one address, leaving the heap
and all the numerical inputs to the clause open. -/
private theorem formulaCase (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 1 = k → Pf Γ (clause good i H U T D x y z p σ v o) d) (a b c : Fin n) :
    Pf Γ (clause good i H U T D a b c p σ v o) (max d (2^229)+300) := by
  let f := shiftSlots n 3
  let P := clause good (f i) (f H) (f U) (f T) (f D) 0 1 2 (f p) (f σ) (f v) (f o)
  have same (a b c : Fin n) :
      rename (fill a b c) P = clause good i H U T D a b c p σ v o := by
    unfold P; rw [clauseMap]; rfl
  rw [← same]
  exact atAddress B addr hk (k':=1) le_rfl
    (show depth P ≤ 1300 from (clauseSize sg ..).trans (by decide)) (same a b c)
    (fun e => (same x y z).symm ▸ body e)

private theorem termCase (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 0 = k → Pf Γ (termClause good i H U T D x y z σ v) d) (a b c : Fin n) :
    Pf Γ (termClause good i H U T D a b c σ v) (max d (2^229)+300) := by
  let f := shiftSlots n 3
  let P := termClause good (f i) (f H) (f U) (f T) (f D) 0 1 2 (f σ) (f v)
  have same (a b c : Fin n) :
      rename (fill a b c) P = termClause good i H U T D a b c σ v := by
    unfold P; rw [termClauseMap]; rfl
  rw [← same]
  exact atAddress B addr hk (k':=0) (by decide)
    (show depth P ≤ 1300 from (termClauseSize sg ..).trans (by decide)) (same a b c)
    (fun e => (same x y z).symm ▸ body e)

open private Truth.inner from Hub.CodeRowUnaryCounter29

def FormulaCase (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H U T D x y z : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i p σ v o, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (clause good i (f H) (f U) (f T) (f D) (f x) (f y) (f z) p σ v o) d

private theorem formulaIntro (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 1 = k → FormulaCase Γ good H U T D x y z d) :
    Pf Γ (Strong.test (formula good) (four H U T D) i) (max d (2^229)+342) := by
  have q := formulaSize sg
  unfold Strong.test formula
  unfold formula at q
  refine openEach (d:=max d (2^229)+336) (q.trans (by decide)) ?_
  intro _ _ f1 j1 a _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+330) (q.trans (by decide)) ?_
  intro _ _ f2 j2 b _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+324) (q.trans (by decide)) ?_
  intro _ _ f3 j3 c _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+318) (q.trans (by decide)) ?_
  intro _ _ f4 j4 p _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+312) (q.trans (by decide)) ?_
  intro _ _ f5 j5 σ ls
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+306) (q.trans (by decide)) ?_
  intro _ _ f6 j6 v _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+300) (q.trans (by decide)) ?_
  intro _ _ f7 j7 o _
  rw [clauseMap]
  have J := Force.comp (Force.comp (Force.comp (Force.comp (Force.comp (Force.comp (j1) j2) j3) j4) j5) j6) j7
  have L := Strong.carry (Force.comp (j6) j7) ls
  refine formulaCase (d:=d) sg (B.map J) (addr.map J) hk ?_ _ _ _
  intro eq
  exact body eq J _ _ _ _ _ L

def TermCase (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H U T D x y z : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i σ v, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (termClause good i (f H) (f U) (f T) (f D) (f x) (f y) (f z) σ v) d

private theorem termIntro (sg : depth good ≤ 1000)
    (B : Base Γ) (addr : Address Γ k i x y z h r w) (hk : k ≤ 1)
    (body : 0 = k → TermCase Γ good H U T D x y z d) :
    Pf Γ (Strong.test (term good) (four H U T D) i) (max d (2^229)+330) := by
  have q := termSize sg
  unfold Strong.test term
  unfold term at q
  refine openEach (d:=max d (2^229)+324) (q.trans (by decide)) ?_
  intro _ _ f1 j1 a _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+318) (q.trans (by decide)) ?_
  intro _ _ f2 j2 b _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+312) (q.trans (by decide)) ?_
  intro _ _ f3 j3 c _
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+306) (q.trans (by decide)) ?_
  intro _ _ f4 j4 σ ls
  have q := Truth.inner q
  refine openEach (d:=max d (2^229)+300) (q.trans (by decide)) ?_
  intro _ _ f5 j5 v _
  rw [termClauseMap]
  have J := Force.comp (Force.comp (Force.comp (Force.comp (j1) j2) j3) j4) j5
  have L := Strong.carry (j5) ls
  refine termCase (d:=d) sg (B.map J) (addr.map J) hk ?_ _ _ _
  intro eq
  exact body eq J _ _ _ L

open private Row.Rejection.Probe.Calc.literalChoice
  from Hub.CodeRowLogicSpecialKind
open DecoderArithmetic.Values (num)

/-- The two nested tests in a bounded formula include a shifted less-than
comparison. Leave room for their cuts below the grammar limit of 2^239. -/
abbrev FormulaWork := 2^238 + 2^237 + 2^236
abbrev Work := FormulaWork + 100000

/-- Storage for either kind of grammar row. Each branch is proved at
the three supplied fields, independently of the choice of address. -/
theorem write (sg : depth good ≤ 1000) (B : Base Γ) (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (hk : k ≤ 1) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (fml : 1 = k → FormulaCase Γ good H U T D x y z Work)
    (obj : 0 = k → TermCase Γ good H U T D x y z Work) :
    Pf Γ (entryF k S x y z) (Work+30000) := by
  let N := (entryF k S x y z).imp .bot
  have j := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (Work+24000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=Work+15000)
      (j:=k) (B.map j) (by omega) ?_) (by omega)
    intro m Δ f e t nt lab
    have j' := Force.comp j e
    refine pad (withNumericAddress (d:=Work+2000) (B.map j') nt lab
      (num j' nx) (num j' ny) (num j' nz) ?_) (by omega)
    intro l Θ g u i r w ni addr
    have J := Force.comp j' u
    have s := size sg (termSize sg)
    have a := formulaIntro (d:=Work) (H:=g (f H)) (T:=g (f T)) (U:=g (f U)) (D:=g (f D))
      sg (B.map J) addr hk (fun h {_ _ _} v => fml h (Force.comp J v))
    have b := termIntro (d:=Work) (H:=g (f H)) (T:=g (f T)) (U:=g (f U)) (D:=g (f D))
      sg (B.map J) addr hk (fun h {_ _ _} v => obj h (Force.comp J v))
    have p : Pf Θ (Strong.test (test good (term good)) (four (g (f H)) (g (f U))
        (g (f T)) (g (f D))) i) (Work+400) := by
      unfold Strong.test test
      rw [Line.rename_and]
      exact pad (a.andI b (fit (by
        rw [test,depth_and] at s
        simp only [Strong.test,depth_and,depth_rename]; omega))) (by decide)
    have le := carry J law
    rw [Strong.renameLaw,four_map] at le
    have inside := (dom.map J).mem (ni.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have hit := Least.writeAt (s.trans (by decide)) le inside p
    have no := carry (Force.comp e u) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at no
    rw [rename,entryMap] at no
    exact pad (ap no (entered hk addr hit)) (by decide)
  have sz := entrySize hk S x y z
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,N,depth,K]; omega

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConstruct
section


/-! # The two grammar introduction rules

Each constructor proves a semantic statement in the actual extended
context. The rules here introduce all guards and binders and write the
result at the address of the constructor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

theorem writeFormula (sg : depth good ≤ 1000) (B : Row.MP.Witness.Reach.Base Γ)
    (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (prove : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b σ y o, Pf Δ (.mem σ (f U)) 0 → Pf Δ (entryF 1 (f H) (f z) (f x) b) 0 →
      Pf Δ (number (f N)) 0 → Pf Δ (number (f z)) 0 → Pf Δ (numeralF (f z) 0) 0 →
      Pf Δ (number (f x)) 0 → Pf Δ (number b) 0 → Pf Δ (number y) 0 → Pf Δ (number o) 0 →
      Pf Δ (Assigned good (f T) σ (f N) (f z) y) 0 →
      Pf Δ (signed good (f U) (f D) (f x) b σ y o) FormulaWork) :
    Pf Γ (entryF 1 S N z x) (Work+30000) := by
  refine write sg B dom law le_rfl nN nz nx ?_ (fun h => by contradiction)
  intro _ m Δ f e i b σ y o live

  let L := [Assigned good (f T) σ (f N) (f z) y,number o,number y,number b,number (f x),
    numeralF (f z) 0,number (f z),number (f N),entryF 1 (f H) (f z) (f x) b,index 1 i (f N) (f z) (f x)]
  have j : Force.extend f Γ (L ++ Δ) := fun _ h => List.mem_append_right _ (e _ h)
  have t := prove j b σ y o (live.weaken (fun _ h => List.mem_append_right L h))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
    (get (.tail _ (.tail _ (List.mem_cons_self))))
    (get (.tail _ (List.mem_cons_self)))
    (get (List.mem_cons_self))
  have h := (done t).imp.imp.imp.imp.imp.imp.imp.imp.imp.imp
  exact pad (h ((clauseSize sg ..).trans (by decide))) (by decide)

theorem writeTerm (sg : depth good ≤ 1000) (B : Row.MP.Witness.Reach.Base Γ)
    (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (prove : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ σ a, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (number (f N)) 0 → Pf Δ (number (f w)) 0 → Pf Δ (number (f x)) 0 →
      Pf Δ (number a) 0 → Pf Δ (Assigned good (f T) σ (f N) (f w) a) 0 →
      Pf Δ (Least.someIn (f U) (output good (f H).succ (f U).succ (f T).succ
        (f D).succ σ.succ (f N).succ (f w).succ (f x).succ 0)) (2^238)) :
    Pf Γ (entryF 0 S N w x) (Work+30000) := by
  refine write sg B dom law (by decide) nN nw nx (fun h => by contradiction) ?_
  intro _ m Δ f e i σ a live

  let L := [Assigned good (f T) σ (f N) (f w) a,number a,number (f x),
    number (f w),number (f N),index 0 i (f N) (f w) (f x)]
  have j : Force.extend f Γ (L ++ Δ) := fun _ h => List.mem_append_right _ (e _ h)
  have t := prove j σ a (live.weaken (fun _ h => List.mem_append_right L h))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
    (get (.tail _ (.tail _ (List.mem_cons_self))))
    (get (.tail _ (List.mem_cons_self)))
    (get (List.mem_cons_self))
  have h := (done t).imp.imp.imp.imp.imp.imp
  exact pad (h ((termClauseSize sg ..).trans (by decide))) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConstruct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariable
section





/-! # The numerical variable rule

Choose the result once from the given assignment. Later assignments and
all emissions, at all shifts, accept this same result. No enumeration of
the elements of N outside the served model is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Hub.ClassCost
open private Row.MP.parts from Hub.CodeRowMPContext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Index.Emit (operator)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {R c t b' : Fin n}

private theorem tagZero (zero : Pf Γ (numeralF z 0) 0) (p : Pf Γ (pairF z j x) 0) :
    Pf Γ (tagged 0 x j) 100 := by
  have a : Fits Γ (tagged 0 x j) 100 := by
    unfold tagged
    apply Fits.some z
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact ((done zero).and (done p)).pad (by decide)
  exact a ((Row.MP.Tag.tagSize (by decide) ..).trans (by decide))

theorem taggedOutput (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (sg : depth good ≤ 1000)
    (valid : Pf Γ (Assigned good (s 4) σ N w a) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0) :
    Pf Γ (Least.someIn (s 2) (output good H.succ (s 2).succ (s 4).succ (s 3).succ
      σ.succ N.succ w.succ x.succ 0)) (2^237) := by
  refine pad (sample (d:=2^236+1000) sg valid m
    (by rw [someDepth]; have := outputSize sg H.succ (s 2).succ (s 4).succ (s 3).succ
          σ.succ N.succ w.succ x.succ 0; omega) ?_) (by decide)
  intro o Θ g e u x' y' j' h
  obtain ⟨nu,lu,v,_⟩ := sampleValue (B.ground.map e) sg h
  have t := Row.MP.Tag.mapTag e tx
  have l := carry e sum
  rw [Line.rename_plus] at l
  have a := totalVariable ((context B live).map e) sg (carry e m) v t (pad l (by decide))
  have b := variableEmission (B.map e) (fixed.map e) (carry e live)
    (Row.MP.numMap e ni) (carry e m) l t v
  simp only [Least.someIn, Line.rename_ex, Line.rename_and, rename, outputMap]
  exact pad (makeOutput sg lu nu a b) (by decide)

attribute [local irreducible] combined Rest.rest

theorem variableOutput (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w a) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (zero : Pf Γ (numeralF z 0) 0) (pr : Pf Γ (pairF z j x) 0) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^238) := by
  let P := tagged 0 x j
  have e := Force.addContext Γ P
  have s₀ := combinedSize (Rest.small.trans (by decide))
  have out := taggedOutput (x:=x) (B.map e) (fixed.map e)
    (extra P live) s₀ (extra P valid) (extra P ni) (extra P m) (extra P sum)
    (get List.mem_cons_self)
  exact pad (out.inlineProof (tagZero zero pr)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNeg
section


/-! # Adding one negation to the actual answer table of its child -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open private signBit explode from Hub.CodeSiteNumericEmptyBase
open private negBody from Hub.CodeSitePositiveProofTail
open private Line.rename_and Line.rename_ex from Hub.ClassCost

private theorem negBits (A : Base Γ) (G : Ground Γ U) (v : Bool)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0) :
    Pf Γ (law (.eq o i) ((HF.Formula.eq c i).imp .bot)) 140000 := by
  let P := HF.Formula.eq o i
  let R := (HF.Formula.eq c i).imp .bot
  have out := signBit A G v bit one
  have src := signBit A G (!v) child one
  cases v with
  | true =>
    have l : Fits Γ (P.imp R) 130002 := (done (extra P (show Pf Γ R 130000 from src))).imp
    have r : Fits Γ (R.imp P) 130002 := (done (extra R (show Pf Γ P 130000 from out))).imp
    exact pad (l.and r (of_decide_eq_true rfl)) (by decide)
  | false =>
    have n : Pf Γ (P.imp .bot) 130000 := out
    have m : Pf Γ (.eq c i) 130000 := src
    have f := ap (extra P n) (get (d:=0) List.mem_cons_self)
    have g := ap (get (p:=R) (d:=0) List.mem_cons_self) (extra R m)
    have l : Fits Γ (P.imp R) 130013 := (explode (P:=R) f).imp
    have r : Fits Γ (R.imp P) 130013 := (explode (P:=P) g).imp
    exact pad (l.and r (of_decide_eq_true rfl)) (by decide)

private theorem negOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t 4) 0)
    (pr : Pf Γ (pairF t x a) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0)
    (fw : Pf Γ (finite W) 24) (ok : Pf Γ (accepts (combined Rest.rest) W) 24)
    (row : Pf Γ (entryF 1 W x y c) 36) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (140036+2^237) := by
  let ρ : Fin 7 → Fin n := Fin.cases i (Fin.cases o (Fin.cases y
    (Fin.cases a (three x t W))))
  have input : Policy.Input .neg Γ ρ := by
    change Policy.assumptions Γ ρ 3 negBody
    simp only [negBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨one,tag,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.neg.result) 140036 := by
    have h := negBits book.basis book.ground v one bit child
    change Pf Γ (rename ρ (negResult 6 4 2 1 0)) 140036
    rw [show rename ρ (negResult 6 4 2 1 0) = negResult W x y o i from by
      rw [negResult,Line.rename_ex,Line.rename_and,entryMap];rfl]
    have sm := entrySize (k:=1) (by decide) W.succ x.succ y.succ 0
    unfold negResult
    refine Fits.some (d:=140024) c ?_ (by
      rw [depth_ex,depth_and]
      have l : depth (law (.eq o.succ i.succ) ((HF.Formula.eq 0 i.succ).imp .bot)) ≤ 30 :=
        of_decide_eq_true rfl
      omega)
    rw [Line.rename_and,entryMap]
    exact (done row).and (done h)
  exact input.hit book reg.union add (W:=W) rfl na.arithmetic ny.arithmetic no.arithmetic fw ok out

theorem negHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t 4) 0)
    (pr : Pf Γ (pairF t x a) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 1 x y c) d) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (d+2^237+141000) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  let j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (d+(140037+2^237)+200) := by
    refine withHit (d:=140037+2^237) (by decide : 1 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have u := Force.comp j e
    have val := negOnTable (book.map u) reg add v (Row.MP.Tag.mapLit u tag)
      (Row.MP.Tag.mapPair u pr) (carry u na) (carry u ny) (carry u no)
      (Row.MP.Tag.mapLit u one) (Row.MP.Tag.mapLit u bit) (Row.MP.Tag.mapLit u child)
      fw ok row
    have n := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at n
    rw [rename,canHitMap] at n
    exact ap n val
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNeg

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegation
section





/-! # Signed answers for negation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open private Row.Rejection.Probe.Calc.literalChoice
  from Hub.CodeRowLogicSpecialKind

theorem bySign (go : ∀ (v : Bool) {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
    Pf Δ (Row.Propositional.signed v (sat U D b σ)) 0 →
    Pf Δ (numeralF o (truthTag v)) 0 →
    Pf Δ (CanHit (combined Rest.rest) 1 a y o) d) :
    Pf Γ (signed (combined Rest.rest) U D a b σ y o) (d+28) := by
  have step (v : Bool) : Fits Γ
      ((Row.Propositional.signed v (sat U D b σ)).imp
        ((numeralF o (truthTag v)).imp (CanHit (combined Rest.rest) 1 a y o))) (d+4) := by
    apply Fits.imp
    apply Fits.imp
    apply done
    exact go v (Force.comp (Force.addContext Γ _) (Force.addContext _ _))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((step true).and (step false)
    ((signedSize (Prefix.sizeGood.trans (by decide)) ..).trans (by decide))) (by omega)

open private renameId from Hub.CodeSetBlock

private theorem negAnswered (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (tag : Pf Γ (numeralF t 4) 0) (pr : Pf Γ (pairF t x a) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (neg : Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234))
    (yes : Pf Γ (signed (combined Rest.rest) U D x p σ y i) 8200)
    (deny : Pf Γ (signed (combined Rest.rest) U D x p σ y z) 8200) :
    Pf Γ (signed (combined Rest.rest) U D a b σ y o) (2^235+2^237+141028) := by
  refine bySign (d:=2^235+2^237+141000) ?_
  intro v Δ e sign bit
  have w : ∀ t ∈ Γ, t ∈ Δ := by
    intro t h
    have q := e t h
    rw [renameId] at q
    exact q
  have n := neg.weaken w
  cases v with
  | true =>
    have hit := signedChild true n (deny.weaken w) (zero.weaken w) sign
    exact negHit (book.map e) reg add true (tag.weaken w) (pr.weaken w)
      (na.weaken w) (ny.weaken w) (no.weaken w) (one.weaken w) bit (zero.weaken w) hit
  | false =>
    have hit := signedChild false n (yes.weaken w) (one.weaken w) sign
    exact negHit (book.map e) reg add false (tag.weaken w) (pr.weaken w)
      (na.weaken w) (ny.weaken w) (no.weaken w) (one.weaken w) bit (one.weaken w) hit

theorem negation (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
      A S (four H (s 2) (s 4) (s 3))) 0)
    (tag : Pf Γ (numeralF t 4) 0) (pr : Pf Γ (pairF t x a) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (grammar : Pf Γ (entryF 1 S N z x) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238) := by
  let R := (signed (combined Rest.rest) (s 2) (s 3) a b σ y o).imp .bot
  let e := Force.addContext Γ R
  have fail : Pf (R::Γ) .bot (2^235+2^237+230000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=2^235+2^237+212000)
      (j:=1) (book.basis.map e) (by decide) ?_) (by decide)
    intro m Δ f j I nI one
    have p := Force.comp e j
    have h := carry p row
    rw [entryMap] at h
    refine pad (Index.Emit.neg (d:=2^235+2^237+141029) (book.basis.map p)
      (fixed.map p) (Row.MP.Tag.mapLit p tag) (Row.MP.Tag.mapPair p pr)
      (Row.MP.Tag.mapLit p zero) h ?_) (by decide)
    intro l Θ g v _ _ P _ _ _ tag7 outer inner lit r low nP emit
    have u := Force.comp p v
    have B := book.map u
    have branch := negStatus (D:=(g ∘ f) (s 3)) B.basis B.ground (carry u live)
      (carry u nb) nP tag7 outer inner lit r low
    have hyp := carry u law
    have row' := carry u grammar
    have asn := carry u assigned
    rw [Strong.renameLaw,four_map] at hyp
    rw [entryMap] at row'
    rw [assignedMap] at asn
    have sr := termSize (Prefix.sizeGood.trans (by decide))
    have zero' := Row.MP.Tag.mapLit u zero
    have ans (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN) (carry u nz)
      zero' (carry u nx) nP (carry u ny) nc row' emit (carry u live) asn
    have ni : Pf Θ (number (g I)) 0 :=
      (DecoderArithmetic.Values.num v nI).enlarge (by decide) le_rfl
    have one' := Row.MP.Tag.mapLit v (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have a := negAnswered B reg add (Row.MP.Tag.mapLit u tag) (Row.MP.Tag.mapPair u pr)
      (carry u na) (carry u ny) (carry u no) zero' one' branch
      (ans _ ni)
      (ans _ (carry u nz))
    have deny := carry (Force.comp j v) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    unfold R at deny
    rw [rename,signedMap] at deny
    exact ap deny a
  have sm := signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ y o
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [price,K,R,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroEmpty
section





/-! # In a transitive region, a live value with no internal members is zero. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}

private def noneIn (U y : Fin n) :=
  HF.Formula.all (.imp (.mem 0 U.succ) (.imp (.mem 0 y.succ) .bot))

private theorem noMember (B : Tag.Supplied Γ G s Λ)
    (ly : Pf Γ (.mem y (s 2)) 0) (h : Pf Γ (noneIn (s 2) y) 0) : Pf Γ (empty y) 200 := by
  let M := HF.Formula.mem 0 y.succ
  let e := Strong.bind Γ M
  have r : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 (s 2).succ) (.imp M .bot)) 2 :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pf (M :: Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have q := Row.Unary.Lookup.lower (B.map e).ground (pad (carry e ly) (by decide)) a
  exact (ap (ap (extra M r) q) a).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem noMemberIn (B : Tag.Supplied Γ G s Λ)
    (eq : Pf Γ (.eq y u) (2^231+530000))
    (zero : Pf Γ (numeralF u 0) 0) : Pf Γ (noneIn (s 2) y) (2^232-24) := by
  rw [numeralF] at zero
  let H := HF.Formula.mem 0 (s 2).succ
  let M := HF.Formula.mem 0 y.succ
  let e := Force.comp (Strong.bind Γ H) (Force.addContext _ M)
  have a : Pf (M :: H :: Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have r : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 u.succ) .bot) 2 :=
    zero.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have l := Order.AtRank.refl (k:=K) (by decide) (B.map e).basis.eq 0
  have z := ap (Order.AtRank.mem (by decide) (B.map e).basis.eq l (carry e eq)) a
  exact (ap (extra M (extra H r)) z).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem emptyValue (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (zero : Pf Γ (numeralF u 0) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Bi Γ (.all (.imp (.mem 0 (s 2).succ) (.imp (.mem 0 y.succ) .bot)))
      (variableValue (s 2) (s 4) τ z u) K (2^232) := by
  let N := noneIn (s 2) y
  let V := variableValue (s 2) (s 4) τ z u
  have nv : depth N = 3 := rfl
  have vv : depth V = 158 := valueSize ..
  refine .ofProofs ?_ ?_
  · let C := B.map (Force.addContext Γ N)
    have n : Pf (N::Γ) N 0 := get List.mem_cons_self
    have d := noMember C (extra N ly) n
    let Z := numeralF y 0
    have eq := Policy.sameLit (a:=y) (C.basis.map (Force.addContext _ Z)) (by decide)
      (get List.mem_cons_self) (extra Z (extra N zero))
    have h : Pf (N::Γ) Z 200 := by unfold Z;rw [numeralF];exact d
    have r := Order.AtRank.refl (k:=K) (by decide) C.basis.eq z
    have m := valueCongr C.basis (pad r (by decide))
      (pad (eq.inlineProof h) (by decide)) (pad (extra N v) (by decide))
    exact m.impI.enlarge (max_le le_rfl (fit (by change depth (N.imp V) ≤ _;rw [depth,nv,vv];decide))) (by decide)
  · let e := Force.addContext Γ V
    let C := B.map e
    have l : Pf (V::Γ) V 0 := get List.mem_cons_self
    have F : Env (V::Γ) (s 2) (s 4) τ :=
      ⟨C.basis,C.ground,pad C.terms (by decide),pad (extra V live) (by decide)⟩
    have m := uniqueValue F (pad (extra V v) (by decide)) (pad l (by decide))
    have t := noMemberIn C m (extra V zero)
    exact t.impI.enlarge (max_le le_rfl (fit (by change depth (V.imp N) ≤ _;rw [depth,vv,nv];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroFields
section




/-! # A decoded zero formula asserts that the target variable is empty -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

theorem zeroFields (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (zero : Pf Γ (numeralF u 0) 0)
    (fields : Index.Emit.ZeroFields Γ z p ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^236+2^232) := by
  have sm : depth (agreement (s 2) (s 4) (s 3) p τ z u) ≤ 2000 := by
    simp only [agreement,depth_and,satDepth,valueSize,depth]
    decide
  refine pad (withVariable (d:=2^236+30) B paid live nz sm ?_) (by decide)
  intro m Δ f e y ly v
  have first := readZero (B.map e) add (carry e live) (Row.MP.numMap e nz)
    (Row.MP.numMap e np) (fields.map e) v
  have second := emptyValue (B.map e) (carry e live) ly (mapLit e zero) v
  have r := Tag.bridge first second (by rw [satDepth]; decide) (of_decide_eq_true rfl)
    (by rw [valueSize]; decide)
  rw [agreementMap]
  exact Tag.fromBi r (by rw [satDepth]; decide) (by rw [valueSize]; decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroFields

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroTotal
section



/-! # The zero compiler can answer on every numerical stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}

open private zeroBody from Hub.CodeSiteTagSchemeRules

theorem zeroHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (two : Pf Γ (numeralF t 2) 0)
    (zero : Pf Γ (numeralF u 0) 0) (pr : Pf Γ (pairF t u x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (CanHit (combined Rest.rest) 0 x y u) (40024+2^237) := by
  let ρ : Fin 6 → Fin n := Fin.cases u (Fin.cases y (Fin.cases x (three t u u)))
  have input : Policy.Input .zero Γ ρ := by
    change Policy.assumptions Γ ρ 3 zeroBody
    simp only [zeroBody, Policy.assumptions, Line.rename_num, Line.rename_pair]
    exact ⟨zero,two,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.zero.result) 2 :=
    Order.AtRank.refl (by decide) book.basis.eq u
  have ew : Pf Γ (empty u) 0 := by rw [numeralF] at zero;exact zero
  have fw := pad (finiteEmpty (pad nu (by decide))) (show 600 ≤ 40024 by decide)
  exact input.hit book reg.union add (W:=u) rfl nx.arithmetic ny.arithmetic nu.arithmetic
    fw (acceptEmpty (pad ew (by decide))) out

theorem zeroTotal (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (two : Pf Γ (numeralF t 2) 0)
    (zero : Pf Γ (numeralF u 0) 0) (pr : Pf Γ (pairF t u x) 0)
    (nx : Pf Γ (number x) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) (2^237+41000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have h := zeroHit (y:=0) (book.map e) reg add (mapLit e two) (mapLit e zero)
    (mapPair e pr) (Row.MP.numMap e nx) (get (.tail _ List.mem_cons_self)) (Row.MP.numMap e nu)
  exact pad ((done h).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N w x u).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroData
section




/-! # Normalising the two zero literals in a grammar constructor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)

variable {τ T h c l r R Y Z E : Fin n}

variable {η : Nat → Fin n}

theorem zeroData (A : Base Γ) (v : Index.Eval Γ η (MatrixEval.zero MatrixEval.E) x) :
    ∃ t u, Pf Γ (numeralF t 2) 0 ∧ Pf Γ (pairF t u x) 0 ∧ Pf Γ (number u) 0 ∧
      Pf Γ (numeralF u 0) (2^226) := by
  change Index.Eval Γ η (.bin .pair (.lit 2) (.bin .pair (.lit 0) (.lit 0))) x at v
  cases v with
  | @pair _ _ t u _ l r _ p =>
    cases l with
    | lit _ _ two =>
      refine ⟨t,u,two.enlarge (by decide) le_rfl,p.enlarge (by decide) le_rfl,
        r.numeric.enlarge (by decide) le_rfl,?_⟩
      cases r with
      | @pair _ _ a b _ s t _ q =>
        cases s with
        | lit _ _ e =>
          cases t with
          | lit _ _ f =>
            have ea : Pf Γ (numeralF a 0) 0 := e.enlarge (by decide) le_rfl
            have eb : Pf Γ (numeralF b 0) 0 := f.enlarge (by decide) le_rfl
            have out : Pf Γ (pairF a b u) 0 := q.enlarge (by decide) le_rfl
            let P := pairF a a a
            let C := A.map (Force.addContext Γ P)
            have r := Policy.sameLit A (by decide) ea eb
            have u := Policy.buildPair (x:=a) (y:=a) (c:=a) C
              (pad (Order.AtRank.refl (k:=K) (by decide) C.eq a) (by decide : 2 ≤ 70000))
              (extra P r) (get List.mem_cons_self) (extra P out)
            have eq := u.inlineProof (Policy.zeroNode A ea)
            exact Row.Rejection.Probe.Calc.moveNumeral A 0 (by decide)
              (pad ea (by decide)) (pad eq (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZero
section






/-! # Zero agrees with the emitted formula and works on every numerical stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}

open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open Index.Emit (operator)
variable {η : Nat → Fin n}

theorem zeroAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) (live : Pf Γ (.mem τ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h x p) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^237-512) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z u
  let P := L.imp .bot
  let J := pairF u u u
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) J)
  have bad : Pf (J::P::Γ) .bot (2^236+2^235) := by
    refine pad (Index.Emit.zero (d:=2^236+2^232+1) (B.basis.map e) (fixed.map e)
      (extra J (extra P two)) (extra J (extra P zero)) (extra J (extra P pr))
      (get List.mem_cons_self) (extra J (extra P rz)) (extra J (extra P row)) ?_) (by decide)
    intro o Θ g ext ta body ti j mem bot i k z0 z' j1 bt bv fields
    let f := Force.comp e ext
    have eq := zeroFields (B.map f) add paid (carry f live) (Row.MP.numMap f nz)
      (Row.MP.numMap f np) (mapLit f zero) fields
    have no := carry ext (get (Γ:=J::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self))
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no eq
  have k := bad.inlineProof (extra P (Policy.zeroNode B.basis zero))
  exact k.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem zeroEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^237-512+256) := by
  apply makeEmission
  intro o Θ g e τ r z p h lt _ nz np _ rz row _
  exact zeroAgreement (B.map e) add paid (fixed.map e)
    (mapLit e two) (mapLit e zero) (mapPair e pr) lt nz np rz row

theorem zeroOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) (nx : Pf Γ (number x) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^237+42000) := by
  exact pad (makeOutput (Prefix.sizeGood.trans (by decide)) (Least.liveNum B.ground nu) nu
    (zeroTotal B reg add two zero pr nx nu)
    (zeroEmission B add paid fixed two zero pr)) (by decide)

theorem zeroEval (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (v : Index.Eval Γ η (MatrixEval.zero MatrixEval.E) x) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^238) := by
  obtain ⟨t,u,two,pr,nu,zero⟩ := zeroData B.basis v
  let P := numeralF u 0
  let e := Force.addContext Γ P
  have nx : Pf Γ (number x) 0 := v.numeric.enlarge (by decide) le_rfl
  have out := zeroOutput (σ:=σ) (N:=N) (w:=w) (B.map e) reg add paid (fixed.map e)
    (extra P two) (get List.mem_cons_self) (extra P pr) (extra P nx) (extra P nu)
  exact pad (out.inlineProof zero) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
section







/-! # Constructor proofs for the numerical comparison set

Each case receives concrete arithmetic evaluations of the constructor
and the entries of its children. The sets H and S stay fixed as the
context grows inside the row writers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E bvar)
open MatrixEval.Coding (pair)
open Index.Grammar (TreeRule)
open Strong (K)

structure GrammarSite (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (Λ : List (HF.Formula 0)) (A H S : Fin n) : Prop where
  book : Tag.Supplied Γ G s Λ
  reg : Registered Λ
  add : adjoinF ∈ Λ
  paid : Row.Rejection.Term.law ∈ Λ
  dom : Least.Domain Γ (s 2) A
  fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H
  law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
    A S (four H (s 2) (s 4) (s 3))) 0

variable (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n)
include site

theorem GrammarSite.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) : GrammarSite Δ G (f ∘ s) Λ (f A) (f H) (f S) := by
  have law := carry e site.law
  rw [Strong.renameLaw, Source.Forcing.Decoder.four_map] at law
  exact ⟨site.book.map e,site.reg,site.add,site.paid,site.dom.map e,site.fixed.map e,law⟩

omit site in
theorem raise0 {p : HF.Formula n} (a : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  a.enlarge (by decide) le_rfl

theorem GrammarSite.constantCase (v : Bool) :
    (TreeRule.hit 1 (.var 15) (.lit 0) (pair (.lit (truthTag v)) (.lit 0))).Valid Γ S η := by
  intro N z x eN ez ex
  refine pad (writeFormula (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law eN.numeric ez.numeric ex.numeric ?_) (by decide)
  intro m Δ f j b σ y o live row _ _ _ nx nb ny no _
  cases ex.map j with
  | pair tag zero _ pr =>
    cases tag with
    | lit _ _ ht =>
      cases zero with
      | lit _ _ hw =>
        exact pad (constant (site.book.map j) site.reg site.add (site.fixed.map j) v (raise0 ht)
          (raise0 hw) (raise0 pr) row live nx nb ny no) (by decide)

theorem GrammarSite.variableCase :
    (TreeRule.lt (.var 17) (.var 15) (.hit 0 (.var 15) (.var 16)
      (bvar (MatrixEval.Table.plus (.var 17) (.var 16))))).Valid Γ S η := by
  intro i N ei eN lt u w x eu ew ex
  cases ei with | var _ ni =>
  cases eN; cases eu; cases ew
  refine pad (writeTerm (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law (by assumption) (by assumption) ex.numeric ?_) (by decide)
  intro m Δ f j σ a live _ _ _ _ valid
  cases ex.map j with
  | pair zero add _ pr =>
    cases zero with
    | lit _ _ hz =>
      cases add with
      | add i w _ sum =>
        cases i; cases w
        exact variableOutput (site.book.map j) (site.fixed.map j) live valid
          (raise0 (DecoderArithmetic.Values.num j ni)) (carry j lt)
          (raise0 sum) (raise0 hz) (raise0 pr)

theorem GrammarSite.zeroCase :
    (TreeRule.hit 0 (.var 15) (.var 16) (MatrixEval.zero E)).Valid Γ S η := by
  intro N w x eN ew ex
  refine pad (writeTerm (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law eN.numeric ew.numeric ex.numeric ?_) (by decide)
  intro m Δ f j σ a _ _ _ _ _ _
  exact zeroEval (σ:=σ) (N:=f N) (w:=f w) (site.book.map j) site.reg site.add
    site.paid (site.fixed.map j) (ex.map j)

open private Index.Emit.shiftEntry from Hub.CodeSiteNumericProject

/-- A child and its parent can use distinct names for the same zero. -/
theorem GrammarSite.rezero (u : Index.Eval Γ η (.lit 0) w)
    (v : Index.Eval Γ η (.lit 0) z) (child : Pf Γ (entryF 1 S N w x) 0) :
    Pf Γ (entryF 1 S N z x) (2^230) := by
  cases u with | lit _ _ hu =>
  cases v with | lit _ _ hv =>
  have B := site.book.basis
  have h := Row.MP.Witness.Reach.Pure.zeroUnique (x:=w) (y:=z) B hu.arithmetic hv.arithmetic
  exact Index.Emit.shiftEntry B child
    (pad (Order.AtRank.refl (k:=K) (by decide) B.eq N) (by decide))
    (h.enlarge (by decide) (by decide))
    (pad (Order.AtRank.refl (k:=K) (by decide) B.eq x) (by decide))

theorem GrammarSite.negationCase :
    (TreeRule.seen 1 (.var 15) (.lit 0) (.var 17)
      (.hit 1 (.var 15) (.lit 0) (pair (.lit 4) (.var 17)))).Valid Γ S η := by
  intro N u x eN eu ex child N' z a eN' ez ea
  cases ex with | var _ xn =>
  cases eN; cases eN' with | var _ nn =>
  have h := site.rezero η eu ez child
  let P := entryF 1 S (η 15) z (η 17)
  let e := Force.addContext Γ P
  have t := site.map e
  suffices q : Pf (P::Γ) (entryF 1 S (η 15) z a) (Work+30000) from
    pad (q.inlineProof h) (by decide)
  refine writeFormula (combinedSize (Rest.small.trans (by decide))) t.book.basis
    t.dom t.law (DecoderArithmetic.Values.num e nn) (ez.map e).numeric (ea.map e).numeric ?_
  intro m Δ f j b σ y o live row nN nz zero na nb ny no assigned
  have r := t.map j
  have g := carry j (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
  unfold P at g
  rw [entryMap] at g
  have l := Force.comp e j
  cases ea.map l with
  | pair tag v _ pr =>
    cases tag with | lit _ _ ht =>
    cases v
    exact pad (negation r.book r.reg r.add r.fixed r.law (raise0 ht) (raise0 pr) row live nN nz
      zero (raise0 (DecoderArithmetic.Values.num l xn)) na nb ny no g assigned) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryTable
section


/-! # Both child entries justify a binary answer on the same table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open private GateKind.rowBody from Hub.CodeSitePositiveProofTail
open private Scan.resultMap from Hub.CodeSiteMeasureFiber

theorem bitMap (gate : GateKind) (g : Fin n → Fin m) :
    rename g (gate.bit o u v i) = gate.bit (g o) (g u) (g v) (g i) := by
  simp only [GateKind.bit,Row.Propositional.law,Line.rename_and,GateKind.relMap,rename]

private theorem secondMap (gate : GateKind) (g : Fin n → Fin m) :
    rename g (gate.second W y w o u i) = gate.second (g W) (g y) (g w) (g o) (g u) (g i) := by
  simp only [GateKind.second,Line.rename_ex,Line.rename_and,entryMap,bitMap]
  rfl

theorem binaryResult (gate : GateKind) (bit : Pf Γ (gate.bit o u v i) d)
    (left : Pf Γ (entryF 1 W x w u) 3436) (right : Pf Γ (entryF 1 W y w v) 3436) :
    Pf Γ (gate.result W x y w o i) (d+3600) := by
  have h : Fits Γ (gate.second W y w o u i) (d+3500) := by
    unfold GateKind.second
    refine Fits.pad (Fits.some (d:=max 3436 d+24) v ?_) (by omega)
    rw [Line.rename_and,entryMap,bitMap]
    exact (done right).and (done bit)
  apply Fits.pad (d:=max 3436 (d+3500)+24+12) _ (by omega)
    ((gate.resultSize ..).trans (by decide))
  unfold GateKind.result
  apply Fits.some u
  rw [Line.rename_and,entryMap,secondMap]
  exact (done left).and h

theorem binaryOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind) (tag : Pf Γ (numeralF t gate.tag) 0)
    (link : Pf Γ (pairF x y r) 0) (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (gate.bit o u v i) d)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 1 W x w u) 3436) (right : Pf Γ (entryF 1 W y w v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a w o) (d+3600+2^237) := by
  let ρ : Fin 9 → Fin n := Fin.cases i (Fin.cases o (Fin.cases w (Fin.cases a
    (Fin.cases r (Fin.cases y (three x t W))))))
  have input : Policy.Input (.gate gate) Γ ρ := by
    change Policy.assumptions Γ ρ 4 (GateKind.rowBody gate)
    simp only [GateKind.rowBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨one,tag,link,pr,trivial⟩
  have out : Pf Γ (rename ρ (Policy.gate gate).result) (d+3600) := by
    change Pf Γ (rename ρ (gate.result 8 6 5 2 1 0)) _
    rw [Scan.resultMap]
    exact binaryResult gate bit left right
  exact pad (input.hit book reg.union add (W:=W) rfl na.arithmetic nw.arithmetic no.arithmetic
    fw ok out) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryBit
section


/-! # Signed child readings determine the bit law of the parent

Each signed reading relates the semantic formula to equality of its
recorded bit with one. Congruence for the four connectives suffices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satDepth)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open GraphKit (depth_and)
open private signBit explode from Hub.CodeSiteNumericEmptyBase
variable {U D p q σ : Fin n} {P Q : HF.Formula n}
local notation "sg" => Row.Propositional.signed

private theorem agreeSigned (v : Bool) (sp : depth P ≤ 500) (sq : depth Q ≤ 500)
    (h : Pf Γ (sg v P) d) (t : Pf Γ (sg v Q) e) :
    Bi Γ P Q K (max d e + 20) := by
  apply Bi.ofProofs
  · have s : depth (P.imp Q) ≤ 2^245 := by rw [depth]; omega
    cases v with
    | true => exact pad ((done (extra P (show Pf Γ Q e from t))).imp s) (by omega)
    | false =>
      have bad := ap (extra P (show Pf Γ (P.imp .bot) d from h))
        (get (p:=P) (d:=0) List.mem_cons_self)
      exact pad ((explode (P:=Q) bad).imp s) (by omega)
  · have s : depth (Q.imp P) ≤ 2^245 := by rw [depth]; omega
    cases v with
    | true => exact pad ((done (extra Q (show Pf Γ P d from h))).imp s) (by omega)
    | false =>
      have bad := ap (extra Q (show Pf Γ (Q.imp .bot) e from t))
        (get (p:=Q) (d:=0) List.mem_cons_self)
      exact pad ((explode (P:=P) bad).imp s) (by omega)

private theorem relAgree (gate : GateKind) (l : Bi Γ P (.eq u i) K 130020)
    (r : Bi Γ Q (.eq w i) K 130020) :
    Bi Γ (gate.rel P Q) (gate.rel (.eq u i) (.eq w i)) K 130050 := by
  cases gate with
  | both => exact (l.and r).pad (by decide)
  | either => exact (l.or r).pad (by decide)
  | arrow => exact (l.imp r).pad (by decide)
  | iff => exact (l.iff r).pad (by decide)

theorem binaryBit (A : Base Γ) (G : Ground Γ U) (gate : GateKind) (v a b : Bool)
    (gateS : Pf Γ (sg v (gate.rel (sat U D p σ) (sat U D q σ))) d)
    (l : Pf Γ (sg a (sat U D p σ)) 0) (r : Pf Γ (sg b (sat U D q σ)) 0)
    (one : Pf Γ (numeralF i 1) 0) (y : Pf Γ (numeralF o (truthTag v)) 0)
    (ly : Pf Γ (numeralF u (truthTag a)) 0) (ry : Pf Γ (numeralF w (truthTag b)) 0) :
    Pf Γ (gate.bit o u w i) (d+2^235) := by
  have l' := agreeSigned a (Q:=.eq u i) (by rw [satDepth];decide) (of_decide_eq_true rfl)
    l (signBit A G a ly one)
  have r' := agreeSigned b (Q:=.eq w i) (by rw [satDepth];decide) (of_decide_eq_true rfl)
    r (signBit A G b ry one)
  have e := relAgree gate l' r'
  let X := gate.rel (sat U D p σ) (sat U D q σ)
  let Y := gate.rel (HF.Formula.eq u i) (.eq w i)
  have sx : depth X ≤ 500 := by
    cases gate with
    | either =>
      change depth (((sat U D p σ).imp .bot).imp (sat U D q σ)) ≤ 500
      rw [depth,depth,satDepth,satDepth,depth]; decide
    | _ => simp only [X, GateKind.rel, Row.Propositional.law, depth_and, depth, satDepth]; decide
  have sy : depth Y ≤ 500 := by cases gate <;> exact of_decide_eq_true rfl
  have e' : Bi Γ (sg v X) (sg v Y) K 130056 := by
    cases v
    · exact e.not
    · exact e.pad (by decide)
  have z := e'.use gateS (Strong.fit (by
    cases v <;> simp only [Row.Propositional.signed,Bool.false_eq_true,↓reduceIte,depth] <;> omega))
  have h := agreeSigned v (P:=.eq o i) (of_decide_eq_true rfl) sy (signBit A G v y one) z
  have x : Pf Γ ((HF.Formula.eq o i).imp Y) (d+200000) :=
    h.forward.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; omega))) (by omega)
  have y' : Pf Γ (Y.imp (.eq o i)) (d+200000) :=
    h.backward.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; omega))) (by omega)
  exact pad ((done x).and (done y') ((gate.bitSmall ..).trans (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryBit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHit
section



/-! # Equality answers from two term rows on the same numerical stack

The supplied sign determines the comparison bit in either direction.
Merge the two finite tables before adjoining the equality address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
open private signBit from Hub.CodeSiteNumericEmptyBase

variable {n : Nat} {Γ : List (HF.Formula n)} {a u w t i x x' y z o r l W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem comparisonBit (book : Tag.Supplied Γ G s Λ) (v : Bool) {P : HF.Formula n}
    (sm : depth P ≤ 500) (one : Pf Γ (numeralF i 1) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (holds : Pf Γ (Row.Propositional.signed v P) 0) :
    Pf Γ (Row.Propositional.law (.eq o i) P) 130044 := by
  have rel := agreeSigned v (P:=.eq o i) (of_decide_eq_true rfl) sm
    (signBit book.basis book.ground v bit one) holds
  exact Tag.fromBi rel (of_decide_eq_true rfl) (sm.trans (by decide))

private theorem eqOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0)
    (rel : Pf Γ (Rest.Kind.eq.relation o u w i) 130044)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x y u) 3436) (right : Pf Γ (entryF 0 W x' y w) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (133644+2^237) := by
  let ρ : Fin 11 → Fin n := Fin.cases a (Fin.cases r (Fin.cases l (Fin.cases t
    (Fin.cases i (Fin.cases z (Fin.cases o (Fin.cases y (three x' x W))))))))
  have input : Policy.Input .eq Γ ρ := by
    change Policy.assumptions Γ ρ 6 Rest.eqBody
    simp only [Rest.eqBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨zero,one,tag,args,mid,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.eq.result) 133644 := by
    change Pf Γ (rename ρ (Rest.Kind.eq.two 10 9 8 7 6 4)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .eq rel left right
  exact input.hit book reg.union add (W:=W) rfl na.arithmetic ny.arithmetic no.arithmetic
    fw ok out

theorem eqHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (_nu : Pf Γ (number u) 0) (_nw : Pf Γ (number w) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (holds : Pf Γ (Row.Propositional.signed v (.eq u w)) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x y u) 0)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' y w) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have rel : Pf Γ (Rest.Kind.eq.relation o u w i) 130044 :=
    comparisonBit book v (P:=.eq u w) (of_decide_eq_true rfl) one bit holds
  have bad : Pf (L::Γ) .bot (2^237+140000) := by
    refine pad (withBothTerms (d:=133644+2^237+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by decide)
    intro m Δ f h W fw ok lt rt
    have e := Force.comp j h
    have rel' := carry e rel
    rw [relationMap] at rel'
    have out := eqOnTable (book.map e) reg add (mapLit e tag) (mapLit e zero)
      (mapPair e pr) (mapPair e mid) (mapPair e args)
      (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e one) rel' fw ok lt rt
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHit
