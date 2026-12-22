import Hub.CodeSiteMeasureFiber
import Hub.CodeSiteNumericProjectInput
import Hub.CodeSitePositiveNumeric
import Hub.CodeRowUnaryLookupBase
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericEmitPush
import Hub.CodeSitePositiveProofTail
import Hub.CodeRowDecoderWitness
import Hub.CodeSiteRankOmegaRules
import Hub.CodeSiteBuildRows
import Hub.CodeSiteNumericLeastBase
import Hub.CodeSiteNumericProject
import Hub.CodeRowLogicReflMatrix
import Hub.CodeSiteNumericPurePush
import Hub.CodeSiteNumericEmitRequests
import Hub.CodeSiteTagReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmptyBase
section


/-! # Empty tables satisfy guarded row laws

The parent entry in every scan row requires an address in the table.
An empty table therefore needs no choice of operands or children.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K get ap extra carry pad)
open Row.Rejection.Trail (Fits done)
open private Line.rename_and from Hub.ClassCost
variable {n k : Nat} {Γ : List (HF.Formula n)} {W p a b : Fin n} {P Q : HF.Formula n}

structure Blank (W : Fin n) (P : HF.Formula n) : Prop where
  run : ∀ {m} {Δ : List (HF.Formula m)} (f : Fin n → Fin m), Pf Δ (empty (f W)) 0 →
    Fits Δ (rename f P) (4000 + 32 * depth P)

theorem Blank.and (l : Blank W P) (r : Blank W Q) : Blank W (andF P Q) := by
  constructor
  intro m Δ f o
  rw [Line.rename_and,depth_and]
  exact ((l.run f o).and (r.run f o)).pad (by omega)

theorem Blank.imp (r : Blank W Q) : Blank W (.imp P Q) := by
  constructor
  intro m Δ f o
  rw [rename,depth]
  exact (r.run f (extra (rename f P) o)).imp.pad (by omega)

theorem Blank.all {R : HF.Formula (n+1)} (h : Blank W.succ R) : Blank W (.all R) := by
  constructor
  intro m Δ f o
  have lift : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  let g : Fin (n+1) → Fin (m+1) := Fin.cases (0 : Fin (m+1)) (Fin.succ ∘ f)
  rw [rename,depth]
  exact (h.run g (carry lift o)).all.pad (by omega)

theorem Blank.block {R : HF.Formula (n+k)} (h : Blank (shiftSlots n k W) R) :
    Blank W (universals n k R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Blank.all h)

theorem Blank.guards (gs : List (Rest.Guard n)) (r : Blank W Q) :
    Blank W (Rest.guard gs Q) := by
  induction gs with
  | nil => exact r
  | cons x xs ih => exact Blank.imp ih

theorem rejectEmpty (hk : k ≤ 1) (o : Pf Γ (empty W) 0)
    (e : Pf Γ (entryF k W p a b) 0) : Pf Γ .bot 3003 := by
  refine withEntry (d:=3) hk e (of_decide_eq_true rfl) ?_
  intro m Δ f h i _ _ _ _ hi _
  have z : Pf Δ (empty (f W)) 0 := carry h o
  have no : Pf Δ ((HF.Formula.mem i (f W)).imp .bot) 2 :=
    (z.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap no hi

theorem Blank.row (k : Nat) (hk : k ≤ 1) (W p a b : Fin n) (Q : HF.Formula n) :
    Blank W ((entryF k W p a b).imp Q) := by
  constructor
  intro m Δ f z
  rw [rename,entryMap]
  refine Fits.pad (Fits.imp (d:=3900) ?_) (by omega)
  intro sz
  let E := entryF k (f W) (f p) (f a) (f b)
  have bad := rejectEmpty hk (extra E z)
    (show Pf (E :: Δ) E 0 from get List.mem_cons_self)
  apply (extra ((rename f Q).imp .bot) bad).impI.classical.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

theorem Blank.truth : Blank W (.imp .bot .bot) := by
  constructor
  intro m Δ f _
  have q : Pf (HF.Formula.bot :: Δ) .bot 0 := get List.mem_cons_self
  exact (done q).imp.pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmptyBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmpty
section


/-! # The empty table meets all seventeen numerical tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K get ap extra carry pad)
open Row.Rejection.Trail (Fits done)
variable {n : Nat} {Γ : List (HF.Formula n)} {W : Fin n}

namespace Blank

private theorem head : Blank 0 headLaw := by
  refine block (k:=6) ?_
  exact imp (imp (imp (row 0 (by decide) _ _ _ _ _)))

private theorem zero : Blank 0 zeroLaw := by
  refine block (k:=5) ?_
  exact imp (imp (imp (row 0 (by decide) _ _ _ _ _)))

private theorem constant (v : Bool) : Blank 0 (constLaw v) := by
  refine block (k:=6) ?_
  exact imp (imp (imp (imp (row 1 (by decide) _ _ _ _ _))))

private theorem tail : Blank 0 tailLaw := by
  refine block (k:=10) ?_
  exact imp (imp (imp (imp (imp (imp (row 0 (by decide) _ _ _ _ _))))))

private theorem next : Blank 0 nextLaw := by
  refine block (k:=9) ?_
  exact imp (imp (imp (imp (imp (imp (row 0 (by decide) _ _ _ _ _))))))

private theorem neg : Blank 0 negLaw := by
  refine block (k:=6) ?_
  exact imp (imp (imp (row 1 (by decide) _ _ _ _ _)))

private theorem gate (v : GateKind) : Blank 0 v.rowLaw := by
  refine block (k:=8) ?_
  exact imp (imp (imp (imp (row 1 (by decide) _ _ _ _ _))))

private theorem add : Blank 0 Rest.addLaw := by
  refine block (k:=10) ?_
  unfold Rest.addBody
  refine guards _ ?_
  exact row 0 (by decide) _ _ _ _ _

private theorem mul : Blank 0 Rest.mulLaw := by
  refine block (k:=11) ?_
  unfold Rest.mulBody
  refine guards _ ?_
  exact row 0 (by decide) _ _ _ _ _

private theorem eq : Blank 0 Rest.eqLaw := by
  refine block (k:=10) ?_
  unfold Rest.eqBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem lt : Blank 0 Rest.ltLaw := by
  refine block (k:=23) ?_
  unfold Rest.ltBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem some : Blank 0 Rest.someLaw := by
  refine block (k:=28) ?_
  unfold Rest.someBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem allRows : Blank 0 Rest.allLaw := by
  refine block (k:=29) ?_
  unfold Rest.allBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

theorem seventeen : Blank 0 (combined Rest.rest) := by
  have first : Blank 0 basic := (head.and zero).and ((constant true).and (constant false))
  have last : Blank 0 Rest.rest :=
    add.and (mul.and (eq.and (lt.and (some.and (allRows.and truth)))))
  exact first.and (tail.and (next.and (neg.and ((gate .both).and ((gate .either).and
    ((gate .arrow).and ((gate .iff).and last)))))))

end Blank

private theorem sizeOfLaws : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem acceptEmpty (e : Pf Γ (empty W) 24) :
    Pf Γ (accepts (combined Rest.rest) W) 40024 := by
  have z : Pf (empty W :: Γ) (empty W) 0 := get List.mem_cons_self
  have out := Blank.seventeen.run (fun _ => W) z
  exact (pad (out (by rw [depth_rename]; exact sizeOfLaws.trans (by decide)))
    (show _ ≤ 40000 by have := sizeOfLaws; omega)).inlineProof e

/-- Zero bounds every address in the zero table by the identity implication. -/
theorem finiteEmpty (nw : Pf Γ (number W) 512) : Pf Γ (finite W) 600 := by
  let Θ := number W :: Γ
  let H := HF.Formula.mem 0 W.succ
  have i : Pf (H :: number 0 :: Θ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have s : Pf Θ (contains W W) 8 := (done i).imp.imp.all (of_decide_eq_true rfl)
  have v := finiteIntro (AddSeed.get (Γ:=Θ) List.mem_cons_self) s
  exact pad (v.inlineProof nw) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartial
section



/-! # A single table for every member of an internal bound

Use inclusion in the final bound as the premise of the induction
predicate. At a successor this inclusion yields both the inclusion
for the predecessor and the right to request one further table. No
choice of witnesses for an externally indexed sequence is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open Source.Forcing.Decoder (four)
open private Strong.Cut Strong.Cut.mk Strong.Cut.finish from Hub.CodeJointLocalRow

attribute [local irreducible] combined Rest.rest

def below (i u : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (.mem 0 u.succ))

def test : HF.Formula 5 := (below 0 3).imp (packet true 1 2 0 4)

theorem testSize : depth test ≤ 354 := by
  have h := packetSize true (1 : Fin 5) 2 0 4
  rw [test,depth]
  have b : depth (below (0 : Fin 5) 3) = 2 := rfl
  omega

theorem testAt (σ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test test σ i = (below i (σ 2)).imp (packet true (σ 0) (σ 1) i (σ 3)) := by
  rw [Strong.test,test,rename,packetMap]
  rfl

/-- Each individual child can arrive with a different accepted table. -/
def Each (Γ : List (HF.Formula n)) (y a u b : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      Pf Δ (packet false (f y) (f a) i (f b)) d

theorem Each.map (h : Each Γ y a u b d) (e : Force.extend g Γ Δ) :
    Each Δ (g y) (g a) (g u) (g b) d := fun j => h (Force.comp e j)

private theorem base (ez : Pf Γ (empty i) 24) (ni : Pf Γ (number i) 512) (y a b : Fin n) :
    Pf Γ (packet true y a i b) 40100 := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem (0 : Fin (n+1)) i.succ
  let P := child i.succ y.succ a.succ 0 b.succ
  have no : Pf (Γ.map (rename Fin.succ)) (H.imp .bot) 26 :=
    ez.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (extra H (extra N no)) (get (d:=0) List.mem_cons_self)
  have t : Pf Γ (Rest.children true i y a i b) 100 := by
    apply (extra (P.imp .bot) bad).impI.classical.impI.impI.allI.enlarge _ (by decide)
    have sm : depth P ≤ 196 := childSize ..
    have nm : depth N = 19 := rfl
    simp only [K,price,depth,H]
    omega
  exact pad (pack (many:=true) (y:=y) (a:=a) (i:=i) (b:=b)
    (pad (finiteEmpty ni) (by decide)) (acceptEmpty ez) t) (by decide)

private theorem restrict (suc : AddSeed.Pf Γ (successor i j) 24) (h : Pf Γ (below j u) 0) :
    Pf Γ (below i u) 400 := by
  let H := HF.Formula.mem (0 : Fin (n+1)) i.succ
  have e := Strong.bind Γ H
  have sc := DecoderArithmetic.Values.succMap e suc
  have inc := (AddAdvance.successorTest (AddSeed.pad sc (by decide)) 0).2
  have z : Pf (H::Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have l : Pf (H::Γ.map (rename Fin.succ)) (orF H (.eq 0 i.succ)) 13 :=
    (Fits.left _ (done z)) (of_decide_eq_true rfl)
  have t : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 j.succ) (.mem 0 u.succ)) 2 :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have f := ap (extra H t) (ap (inc.enlarge (show AddSeed.K ≤ K by decide) le_rfl) l)
  exact f.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem step (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (childAt : Each Γ y a u b d) (suc : Pf Γ (successor i j) 24)
    (ni : Pf Γ (number i) 512)
    (prev : Pf Γ ((below i u).imp (packet true y a i b)) 51) :
    Pf Γ ((below j u).imp (packet true y a j b)) (max d (2^225)+10000) := by
  let H := below j u
  let S := successor i j
  let N := number i
  let M := HF.Formula.mem i u
  have ext := Force.comp (Force.addContext Γ H) (Force.addContext _ S)
  have old := h.map ext
  have low : Pf (S::H::Γ) H 0 := get (.tail _ List.mem_cons_self)
  have sc : AddSeed.Pf (S::H::Γ) S 24 := AddSeed.get List.mem_cons_self
  have seat := AddAdvance.selfMember old.basis.facts.data.basis.env (AddSeed.pad sc (by decide))
  have eq : Pf (S::H::Γ) ((HF.Formula.mem i j).imp M) 2 :=
    (low.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have lt := ap eq (seat.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have cover := Force.comp ext (Force.comp (Force.addContext _ N) (Force.addContext _ M))
  have add : Pf (M::N::S::H::Γ) (packet false y a i b) d :=
    childAt cover i (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have out := (add.inlineProof (extra N lt)).inlineProof (extra S (extra H ni))
  have init := ap (extra S (extra H prev)) (restrict sc low)
  have t := (append old paid sc init out).inlineProof (extra H suc)
  apply t.impI.enlarge _ (by omega)
  exact max_le le_rfl (fit (by
    have p := packetSize true y a j b
    have r : depth H = 2 := rfl
    rw [depth]
    omega))

theorem casesOfEach (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (childAt : Each Γ y a u b d) :
    Strong.Cases Γ test (four y a u b) (max d (2^225)+10000) := by
  refine ⟨testSize.trans (by decide),?_,?_⟩
  · intro m Δ f e i z ni
    rw [testAt]
    let H := below i (f u)
    have h := extra H (base z ni (f y) (f a) (f b))
    apply h.impI.enlarge _ (by omega)
    have t := packetSize true (f y) (f a) i (f b)
    have r : depth H = 2 := rfl
    exact max_le le_rfl (fit (by rw [depth]; omega))
  intro m Δ f e i j sc ni nj ih
  rw [testAt] at ih ⊢
  exact step (h.map e) paid (childAt.map e) sc ni ih

/-- The caller supplies the subset defined by `test` on the actual number domain. -/
theorem full (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (domain : Strong.Domain Γ A)
    (subset : Pf Γ (Strong.subset test A (four y a u b)) e)
    (nu : Pf Γ (number u) 512) (childAt : Each Γ y a u b d) :
    Pf Γ (packet true y a u b) (max e (max d (2^225))+11000) := by
  let σ := four y a u b
  let t := Strong.law test A.succ 0 (Fin.succ ∘ σ)
  let Θ := t :: Γ.map (rename Fin.succ)
  have c := casesOfEach h paid childAt
  have cut : Strong.Cut Θ test A.succ 0 (Fin.succ ∘ σ) (max d (2^225)+10000) :=
    Strong.Cut.mk (get List.mem_cons_self) (domain.next t) (c.map (Strong.bind Γ t))
  have atEnd : Pf Θ (rename Fin.succ (Strong.test test σ u)) (max d (2^225)+10000+600) := by
    rw [Strong.renameTest]
    exact Strong.Cut.finish cut (y:=u.succ) (Strong.raise t nu)
  have v := subset.exE (p:=t) (q:=Strong.test test σ u) atEnd
    (room ((Strong.subsetSize c.small A σ).trans (by decide)))
    (room (by rw [Strong.test,depth_rename];exact c.small.trans (by decide)))
  rw [testAt] at v
  have self : Pf Γ (below u u) 6 := by
    have r : Pf (.mem 0 u.succ::Γ.map (rename Fin.succ)) (.mem 0 u.succ) 0 :=
      get List.mem_cons_self
    exact r.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (ap v self) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialCan
section




/-! # From pointwise answers at the extended stacks to one common table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap)
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Decoder (four)
open private Line.rename_pair from Hub.ClassCost

attribute [local irreducible] combined Rest.rest

private theorem row (p : Pf Γ (pairF i a r) 0) (entry : Pf Γ (.mem u W) 0)
    (idx : Pf Γ (index 1 u y r b) 0) : Pf Γ (child W y a i b) 72 := by
  have sub : Fits Γ (entryF 1 W y r b) 36 := by
    unfold entryF
    apply Fits.some u
    rw [Line.rename_and,indexMap,rename]
    exact (done entry).and (done idx)
  have t : Fits Γ (child W y a i b) 72 := by
    unfold Rest.child
    apply Fits.some r
    rw [Line.rename_and,Line.rename_pair,entryMap]
    exact (done p).and sub
  exact t ((childSize ..).trans (by decide))

theorem canChild (p : Pf Γ (pairF i a r) 0)
    (src : Pf Γ (CanHit (combined Rest.rest) 1 y r b) d) :
    Pf Γ (packet false y a i b) (d+1000) := by
  refine pad (takeBoth (d:=800) src
    ((canHitSize (sizeGood.trans (by decide)) (by decide : 1 ≤ 1) ..).trans (by decide))
    ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro Δ g h addr
  rw [packetMap]
  refine pad (takeBoth (d:=500) h ((canSize (sizeGood.trans (by decide)) ..).trans (by decide))
    ((packetSize ..).trans (by decide)) ?_) (by decide)
  intro Θ f m out
  rw [packetMap]
  have q := carry (Force.comp g f) p
  have u := carry f addr
  rw [Line.rename_pair] at q
  rw [indexMap] at u
  have z := row q m u
  have room : price (andF (finite (0 : Fin (n+2))) (accepts (combined Rest.rest) 0)) ≤ K := by
    have sm : depth (finite (0 : Fin (n+2))) ≤ 100 := of_decide_eq_true rfl
    have gd := sizeGood
    apply fit
    rw [depth_and,accepts,depth_rename]
    omega
  exact pad (pack (many:=false) (i:=i.succ.succ) (a:=a.succ.succ) (y:=y.succ.succ)
    (b:=b.succ.succ) (out.left room) (out.right room) z) (by decide)

/-- Answers are requested only for real members of the bound. The input
stack code is the numerical pair of this member and the given stack. -/
theorem fromHits (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (domain : Strong.Domain Γ A)
    (subset : Pf Γ (Strong.subset test A (four y a u b)) e)
    (nu : Pf Γ (number u) 512) (na : AddSeed.Pf Γ (number a) 512)
    (point : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      AddSeed.Pf Δ (number r) 0 → AddSeed.Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (CanHit (combined Rest.rest) 1 (f y) r (f b)) d) :
    Pf Γ (packet true y a u b) (max e (max d (2^225))+16000) := by
  refine pad (full (d:=d+4500) h paid domain subset nu ?_) (by omega)
  intro m Δ f ext i ni lt
  have v := (h.basis.map ext).facts.data.pairAt (AddSeed.pad ni (by decide))
    (DecoderArithmetic.Values.num ext na)
  rw [DecoderArithmetic.Values.value,DecoderArithmetic.Values.asPair] at v
  have val := v.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  refine pad (takeBoth (Q:=packet false (f y) (f a) i (f b)) (d:=d+1000)
    val (by rw [depth_ex,depth_and,AddAdvance.numDepth,Row.MP.Tag.size]; decide)
    ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro Θ g nr pr
  rw [packetMap]
  have ans := point (Force.comp ext g) i.succ 0 (DecoderArithmetic.Values.num g ni)
    (DecoderArithmetic.Values.carry g lt) nr.arithmetic pr.arithmetic
  exact canChild pr ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialCan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCompactFull
section


/-! # Prefix induction for pointwise answers

Separate the indices that admit a single table for all earlier children.
The four slots hold the formula, stack, bound and truth value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry)
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
  {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {y a u b : Fin n}

attribute [local irreducible] combined Rest.rest

theorem withHits (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (prefixes : RawSeparate.sepF test ∈ Λ)
    (na : AddSeed.Pf Γ (number a) 512) (nu : Pf Γ (number u) 512)
    (point : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      AddSeed.Pf Δ (number r) 0 → AddSeed.Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (CanHit (combined Rest.rest) 1 (f y) r (f b)) d) :
    Pf Γ (packet true y a u b) (max d (2^235)+20000) := by
  refine pad (Strong.withDomain (d:=max d (2^235)+17000) h.ground.site.region
    (p:=packet true y a u b) ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro m Δ g ext A domain
  rw [packetMap]
  have na' := DecoderArithmetic.Values.num ext na
  have sub := Strong.separate ((h.map ext).laws _ prefixes) (testSize.trans (by decide))
    A (four (g y) (g a) (g u) (g b))
  exact pad (fromHits (d:=d) (h.map ext) paid domain sub (carry ext nu) na'
    (fun j => point (Force.comp ext j))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCompactFull

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProfile
section






/-! # The five Separation tests used in the comparison proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
variable {Λ : List (HF.Formula 0)}

attribute [local irreducible] combined Rest.rest

def profile : List (HF.Formula 5) :=
  [unionTest, Prefix.test, Least.family Index.Emit.operator, Index.Emit.operator,
    Truth.test (combined Rest.rest) (Truth.term (combined Rest.rest))]

theorem profileSize : ∀ p ∈ profile, depth p ≤ 9000 := by
  intro p hp
  simp only [profile,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact unionTestSize.trans (by decide)
  · exact Prefix.testSize.trans (by decide)
  · rw [Least.familyDepth]
    exact (Nat.add_le_add_right Index.Emit.operatorDepth _).trans (by decide)
  · exact Index.Emit.operatorDepth.trans (by decide)
  · have sg := combinedSize (Rest.small.trans (by decide))
    exact (Truth.size sg (Truth.termSize sg)).trans (by decide)

def Registered (Λ : List (HF.Formula 0)) :=
  ∀ p ∈ profile, RawSeparate.sepF p ∈ Λ

theorem Registered.union (b : Registered Λ) : RawSeparate.sepF unionTest ∈ Λ :=
  b _ List.mem_cons_self

theorem Registered.prefixes (b : Registered Λ) : RawSeparate.sepF Prefix.test ∈ Λ :=
  b _ (.tail _ List.mem_cons_self)

theorem Registered.filters (b : Registered Λ) :
    Filters Λ (combined Rest.rest) Index.Emit.operator (Truth.term (combined Rest.rest)) :=
  ⟨Index.Emit.operatorDepth, Truth.termSize (combinedSize (Rest.small.trans (by decide))),
    Index.Emit.operatorPositive, b _ (.tail _ (.tail _ List.mem_cons_self)),
    b _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProfile

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
section





/-! # The answer table for a constant, at the supplied stack and bit -/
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

open private Row.Rejection.Probe.Calc.literalChoice
  from Hub.CodeRowLogicSpecialKind
open private constBody from Hub.CodeSitePositiveNumeric

private theorem signBit (A : Base Γ) (G : Ground Γ U) (v : Bool)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0) :
    Pf Γ (sign v o i) 130000 := by
  cases v with
  | true => exact pad (Policy.sameLit A (by decide : 1 ≤ 31) bit one) (by decide)
  | false =>
    let P := HF.Formula.eq o i
    have c := (Row.Rejection.Gate.baseContext A G).map (Force.addContext Γ P)
    have w := Row.MP.Tag.conflict (l:=0) (k:=1) c (by decide) (by decide) (by decide)
      (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      (pad (extra P bit) (by decide)) (pad (extra P one) (by decide))
    exact w.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem writeBit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y o) (130000+2^237) := by
  let ρ : Fin 7 → Fin n := Fin.cases o (Fin.cases y (Fin.cases x
    (Fin.cases t (three i w w))))
  have input : Policy.Input (.constant v) Γ ρ := by
    change Policy.assumptions Γ ρ 4 (constBody v)
    simp only [constBody, Policy.assumptions, Line.rename_num, Line.rename_pair]
    exact ⟨zero,one,tag,pr,trivial⟩
  have out : Pf Γ (rename ρ (Policy.constant v).result) 130000 := by
    change Pf Γ (rename ρ (sign v 0 4)) 130000
    have e := signBit book.basis book.ground v bit one
    cases v <;> exact e
  have ew : Pf Γ (empty w) 0 := by rw [numeralF] at zero;exact zero
  have nw := (book.ground.env.zero ew.arithmetic).enlarge (show AddSeed.K ≤ K by decide)
    (by decide : 160 ≤ 512)
  have fw := pad (finiteEmpty nw) (show 600 ≤ 40024 by decide)
  exact input.hit book reg.union add (W:=w) rfl nx.arithmetic ny.arithmetic no.arithmetic
    fw (acceptEmpty (pad ew (by decide))) out

theorem constantHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y o) (2^237+140000) := by
  let P := (CanHit (combined Rest.rest) 1 x y o).imp .bot
  let e := Force.addContext Γ P
  have out : Pf (P::Γ) .bot (130001+2^237+2000*1+3300) := by
    refine Row.Rejection.Probe.Calc.literalChoice (j:=1) (book.basis.map e) (by decide) ?_
    intro m Δ f a i _ one
    have ext := Force.comp e a
    have hit := writeBit (book.map ext) reg add v (Row.MP.Tag.mapLit ext tag)
      (Row.MP.Tag.mapLit ext zero) (Row.MP.Tag.mapPair ext pr)
      (carry ext nx) (carry ext ny) (carry ext no) (Row.MP.Tag.mapLit ext bit)
      (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have deny := carry a (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P at deny
    rw [rename,canHitMap] at deny
    exact ap deny hit
  have sz := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) x y o
  apply out.impI.classical.enlarge _ (by decide)
  simp only [price,K,P,depth];omega

private theorem explode {P : HF.Formula n} (bad : Pf Γ .bot d) :
    Fits Γ P (d+10) := by
  intro sm
  apply (extra (P.imp .bot) bad).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth];omega

theorem constantValue (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (status : Pf Γ (Row.Propositional.signed v (sat U D b σ)) (2^235)) :
    Pf Γ (signed (combined Rest.rest) U D x b σ y o) (2^238) := by
  let B := numeralF o (truthTag v)
  let R := CanHit (combined Rest.rest) 1 x y o
  let S := sat U D b σ
  let e := Force.addContext Γ B
  have bval : Pf (B::Γ) R (2^237+140000) :=
    constantHit (book.map e) reg add v (extra _ tag) (extra _ zero) (extra _ pr)
      (extra _ nx) (extra _ ny) (extra _ no) (get List.mem_cons_self)
  have size := (signedSize (Prefix.sizeGood.trans (by decide)) U D x b σ y o).trans
    (show 1140 ≤ 2^245 by decide)
  have yes : Pf Γ (B.imp R) (2^237+140000+2) := by
    have s := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) x y o
    have l := Row.Recognize.numeralSize (i:=truthTag v) (by cases v <;> decide) o
    exact (done bval).imp (by rw [depth];unfold B R;omega)
  cases v with
  | false =>
    have no : Pf (S::Γ) S 0 := get List.mem_cons_self
    have bad := ap (extra S (show Pf Γ (S.imp .bot) (2^235) from status)) no
    have f := explode (P:=(numeralF o 1).imp R) bad
    exact pad (f.imp.and (done (extra (S.imp .bot) yes)).imp size) (by decide)
  | true =>
    have no : Pf ((S.imp .bot)::Γ) (S.imp .bot) 0 := get List.mem_cons_self
    have bad := ap no (extra _ (show Pf Γ S (2^235) from status))
    have f := explode (P:=(numeralF o 0).imp R) bad
    exact pad ((done (extra S yes)).imp.and f.imp size) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSuccessor
section





/-! # Absoluteness of the successor graph and substitution at the head -/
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

open GuardRewrite (Bi)
open SetArithmetic (two)
open Q5Bounds.Choice.Relativize (rel)
open private guarded from Hub.CodeSiteRankOmegaRules
open Row.Rejection.Trail.Native (casesAt)

private abbrev succIn (U x y : Fin n) := rel (successor 0 1) U (two x y)

private theorem down (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (h : Pf Γ (.mem a x) 0) : Pf Γ (.mem a U) 150 := by
  let R := rename (fun _ => U) Line.regionF
  have v : Construct.Bounds.Region (R::Γ) U :=
    ⟨get List.mem_cons_self,gr.site.eq.push _⟩
  have m := Construct.Bounds.down v (pad (extra R lx) (by decide)) (extra R h)
  exact pad (m.inlineProof gr.site.region) (by decide)

private theorem smallEither (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (h : Pf Γ (orF (.mem a x) (.eq a x)) 0) : Pf Γ (.mem a U) 174 := by
  refine casesAt (d:=150) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_
  · exact down (gr.map (Force.addContext Γ _)) (extra _ lx) (get List.mem_cons_self)
  · have e := gr.site.eq.push (.eq a x)
    have f := Order.AtRank.symm (k:=K) (by decide) e (get (d:=0) List.mem_cons_self)
    exact pad (ap (Order.AtRank.mem (by decide) e f
      (Order.AtRank.refl (by decide) e U)) (extra _ lx)) (by decide)

private theorem finitePart (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (h : Pf Γ (succIn U x y) 0) (a : Fin n) :
    Pf Γ (Superhuge.both (.mem a y) (orF (.mem a x) (.eq a x))) 240 := by
  let P := HF.Formula.mem a y
  let Q := orF (.mem a x) (.eq a x)
  have f : Pf Γ ((HF.Formula.mem a U).imp (Superhuge.both P Q)) 2 :=
    (h.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have l := down (gr.map (Force.addContext Γ P)) (extra P ly)
    (a:=a) (get List.mem_cons_self)
  have r := smallEither (gr.map (Force.addContext Γ Q)) (extra Q lx)
    (a:=a) (get List.mem_cons_self)
  have x₀ := ap ((ap (extra P f) l).left (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  have y₀ := ap ((ap (extra Q f) r).right (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  exact pad ((x₀.impI.enlarge (of_decide_eq_true rfl) le_rfl).andI
    (y₀.impI.enlarge (of_decide_eq_true rfl) le_rfl) (of_decide_eq_true rfl)) (by decide)

private theorem actual (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (h : Pf Γ (succIn U x y) 0) :
    Pf Γ (successor x y) 244 := by
  let e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  have g := finitePart (gr.map e) (carry e lx) (carry e ly) (carry e h) 0
  exact g.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem along (E : Order.EqEnv Γ) (u : Pf Γ (.eq y v) 0)
    (s : Pf Γ (successor x v) 0) : Pf Γ (successor x y) 200 := by
  have t := pad (Order.AtRank.refl (k:=K) (by decide) E x) (show 2 ≤ 5 by decide)
  have a : Order.AtRank.Agree K Γ (two x v) (two x y) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨t,t⟩
    · exact ⟨Order.AtRank.symm (by decide) E u,pad u (by decide)⟩
  have q := Order.AtRank.congr E (successor 0 1) (by rw [AddAdvance.succDepth];decide)
    _ _ a (by decide)
  rw [AddAdvance.succDepth] at q
  exact pad (ap q s) (by decide)

theorem succRel (B : Tag.Supplied Γ G s Λ) (lx : Pf Γ (.mem x (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (suc : Pf Γ (successor x v) 0) :
    Bi Γ (rel (successor 0 1) (s 2) (two x y)) (.eq y v) K (2^235) := by
  apply Bi.ofProofs
  · let L := succIn (s 2) x y
    have q := actual (B.ground.map (Force.addContext Γ L)) (extra _ lx) (extra _ ly)
      (get List.mem_cons_self)
    have eq := AddAdvance.sameSucc ((B.ground.env.push L).push (successor x y))
      (AddSeed.get List.mem_cons_self) (AddSeed.pad
        (AddSeed.extra _ (AddSeed.extra _ (suc.arithmetic (e:=0)))) (by decide))
    exact ((eq.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof q).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · let L := HF.Formula.eq y v
    have h := along (B.basis.eq.push L) (get List.mem_cons_self) (extra L suc)
    have t := guarded (p:=Superhuge.both (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))
      (Γ:=successor x y :: L :: Γ) (s 2) (of_decide_eq_true rfl)
      (get List.mem_cons_self)
    exact (t.inlineProof h).impI.enlarge (of_decide_eq_true rfl) (by decide)

private def witness (U u y : Fin n) :=
  andF (.eq 0 u.succ) (succIn U.succ 0 y.succ)

private theorem choose (E : Order.EqEnv Γ) (lu : Pf Γ (.mem u U) 0) :
    Bi Γ (Least.refuteAll U (witness U u y)) (succIn U u y) K 600 := by
  let P := succIn U u y
  let R := witness U u y
  let Q := HF.Formula.all ((HF.Formula.mem 0 U.succ).imp (R.imp .bot))
  apply Bi.ofProofs
  · let Δ := (P.imp .bot)::(Q.imp .bot)::Γ
    let l := HF.Formula.mem 0 U.succ
    let Θ := R :: l :: Δ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((E.push _).push _).next _).push _
    let T := succIn (2 : Fin 3) 0 1
    have h : Pf Θ R 0 := get List.mem_cons_self
    have yx : Pf Θ (.eq 0 u.succ) 24 := h.left (of_decide_eq_true rfl)
    have t : Order.AtRank.Agree K Θ (three 0 y.succ U.succ) (three u.succ y.succ U.succ) 29 := by
      have same (a : Fin (n+1)) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
        (show 2 ≤ 29 by decide)
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
      · exact ⟨pad yx (by decide),Order.AtRank.symm (by decide) e yx⟩
      · exact ⟨same y.succ,same y.succ⟩
      · exact ⟨same U.succ,same U.succ⟩
    have a := Order.AtRank.congr e T (by unfold T;decide +kernel) _ _ t (by decide)
    have b : Pf Θ (rename Fin.succ P) 220 :=
      pad (ap a (h.right (of_decide_eq_true rfl))) (by unfold T;decide +kernel)
    have no : Pf Θ ((rename Fin.succ P).imp .bot) 0 :=
      get (.tail _ (.tail _ List.mem_cons_self))
    have all : Pf Δ Q 230 :=
      (ap no b).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=Q.imp .bot) (d:=0)
      (.tail _ List.mem_cons_self)) all
    exact clash.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Δ := Q::P::Γ
    have w := Order.AtRank.refl (k:=K) (by decide) ((E.push P).push Q) u
    have yes : Pf Δ (andF (.eq u u) P) 26 :=
      w.andI (get (d:=0) (.tail _ List.mem_cons_self)) (of_decide_eq_true rfl)
    have t : Pf Δ ((HF.Formula.mem u U).imp ((andF (.eq u u) P).imp .bot)) 2 :=
      ((get (Γ:=Δ) (p:=Q) (d:=0) List.mem_cons_self).allE u).enlarge
        (of_decide_eq_true rfl) le_rfl
    exact (ap (ap t (extra _ (extra _ lu))) yes).impI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem withHead (B : Tag.Supplied Γ G s Λ) (lu : Pf Γ (.mem u (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (suc : Pf Γ (successor u v) 0) :
    Bi Γ (Least.refuteAll (s 2) (andF (.eq 0 u.succ)
      (rel (successor 0 1) (s 2).succ (two 0 y.succ)))) (.eq y v) K (2^236) := by
  exact (Gate.chain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (choose (y:=y) B.basis.eq lu) (succRel B lu ly suc)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSuccessor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSquare
section



/-! # A live carrier for every numerical iteration graph

All ordered pairs of numbers lie in the second power set of the
domain of numbers. The carrier is chosen independently of the
operation and its parameter. -/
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

namespace Arithmetic
open private Line.rename_comp from Hub.ClassCost
open Row.Unary.Lookup (withPower lower powerLaw contains subsetLive)
open private Construct.Bounds.subsetOf from Hub.CodeSiteBuildRows
open HistoryAgreement.Graph (within select result)
variable {L B R : Fin n} {Q : HF.Formula n} {P : HF.Formula 6} {ρ : Fin 4 → Fin n}

private theorem twoPoints (E : Order.EqEnv Γ)
    (a : Pf Γ (powerLaw N L) 24)
    (p : Pf Γ (doubleton x y w) 48)
    (mx : Pf Γ (.mem x N) d) (my : Pf Γ (.mem y N) d) :
    Pf Γ (.mem w L) (d+d+170) := by
  let D := doubleton x y w
  let X := HF.Formula.mem x N
  let Y := HF.Formula.mem y N
  have b := Construct.Bounds.subsetOf (x:=x) (y:=y) (z:=w) (a:=N)
    (((E.push D).push X).push Y) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v := ((b.inlineProof (extra X (extra D my))).inlineProof (extra D mx)).inlineProof p
  exact pad (ap ((Row.Unary.Lookup.contains a w).right (of_decide_eq_true rfl)) v) (by omega)

structure Square (Γ : List (HF.Formula n)) (U N L B : Fin n) : Prop where
  region : Ground Γ U
  domain : Least.Domain Γ U N
  single : Pf Γ (powerLaw N L) 24
  double : Pf Γ (powerLaw L B) 24
  live : Pf Γ (.mem B U) 24

theorem Square.map (v : Square Γ U N L B) (e : Force.extend g Γ Δ) :
    Square Δ (g U) (g N) (g L) (g B) :=
  ⟨v.region.map e,v.domain.map e,carry e v.single,carry e v.double,carry e v.live⟩

private theorem Square.bounds (t : Square Γ U N L B)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (p : Pf Γ (ordered x y w) 0) : Pf Γ (.mem w B) 750 := by
  let a := x.succ.succ
  let b := y.succ.succ
  let R := andF (doubleton a a 1)
    (andF (doubleton a b 0) (doubleton 1 0 w.succ.succ))
  let j := Strong.bind Γ (ex R)
  let i := Strong.bind (ex R :: Γ.map (rename Fin.succ)) R
  let e := Force.comp j i
  have C := t.map e
  have E := C.region.site.eq
  have r : Pf (R::(ex R::Γ.map (rename Fin.succ)).map (rename Fin.succ)) R 0 :=
    get List.mem_cons_self
  have u := r.left (of_decide_eq_true rfl)
  have v := r.right (of_decide_eq_true rfl)
  have l := v.left (of_decide_eq_true rfl)
  have h := v.right (of_decide_eq_true rfl)
  have mx := C.domain.mem (Row.MP.numMap e nx)
  have my := C.domain.mem (Row.MP.numMap e ny)
  have m₁ := twoPoints E C.single (pad u (by decide)) mx mx
  have m₂ := twoPoints E C.single l mx my
  have w' := twoPoints E C.double h m₁ m₂
  have z : Pf (ex R::Γ.map (rename Fin.succ)) (ex R) 0 := get List.mem_cons_self
  have v := z.exE (q:=.mem w.succ B.succ) w' (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (p.exE (p:=ex R) (q:=.mem w B) v
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Square.within (t : Square Γ U N L B)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) :
    Pf Γ (HistoryAgreement.Graph.within B x y) 900 := by
  let Y := ordered x.succ y.succ 0
  have k := Strong.bind Γ Y
  have a : Pf (Y :: Γ.map (rename Fin.succ)) Y 0 := get List.mem_cons_self
  have h := (t.map k).bounds (Row.MP.numMap k nx) (Row.MP.numMap k ny) a
  let body := andF (.mem 0 B.succ) Y
  have p : Pf Γ (ex Y) 228 := (AddSeed.makePairs t.region.env.pair x y).enlarge
    (by decide) le_rfl
  exact pad (p.exE (q:=ex body) (Deriv.exFresh (p:=body)
    (h.andI a (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem withSquare (B₀ : Tag.Supplied Γ G s Λ) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ N L B, Square Δ (g (s 2)) N L B → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+600) := by
  refine pad (Least.withDomain (d:=max d 8193+96) B₀ (sq.trans (by decide)) ?_) (by omega)
  intro m Δ f e N dom
  have G := B₀.ground.map e
  refine pad (withPower (d:=max d 8193+48) G (pad dom.live (by decide))
    (by rw [depth_rename];exact sq) ?_) (by omega)
  intro k Θ g j L l p
  refine pad (withPower (d:=d) (G.map j) (pad l (by decide))
    (by rw [depth_rename,depth_rename];exact sq) ?_) (by omega)
  intro h Ω u i B b q
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp e (Force.comp j i)) (u (g N)) (u L) B
    ⟨G.map (Force.comp j i),dom.map (Force.comp j i),carry i p,q,b⟩

theorem selectorSmall (sp : depth P ≤ 180) : depth (select P) ≤ 210 := by
  have h := congrArg depth (HistoryAgreement.Graph.shape P (n:=5) Fin.succ 0)
  simp only [Strong.test,depth_rename,HistoryAgreement.Graph.hits,depth_ex,
    HistoryAgreement.Graph.point,depth_and,DecoderLookup.orderedDepth,DecoderLookup.numberDepth,
    result] at h
  omega

def Graph (Γ : List (HF.Formula n)) (P : HF.Formula 6) (ρ : Fin 4 → Fin n)
    (U R : Fin n) : Prop :=
  depth P ≤ 180 ∧ ∃ N L B, Square Γ U N L B ∧ Pf Γ (Strong.law (select P) B R ρ) 0

theorem Graph.map (h : Graph Γ P ρ U R) (i : Force.extend g Γ Δ) :
    Graph Δ P (g ∘ ρ) (g U) (g R) := by
  obtain ⟨sp,N,L,B,s,t⟩ := h
  have t' := carry i t
  rw [Strong.renameLaw] at t'
  exact ⟨sp,g N,g L,g B,s.map i,t'⟩

theorem Graph.read (h : Graph Γ P ρ U R) (v : Pf Γ (entry R x y) 0) :
    Pf Γ (result P ρ x y) 8336 := by
  obtain ⟨sp,_,_,_,s,t⟩ := h
  exact HistoryAgreement.Graph.read s.region.env (sp.trans (by decide)) t v

theorem Graph.write (h : Graph Γ P ρ U R) (nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (v : Pf Γ (result P ρ x y) 0) :
    Pf Γ (entry R x y) 948 := by
  obtain ⟨sp,_,_,_,s,t⟩ := h
  exact HistoryAgreement.Graph.write (sp.trans (by decide)) t v
    (pad nx (by decide)) (s.within nx ny)

theorem Graph.live (h : Graph Γ P ρ U R) : Pf Γ (.mem R U) 9000 := by
  obtain ⟨sp,_,_,B,s,t⟩ := h
  let a := HF.Formula.mem 0 R.succ
  have j := Strong.bind Γ a
  have t' := carry j t
  rw [Strong.renameLaw] at t'
  have sm := sp.trans (show 180 ≤ 500 by decide)
  have r := ap (HistoryAgreement.Graph.split sm t' 0).1 (get (d:=0) List.mem_cons_self)
  have p := r.left (fit ((Strong.partSize (HistoryAgreement.Graph.selectSize sm) ..).trans (by decide)))
  exact subsetLive s.region s.live (p.impI.allI.enlarge (of_decide_eq_true rfl) (by decide))

theorem withGraph (B₀ : Tag.Supplied Γ G s Λ) (sp : depth P ≤ 180)
    (fee : RawSeparate.sepF (select P) ∈ Λ) (ρ : Fin 4 → Fin n) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, Graph Δ P (g ∘ ρ) (g (s 2)) R → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+700) := by
  refine pad (withSquare (d:=d+100) B₀ sq ?_) (by omega)
  intro m Δ f i N L B t
  let F := Strong.law (select P) B.succ 0 (Fin.succ ∘ f ∘ ρ)
  have v := body (Force.comp i (Strong.bind Δ F)) 0
    ⟨sp,N.succ,L.succ,B.succ,t.map (Strong.bind Δ F),get List.mem_cons_self⟩
  have small := (selectorSmall sp).trans (show 210 ≤ 1000 by decide)
  refine pad ((Strong.separate ((B₀.map i).laws _ fee) small B (f ∘ ρ)).exE
    (p:=F) (e:=d) (q:=rename f Q) ?_ (room ((Strong.subsetSize small ..).trans (by decide)))
    (room (by rw [depth_rename];omega))) (by omega)
  rw [Line.rename_comp]
  exact v

open private Line.rename_prod Line.rename_plus from Hub.ClassCost
open Source.Forcing.Arithmetic (prodF)

def op (mul : Bool) (x y z : Fin n) := if mul then prodF x y z else plus x y z
def graphTest (mul : Bool) : HF.Formula 6 := op mul 2 1 0
def clause (mul : Bool) : HF.Formula 5 := select (graphTest mul)

theorem opSmall (mul : Bool) (x y z : Fin n) : depth (op mul x y z) ≤ 180 := by
  cases mul with
  | false => exact (AddAdvance.graphDepth x y z).le.trans (by decide)
  | true => exact (MulAdvance.productDepth x y z).le.trans (by decide)

theorem clauseSmall (mul : Bool) : depth (clause mul) ≤ 210 :=
  selectorSmall (P:=graphTest mul) (opSmall ..)

theorem opMap (mul : Bool) (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (op mul x y z) = op mul (f x) (f y) (f z) := by
  cases mul
  · exact Line.rename_plus ..
  · exact Line.rename_prod ..

theorem resultEq (mul : Bool) (x y z : Fin n) :
    result (graphTest mul) (fun _ => x) y z = op mul x y z := by
  rw [result,graphTest,opMap]
  rfl

private theorem guards {F : HF.Formula n} (sm : depth F ≤ 150)
    (a : Pf Γ (andF (number x) (andF (number y) (andF (number z) F))) 0) :
    Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  have h := a.right (fit (by simp only [depth_and,AddAdvance.numDepth];omega))
  have s := fit (p:=andF (number y) (andF (number z) F)) (by
    simp only [depth_and,AddAdvance.numDepth];omega)
  exact ⟨h.left s,(h.right s).left (fit (by simp only [depth_and,AddAdvance.numDepth];omega))⟩

theorem opGuards {mul : Bool} (v : Pf Γ (op mul x y z) 0) :
    Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  cases mul
  · exact guards (x:=x) (F:=AddAdvance.run x y z) (by rw [AddAdvance.runDepth];decide) v
  · exact guards (x:=x) (F:=MulAdvance.run x y z) (by rw [MulAdvance.runDepth];decide) v

abbrev Table (Γ : List (HF.Formula n)) (mul : Bool) (x U R : Fin n) :=
  Graph Γ (graphTest mul) (fun _ => x) U R

theorem applies {mul : Bool} (h : Table Γ mul x U R) (y z : Fin n) :
    GuardRewrite.Bi Γ (entry R y z) (op mul x y z) K 10000 := by
  have s := opSmall mul x y z
  apply GuardRewrite.Bi.ofProofs
  · let A := entry R y z
    have t := h.map (Force.addContext Γ A)
    have v := t.read (x:=y) (y:=z) (get List.mem_cons_self)
    change Pf (A::Γ) (result (graphTest mul) (fun _ => x) y z) _ at v
    rw [resultEq] at v
    exact v.impI.enlarge (by simp only [price,K,A,depth,AddSeed.entryDepth];omega) (by decide)
  · let A := op mul x y z
    have i := Force.comp (Force.addContext Γ A) (Force.comp
      (Force.addContext _ (number y)) (Force.addContext _ (number z)))
    have v : Pf (A::Γ) A 0 := get List.mem_cons_self
    have d := opGuards v
    change Pf (A::Γ) (op mul x y z) 0 at v
    rw [← resultEq] at v
    have w := (h.map i).write (x:=y) (y:=z) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (extra _ (extra _ v))
    exact ((w.inlineProof (extra _ d.2)).inlineProof d.1).impI.enlarge
      (by simp only [price,K,A,depth,AddSeed.entryDepth];omega) (by decide)

theorem withTable (B₀ : Tag.Supplied Γ G s Λ) (mul : Bool)
    (fee : RawSeparate.sepF (clause mul) ∈ Λ) (x : Fin n) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, Table Δ mul (g x) (g (s 2)) R → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+700) :=
  withGraph B₀ (P:=graphTest mul) (opSmall ..) fee (fun _ => x) sq (fun i R h => body i R h)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSquare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat
section




/-! # The two constant expressions give the correct sign at every live stack

The false formula is compiled to falsum. Truth uses the implication
with two false operands. Only the first operand has to be refuted.
-/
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
open Row.MP.Witness.Reach.Grow (outputGuard)

private theorem lowStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (p : Pf Γ (pairF t u b) 0) :
    Pf Γ ((sat U D b σ).imp .bot) (2^233) := by
  have nt : Pf Γ (number t) 512 := by
    rw [numeralF] at tx
    exact (G.env.zero tx.arithmetic).enlarge (by decide) (by decide)
  have nu : Pf Γ (number u) 512 := by
    rw [numeralF] at ty
    exact (G.env.zero ty.arithmetic).enlarge (by decide) (by decide)
  exact Row.Rejection.Gate.constant false A G (pad live (by decide)) (pad nb (by decide))
    nt nu tx p ty

private theorem highStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (left : Pf Γ (pairF t u p) 0)
    (right : Pf Γ (pairF v w q) 0) :
    Pf Γ (sat U D b σ) (2^233+6000) := by
  let ex := Force.comp (Force.addContext Γ (number p)) (Force.addContext _ (number q))
  let Θ := number q :: number p :: Γ
  have l : Pf Θ (number p) 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Θ (number q) 0 := get List.mem_cons_self
  have e := (G.map ex)
  have k : Pf Θ (.mem σ U) 0 := carry ex live
  have f := lowStatus (D:=D) (A.map ex) e k l (Row.MP.Tag.mapLit ex tx)
    (Row.MP.Tag.mapLit ex ty) (Row.MP.Tag.mapPair ex left)
  let P := sat U D p σ
  let Q := sat U D q σ
  let R := sat U D b σ
  have contra : Pf (P::Θ) .bot (2^233+1) :=
    ap (extra P f) (get (d:=0) List.mem_cons_self)
  have imp : Pf Θ (P.imp Q) (2^233+100) := by
    apply (extra (Q.imp .bot) contra).impI.classical.impI.enlarge _ (by decide)
    simp only [price,K,P,Q,depth,satDepth];decide
  have h : Pf Θ (law R (P.imp Q)) (2^233) :=
    Row.Rejection.Gate.binary (D:=D) 7 (by decide) (A.map ex) e (pad k (by decide))
      (pad (carry ex nb) (by decide)) (pad l (by decide)) (pad r (by decide))
      (Row.MP.Tag.mapLit ex lab) (Row.MP.Tag.mapPair ex outer) (Row.MP.Tag.mapPair ex inner)
  have t := ap (h.right (by
    simp only [price,K,P,Q,R,depth_and,depth,satDepth];decide)) imp
  have np := (outputGuard left.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have nq := (outputGuard right.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad ((t.inlineProof (extra (number p) nq)).inlineProof np) (by decide)

theorem constantStatus (A : Base Γ) (G : Ground Γ U)
    (h : Least.Fixed Γ Index.Emit.operator N U U U H) (v : Bool)
    (tag : Pf Γ (numeralF t (truthTag v)) 0) (pr : Pf Γ (pairF t w x) 0)
    (row : Pf Γ (entryF 1 H z x b) 0) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) :
    Pf Γ (Row.Propositional.signed v (sat U D b σ)) (2^235) := by
  let P := sat U D b σ
  cases v with
  | false =>
    let e := Force.addContext Γ P
    have q : Pf (P::Γ) .bot (2^234) := by
      refine pad (Index.Emit.bottom (d:=2^233+1) (A.map e) (h.map e)
        (extra P tag) (extra P pr) (extra P row) ?_) (by decide)
      intro m Δ f j i k l r p
      have i := Force.comp e j
      have sat := carry j (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P at sat
      rw [satMap] at sat
      exact ap (lowStatus (A.map i) (G.map i) (carry i live) (carry i nb) l r p) sat
    exact q.impI.enlarge (max_le le_rfl (by simp only [P,K,price,depth,satDepth];decide))
      (by decide)
  | true =>
    let R := P.imp .bot
    let e := Force.addContext Γ R
    have q : Pf (R::Γ) .bot (2^234) := by
      refine pad (Index.Emit.top (d:=2^233+6001) (A.map e) (h.map e)
        (extra R tag) (extra R pr) (extra R row) ?_) (by decide)
      intro m Δ f j _ _ _ _ _ _ _ _ lab outer inner tx ty left _ _ right
      have i := Force.comp e j
      have no := carry j (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
      unfold R P at no
      rw [rename,satMap] at no
      exact ap no (highStatus (A.map i) (G.map i) (carry i live) (carry i nb)
        lab outer inner tx ty left right)
    apply q.impI.classical.enlarge _ (by decide)
    simp only [R,P,K,price,depth,satDepth];decide

theorem constant (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (h : Least.Fixed Γ Index.Emit.operator N (s 2) (s 2) (s 2) H)
    (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0) (zero : Pf Γ (numeralF w 0) 0)
    (pr : Pf Γ (pairF t w x) 0) (row : Pf Γ (entryF 1 H z x b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0) (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x b σ y o) (2^238) :=
  constantValue book reg add v tag zero pr nx ny no
    (constantStatus book.basis book.ground h v tag pr row live nb)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegSat
section


/-! # Satisfaction of an emitted negation

The input program uses label four. Its output formula uses label
seven, implication, whose right operand is the low constant.
-/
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

open Row.MP.Witness.Reach.Grow (outputGuard)


private theorem satArr (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (np : Pf Γ (number p) 0) (nq : Pf Γ (number q) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (right : Pf Γ (pairF t u q) 0) :
    Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^233+100) := by
  let P := sat U D p σ
  let R := sat U D q σ
  let B := sat U D b σ
  have l : Pf Γ (law B (P.imp R)) (2^233) :=
    Row.Rejection.Gate.binary (D:=D) 7 (by decide) A G (pad live (by decide)) (pad nb (by decide))
      (pad np (by decide)) (pad nq (by decide)) lab outer inner
  have tag : price (law B (P.imp R)) ≤ K := by
    simp only [B,P,R,law,price,K,depth,depth_and,satDepth];decide
  have law := Bi.ofProofs (l.left tag) (l.right tag)
  have f := lowStatus (D:=D) A G live nq tx ty right
  have ff : Pf ((R.imp .bot)::HF.Formula.bot::Γ) .bot 0 := get (.tail _ List.mem_cons_self)
  have empty : Bi Γ R .bot K (2^233) :=
    Bi.ofProofs f (ff.impI.classical.impI.enlarge (by
      simp only [price,K,R,depth,satDepth];decide) (by decide))
  exact (Gate.chain ((satDepth ..).le.trans (by decide))
    (by simp only [P,R,depth,satDepth];decide)
    (by simp only [P,depth,satDepth];decide) law ((Bi.refl P).imp empty)).pad (by decide)

theorem negStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (np : Pf Γ (number p) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (right : Pf Γ (pairF t u q) 0) :
    Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234) := by
  let e := Force.addContext Γ (number q)
  have a := satArr (D:=D) (A.map e) (G.map e) (extra _ live) (extra _ nb) (extra _ np)
    (get List.mem_cons_self) (extra _ lab) (extra _ outer)
    (extra _ inner) (extra _ tx) (extra _ ty) (extra _ right)
  have nq := (outputGuard right.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact Bi.pad ⟨a.forward.inlineProof (nq.enlarge (le_max_left ..) le_rfl),
    a.backward.inlineProof (nq.enlarge (le_max_left ..) le_rfl)⟩ (by decide)

theorem signedChild (v : Bool)
    (neg : Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234))
    (child : Pf Γ (signed (combined Rest.rest) U D x p σ y c) 8200)
    (bit : Pf Γ (numeralF c (truthTag (!v))) 0)
    (status : Pf Γ (Row.Propositional.signed v (sat U D b σ)) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y c) (2^235) := by
  have sm := fit ((signedSize (Prefix.sizeGood.trans (by decide)) U D x p σ y c).trans (by decide))
  cases v with
  | true =>
    have no := neg.use (show Pf Γ (sat U D b σ) 0 from status)
      (by simp only [price,K,depth,satDepth];decide)
    exact pad (ap (ap (child.right sm) no) bit) (by decide)
  | false =>
    have yes := neg.not.use (show Pf Γ ((sat U D b σ).imp .bot) 0 from status)
      (by simp only [GuardRewrite.neg,price,K,depth,satDepth];decide)
    have force : Pf Γ (sat U D p σ) (2^234+17) :=
      yes.classical.enlarge (max_le le_rfl (by simp only [price,K,satDepth];decide)) (by decide)
    exact pad (ap (ap (child.left sm) force) bit) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegSat

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateMeaning
section



/-! # Reading emitted expressions built from implication and falsum -/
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

open MatrixEval (E)
open Index.Emit (Value)
open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.bi
  from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P Q : HF.Formula n} {r : Fin n}

theorem recoverMeaning (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      (∀ {m} {Θ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Δ Θ →
         Bi Θ (rename g P) (rename g Q) K d → Pf Θ .bot (d+25)) →
      Pf Δ .bot (d+825)) :
    Bi Γ P Q K (d+900) := by
  let R := (law P Q).imp .bot
  have sz : price (law P Q) ≤ K := by
    simp only [price,K,law,depth_and,depth];omega
  have fail : Pf (R::Γ) .bot (d+825) := by
    refine go (Force.addContext Γ R) ?_
    intro m Θ g i u
    have v := carry i (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    change Pf Θ ((law (rename g P) (rename g Q)).imp .bot) 0 at v
    have rk : GuardRewrite.rank K (rename g P) (rename g Q) ≤ K := by
      simp only [GuardRewrite.rank,price,depth,depth_rename,K];omega
    exact pad (ap v (((done (u.forward.enlarge rk le_rfl)).and
      (done (u.backward.enlarge rk le_rfl))) (by
        simp only [depth_and,depth,depth_rename];omega))) (by omega)
  have f : Pf Γ (law P Q) (d+835) := fail.impI.classical.enlarge (by
    simp only [price,K,R,law,depth_and,depth];omega) (by omega)
  exact Bi.ofProofs (pad (f.left sz) (by omega)) (pad (f.right sz) (by omega))

theorem satCong (A : Base Γ) (eq : Pf Γ (.eq b p) (2^229)) :
    Bi Γ (sat U D b σ) (sat U D p σ) K (2^231) := by
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) A.eq v)
    (show 2 ≤ 2^229+6 by decide)
  have both : Order.AtRank.Agree K Γ (four U D b σ) (four U D p σ) (2^229+6) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l U,l U⟩
    · exact ⟨l D,l D⟩
    · exact ⟨pad eq (by decide),pad (Order.AtRank.symm (by decide) A.eq eq) (by decide)⟩
    · exact ⟨l σ,l σ⟩
  have back : Order.AtRank.Agree K Γ (four U D p σ) (four U D b σ) (2^229+6) :=
    fun i => ⟨(both i).2,(both i).1⟩
  have f := Order.AtRank.congr A.eq (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ both (by decide)
  have h := Order.AtRank.congr A.eq (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ back (by decide)
  rw [satMap,satMap,satDepth] at f h
  exact Bi.ofProofs (pad f (by decide)) (pad h (by decide))

structure Meaning (Γ : List (HF.Formula n)) (U D σ : Fin n) (η : Nat → Fin n)
    (α : E) (P : HF.Formula n) (d : Nat) : Prop where
  read : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ {b}, Value Δ (g U) (g ∘ η) α b → depth P ≤ 1000 →
    Bi Δ (sat (g U) (g D) b (g σ)) (rename g P) K d

theorem Meaning.slot (A : Base Γ) (i : Nat) :
    Meaning Γ U D σ η (.var i) (sat U D (η i) σ) (2^233) := by
  constructor
  intro m Δ g e b v _
  rw [satMap]
  have eq : Pf Δ (.eq (g (η i)) b) 0 := v.val
  exact ((satCong (A.map e) (pad eq (by decide))).symm).pad (by decide)



theorem Meaning.bottom (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0) :
    Meaning Γ U D σ η MatrixEval.RejectRoot.Numeric.Emit.low .bot (2^233+900) := by
  constructor
  intro m Δ g e b v _
  refine recoverMeaning (d:=2^233) (by rw [satDepth];decide) (by rw [depth_rename,depth];decide) ?_
  intro Θ j k
  refine pad (Value.openBinary (d:=2^233+25) (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (v.map j) ?_) (by decide)
  intro l Ξ f w x y tx ty pr
  let z := Force.comp j w
  let a := Force.comp e z
  apply k w
  rw [satMap]
  have ff₀ := lowStatus (D:=f (g D)) (A.map a) (G.map a) (carry a live)
    ((v.map z).num.enlarge (show AddSeed.K ≤ K by decide) le_rfl) tx.val ty.val pr
  let R := sat (f (g U)) (f (g D)) (f b) (f (g σ))
  have ff : Pf ((R.imp .bot)::HF.Formula.bot::Ξ) .bot 0 := get (.tail _ List.mem_cons_self)
  exact Bi.ofProofs ff₀ (ff.impI.classical.impI.enlarge (by
    simp only [R,price,K,depth,satDepth];decide) (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateMeaning

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSlot
section




/-! # Reading a child term as equality at a selected slot -/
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
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

variable {η : Nat → Fin n}

theorem headValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (numeralF z 0) 0) :
    Pf Γ (variableValue (s 2) (s 4) τ' z a) (2^234+13200) := by
  refine Row.Unary.Alignment.withTagZero B.basis (pad nz (by decide)) (by rw [valueSize];decide) ?_
  intro m Δ f e c nc tag
  have o := carry e ord
  rw [Order.renameOrdered] at o
  have t := newestValue (B.map e) add (carry e live) (carry e arg) o
    (carry e fresh) (mapLit e zero) tag
  rw [valueMap]
  exact valueOfTriple (B.map e) nc tag t

theorem slotAnswer (B : Tag.Supplied Γ G s Λ)
    (h₀ : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number (η k)) 0) (nh : Pf Γ (number h) 0)
    (pr : Pf Γ (pairF r z h) 0) (entry : Pf Γ (entryF 0 H h x (η k)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) d)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z a) e) :
    Meaning Γ (s 2) (s 3) τ η (.var k) (.eq a u) (max (d+7000) (e+2^232+500)) := by
  have l := useEmission B h₀ lt nr nz np nh pr entry tr
  let P := variableValue (s 2) (s 4) τ z a
  have q := eqValue (v:=u) (B.map (Force.addContext Γ P))
    (extra P lt) (z:=z) (y:=a) (get List.mem_cons_self)
  have t := (Tag.fromBi q.symm (by rw [valueSize];decide) (by rw [depth];decide)).inlineProof val
  have h := Tag.bridge l (Tag.toBi t (by rw [valueSize];decide) (by rw [depth];decide))
    (by rw [satDepth];decide) (by rw [valueSize];decide) (by rw [depth];decide)
  constructor
  intro m Δ f j p v _
  have hp := carry j (Tag.fromBi h (by rw [satDepth];decide) (by rw [depth];decide))
  simp only [Row.Propositional.law,Line.rename_and,rename,satMap] at hp
  have rel := Tag.toBi (p:=sat (f (s 2)) (f (s 3)) (f (η k)) (f τ)) (q:=.eq (f a) (f u)) hp
    (by rw [satDepth];decide) (by rw [depth];decide)
  have eq : Pf Δ (.eq (f (η k)) p) 0 := v.val
  exact (Tag.bridge (satCong (B.map j).basis (pad eq (by decide))).symm rel
    (by rw [satDepth];decide) (by rw [satDepth];decide) (by rw [depth];decide)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSlot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateArrow
section


/-! # Transfer of satisfaction through all four emitted binary connectives -/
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

open MatrixEval (E)
open Index.Emit (Value)
open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.bi
  from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P Q : HF.Formula n} {r : Fin n}

open private Line.rename_comp from Hub.ClassCost

theorem Meaning.arrow (X : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (l : Meaning Γ U D σ η α P d) (r : Meaning Γ U D σ η β Q e) :
    Meaning Γ U D σ η (MatrixEval.RejectRoot.Numeric.Emit.arr α β) (P.imp Q) (max (2^233) (max d e)+1000) := by
  constructor
  intro m Δ g i b v s
  rw [depth] at s
  let c := max (2^233) (max d e)+100
  refine recoverMeaning (d:=c) (by rw [satDepth];decide) (by rw [depth_rename,depth];exact s) ?_
  intro Θ j k
  refine pad (Value.openBinary (d:=c+421) (op:=.pair)
    (α:=.lit 7) (β:=.bin .pair α β) (v.map j) ?_) (by omega)
  intro o Ξ f w t u lab tail outer
  refine tail.openBinary (d:=c+25) ?_
  intro o' Ψ h a x y vx vy inner
  let jp := Force.comp w a
  let z := Force.comp j jp
  let b₀ := Force.comp i z
  let pp := sat (h (f (g U))) (h (f (g D))) x (h (f (g σ)))
  let qq := sat (h (f (g U))) (h (f (g D))) y (h (f (g σ)))
  let head := sat (h (f (g U))) (h (f (g D))) (h (f b)) (h (f (g σ)))
  have tag : price (law head (pp.imp qq)) ≤ K := by
    simp only [head,pp,qq,law,depth_and,depth,price,satDepth,K];decide
  have pr := Row.MP.Tag.mapPair a (show Pf Ξ (pairF t u (f b)) 0 from outer)
  have fid : Pf Ψ (law head (pp.imp qq)) (2^233) :=
    Row.Rejection.Gate.binary (D:=h (f (g D))) 7 (by decide) (X.map b₀) (G.map b₀)
      (pad (carry b₀ live) (by decide))
      ((v.map z).num.enlarge (by decide) (by decide))
      (vx.num.enlarge (by decide) (by decide)) (vy.num.enlarge (by decide) (by decide))
      (lab.map a).val pr inner
  have ok := Bi.ofProofs (fid.left tag) (fid.right tag)
  have ll := l.read b₀ vx (by omega)
  have rr := r.read b₀ vy (by omega)
  apply k jp
  rw [satMap,Line.rename_comp,rename]
  exact (Gate.chain (by rw [satDepth];decide)
    (by simp only [pp,qq,depth,satDepth];decide)
    (by simp only [depth,depth_rename];omega) ok (ll.imp rr)).pad (by unfold c;omega)

open private renameId from Hub.CodeSetBlock

theorem gateSize (k : GateKind) (U D b p σ : Fin n) :
    depth (k.rel (sat U D b σ) (sat U D p σ)) ≤ 1000 := by
  cases k with
  | either =>
    change depth (((sat U D b σ).imp .bot).imp (sat U D p σ)) ≤ 1000
    rw [depth,depth,satDepth,satDepth,depth]; decide
  | _ => simp only [GateKind.rel,law,depth_and,depth,satDepth];decide

theorem Meaning.raise (l : Meaning Γ U D σ η α P d) (h : d ≤ e) :
    Meaning Γ U D σ η α P e := ⟨fun f _ v s => (l.read f v s).pad h⟩

theorem binaryStatus (X : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (k : GateKind)
    (v : Value Γ U η (MatrixEval.RejectRoot.Numeric.Emit.bi k.tag (.var 18) (.var 19)) y)
    (eq : Pf Γ (.eq y b) (2^228)) :
    Bi Γ (sat U D b σ) (k.rel (sat U D (η 18) σ) (sat U D (η 19) σ)) K (2^234) := by
  have f := Meaning.slot (η:=η) (σ:=σ) (U:=U) (D:=D) X 18
  have g := Meaning.slot (η:=η) (σ:=σ) (U:=U) (D:=D) X 19
  have r := Meaning.bottom (D:=D) (η:=η) X G live
  have app {α β P Q d e} (a : Meaning Γ U D σ η α P d)
      (b : Meaning Γ U D σ η β Q e) := Meaning.arrow X G live a b
  have build : Meaning Γ U D σ η
      (MatrixEval.RejectRoot.Numeric.Emit.bi k.tag (.var 18) (.var 19))
      (k.rel (sat U D (η 18) σ) (sat U D (η 19) σ)) (2^233+8000) := by
    cases k with
    | both => exact (app (app f (app g r)) r).raise (by decide)
    | either => exact (app (app f r) g).raise (by decide)
    | arrow => exact (app f g).raise (by decide)
    | iff => exact (app (app (app f g) (app (app g f) r)) r).raise (by decide)
  have sem := build.read (Force.sameContext Γ) v (gateSize ..)
  rw [renameId] at sem
  have link := satCong (D:=D) (U:=U) (σ:=σ) X (pad eq (by decide))
  exact (Gate.chain (by rw [satDepth];decide) (by rw [satDepth];decide)
    ((gateSize ..).trans (by decide)) link.symm sem).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateArrow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAtom
section




/-! # The two terms in an emitted atomic formula -/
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
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Hub.RootLink
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Gate (taggedAt)
open Row.Propositional (law)
open Alignment (Atomic)
open private Line.rename_and from Hub.ClassCost

theorem Aligned.index (a : Aligned Γ U T τ η ρ μ d) (A : Base Γ) (i : Fin k)
    (v : Value Γ U η (MatrixEval.bvar (ρ i)) x)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ j, Pf Δ (tagged 0 (g x) j) 0 →
        Pf Δ (tripleF (g T) (g x) (g τ) (g (μ i))) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max e d+531000) := by
  refine pad (Value.openBinary (α:=.lit 0) (β:=ρ i) (op:=.pair)
    (d:=max e d+530500) v ?_) (by omega)
  intro m Δ g r t j z p q
  have l := taggedAt (k:=0) (t:=t) (x:=j) (a:=g x) (by decide) z.val q
  let H := tagged 0 (g x) j
  let V := variableValue (g U) (g T) (g τ) j (g (μ i))
  let R := tripleF (g T) (g x) (g τ) (g (μ i))
  let u := Force.comp (Force.addContext Δ H) (Force.addContext (H::Δ) V)
  have s : Pf (V::H::Δ) R 530000 := valueTriple ((A.map r).map u)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b := go (Force.comp r (Force.comp u (Force.addContext _ R))) j
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have c := b.inlineProof s
  have t := (extra H (a r i j p)).cut c
  have w : Pf (H::Δ) .bot (max (530000+e+2) d+1) :=
    t.enlarge (by simp only [K,price,depth,valueSize];decide) le_rfl
  exact pad (w.inlineProof l) (by omega)

theorem Aligned.atom {op : Nat} (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k)
    (hk : op = 2 ∨ op = 3) (H : Atomic Γ op p x y)
    (l : Value Γ (s 2) η (MatrixEval.bvar (ρ i)) x)
    (r : Value Γ (s 2) η (MatrixEval.bvar (ρ j)) y) :
    Bi Γ (sat (s 2) (s 3) p τ) (Alignment.rel op (μ i) (μ j)) K (max (2^235) d+1100000) := by
  let R := law (sat (s 2) (s 3) p τ) (Alignment.rel op (μ i) (μ j))
  let P := R.imp .bot
  let f := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (max (2^235) d+1090000) := by
    refine pad (Aligned.index (a.map f) (e:=max (2^235) d+532000) (B.basis.map f) i (l.map f) ?_) (by omega)
    intro m Δ g e b left left'
    let h := Force.comp f e
    refine pad (Aligned.index (a.map h) (e:=2^235+1) (B.basis.map h) j (r.map h) ?_) (by omega)
    intro o Θ u t c right right'
    let v := Force.comp h t
    have q := carry t left'
    rw [tripleMap] at q
    have la := mapTag t left
    have answer := Tag.atom (B.map v) (carry v live) hk (H.map v)
      (pad la (by decide)) (pad right (by decide)) (pad q (by decide))
      (pad right' (by decide))
    have deny := carry (Force.comp e t) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P R law at deny
    simp only [rename,Line.rename_and,satMap,Alignment.relMap] at deny
    exact ap deny answer
  have sg : depth R ≤ 500 := by
    simp only [R,law,depth_and,depth,satDepth,Alignment.relSize];decide
  have out : Pf Γ R (max (2^235) d+1090100) :=
    bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by omega)
  exact (Tag.toBi out (by rw [satDepth];decide) (by rw [Alignment.relSize];decide)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAtom
