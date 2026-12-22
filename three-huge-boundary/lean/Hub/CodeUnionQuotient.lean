import Hub.CodeUnionAgreement
import Hub.CodeAddSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionQuotient
section


/-! # Reading a bounded witness on a changed representative -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

theorem literalMember (h : Inputs Γ d) (e : d ≤ 30)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (m : Deduction Γ (lit x a) 512 1) :
    Deduction Γ (mem x a) K 14003 := by
  have r := Diagonal.reflexive x (small.trans (by decide)) (short.trans (by decide))
    (h.pairs.enlarge le_rfl (by omega))
  exact (Quot.put (x:=x) (z:=x) (m.enlarge (by decide) (by decide)) r).enlarge
    (by decide) le_rfl

theorem takeInside (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 28)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (r : Deduction Γ (inside P σ x b) K 14100) :
    Deduction Γ (answer P σ x b) K 14101 := by
  let q := (lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have u := relRank p (up ∘ σ) (up x) .here
  have v := readRank p (up ∘ σ) (up x) .here
  have j := memRank .here (up b)
  have t : Deduction Δ (lit .here (up b)) 512 1 := by
    apply w.left.enlarge _ le_rfl
    simp only [formulaRank,Graph.litRank]; omega
  have m := literalMember (h.push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [q,liftHyps,List.length_cons,List.length_map]; omega) t
  have g : Deduction Δ (guard top) K 14007 := by
    apply w.right.left.enlarge _ (by decide)
    simp only [K,relation,formulaRank,Graph.litRank,guardRank]; omega
  have a : Deduction Δ (readAt P (up ∘ σ) (up x) .here) K 14003 := by
    apply w.right.right.enlarge _ (by decide)
    simp only [K,relation,formulaRank,Graph.litRank,guardRank]; omega
  have y := RawSeparate.bothI (j.trans (by decide)) (v.trans (by decide)) m a
  have z : Deduction Δ ((answer P σ x b).weakenFree Kind.raw) K 14011 := by
    apply RawSeparate.fresh _ g y
    simp only [both,formulaRank]; omega
  unfold inside at r
  apply (r.exE (q:=answer P σ x b) z).enlarge _ (by decide)
  have k := answerRank p σ x b
  simp only [K,formulaRank,Graph.litRank]; omega

private theorem totalAt (p : depth P ≤ 90) (x : Idx F)
    (t : Deduction Γ (total P σ a) K 100) :
    Deduction Γ ((guard (nm x)).imp ((mem x a).imp (need P σ x))) K 101 := by
  unfold total at t
  have w := t.allE (nm x)
  rw [atRaw,rImp,rImp,rMem,rNeed] at w
  apply w.enlarge _ le_rfl
  have v := needRank p (up ∘ σ) .here
  have m := memRank .here (up a)
  simp only [K,formulaRank,guardRank]; omega

private theorem ownerAt (p : depth P ≤ 90) (x : Idx F)
    (o : Deduction Γ (owner P σ a b) K 100) :
    Deduction Γ (propertyAt P σ x a b) K 101 := by
  unfold owner at o
  have w := o.allE (nm x)
  rw [atRaw,rProp] at w
  apply w.enlarge _ le_rfl
  have v := propRank p (up ∘ σ) .here (up a) (up b)
  unfold K; omega

theorem representative (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 28)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (g : Ref Γ (guard (nm a))) (i : Ref Γ (guard (nm z)))
    (l : RawSeparate.Live Γ (Fin.cases b σ))
    (q : Ref Γ ((lit x a).conj (ep z x)))
    (o : Deduction Γ (owner P σ a b) K 100)
    (t : Deduction Γ (total P σ a) K 100) :
    Deduction Γ (answer P σ z b) K 16275 := by
  have m := RawUnion.litOfPick q
  have y := RawUnion.childGuard (small.trans (by decide)) (short.trans (by decide))
    ((Deduction.hyp g).enlarge (by decide) le_rfl) m
  have r := literalMember h (by omega) (small.trans (by decide)) (short.trans (by decide))
    (m.enlarge (by decide) le_rfl)
  have f := (unpack p σ x).mp (((totalAt p x t).mp y).mp r)
  have u := (ownerAt p x o).mp m |>.mp f
  have v := takeInside p h e small short (u.enlarge (by decide) (by decide))
  have s := RawSeparate.supply h.laws (by omega) (Fin.cases b σ) l
    ((Deduction.hyp i).enlarge (by decide) (by decide))
    (y.enlarge (by decide) (by decide)) (RawUnion.eqOfPick q)
  have k := (RawSeparate.agreement (boundedEx P) (exDepth p) s).2
  rw [answerEq,answerEq] at k
  exact k.mp v

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionCollect
section


/-! # From a raw bound to the Collection scheme at guarded parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private RawCollect.refUp from Hub.CodeUnionAgreement

theorem Inputs.weaken (h : Inputs Γ d) (q : Form F) : Inputs (q :: Γ) (d+1) :=
  ⟨h.issue.weaken _,h.pairs.weaken _,h.order.weaken _,h.laws.weaken _⟩

def Guards (Γ : Assumptions F) (σ : Fin n → Idx F) :=
  ∀ i, Ref Γ (guard (nm (σ i)))

private def raised (i : Ref Γ (guard (nm x))) :
    Ref (liftHyps .raw Γ) (guard (nm (up x))) :=
  RawCollect.refUp i .raw

private theorem atMember (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 24)
    (small : F.length ≤ 18) (short : Γ.length ≤ 17)
    (g : Ref Γ (guard (nm a))) (i : Ref Γ (guard (nm z)))
    (j : Ref Γ (guard (nm b))) (l : Guards Γ σ)
    (o : Deduction Γ (owner P σ a b) K 20)
    (t : Deduction Γ (total P σ a) K 20) :
    Deduction Γ ((mem z a).imp (answer P σ z b)) K 16280 := by
  let m := mem z a
  let q := Quot.pick z a
  let Δ := q :: liftHyps .raw (m :: Γ)
  have u : Deduction Δ (owner P (up ∘ σ) (up a) (up b)) K 100 := by
    have y := ((o.weaken m).lift .raw).weaken q
    rw [Compose.weaken,rOwner] at y
    exact y.enlarge le_rfl (by decide)
  have v : Deduction Δ (total P (up ∘ σ) (up a)) K 100 := by
    have y := ((t.weaken m).lift .raw).weaken q
    rw [Compose.weaken,rTotal] at y
    exact y.enlarge le_rfl (by decide)
  have w : RawSeparate.Live Δ (Fin.cases (up b) (up ∘ σ)) := by
    refine Fin.cases ?_ ?_
    · have r : Ref Δ (guard (nm (up b))) := .there (raised (.there j))
      exact (Deduction.hyp r).enlarge (by decide) le_rfl
    · intro k
      have r : Ref Δ (guard (nm (up (σ k)))) := .there (raised (.there (l k)))
      exact (Deduction.hyp r).enlarge (by decide) le_rfl
  have r := representative p ((h.weaken m).push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [q,m,liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised (.there g))) (.there (raised (.there i))) w (x:=.here) .here u v
  have y : Deduction Δ ((answer P σ z b).weakenFree Kind.raw) K 16275 := by
    rw [Compose.weaken,rAnswer]
    exact r
  have a' : Deduction (m :: Γ) (mem z a) 0 0 := .hyp .here
  rw [memOpen] at a'
  apply (a'.exE (q:=answer P σ z b) (b:=Quot.pick z a) y).intro.enlarge _ le_rfl
  have a₀ := pickRank z a
  have a₁ := answerRank p σ z b
  have a₂ := memRank z a
  simp only [m,formulaRank,K]; omega

private theorem boundedAt (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 22)
    (small : F.length ≤ 17) (short : Γ.length ≤ 16)
    (g : Ref Γ (guard (nm a))) (j : Ref Γ (guard (nm b))) (l : Guards Γ σ)
    (o : Deduction Γ (owner P σ a b) K 10)
    (t : Deduction Γ (total P σ a) K 10) :
    Deduction Γ (bounded P σ a b) K 16282 := by
  have u : Deduction (Quot.Input.add Γ) (owner P (up ∘ σ) (up a) (up b)) K 20 := by
    have y := (o.lift .raw).weaken (guard top)
    rw [Compose.weaken,rOwner] at y
    exact y.enlarge le_rfl (by decide)
  have v : Deduction (Quot.Input.add Γ) (total P (up ∘ σ) (up a)) K 20 := by
    have y := (t.lift .raw).weaken (guard top)
    rw [Compose.weaken,rTotal] at y
    exact y.enlarge le_rfl (by decide)
  have r := atMember p h.add (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [Quot.Input.add,liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised g)) (z:=.here) .here (.there (raised j))
    (fun k => .there (raised (l k))) u v
  apply r.intro.allI.enlarge _ le_rfl
  have u := memRank .here (up a)
  have v := answerRank p (fun k => up (σ k)) .here (up b)
  simp only [formulaRank,guardRank,K]; omega

private theorem useClaim (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 21)
    (small : F.length ≤ 17) (short : Γ.length ≤ 15)
    (g : Ref Γ (guard (nm a))) (l : Guards Γ σ)
    (r : Deduction Γ ((guard (nm b)).conj (owner P σ a b)) 0 0)
    (t : Deduction Γ (total P σ a) K 2) :
    Deduction Γ (bounded P σ a b) K 16284 := by
  have u := ownerRank p σ a b
  have o : Deduction (guard (nm b) :: Γ) (owner P σ a b) K 10 := by
    apply (r.right.weaken _).enlarge _ (by decide)
    simp only [K,formulaRank,guardRank]; omega
  have y := boundedAt p (h.weaken (guard (nm b))) (by omega) small
    (by rw [List.length_cons]; omega) (.there g) .here (fun k => .there (l k))
    o ((t.weaken _).enlarge le_rfl (by decide))
  apply (r.left.cut y).enlarge _ le_rfl
  have v := boundedRank p σ a b
  simp only [K,formulaRank,guardRank]; omega

theorem collect (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 10)
    (small : F.length ≤ 16) (short : Γ.length ≤ 13)
    (g : Ref Γ (guard (nm a))) (l : Guards Γ σ) :
    Deduction Γ (collection P σ a) K 16293 := by
  let t := total P σ a
  let q := claim P σ a
  let Δ := q :: liftHyps .raw (t :: Γ)
  have f : Deduction (t :: Γ) t K 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have u : Deduction Δ (total P (up ∘ σ) (up a)) K 2 := by
    have x := (f.lift .raw).weaken q
    simp only [Compose.weaken,t,rTotal] at x
    exact x
  have w : Deduction Δ ((guard top).conj (owner P (up ∘ σ) (up a) .here)) 0 0 := .hyp .here
  have v := useClaim p ((h.weaken t).push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised (.there g))) (fun i => .there (raised (.there (l i)))) (b:=.here) w u
  have s := boundedRank p (up ∘ σ) (up a) .here
  have z : Deduction Δ (guard top) K 16284 := by
    apply w.left.enlarge _ (by decide)
    have k := ownerRank p (up ∘ σ) (up a) .here
    simp only [K,formulaRank,guardRank]; omega
  have y := RawSeparate.fresh (s.trans (by decide)) z v
  have a₀ := (literal p h e (small.trans (by decide)) (short.trans (by decide)) σ a).weaken t
  unfold promise at a₀
  apply (a₀.exE (q:=quantified (bounded P (up ∘ σ) (up a) .here)) y).intro.enlarge _ le_rfl
  have k := claimRank p σ a
  have r := totalRank p σ a
  simp only [t,K,quantified,formulaRank,formulaRank_all,guardRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionCollect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionClose
section


/-! # Four and five parameter closures of Collection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open Atoms.Equation (allIn forEach closeFour closeFive)
open VonNeumannArithmetic (ex)
open SetArithmetic (rename)

def sentenceAt (i : Fin n) (P : HF.Formula (n+2)) : HF.Formula n :=
  (allIn i (ex P)).imp (ex (forEach i.succ 0 (rename (omitBound n) P)))

theorem interpret (i : Fin n) (P : HF.Formula (n+2)) (σ : Fin n → Idx F) :
    ambient (sentenceAt i P) (nm ∘ σ) = collection P σ (σ i) := by
  let v := nm ∘ σ
  let consequent : Form (.raw :: .raw :: .raw :: F) → Form F := fun q =>
    quantified (((guard top).imp ((mem .here (up (up (σ i)))).imp
      (quantified (both (mem .here (up (up .here))) q)))).forallFreeTop Kind.raw)
  let antecedent : Form (.raw :: .raw :: F) → Form F := fun q =>
    ((guard top).imp ((mem .here (up (σ i))).imp (quantified q))).forallFreeTop Kind.raw
  change (antecedent (ambient P (extend (extend v)))).imp
    (consequent (ambient (rename (omitBound n) P) (extend (extend (extend v))))) = _
  rw [Local.ambientRename]
  have g : extend (extend v) = Fin.cases (nm .here) (Fin.cases (nm (up .here))
      (nm ∘ up ∘ up ∘ σ)) := funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have h : extend (extend (extend v)) ∘ omitBound n =
      Fin.cases (nm .here) (Fin.cases (nm (up .here)) (nm ∘ up ∘ up ∘ up ∘ σ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [h,g]
  rfl

def more (σ : Fin n → Idx F) : Fin (n+1) → Idx (.raw :: F) :=
  Fin.cases .here (up ∘ σ)

def moreGuards (l : Guards Γ σ) : Guards (Quot.Input.add Γ) (more σ) := by
  refine Fin.cases ?_ ?_
  · exact .here
  · intro j
    have h := l j
    have r : Ref (liftHyps .raw Γ) ((guard (nm (σ j))).weakenFree Kind.raw) := by
      clear l
      generalize guard (nm (σ j)) = u at h ⊢
      induction h with
      | here => exact .here
      | there _ ih => exact .there ih
    exact .there r

def none : Fin 0 → Idx Uniform.inputScope := Fin.elim0

def noneGuards : Guards context none := fun i => i.elim0

private theorem push {q : HF.Formula (n+1)}
    (r : depth q ≤ 115)
    (a : Deduction (Quot.Input.add Γ) (ambient q (nm ∘ more σ)) K d) :
    Deduction Γ (ambient (.all q) (nm ∘ σ)) K (d+2) := by
  change Deduction Γ (((guard top).imp (ambient q (extend (nm ∘ σ)))).forallFreeTop Kind.raw) _ _
  rw [show extend (nm ∘ σ) = nm ∘ more σ from funext (Fin.cases rfl fun _ => rfl)]
  apply a.intro.allI.enlarge _ le_rfl
  have q := ambientCost q (nm ∘ more σ)
  simp only [K,formulaRank,guardRank]; omega

theorem sentenceDepth (p : depth P ≤ 90) (i : Fin n) : depth (sentenceAt i P) ≤ 105 := by
  simp only [sentenceAt,Atoms.Equation.forEachDepth,allIn,depth,GraphKit.depth_rename,
    GraphKit.depth_ex]; omega

theorem atFour {P : HF.Formula 6} (p : depth P ≤ 90) :
    Deduction context (ambient (closeFour (sentenceAt 0 P)) Fin.elim0) K 16301 := by
  let i : Fin 4 := 0
  let v := more (more (more (more none)))
  have h := inputs.add.add.add.add
  have g := moreGuards (moreGuards (moreGuards (moreGuards noneGuards)))
  have j := collect p h (by decide) (by decide) (by decide) (g i) g
  rw [← interpret i P v] at j
  have u := sentenceDepth p i
  have a := push (σ:=more (more (more none))) (u.trans (by decide)) j
  have b := push (σ:=more (more none)) (by rw [depth]; omega) a
  have c := push (σ:=more none) (by simp only [depth]; omega) b
  have d := push (σ:=none) (by simp only [depth]; omega) c
  rw [show nm ∘ none = Fin.elim0 from funext (fun i => i.elim0)] at d
  exact d

theorem atFive {P : HF.Formula 7} (p : depth P ≤ 90) :
    Deduction context (ambient (closeFive (sentenceAt 0 P)) Fin.elim0) K 16303 := by
  let i : Fin 5 := 0
  let v := more (more (more (more (more none))))
  have h := inputs.add.add.add.add.add
  have g := moreGuards (moreGuards (moreGuards (moreGuards (moreGuards noneGuards))))
  have j := collect p h (by decide) (by decide) (by decide) (g i) g
  rw [← interpret i P v] at j
  have u := sentenceDepth p i
  have a := push (σ:=more (more (more (more none)))) (u.trans (by decide)) j
  have b := push (σ:=more (more (more none))) (by rw [depth]; omega) a
  have c := push (σ:=more (more none)) (by simp only [depth]; omega) b
  have d := push (σ:=more none) (by simp only [depth]; omega) c
  have e := push (σ:=none) (by simp only [depth]; omega) d
  rw [show nm ∘ none = Fin.elim0 from funext (fun i => i.elim0)] at e
  exact e

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionRename
section


/-! # Renaming the three Collection matrices through the output binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open LaverWA0
open CodeInduction
open Atoms.Equation (cell conditional forEach renCert)
open Force (Site)
open SetArithmetic (rename)
open VonNeumannArithmetic (ex)
open private Line.rename_comp from Hub.ClassCost
variable {n m : Nat} {w : Site n} {s D u W : Fin n}

private def under (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ f)

private theorem renEx (f : Fin n → Fin m) (P : HF.Formula (n+1)) :
    rename f (ex P) = ex (rename (under f) P) := rfl

private theorem renCond (f : Fin n → Fin m) (P : HF.Formula (n+1)) :
    rename (under f) (conditional P) = conditional (rename (under f) P) := by
  rw [conditional,rename,conditional,Line.rename_comp,← renEx,Line.rename_comp]
  rfl

private theorem renEach (f : Fin n → Fin m) (A B : Fin n) (P : HF.Formula (n+2)) :
    rename f (forEach A B P) = forEach (f A) (f B) (rename (under (under f)) P) := rfl

private theorem renCell (f : Fin n → Fin m) :
    rename (under (under f)) (cell w s u) = cell (w.map f) (f s) (f u) := by
  rw [cell,renCond,renCert]
  rfl

private theorem renRow (f : Fin n → Fin m) :
    rename f (Atoms.Equation.row w D s u W) =
      Atoms.Equation.row (w.map f) (f D) (f s) (f u) (f W) := by
  rw [Atoms.Equation.row,renEach,renCell]
  rfl

private theorem renBlock (f : Fin n → Fin m) :
    rename f (Atoms.Equation.block w D s W) =
      Atoms.Equation.block (w.map f) (f D) (f s) (f W) := by
  rw [Atoms.Equation.block,renEach,renRow]
  rfl

theorem insertBound (w : Site n) (s u : Fin n) :
    rename (omitBound n) (cell w s u) = cell (w.map Fin.succ) s.succ u.succ := by
  rw [show omitBound n = under (under Fin.succ) from
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)),renCell]

theorem rowBound (w : Site (n+2)) (D s : Fin (n+2)) :
    rename (omitBound n) (Atoms.Equation.row w D s 1 0) =
      Atoms.Equation.row (w.map (omitBound n)) (omitBound n D) (omitBound n s) 1 0 :=
  renRow _

theorem blockBound (w : Site (n+2)) (D : Fin (n+2)) :
    rename (omitBound n) (Atoms.Equation.block w D 1 0) =
      Atoms.Equation.block (w.map (omitBound n)) (omitBound n D) 1 0 :=
  renBlock _

end Q5Bounds.Frontend.SetProof.RawCollect
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionRename

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection
section


/-! # All three Collection instances in the verifier background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Atoms.Equation (cell row block atV atU atS closeFour closeFive Instances)
open Force (K)

namespace RawCollect

private def innerP := cell (n:=5) ⟨3,4,4⟩ 2 1
private def middleP := Atoms.Equation.row (n:=7) ⟨5,6,6⟩ 4 3 1 0
private def outerP := Atoms.Equation.block (n:=6) ⟨4,5,5⟩ 3 1 0

private theorem innerEq : atV = sentenceAt 0 innerP := by
  rw [sentenceAt,innerP,insertBound]; rfl
private theorem middleEq : atU = sentenceAt 0 middleP := by
  rw [sentenceAt,middleP,rowBound]; rfl
private theorem outerEq : atS = sentenceAt 0 outerP := by
  rw [sentenceAt,outerP,blockBound]; rfl

theorem innerAtSetup : Deduction start (Line.read (closeFive atV) Fin.elim0) K 16313 := by
  rw [innerEq]
  exact closedAtSetup (atFive (P:=innerP) ((Atoms.Equation.cellDepth ..).trans (by decide)))

theorem middleAtSetup : Deduction start (Line.read (closeFive atU) Fin.elim0) K 16313 := by
  rw [middleEq]
  exact closedAtSetup (atFive (P:=middleP) ((Atoms.Equation.rowDepth ..).trans (by decide)))

theorem outerAtSetup : Deduction start (Line.read (closeFour atS) Fin.elim0) K 16311 := by
  rw [outerEq]
  exact closedAtSetup (atFour (P:=outerP) ((Atoms.Equation.blockDepth ..).trans (by decide)))

end RawCollect

def withCollection (Ω : List (HF.Formula 1)) :=
  closedAtInput (closeFive atV) :: closedAtInput (closeFive atU) ::
  closedAtInput (closeFour atS) :: Ω

variable {Ω : List (HF.Formula 1)}

theorem Background.withCollection (h : Background Ω) : Background (SetProof.withCollection Ω) := by
  have s := h.consClosed RawCollect.outerAtSetup le_rfl (by decide)
  have u := s.consClosed RawCollect.middleAtSetup le_rfl (by decide)
  exact u.consClosed RawCollect.innerAtSetup le_rfl (by decide)

theorem collectionInputs (Ω : List (HF.Formula 1)) : Instances (withCollection Ω) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _))⟩

theorem collectionKept {p : HF.Formula 1} (h : p ∈ Ω) : p ∈ withCollection Ω :=
  .tail _ (.tail _ (.tail _ h))

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic
section


/-! # Bounded set proofs under newly introduced conditions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

variable {P : HF.Formula (n+1)} {l : Nat}

structure Hit (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ p d
  size : depth p ≤ 430

theorem Hit.left (a : Hit Γ (andF p q) d) : Hit Γ p (d+24) := by
  have r := a.size
  refine ⟨a.pf.left (fits r),?_⟩
  rw [depth_and] at r
  omega

theorem Hit.right (a : Hit Γ (andF p q) d) : Hit Γ q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right (fits r),?_⟩
  rw [depth_and] at r
  omega

theorem Hit.fresh (a : Hit Γ (.all P) d) :
    Hit (Γ.map (rename Fin.succ)) P (d+2) := by
  have r := a.size
  refine ⟨a.pf.fresh.enlarge (max_le le_rfl (fits r)) le_rfl,?_⟩
  rw [depth] at r
  omega

theorem Hit.atSlot (a : Hit Γ (.all P) d) (x : Fin n) :
    Hit Γ (rename (SetProof.atSlot x) P) (d+2) := by
  have r := a.size
  refine ⟨(a.pf.allE x).enlarge (max_le le_rfl (fits r)) le_rfl,?_⟩
  rw [depth_rename]
  rw [depth] at r
  omega

theorem Hit.ap (a : Hit Γ (p.imp q) d) (u : Pf Γ p e) : Hit Γ q (max d e+1) := by
  have r := a.size
  refine ⟨Force.ap a.pf u,?_⟩
  rw [depth] at r
  omega

theorem Hit.under (a : Hit Γ p d) (q : HF.Formula n) : Hit (q :: Γ) p d :=
  ⟨extra _ a.pf,a.size⟩

theorem Hit.map (a : Hit Γ p d) (h : Force.extend σ Γ Δ) : Hit Δ (rename σ p) d :=
  ⟨Force.carry h a.pf,(depth_rename _ _).le.trans a.size⟩

def Goal (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  depth p ≤ 430 → Pf Γ p d

theorem done (a : Pf Γ p d) : Goal Γ p d := fun _ => a

theorem Goal.leftRight (a : Goal Γ p d) (b : Goal Γ q e) :
    Goal Γ (andF p q) (max d e+24) := by
  intro r
  have h := r
  rw [depth_and] at h
  exact (a (by omega)).andI (b (by omega)) (fits r)

theorem Goal.imp (a : Goal (p :: Γ) q d) : Goal Γ (p.imp q) (d+2) := by
  intro r
  have h := r
  rw [depth] at h
  exact (a (by omega)).impI.enlarge (max_le le_rfl (fits r)) le_rfl

theorem Goal.all (a : Goal (Γ.map (rename Fin.succ)) P d) : Goal Γ (.all P) (d+4) := by
  intro r
  have h := r
  rw [depth] at h
  exact (a (by omega)).allI.enlarge (max_le le_rfl (fits r)) le_rfl

theorem Goal.witness (x : Fin n) (a : Goal Γ (rename (SetProof.atSlot x) P) d) :
    Goal Γ (ex P) (d+12) := by
  intro r
  have h := r
  rw [depth_ex] at h
  exact Deriv.exI x (a (by rw [depth_rename]; omega)) (fits r)

theorem Goal.raise (a : Goal Γ p d) (h : d ≤ e) : Goal Γ p e := fun r => pad (a r) h

theorem Hit.elim (a : Hit Γ (ex P) d)
    (b : Goal (P :: Γ.map (rename Fin.succ)) (rename Fin.succ p) e) :
    Goal Γ p (max d e+48) := by
  intro r
  exact a.pf.exE (b ((depth_rename _ _).le.trans r)) (room a.size) (room r)

theorem small {l : Nat} (h : depth p ≤ l) (b : l ≤ 430 := by decide) :
    depth p ≤ 430 := h.trans b

theorem source {P : HF.Formula 0} {k : Nat} (a : closedAtInput P ∈ Ω) :
    closed (k+1) P ∈ base k Ω := by
  have u : rename (fun _ => Fin.last k) (closedAtInput P) ∈ base k Ω :=
    List.mem_map_of_mem a
  rw [closedAtInput,Line.rename_comp,show ((fun _ : Fin 1 => Fin.last k) ∘
      (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 from funext fun i => i.elim0] at u
  exact u

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeSyntax
section


/-! # Substitution for levels, restrictions, and fixed-history induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open private Order.cut Order.level Order.coord from Hub.CodeSetOrderSyntax

def test (g x t r : Fin n) :=
  ex (andF (cutF x.succ t.succ 0) (tripleF g.succ t.succ r.succ 0))

def raw (x : Fin n) := rename (fun _ => x) rawF

def prior (s g : Fin n) :=
  HF.Formula.all (.imp (.mem 0 s.succ) (atStage 0 g.succ))

def equation (g t x y : Fin n) := iffF (tripleF g t x y) (stepF g t x y)

def rows (g t : Fin n) :=
  HF.Formula.all (.all (equation g.succ.succ t.succ.succ 1 0))

theorem renLevel (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (level s u) = level (σ s) (σ u) := by
  rw [level,Line.rename_comp,SetArithmetic.two_map]
  rfl

theorem renIn (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (inLevelF x s) = inLevelF (σ x) (σ s) := Order.level ..

theorem renCoord (σ : Fin n → Fin m) (t : Fin n) :
    rename σ (coordinateF t) = coordinateF (σ t) := Order.coord ..

theorem renReg (σ : Fin n → Fin m) (t : Fin n) :
    rename σ (regularF t) = regularF (σ t) := by
  rw [regularF,Line.rename_comp]
  rfl

theorem renCut (σ : Fin n → Fin m) (x s t : Fin n) :
    rename σ (cutF x s t) = cutF (σ x) (σ s) (σ t) := Order.cut ..

theorem renRaw (σ : Fin n → Fin m) (x : Fin n) :
    rename σ (raw x) = raw (σ x) := by
  rw [raw,Line.rename_comp]
  rfl

theorem renTriple (σ : Fin n → Fin m) (g t x y : Fin n) :
    rename σ (tripleF g t x y) = tripleF (σ g) (σ t) (σ x) (σ y) := rfl

theorem renTest (σ : Fin n → Fin m) (g x t r : Fin n) :
    rename σ (test g x t r) = test (σ g) (σ x) (σ t) (σ r) := by
  rw [test,Line.rename_ex,Line.rename_and,renCut,renTriple]
  rfl

theorem renCons (σ : Fin n → Fin m) (g x y t r : Fin n) :
    rename σ (consistentF g x y t r) = consistentF (σ g) (σ x) (σ y) (σ t) (σ r) := rfl

theorem renEquation (σ : Fin n → Fin m) (g t x y : Fin n) :
    rename σ (equation g t x y) = equation (σ g) (σ t) (σ x) (σ y) := by
  simp only [equation,iffF,Line.rename_and,rename,renTriple,renameStep]

theorem renRows (σ : Fin n → Fin m) (g t : Fin n) :
    rename σ (rows g t) = rows (σ g) (σ t) := by
  simp only [rows,rename,renEquation]
  rfl

theorem renChain (σ : Fin n → Fin m) (g s x y z : Fin n) :
    rename σ (chain g s x y z) = chain (σ g) (σ s) (σ x) (σ y) (σ z) := by
  simp only [chain,rename,renameStep]

theorem renStage (σ : Fin n → Fin m) (s g : Fin n) :
    rename σ (atStage s g) = atStage (σ s) (σ g) := by
  simp only [atStage,allChains,rename,renReg,renameHistory,renChain]
  rfl

theorem renPrior (σ : Fin n → Fin m) (s g : Fin n) :
    rename σ (prior s g) = prior (σ s) (σ g) := by
  simp only [prior,rename,renStage]
  rfl

theorem renBounded (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (bounded x s) = bounded (σ x) (σ s) := by
  simp only [bounded,rename,renIn]
  rfl

theorem renLower (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (lowerBound x s) = lowerBound (σ x) (σ s) := by
  simp only [lowerBound,Line.rename_ex,Line.rename_and,rename,renBounded]
  rfl

theorem renLaw (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (levelLaw s u) = levelLaw (σ s) (σ u) := by
  simp only [levelLaw,iffF,Line.rename_and,rename,renLower]
  rfl

theorem renLevelAt (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (levelAt s) = levelAt (σ s) := by
  simp only [levelAt,rename,renLevel,renLaw]
  rfl

theorem depthTest (g x t r : Fin n) : depth (test g x t r) ≤ 80 := by
  have a := dep_cut x.succ t.succ 0
  have b := dep_triple g.succ t.succ r.succ 0
  simp only [test,depth_ex,depth_and]
  omega

theorem depthRaw (x : Fin n) : depth (raw x) ≤ 300 :=
  (depth_rename _ _).le.trans dep_raw

theorem depthPrior (s g : Fin n) : depth (prior s g) ≤ 354 := by
  have a := stageDepth 0 g.succ
  simp only [prior,depth]
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeCore
section


/-! # Inputs retained under the open comparison arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

/-- The auxiliary calculations use ordinary equality, intersection,
and the conclusion of induction on the level computation predicate. -/
structure Ground (Γ : List (HF.Formula n)) : Prop where
  equality : EqEnv Γ
  meet : closed n intersection ∈ Γ
  levels : Pf Γ (.all (levelAt 0)) (2^100)

theorem Ground.map (h : Ground Γ) (j : Force.extend σ Γ Δ) : Ground Δ := by
  have k := Force.carry j h.levels
  rw [rename,renLevelAt] at k
  exact ⟨h.equality.map j,j _ h.meet,k⟩

theorem Ground.push (h : Ground Γ) (p : HF.Formula n) : Ground (p :: Γ) :=
  ⟨h.equality.push _,.tail _ h.meet,extra _ h.levels⟩

theorem Ground.fresh (h : Ground Γ) : Ground (Γ.map (rename Fin.succ)) :=
  h.map (σ:=Fin.succ) (fun _ j => List.mem_map_of_mem j)

theorem Ground.next (h : Ground Γ) (P : HF.Formula (n+1)) :
    Ground (P :: Γ.map (rename Fin.succ)) := h.map (added P Γ)

theorem up (Γ : List (HF.Formula n)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ i => List.mem_map_of_mem i

/-- The two calculations used at a coordinate in the induction step. -/
structure Restriction : Prop where
  cut : ∀ {n} {Γ : List (HF.Formula n)} {x s t : Fin n}, Ground Γ →
    Pf Γ (inLevelF x s) 24 → Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
    (y : Fin n) → Pf Γ (ex (cutF y.succ t.succ 0)) (2^144)
  lower : ∀ {n} {Γ : List (HF.Formula n)} {g x y s t a b : Fin n}, Ground Γ →
    Pf Γ (regularF s) 0 → Pf Γ (stepF g s x y) 0 → Pf Γ (stepF g s y y) 0 →
    Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
    Pf Γ (cutF x t a) 24 → Pf Γ (cutF y t b) 0 →
    Pf Γ (stepF g t a b) (2^180)

structure Data (Γ : List (HF.Formula n)) (g s x y : Fin n) : Prop extends Ground Γ where
  hyp : Pf Γ (prior s g) 0
  reg : Pf Γ (regularF s) 0
  hist : Pf Γ (history g s) 0
  xy : Pf Γ (stepF g s x y) 0
  yy : Pf Γ (stepF g s y y) 0

theorem Data.map (h : Data Γ g s x y) (j : Force.extend σ Γ Δ) :
    Data Δ (σ g) (σ s) (σ x) (σ y) := by
  have a := Force.carry j h.hyp
  have b := Force.carry j h.reg
  have c := Force.carry j h.hist
  have d := Force.carry j h.xy
  have e := Force.carry j h.yy
  rw [renPrior] at a
  rw [renReg] at b
  rw [renameHistory] at c
  rw [renameStep] at d e
  exact ⟨h.toGround.map j,a,b,c,d,e⟩

structure At (Γ : List (HF.Formula n)) (g s x y t : Fin n) : Prop extends Data Γ g s x y where
  earlier : Pf Γ (.mem t s) 0
  coord : Pf Γ (coordinateF t) 0

theorem At.map (h : At Γ g s x y t) (j : Force.extend σ Γ Δ) :
    At Δ (σ g) (σ s) (σ x) (σ y) (σ t) := by
  have a := Force.carry j h.coord
  rw [renCoord] at a
  exact ⟨h.toData.map j,Force.carry j h.earlier,a⟩

theorem At.next (h : At Γ g s x y t) (P : HF.Formula (n+1)) :
    At (P :: Γ.map (rename Fin.succ)) g.succ s.succ x.succ y.succ t.succ :=
  h.map (added P Γ)

theorem At.regular (h : At Γ g s x y t) : Pf Γ (regularF t) 24 := by
  have k := Hit.mk h.coord (small (dep_coord t))
  rw [GraphKit.Orders.coordinateF,Line.rename_and] at k
  exact k.left.pf

open private Change.transitiveAt from Hub.CodeForceCongruence

theorem At.lowerHistory (h : At Γ g s x y t) : Pf Γ (history g t) 61 := by
  have b : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h.hist,small (histDepth g s)⟩
  have a : Pf Γ (.all (.imp (.mem 0 t.succ) (.mem 0 s.succ))) 51 :=
    ap (((Change.transitiveAt h.reg).allE t).enlarge (of_decide_eq_true rfl) le_rfl) h.earlier
  let p := HF.Formula.mem 0 t.succ
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := ap (extra p (a.fresh.enlarge (of_decide_eq_true rfl) le_rfl)) i
  have r := (b.fresh.under p).ap k
  exact ((done r.pf).imp.all (small (histDepth g t)))

theorem At.row (h : At Γ g s x y t) (r a : Fin n) :
    Hit Γ (equation g t r a) 7 := by
  have b : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h.hist,small (histDepth g s)⟩
  have c := b.atSlot t
  rw [rename,renRows] at c
  have u : Hit Γ (rows g t) 3 := c.ap h.earlier
  have v := u.atSlot r
  rw [rename,renEquation] at v
  have w := v.atSlot a
  rw [renEquation] at w
  exact w

theorem At.chainAt (h : At Γ g s x y t) (r a b : Fin n) :
    Hit Γ (chain g t r a b) 68 := by
  have u := (Hit.mk h.hyp (small (depthPrior s g))).atSlot t
  rw [rename,renStage] at u
  have v : Hit Γ (atStage t g) 3 := u.ap h.earlier
  have e := (v.ap h.regular).ap h.lowerHistory
  have c := e.atSlot r
  rw [rename,rename,renChain] at c
  have d := c.atSlot a
  rw [rename,renChain] at d
  have f := d.atSlot b
  rw [renChain] at f
  exact f

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeCore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel
section


/-! # Using the level predicate at an ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

variable {P : HF.Formula (n+1)} {l : Nat}

theorem Hit.opened (a : Hit Γ (ex P) d) :
    Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
  have r := a.size
  rw [depth_ex] at r
  exact ⟨get List.mem_cons_self,by omega⟩

theorem Hit.pad (a : Hit Γ p d) (h : d ≤ e) : Hit Γ p e :=
  ⟨Force.pad a.pf h,a.size⟩

theorem Hit.assume (a : Hit Γ (p.imp q) d) : Hit (p :: Γ) p 0 := by
  have h := a.size
  rw [depth] at h
  exact ⟨get List.mem_cons_self,by omega⟩

theorem Hit.start (a : Hit Γ (p.imp q) d) : Hit (p :: Γ) q (max d 0+1) :=
  (a.under p).ap a.assume.pf

theorem Hit.push (a : Hit Γ p d) (P : HF.Formula (n+1)) :
    Hit (P :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  a.map (added P Γ)

theorem renOrd (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (ordinalFormula s) = ordinalFormula (σ s) := rfl

theorem ordDepth (s : Fin n) : depth (ordinalFormula s) ≤ 40 := of_decide_eq_true rfl

theorem trans (h : Pf Γ (ordinalFormula s) d) (i : Pf Γ (.mem t s) e)
    (k : Pf Γ (.mem x t) l) : Pf Γ (.mem x s) (max (max d e) l+30) := by
  have a := (Hit.mk h (small (ordDepth ..))).left.atSlot t
  have b : Hit Γ ((HF.Formula.mem t s).imp (sub t s)) (d+26) := a
  have f := (b.ap i).atSlot x
  exact pad (ap f.pf k) (by omega)

theorem ordinalDown (h : Pf Γ (ordinalFormula s) d) (i : Pf Γ (.mem t s) e) :
    Pf Γ (ordinalFormula t) (max d e+104) := by
  have a := (Hit.mk h (small (ordDepth ..))).right
  have b : Hit Γ ((HF.Formula.mem t s).imp (transitiveFormula t)) (d+26) := a.atSlot t
  let p := HF.Formula.mem 0 t.succ
  have j : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := Force.carry (added p Γ) h
  rw [renOrd] at k
  have v := trans k (t:=t.succ) (Force.carry (added p Γ) i) j
  have w := (a.fresh.under p).ap v
  exact pad (((done (b.ap i).pf).leftRight (done w.pf).imp.all)
    (small (ordDepth t))) (by omega)

theorem inOfMem (h : Pf Γ (level s u) d) (i : Pf Γ (.mem x u) e) :
    Pf Γ (inLevelF x s) (max d e+36) := by
  have m : Goal Γ (inLevelF x s) (max d e+36) := by
    apply Goal.witness (P:=andF (level s.succ 0) (.mem x.succ 0)) u
    rw [Line.rename_and,renLevel]
    exact (done h).leftRight (done i)
  exact m (small (dep_in ..))

def uniform (s : Fin n) :=
  HF.Formula.all ((level s.succ 0).imp (levelLaw s.succ 0))

theorem renUniform (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (uniform s) = uniform (σ s) := by
  rw [uniform,rename,rename,renLevel,renLaw]
  rfl

theorem Hit.values (h : Hit Γ (uniform s) d) (a : Pf Γ (level s u) e) :
    Hit Γ (levelLaw s u) (max (d+2) e+1) := by
  have b := h.atSlot u
  rw [rename,renLevel,renLaw] at b
  exact b.ap a

theorem Hit.character (h : Hit Γ (levelLaw s u) d) (x : Fin n) :
    Hit Γ (iffF (.mem x u) (lowerBound x s)) (d+26) := by
  have a := h.right.atSlot x
  simp only [iffF,Line.rename_and,rename,renLower] at a
  exact a

theorem lowerOfIn (h : Hit Γ (uniform s) d) (i : Pf Γ (inLevelF x s) e) :
    Pf Γ (lowerBound x s) (max d e+128) := by
  let P := andF (level s.succ 0) (.mem x.succ 0)
  have a : Hit Γ (ex P) e := ⟨i,small (dep_in ..)⟩
  have b := h.push P
  rw [renUniform] at b
  have q := ((b.values a.opened.left.pf).character x.succ).left.ap a.opened.right.pf
  apply pad (e:=max d e+128) (d:=max e (d+78)+48) _ (by omega)
  refine a.elim (e:=d+78) ?_ (small (lowerDepth x s))
  rw [renLower]
  exact (done q.pf).raise (by omega)

theorem memOfIn (h : Hit Γ (uniform s) d) (a : Pf Γ (level s u) l)
    (i : Pf Γ (inLevelF x s) e) : Pf Γ (.mem x u) (max (max d l) e+130) := by
  have k := (h.values a).character x
  exact pad (ap k.right.pf (lowerOfIn h i)) (by omega)

theorem Ground.uniformAt (h : Ground Γ) (a : Pf Γ (ordinalFormula s) d) :
    Hit Γ (uniform s) (max (2^100+2) d+1) := by
  have z := levelAtDepth (0 : Fin (n+1))
  have m := (Hit.mk h.levels (by rw [depth]; omega)).atSlot s
  rw [renLevelAt] at m
  exact m.ap a

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeGraph
section


/-! # Opening a hierarchy computation at its graph nodes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def powers (u v : Fin n) :=
  HF.Formula.all ((sub 0 v.succ).imp (.mem 0 u.succ))

def covers (g t u : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (powers u.succ 0))

def subsetAt (g t x : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (sub x.succ 0))

def reason (g s x : Fin n) :=
  ex (andF (.mem 0 s.succ) (subsetAt g.succ 0 x.succ))

def node (g s u : Fin n) :=
  andF (.all (.imp (.mem 0 u.succ) (reason g.succ s.succ 0)))
    (.all (.imp (.mem 0 s.succ) (covers g.succ 0 u.succ)))

def good (g : Fin n) :=
  HF.Formula.all (.all ((entry g.succ.succ 1 0).imp (node g.succ.succ 1 0)))

def record (g s u : Fin n) := andF (good g) (entry g s u)

theorem renSub (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (sub s u) = sub (σ s) (σ u) := rfl

theorem renGood (σ : Fin n → Fin m) (g : Fin n) :
    rename σ (good g) = good (σ g) := rfl

theorem renNode (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (node g s u) = node (σ g) (σ s) (σ u) := rfl

theorem renEntry (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (entry g s u) = entry (σ g) (σ s) (σ u) := rfl

theorem levelEq (s u : Fin n) : level s u = ex (record 0 s.succ u.succ) := by
  rw [level,GraphKit.levelFormula,GraphKit.computation,Line.rename_comp,
    SetArithmetic.two_map,Q5Bounds.Theory.StructuralRecursion.template,Line.rename_ex,
    Line.rename_and,renEntry]
  rfl

theorem Hit.graph (h : Hit Γ (level s u) d) :
    Hit Γ (ex (record 0 s.succ u.succ)) d := by
  rw [← levelEq]
  exact h

theorem levelOf (h : Hit Γ (good g) d) (a : Pf Γ (entry g s u) e) :
    Pf Γ (level s u) (max d e+36) := by
  have w : Goal Γ (ex (record 0 s.succ u.succ)) (max d e+36) := by
    apply Goal.witness (P:=record 0 s.succ u.succ) g
    rw [record,Line.rename_and,renGood,renEntry]
    exact (done h.pf).leftRight (done a)
  rw [←levelEq] at w
  exact w (small (levelDepth ..))

theorem Hit.rowAt (h : Hit Γ (good g) d) (a : Pf Γ (entry g s u) e) :
    Hit Γ (node g s u) (max (d+4) e+1) := by
  have b := h.atSlot s
  rw [rename,rename,renEntry,renNode] at b
  have c := b.atSlot u
  rw [rename,renEntry,renNode] at c
  exact c.ap a

theorem Hit.cover (h : Hit Γ (node g s u) d) (a : Pf Γ (.mem t s) e) :
    Hit Γ (covers g t u) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem t s).imp (covers g t u)) (d+26) := h.right.atSlot t
  exact b.ap a

theorem Hit.justify (h : Hit Γ (node g s u) d) (a : Pf Γ (.mem x u) e) :
    Hit Γ (reason g s x) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem x u).imp (reason g s x)) (d+26) := h.left.atSlot x
  exact b.ap a

theorem levelBelow (h : Pf Γ (level s u) d) (a : Pf Γ (.mem t s) e) :
    Pf Γ (ex (level t.succ 0)) (max d e+224) := by
  have w := (Hit.mk h (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) a)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have l : depth (ex (level t.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have m := levelDepth t.succ 0
    omega
  apply pad (d:=max d (e+176)+48) _ (by omega)
  refine w.elim (e:=e+176) ?_ l
  rw [Line.rename_ex,renLevel]
  apply Goal.raise (d:=max (max 55 e+1) 72+48) _ (by omega)
  refine c.elim (e:=72) ?_
  rw [Line.rename_ex,renLevel]
  apply Goal.witness (P:=level t.succ.succ.succ 0) 0
  rw [renLevel]
  exact done k

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeCoverage
section


/-! # Coverage and justification in the hierarchy computation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def earlier (s : Fin n) := HF.Formula.all (.imp (.mem 0 s.succ) (levelAt 0))

structure Calc (Γ : List (HF.Formula n)) (g s u : Fin n) : Prop where
  ih : Pf Γ (earlier s) 0
  ord : Pf Γ (ordinalFormula s) 0
  recd : Hit Γ (record g s u) 0

theorem Calc.next (k : Calc Γ g s u) (P : HF.Formula (n+1)) :
    Calc (P :: Γ.map (rename Fin.succ)) g.succ s.succ u.succ := by
  have a := Force.carry (added P Γ) k.ih
  rw [earlier,rename,rename,renLevelAt] at a
  exact ⟨a,Force.carry (added P Γ) k.ord,k.recd.push P⟩

theorem Calc.row (k : Calc Γ g s u) : Hit Γ (node g s u) 29 :=
  k.recd.left.rowAt k.recd.right.pf

theorem Calc.before (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 24) :
    Hit Γ (uniform t) 129 := by
  have z := levelAtDepth (0 : Fin (n+1))
  have b := (Hit.mk k.ih (by simp only [earlier,depth]; omega)).atSlot t
  rw [rename,renLevelAt] at b
  exact (b.ap a).ap (ordinalDown k.ord a)

theorem Calc.subset (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 0) :
    Pf Γ (.mem t u) 206 := by
  let P := andF (entry g.succ t.succ 0) (powers u.succ 0)
  have c := k.row.cover a
  have i := (k.recd.left.push P)
  rw [renGood] at i
  have f := levelOf i c.opened.left.pf
  have e := (k.before (pad a (by decide : 0 ≤ 24))).push P
  rw [renUniform] at e
  have b := (e.values f).left
  have j := c.opened.right.atSlot t.succ
  have x := ap j.pf b.pf
  exact c.elim (p:=.mem t u) (done (pad x (by decide : 157 ≤ 158))) (of_decide_eq_true rfl)

theorem subsetOfBounded (h : Hit Γ (uniform t) 129) (a : Pf Γ (level t v) 60)
    (i : Hit Γ (bounded x t) 24) : Pf Γ (sub x v) 266 := by
  let p := HF.Formula.mem 0 x.succ
  have b := h.push p
  have f := Force.carry (added p Γ) a
  rw [renUniform] at b
  rw [renLevel] at f
  have m := memOfIn b f i.fresh.start.pf
  exact pad ((done m).imp.all (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem Calc.ofBound (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 24)
    (i : Hit Γ (bounded x t) 24) : Pf Γ (.mem x u) 315 := by
  let P := andF (entry g.succ t.succ 0) (powers u.succ 0)
  have c := k.row.cover a
  have l := k.recd.left.push P
  rw [renGood] at l
  have e := (k.before a).push P
  rw [renUniform] at e
  have j := i.push P
  rw [renBounded] at j
  have m := subsetOfBounded e (levelOf l c.opened.left.pf) j
  have b := ap (c.opened.right.atSlot x.succ).pf m
  exact c.elim (p:=.mem x u) (done b) (of_decide_eq_true rfl)

theorem Calc.ofLower (k : Calc Γ g s u) (h : Hit Γ (lowerBound x s) 0) :
    Pf Γ (.mem x u) 363 := by
  let P := andF (.mem 0 s.succ) (bounded x.succ 0)
  have a := (k.next P).ofBound h.opened.left.pf h.opened.right
  exact h.elim (p:=.mem x u) (done a) (of_decide_eq_true rfl)

theorem boundedOfSub (a : Pf Γ (level t v) 60) (i : Hit Γ (sub x v) 24) :
    Pf Γ (bounded x t) 102 := by
  let p := HF.Formula.mem 0 x.succ
  have f := Force.carry (added p Γ) a
  rw [renLevel] at f
  have m := inOfMem f i.fresh.start.pf
  exact (done m).imp.all (small (boundedDepth x t))

theorem Hit.bounded (h : Hit Γ (good g) 24) (i : Hit Γ (subsetAt g t x) 24) :
    Pf Γ (Compose.bounded x t) 150 := by
  let P := andF (entry g.succ t.succ 0) (sub x.succ 0)
  have b := h.push P
  rw [renGood] at b
  have m := boundedOfSub (levelOf b i.opened.left.pf) i.opened.right
  refine i.elim (e:=102) ?_ (small (boundedDepth x t))
  rw [renBounded]
  exact done m

theorem lowerOfBound (a : Pf Γ (.mem t s) d) (b : Pf Γ (bounded x t) e) :
    Pf Γ (lowerBound x s) (max d e+36) := by
  have w : Goal Γ (lowerBound x s) (max d e+36) := by
    apply Goal.witness (P:=andF (.mem 0 s.succ) (bounded x.succ 0)) t
    rw [Line.rename_and,renBounded]
    exact (done a).leftRight (done b)
  exact w (small (lowerDepth x s))

theorem Calc.toLower (k : Calc Γ g s u) (a : Pf Γ (.mem x u) 0) :
    Pf Γ (lowerBound x s) 234 := by
  let P := andF (.mem 0 s.succ) (subsetAt g.succ 0 x.succ)
  have j := k.row.justify a
  have h := k.recd.left.push P
  rw [renGood] at h
  have r := lowerOfBound j.opened.left.pf (h.bounded j.opened.right)
  refine j.elim (e:=186) ?_ (small (lowerDepth x s))
  rw [renLower]
  exact done r

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeCoverage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute
section


/-! # The hierarchy calculation by ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

theorem Calc.push (k : Calc Γ g s u) (p : HF.Formula n) : Calc (p :: Γ) g s u :=
  ⟨extra _ k.ih,extra _ k.ord,k.recd.under p⟩

theorem Calc.full (k : Calc Γ g s u) : Pf Γ (levelLaw s u) 417 := by
  let p := HF.Formula.mem 0 s.succ
  have a := (k.next p).subset (t:=0) (get List.mem_cons_self)
  let q := HF.Formula.mem 0 u.succ
  let r := lowerBound 0 s.succ
  have b := (k.next q).toLower (x:=0) (get List.mem_cons_self)
  have f : Calc (Γ.map (rename Fin.succ)) g.succ s.succ u.succ := by
    have i := Force.carry (up Γ) k.ih
    rw [earlier,rename,rename,renLevelAt] at i
    exact ⟨i,Force.carry (up Γ) k.ord,k.recd.map (up Γ)⟩
  have c := (f.push r).ofLower (x:=0) ⟨get List.mem_cons_self,small (lowerDepth ..)⟩
  have h := (done a).imp.all.leftRight ((done b).imp.leftRight (done c).imp).all
  exact h (small (levelLawDepth s u))

theorem computed (ih : Pf Γ (earlier s) 0) (ord : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (level s u) 0) : Pf Γ (levelLaw s u) 465 := by
  have a := (Hit.mk h (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have i := Force.carry (added P Γ) ih
  rw [earlier,rename,rename,renLevelAt] at i
  have k : Calc (P :: Γ.map (rename Fin.succ)) 0 s.succ u.succ :=
    ⟨i,Force.carry (added P Γ) ord,a.opened⟩
  refine a.elim (e:=417) ?_ (small (levelLawDepth s u))
  rw [renLaw]
  exact done k.full

theorem progressQ (Γ : List (HF.Formula n)) :
    Pf Γ (.all (.imp (earlier 0) (levelAt 0))) 479 := by
  let i := earlier (0 : Fin (n+1))
  let o := ordinalFormula (0 : Fin (n+1))
  let Δ := o :: i :: Γ.map (rename Fin.succ)
  let P := level (Fin.succ (0 : Fin (n+1))) 0
  have a : Pf Δ i 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Δ o 0 := get List.mem_cons_self
  have c := Force.carry (added P Δ) a
  rw [show i = earlier 0 from rfl,earlier,rename,rename,renLevelAt] at c
  have r := computed (s:=1) (u:=0) c (Force.carry (added P Δ) b) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (earlier 0) (levelAt 0))) 479 := (done r).imp.all.imp.imp.all
  have j := levelAtDepth (0 : Fin (n+1))
  have k := levelAtDepth (0 : Fin (n+2))
  exact q (by simp only [earlier,depth]; omega)

theorem levelsOf (h : closed n (close (inductionF Q)) ∈ Γ) :
    Pf Γ (.all (levelAt 0)) (2^100) := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renLevelAt] at a
  have z : Pf Γ ((HF.Formula.all (.imp (earlier 0) (levelAt 0))).imp (.all (levelAt 0))) 0 := a
  exact pad (ap z (progressQ Γ)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeStep
section


/-! # Step projections and pointwise consistency -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def clause (g s x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) (.imp (coordinateF 0) (.all
    (.imp (test g.succ.succ x.succ.succ 1 0)
      (consistentF g.succ.succ x.succ.succ y.succ.succ 1 0)))))

theorem unpack (k : Pf Γ (stepF g s x y) d) :
    Hit Γ (andF (inLevelF x s)
      (andF (inLevelF y s) (andF (raw x) (clause g s x y)))) d :=
  ⟨k,small (dep_step g s x y)⟩

theorem evalAt (k : Pf Γ (stepF g s x y) d)
    (i : Pf Γ (.mem t s) 0) (c : Pf Γ (coordinateF t) 0) (b : Pf Γ (test g x t r) e) :
    Pf Γ (consistentF g x y t r) (max d e + 80) := by
  have a := (unpack k).right.right.right.atSlot t
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap c).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by omega)

theorem build (ix : Pf Γ (inLevelF x s) d) (iy : Pf Γ (inLevelF y s) d)
    (r : Pf Γ (raw x) d)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}, Force.extend σ Γ Δ →
      ∀ t u, Pf Δ (.mem t (σ s)) 0 → Pf Δ (coordinateF t) 0 →
      Pf Δ (test (σ g) (σ x) t u) 0 → Pf Δ (consistentF (σ g) (σ x) (σ y) t u) d) :
    Pf Γ (stepF g s x y) (d+86) := by
  let p := HF.Formula.mem 0 s.succ
  let q := coordinateF (0 : Fin (n+1))
  let Ω := q :: p :: Γ.map (rename Fin.succ)
  let z := test g.succ.succ x.succ.succ 1 0
  let Ξ := z :: Ω.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ω := fun _ i => .tail _ (added p Γ _ i)
  have a : Pf Ξ (.mem 1 s.succ.succ) 0 :=
    Force.carry (added z Ω) (get (u:=p) (.tail _ List.mem_cons_self))
  have b : Pf Ξ (coordinateF 1) 0 := by
    have h := Force.carry (added z Ω) (get (d:=0) (u:=q) List.mem_cons_self)
    unfold q at h
    rw [renCoord] at h
    exact h
  have t := body (Force.comp j (added z Ω)) 1 0 a b (get List.mem_cons_self)
  have h : Goal Γ (clause g s x y) (d+14) :=
    (done t).imp.all.imp.imp.all
  have m := (done ix).leftRight ((done iy).leftRight ((done r).leftRight h))
  exact pad (m (small (dep_step g s x y))) (by omega)

private theorem identity (_ : Pf Γ (q.imp p) d) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

private theorem comp {a b c : HF.Formula n} (r : Pf Γ (b.imp a) d) (s : Pf Γ (c.imp b) d) :
    Goal Γ (c.imp a) (d+4) := by
  have i : Pf (c :: Γ) c 0 := get List.mem_cons_self
  exact (done (ap (extra _ r) (ap (extra _ s) i))).imp.raise (by omega)

theorem consSelf (k : Pf Γ (consistentF g x y t r) d) :
    Pf Γ (consistentF g x x t r) (d+64) := by
  have a := (Hit.mk k (small (dep_con ..))).fresh.fresh
  have h := ((done a.left.pf).leftRight (identity a.right.pf)).all.all
  exact pad (h (small (dep_con ..))) (by omega)

theorem consChain (k : Pf Γ (consistentF g x y t r) d)
    (l : Pf Γ (consistentF g y z t r) d) :
    Pf Γ (consistentF g x z t r) (d+64) := by
  have a := (Hit.mk k (small (dep_con ..))).fresh.fresh
  have b := (Hit.mk l (small (dep_con ..))).fresh.fresh
  have h := ((done a.left.pf).leftRight (comp a.right.pf b.right.pf)).all.all
  exact pad (h (small (dep_con ..))) (by omega)

theorem stepCarry (j : Force.extend σ Γ Δ) (k : Pf Γ (stepF g s x y) d) :
    Pf Δ (stepF (σ g) (σ s) (σ x) (σ y)) d := by
  have a := Force.carry j k
  rw [renameStep] at a
  exact a

theorem stepSelf (h : Pf Γ (stepF g s x y) d) : Pf Γ (stepF g s x x) (d+230) := by
  have a := (unpack h).left.pf
  have b := (unpack h).right.right.left.pf
  refine build (d:=d+144) (pad a (by omega)) (pad a (by omega)) (pad b (by omega)) ?_
  intro m Δ σ j t r i c b
  exact pad (consSelf (evalAt (stepCarry j h) i c b)) (by omega)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger
section


/-! # Transferring the trigger through the intermediate cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

private theorem introduceTest (c : Pf Γ (cutF y t b) 0) (u : Pf Γ (tripleF g t r b) d) :
    Pf Γ (test g y t r) (d+36) := by
  have k : Goal Γ (test g y t r) (d+36) := by
    refine Goal.witness (P:=andF (cutF y.succ t.succ 0)
      (tripleF g.succ t.succ r.succ 0)) (d:=d+24) b ?_
    rw [Line.rename_and,renCut,renTriple]
    exact ((done c).leftRight (done u)).raise (by omega)
  exact k (small (depthTest ..))

theorem At.activate (h : At Γ g s x y t) (l : Restriction)
    (c : Pf Γ (cutF x t a) 24) (t₀ : Pf Γ (tripleF g t r a) 24)
    (b₀ : Pf Γ (cutF y t b) 0) : Pf Γ (test g y t r) (2^180+270) := by
  have ra := ap (h.row r a).left.pf t₀
  have ab := l.lower h.toGround h.reg h.xy h.yy h.earlier h.coord c b₀
  have aa := stepSelf ab
  have rb := (((h.chainAt r a b).ap ra).ap aa).ap ab
  have t₁ := ap (h.row r b).right.pf rb.pf
  exact pad (introduceTest b₀ t₁) (by decide)

private theorem At.middle (h : At Γ g s x y t) (l : Restriction)
    (c : Pf Γ (cutF x t a) 24) (t₀ : Pf Γ (tripleF g t r a) 24) :
    Pf Γ (test g y t r) (2^180+318) := by
  let P := cutF y.succ t.succ 0
  have u := l.cut h.toGround (unpack h.xy).left.pf h.earlier h.coord y
  have v : Hit Γ (ex P) (2^144) :=
    ⟨u,by rw [depth_ex]; have z : depth P ≤ 70 := dep_cut ..; omega⟩
  have f := Force.carry (added P Γ) c
  have j := Force.carry (added P Γ) t₀
  rw [renCut] at f
  rw [renTriple] at j
  have m := (h.next P).activate l f j (get (u:=P) List.mem_cons_self)
  refine v.elim (p:=test g y t r) (e:=2^180+270) ?_ (small (depthTest ..))
  rw [renTest]
  exact done m

theorem At.transfer (h : At Γ g s x y t) (l : Restriction)
    (i : Pf Γ (test g x t r) 0) : Pf Γ (test g y t r) (2^180+366) := by
  let P := andF (cutF x.succ t.succ 0) (tripleF g.succ t.succ r.succ 0)
  have v : Hit Γ (ex P) 0 := ⟨i,small (depthTest ..)⟩
  have w : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have a := v.size
    rw [depth_ex] at a
    exact ⟨get List.mem_cons_self,by omega⟩
  have m := (h.next P).middle l w.left.pf w.right.pf
  refine v.elim (p:=test g y t r) (e:=2^180+318) ?_ (small (depthTest ..))
  rw [renTest]
  exact done m

theorem Data.result (h : Data Γ g s x y) (l : Restriction)
    (w : Pf Γ (stepF g s y z) 0) : Pf Γ (stepF g s x z) (2^180+598) := by
  refine build (d:=2^180+512)
    (pad (unpack h.xy).left.pf (by decide))
    (pad (unpack w).right.left.pf (by decide))
    (pad (unpack h.xy).right.right.left.pf (by decide)) ?_
  intro m Δ σ j t r i c b
  have a : At Δ (σ g) (σ s) (σ x) (σ y) t := ⟨h.map j,i,c⟩
  have e := evalAt a.xy i c b
  have f := evalAt (stepCarry j w) i c (a.transfer l b)
  exact pad (consChain (pad e (by decide : max 0 0 + 80 ≤ 2^180+446)) f) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeInduction
section


/-! # Ordinary induction at the fixed history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def ready (g : Fin n) :=
  HF.Formula.all (.imp (prior 0 g.succ) (atStage 0 g.succ))

private theorem localChain (k : Ground Γ) (l : Restriction)
    (ih : Pf Γ (prior s g) 0) (reg : Pf Γ (regularF s) 0)
    (hist : Pf Γ (history g s) 0) (x y z : Fin n) :
    Goal Γ (chain g s x y z) (2^180+604) := by
  let a := stepF g s x y
  let b := stepF g s y y
  let c := stepF g s y z
  let Δ := c :: b :: a :: Γ
  have h : Data Δ g s x y :=
    ⟨((k.push a).push b).push c,extra c (extra b (extra a ih)),
      extra c (extra b (extra a reg)),extra c (extra b (extra a hist)),
      get (.tail _ (.tail _ List.mem_cons_self)),get (.tail _ List.mem_cons_self)⟩
  have r := h.result l (z:=z) (get List.mem_cons_self)
  exact (done r).imp.imp.imp

private theorem localStage (k : Ground Γ) (l : Restriction)
    (ih : Pf Γ (prior s g) 0) :
    Goal Γ (atStage s g) (2^180+620) := by
  let a := regularF s
  let b := history g s
  let Ξ := b :: a :: Γ
  have i : Pf Ξ a 0 := get (.tail _ List.mem_cons_self)
  have j : Pf Ξ b 0 := get List.mem_cons_self
  have f := Force.comp (Force.comp (up Ξ) (up _)) (up _)
  have p := Force.carry f (extra b (extra a ih))
  have q := Force.carry f i
  have r := Force.carry f j
  rw [renPrior] at p
  unfold a at q
  unfold b at r
  rw [renReg] at q
  rw [renameHistory] at r
  exact (localChain (((k.push a).push b).map f) l p q r 2 1 0).all.all.all.imp.imp

theorem progress (k : Ground Γ) (l : Restriction) (g : Fin n) :
    Pf Γ (ready g) (2^180+626) := by
  have a := localStage (k.next (prior 0 g.succ)) l (g:=g.succ) (s:=0) (get List.mem_cons_self)
  have u := stageDepth 0 g.succ
  have v := depthPrior 0 g.succ
  exact a.imp.all (by simp only [depth]; omega)

theorem through (k : Ground Γ) (l : Restriction)
    (h : closed n (close (inductionF C)) ∈ Γ) (g s : Fin n) :
    Hit Γ (atStage s g) (2^180+629) := by
  have b : depth (inductionF C) + 1 ≤ 2^252 + 32 := by
    rw [depth_induction]
    have a := Cdepth
    omega
  have t := reopenAt (p:=inductionF C) (fun _ => g) b h
  simp only [inductionF,progressiveF,beforeF,C,rename,renStage] at t
  have u : Pf Γ ((ready g).imp (.all (atStage 0 g.succ))) 2 := t
  have z := ap u (progress k l g)
  have d := stageDepth 0 g.succ
  have f := (Hit.mk z (by rw [depth]; omega)).atSlot s
  rw [renStage] at f
  exact f

private theorem target (k : Hit Γ (atStage s g) (2^180+629)) (x y z : Fin n) :
    Pf Γ ((regularF s).imp ((history g s).imp (chain g s x y z))) (2^225) := by
  let a := regularF s
  let b := history g s
  let Ξ := b :: a :: Γ
  have i : Pf Ξ a 0 := get (.tail _ List.mem_cons_self)
  have j : Pf Ξ b 0 := get List.mem_cons_self
  have u := ((((k.under a).under b).ap i).ap j).atSlot x
  rw [rename,rename,renChain] at u
  have v := u.atSlot y
  rw [rename,renChain] at v
  have w := v.atSlot z
  rw [renChain] at w
  have r := regDepth s
  have h := histDepth g s
  have i : Pf Ξ (chain g s x y z) (2^180+637) := w.pf
  have v := chainDepth g s x y z
  exact pad ((done i).imp.imp (by unfold a b; simp only [depth]; omega)) (by decide)

theorem deriveFrom (h : Inputs Ω) (l : Restriction)
    (q : Pf (base 5 Ω) (.all (levelAt 0)) (2^100)) :
    StepComposition Ω :=
  target (through ⟨h.equality.atBase 5,source h.meet,q⟩ l (source h.steps) 1 0) 2 3 4

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeInduction
