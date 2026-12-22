import Q5Bounds.Q5.Lower.Frontend.CodePathSeparateWide
import Hub.CodeDecoderUnpairCut
import Hub.CodeSearchProject
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePathSeparate
section


noncomputable section
namespace Q5Bounds.Frontend.SetProof.PathSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up litRank)
open Compose (atRaw rConj rIff)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
open RawSeparate (atArg argShift)
open RawCollect (Inputs guardRank)
open private fwd iffIntro raiseRef from Hub.CodeCoordBase
variable {δ : Nat} {F G : Ctx} {Γ : Assumptions F} {k n d : Nat}
  {x y a b t : Idx F} {l : C F} {P : HF.Formula (n+1)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (packet memberAt lowerRank)

/-! ## Closing the schema -/

open VonNeumannArithmetic (andF ex)
open GraphKit (depth_rename depth_and depth_ex)
open SetArithmetic (rename)

def describe (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) : Form (.raw :: F) :=
  let z := (.here : Idx (.raw :: .raw :: F))
  let m := mem z (up .here)
  let t := target P (up ∘ up ∘ σ) (up (up a)) z
  ((guard top).imp (both (m.imp t) (t.imp m))).forallFreeTop Kind.raw

theorem descRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (describe P σ a) ≤ (4070+4*δ) := by
  have t := targetRank p (up ∘ up ∘ σ) (up (up a)) .here
  have m := memRank (.here : Idx (.raw :: .raw :: F)) (up .here)
  simp only [describe,both,formulaRank_all,formulaRank,guardRank]
  omega

theorem specified (h : Inputs Γ d) (ed : d ≤ 30) (f : F.length ≤ 19) (g : Γ.length ≤ 15)
    (p : depth P ≤ (1000+δ)) (ga : Live Γ a) (s : ∀ i, Live Γ (σ i)) :
    Deduction (result P σ a :: liftHyps .raw Γ) (describe P σ a) (32768+4*δ) (27095+12*δ) := by
  let r := result P σ a
  let Δ := r :: liftHyps .raw Γ
  let Ξ := Quot.Input.add Δ
  have v : Ref Δ (owner P (up ∘ σ) (up a) .here) := .here
  have j : Ref Ξ (owner P (up ∘ up ∘ σ) (up (up a)) (up .here)) := .there (raiseOwner v)
  have l := (h.push .raw r).add.laws
  have le : 14140 + (d+2+2) + 3 ≤ 15000 := by omega
  have small : (.raw :: .raw :: F).length + 1 ≤ 22 := by simp; omega
  have short : Ξ.length + 2 ≤ 20 := by
    simp only [Ξ,Δ,Quot.Input.add,List.length_cons,liftHyps,List.length_map]; omega
  have x : Live Ξ .here := ⟨.here⟩
  have live : ∀ i, Live Ξ ((up ∘ up ∘ σ) i) :=
    fun i => ((s i).push r).push _
  have u := outgoingWide p l le small short ((ga.push r).push _) x live j
  have w := incomingWide p l le small short ((ga.push r).push _) x live j
  have t := targetRank p (up ∘ up ∘ σ) (up (up a)) .here
  have m := memRank (.here : Idx (.raw :: .raw :: F)) (up .here)
  have k := bothAt (δ:=δ) (p:=(mem .here (up .here)).imp
      (target P (up ∘ up ∘ σ) (up (up a)) .here))
    (by rw [formulaRank]; omega) (by rw [formulaRank]; omega) u w
  apply k.intro.allI.enlarge _ (by omega)
  simp only [both,formulaRank,guardRank]; omega

private theorem fresh {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ (4100+4*δ)) (a : Deduction Ξ (guard top) (32768+4*δ) d)
    (b : Deduction Ξ p (32768+4*δ) d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) (32768+4*δ) (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (p.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have t : Deduction (no :: Ξ) test (32768+4*δ) 1 := by
    let q : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) q,?_,?_⟩
    · have z : q.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,guardRank]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,guardRank]; omega
  · omega

theorem existsAt (h : Inputs Γ d) (ed : d ≤ 30) (f : F.length ≤ 19) (g : Γ.length ≤ 15)
    (p : depth P ≤ (1000+δ)) (ga : Live Γ a) (s : ∀ i, Live Γ (σ i)) :
    Deduction Γ (quantified (describe P σ a)) (32768+4*δ) (27103+12*δ) := by
  have v := guardOwnerWide (Ξ:=result P σ a :: liftHyps .raw Γ) (σ:=up ∘ σ) p
    (by omega) (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    .here (ga.push _)
  have u := descRank p σ a
  have b := fresh (δ:=δ) (u.trans (by omega))
    (v.enlarge (by omega) (by omega)) (specified h ed f g p ga s)
  have r := restrict h (by omega) (by omega) (by omega) p σ a
  apply (r.exE (q:=quantified (describe P σ a)) b).enlarge _ (by omega)
  have t : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
  simp only [quantified,formulaRank_all,formulaRank,guardRank]; omega

def indices (n : Nat) : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)

def schema (P : HF.Formula (n+1)) : HF.Formula (n+1) :=
  let q := andF (.mem 0 2) (rename (indices n) P)
  ex (.all (andF ((HF.Formula.mem 0 1).imp q) (q.imp (.mem 0 1))))

def sepF (P : HF.Formula (n+1)) := Foundation.close (schema P)

theorem schemaDepth (P : HF.Formula (n+1)) : depth (schema P) = depth P + 11 := by
  simp only [schema,depth_ex,depth_and,depth_rename,depth]; omega

private def extend (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

private def wrap (a : Idx F) (p : Form (.raw :: .raw :: F)) : Form F :=
  let t := both (mem .here (up (up a))) p
  let m := mem (.here : Idx (.raw :: .raw :: F)) (up .here)
  quantified (((guard top).imp (both (m.imp t) (t.imp m))).forallFreeTop Kind.raw)

theorem readSchema (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) :
    ambient (schema P) (nm ∘ Fin.cases a σ) = quantified (describe P σ a) := by
  let v := extend (extend (nm ∘ Fin.cases a σ))
  change wrap a (ambient (rename (indices n) P) v) = _
  have t : ambient (rename (indices n) P) v =
      atArg P (up ∘ up ∘ σ) .here := by
    rw [Local.ambientRename,atArg]
    exact congrArg (ambient P) (funext (Fin.cases rfl (fun _ => rfl)))
  rw [t]
  rfl

def available (δ : Nat) (p : HF.Formula n) (d : Nat) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F},
    Inputs Γ (2*n) → F.length ≤ 9+n → Γ.length ≤ 5+n →
    ∀ σ : Fin n → Idx F, (∀ i, Live Γ (σ i)) →
      Deduction Γ (ambient p (nm ∘ σ)) (32768+4*δ) d

theorem bindOne {p : HF.Formula (n+1)} (sm : depth p ≤ (1030+δ))
    (u : available δ p d) : available δ (.all p) (d+2) := by
  intro F Γ h f g σ live
  let Δ := Quot.Input.add Γ
  let τ : Fin (n+1) → Idx (.raw :: F) := Fin.cases .here (up ∘ σ)
  have a : Inputs Δ (2*(n+1)) := by rw [Nat.mul_add]; exact h.add
  have s : ∀ i, Live Δ (τ i) :=
    Fin.cases ⟨.here⟩ (fun i => (live i).push _)
  have t := u a (by rw [List.length_cons]; omega)
    (by simp only [Δ,Quot.Input.add,liftHyps,List.length_cons,List.length_map]; omega) τ s
  have c : nm ∘ τ = extend (nm ∘ σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [c] at t
  apply t.intro.allI.enlarge _ le_rfl
  have r := ambientCost p (extend (nm ∘ σ))
  simp only [formulaRank,guardRank]; omega

theorem closeAvailable {p : HF.Formula n} (sm : depth p + n ≤ (1030+δ))
    (u : available δ p d) :
    Deduction context (ambient (Foundation.close p) Fin.elim0) (32768+4*δ) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have h := u RawCollect.inputs (by decide) (by decide +kernel) Fin.elim0
      (fun i => i.elim0)
    have t : nm ∘ (Fin.elim0 : Fin 0 → Idx Uniform.inputScope) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [t] at h
    exact h
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

/-- Ground Separation, allowing all nine parameters of the path name.
The predicate may use fewer parameters without padding. -/
theorem sepGroundAt (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ (1000+δ)) :
    Deduction context (ambient (sepF P) Fin.elim0) (32768+4*δ) (27123+12*δ) := by
  have u : available δ (schema P) (27103+12*δ) := by
    intro F Γ h f g σ live
    have e : σ = Fin.cases (σ 0) (σ ∘ Fin.succ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e,readSchema]
    exact existsAt h (by omega) (by omega) (by omega) p (live 0) (fun i => live i.succ)
  have b : depth (schema P) + (n+1) ≤ (1030+δ) := by rw [schemaDepth]; omega
  exact (closeAvailable b u).enlarge le_rfl (by omega)

theorem sepGround (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000) :
    Deduction context (ambient (sepF P) Fin.elim0) RawSeparate.sepK 27123 :=
  sepGroundAt (δ:=0) P arity p

theorem deepSetup (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 37000) :
    Deduction ForcedFinish.start (Line.read (sepF P) Fin.elim0) (2^20) 500000 :=
  (Local.Vacant.closedAtSetup (p:=sepF P)
    (sepGroundAt (δ:=36000) P arity p)).enlarge (by decide) (by decide)

theorem sepAtSetup (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000) :
    Deduction ForcedFinish.start (Line.read (sepF P) Fin.elim0) RawSeparate.sepK 27133 :=
  Local.Vacant.closedAtSetup (p:=sepF P) (sepGround P arity p)

/-- Instantiate the closed scheme in a pure set proof. The bounding
set is independent of the parameters used to test membership. -/
theorem reopen {m : Nat} {Δ : List (HF.Formula m)}
    (P : HF.Formula (n+1)) (arity : n ≤ 9) (p : depth P ≤ 1000)
    (a : Fin m) (σ : Fin n → Fin m) (h : Order.closed m (sepF P) ∈ Δ) :
    Force.Pf Δ (rename (Fin.cases a σ) (schema P)) (2*(n+1)) :=
  Foundation.reopenAt (p:=schema P) (Fin.cases a σ) (by rw [schemaDepth]; omega) h

end Q5Bounds.Frontend.SetProof.PathSeparate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitInduction
section




/-! # Induction on numerical graph outputs with one fixed parameter

Separate the successful indices inside one inductive set. The
continuations below handle an arbitrary empty member and any
successor supplied by this set, even if the source set contains
other elements. Only the selected output must be numerical. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

def test (P : HF.Formula 2) (x i : Fin n) := rename (two i x) P
def sep (P : HF.Formula 2) := RawSeparate.sepF (test P (1 : Fin 5) 0)
def part (P : HF.Formula 2) (X x i : Fin n) := andF (.mem i X) (test P x i)
def row (P : HF.Formula 2) (X B x i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part P X x i)) ((part P X x i).imp (.mem i B))
def law (P : HF.Formula 2) (X B x : Fin n) : HF.Formula n :=
  .all (row P X.succ B.succ x.succ 0)
def subset (P : HF.Formula 2) (X x : Fin n) := ex (law P X.succ 0 x.succ)

theorem renameTest (f : Fin n → Fin m) (P : HF.Formula 2) (x i : Fin n) :
    rename f (test P x i) = test P (f x) (f i) := by
  rw [test,Line.rename_comp,SetArithmetic.two_map,test]

theorem renameRow (f : Fin n → Fin m) (P : HF.Formula 2) (X B x i : Fin n) :
    rename f (row P X B x i) = row P (f X) (f B) (f x) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameTest]

theorem renameLaw (f : Fin n → Fin m) (P : HF.Formula 2) (X B x : Fin n) :
    rename f (law P X B x) = law P (f X) (f B) (f x) := by
  rw [law,rename,renameRow]
  rfl

theorem closedMap {u : HF.Formula 0} (i : Force.extend f Γ Δ)
    (h : Order.closed n u ∈ Γ) : Order.closed m u ∈ Δ := by
  have a := i _ h
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at a
  exact a

theorem carry (i : Force.extend f Γ Δ) (h : Pf Γ p d) : Pf Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro u hu
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp hu
  exact i v a

theorem bind (Γ : List (HF.Formula n)) (t : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (t :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem room (h : depth p ≤ 4000) : price p + 64 ≤ K := by
  unfold price K GroundMatrix.Terms.Addition.cap
  omega

theorem fit (h : depth p ≤ 4000) : price p ≤ K :=
  (Nat.le_add_right ..).trans (room h)

theorem partSize (h : depth P ≤ 1000) (X x i : Fin n) : depth (part P X x i) ≤ 1010 := by
  rw [part,depth_and,depth,test,depth_rename]
  omega

theorem rowSize (h : depth P ≤ 1000) (X B x i : Fin n) : depth (row P X B x i) ≤ 1020 := by
  have t := partSize h X x i
  simp only [row,depth_and,depth]
  omega

theorem subsetSize (h : depth P ≤ 1000) (X x : Fin n) : depth (subset P X x) ≤ 1030 := by
  have t := rowSize h X.succ.succ (0 : Fin (n+1)).succ x.succ.succ 0
  rw [subset,depth_ex,law,depth]
  omega

theorem sepShape (P : HF.Formula 2) :
    sep P = Atoms.Equation.closeFive (subset P 0 1) := by
  unfold sep RawSeparate.sepF
  rw [renameTest]
  rfl

theorem separate (a : Order.closed n (sep P) ∈ Γ) (h : depth P ≤ 1000) (X x : Fin n) :
    Pf Γ (subset P X x) 10 := by
  rw [sepShape] at a
  let σ : Fin 5 → Fin n := Fin.cases X (fun _ => x)
  have t := Iteration.applyFive (p:=subset P 0 1) (k:=K) a
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((subsetSize h _ _).trans (by decide)))) σ
  rw [subset,Line.rename_ex,renameLaw] at t
  exact t

structure Cases (Γ : List (HF.Formula n)) (P : HF.Formula 2) (x : Fin n) (d : Nat) : Prop where
  small : depth P ≤ 1000
  zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (empty i) 24 → Pf Δ (test P (f x) i) d
  step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i j : Fin m}, Pf Δ (successor i j) 24 → Pf Δ (test P (f x) i) 51 →
      Pf Δ (test P (f x) j) d

theorem Cases.map (a : Cases Γ P x d) (u : Force.extend f Γ Δ) : Cases Δ P (f x) d :=
  ⟨a.small,fun v => a.zero (Force.comp u v),fun v => a.step (Force.comp u v)⟩

private structure Cut (Γ : List (HF.Formula n)) (P : HF.Formula 2)
    (X B x : Fin n) (d : Nat) : Prop where
  evidence : Pf Γ (law P X B x) 0
  domain : Pf Γ (induct X) 0
  cases : Cases Γ P x d

private theorem Cut.next (a : Cut Γ P X B x d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) P X.succ B.succ x.succ d := by
  have t := AddSeed.raise p a.evidence
  rw [renameLaw] at t
  exact ⟨t,AddSeed.raise p a.domain,a.cases.map (bind _ _)⟩

private theorem Cut.split (a : Cut Γ P X B x d) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i B).imp (part P X x i)) 26 ∧
    Pf Γ ((part P X x i).imp (.mem i B)) 26 := by
  have b := rowSize a.cases.small X.succ B.succ x.succ 0
  have t := (a.evidence.allE i).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize a.cases.small X B x i).trans (by decide))
  exact ⟨t.left r,t.right r⟩

private theorem Cut.read (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (test P x i) 51 :=
  (ap (a.split i).1 m).right (fit ((partSize a.cases.small X x i).trans (by decide)))

private theorem Cut.write (a : Cut Γ P X B x d) (b : Pf Γ (.mem i X) 24)
    (t : Pf Γ (test P x i) d) : Pf Γ (.mem i B) (d+51) :=
  pad (ap (a.split i).2 (b.andI t (fit ((partSize a.cases.small X x i).trans (by decide))))) (by omega)

private theorem Cut.startsAt (a : Cut Γ P X B x d) (t : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.zero (Force.sameContext Γ) e
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.movesAt (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0)
    (t : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+87) := by
  have e := t.left (of_decide_eq_true rfl)
  have s := a.cases.step (Force.sameContext Γ) e (a.read m)
  have hit := a.write (t.right (of_decide_eq_true rfl)) s
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.start (a : Cut Γ P X B x d) : Pf Γ (starts B) (d+135) := by
  let p := zeroMem X.succ 0
  have h := (a.next p).startsAt (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.move (a : Cut Γ P X B x d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+135) := by
  have f : Pf Γ (closed X) 24 := a.domain.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (f.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have u := ap g ((ap (a.split i).1 m).left (fit ((partSize a.cases.small X x i).trans (by decide))))
  let p := stepMem X.succ i.succ 0
  have h := (a.next p).movesAt (i:=i.succ) (j:=0) (AddSeed.raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) u h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.finish (a : Cut Γ P X B x d) (t : Pf Γ (number y) 512) :
    Pf Γ (test P x y) (d+600) := by
  have b := (a.next (.mem 0 B.succ)).move (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+141) := b.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf Γ (induct B) (d+165) := pad (a.start.andI f (of_decide_eq_true rfl)) (by omega)
  have g : Pf Γ ((induct B).imp (.mem y B)) 514 :=
    (t.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have z := ap (a.split y).1 (ap g m)
  exact pad (z.right (fit ((partSize a.cases.small X x y).trans (by decide)))) (by omega)

theorem Cases.induct (a : Cases Γ P x d)
    (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (s : Order.closed n (sep P) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P x y) (d+696) := by
  let p := AddAdvance.induct (0 : Fin (n+1))
  let q := law P (1 : Fin (n+2)) 0 x.succ.succ
  let Θ := p :: Γ.map (rename Fin.succ)
  let Ξ := q :: Θ.map (rename Fin.succ)
  have j := Force.comp (bind Γ p) (bind Θ q)
  have l : Pf Θ p 0 := get List.mem_cons_self
  have v := separate (Γ:=Θ) (.tail _ (Unpair.freshLaw s)) a.small 0 x.succ
  have c : Cut Ξ P 1 0 x.succ.succ d :=
    ⟨get List.mem_cons_self,AddSeed.raise q l,a.map j⟩
  have g : Pf Ξ (rename Fin.succ (test P x.succ y.succ)) (d+600) := by
    rw [renameTest]
    exact c.finish (y:=y.succ.succ) (carry j t)
  have sm := a.small
  have f := Deriv.exE (p:=q) (q:=test P x.succ y.succ) v g
    (room ((subsetSize sm 0 x.succ).trans (by decide)))
    (room (by rw [test,depth_rename]; omega))
  have w : Pf Θ (rename Fin.succ (test P x y)) (max 10 (d+600)+48) := by
    rw [renameTest]
    exact f
  have r : Pf Γ (ex p) 0 := get seed
  exact pad (Deriv.exE (p:=p) (q:=test P x y) r w
    (of_decide_eq_true rfl) (room (by rw [test,depth_rename]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitGraph
section



/-! # Basic numerical choices at the parser's arithmetic rank

An operation output includes its own number guard, so opening the
existential gives that guard and the graph at equal low heights.
All subsequent choices may use both in a larger context. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

variable {F : HF.Formula 3}

def rel (F : HF.Formula 3) (x y z : Fin n) := rename (three x y z) F
def value (F : HF.Formula 3) (x y : Fin n) := ex (andF (number 0) (rel F x.succ y.succ 0))
def pred (F : HF.Formula 3) : HF.Formula 2 := value F 1 0
def succAt (x : Fin n) := ex (andF (number 0) (successor x.succ 0))

theorem renRel (f : Fin n → Fin m) (F : HF.Formula 3) (x y z : Fin n) :
    rename f (rel F x y z) = rel F (f x) (f y) (f z) := by
  rw [rel,Line.rename_comp,SetArithmetic.three_map,rel]

theorem renValue (f : Fin n → Fin m) (F : HF.Formula 3) (x y : Fin n) :
    rename f (value F x y) = value F (f x) (f y) := by
  rw [value,Line.rename_ex,Line.rename_and,Line.rename_number,renRel,value]
  rfl

theorem testValue (F : HF.Formula 3) (x y : Fin n) :
    test (pred F) x y = value F x y := by
  rw [test,pred,renValue]
  rfl

theorem valueSize (a : depth F ≤ 200) (x y : Fin n) : depth (value F x y) ≤ 220 := by
  rw [value,depth_ex,depth_and,AddAdvance.numDepth,rel,depth_rename]
  omega

theorem addSize : depth symbols.add ≤ 200 := by decide +kernel
theorem mulSize : depth symbols.mul ≤ 200 := by decide +kernel

structure Data (Γ : List (HF.Formula n)) : Prop where
  basis : AddAdvance.Basis Γ
  seed : Order.closed n NumberSetup.seed ∈ Γ
  add : Order.closed n (sep (pred symbols.add)) ∈ Γ
  mul : Order.closed n (sep (pred symbols.mul)) ∈ Γ

theorem Data.map (a : Data Γ) (j : Force.extend f Γ Δ) : Data Δ := by
  have b := a.basis
  have e := b.env
  have g : Env Δ := ⟨e.toEqEnv.map j,closedMap j e.ext,closedMap j e.pair⟩
  exact ⟨⟨g,closedMap j b.reg,closedMap j b.update⟩,closedMap j a.seed,
    closedMap j a.add,closedMap j a.mul⟩

theorem emit (s : depth F ≤ 200) (nz : Pf Γ (number z) d)
    (h : Pf Γ (rel F x y z) e) : Pf Γ (value F x y) (max d e+36) := by
  have u : Build Γ (value F x y) K (max d e+36) := by
    apply Build.one (d:=max d e+24) z
    rw [Line.rename_and,Line.rename_number,renRel]
    exact (done nz).and (done h)
  exact u (fit ((valueSize s x y).trans (by decide)))

theorem pick (s : depth F ≤ 200) (a : Pf Γ (value F x y) d)
    (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (rel F (f x) (f y) z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e + 48) := by
  let w := andF (number 0) (rel F x.succ y.succ 0)
  have sm := valueSize s x y
  have r : price w ≤ K := by
    change depth (ex w) ≤ 220 at sm
    rw [depth_ex] at sm
    exact fit (by omega)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact a.exE (use (bind Γ w) (t.left r) (t.right r))
    (room (sm.trans (by decide))) (room small)

open private AddAdvance.nextMember from Hub.CodeAddSeedMul
open private DecoderArithmetic.fromSeed from Hub.CodeSearchProject

theorem zero (a : Data Γ) : Pf Γ (ex (andF (number 0) (empty 0))) 376 := by
  have e : Pf Γ (ex (empty 0)) 132 := DecoderArithmetic.fromSeed (get a.seed)
  exact (originProof (a.basis.env.push _) (get List.mem_cons_self)).inlineProof e

private theorem succIn (E : Env Γ) (nx : Pf Γ (number x) 512) (h : Pf Γ (induct X) 0) :
    Pf Γ (succAt x) 684 := by
  let p := andF (successor x.succ 0) (.mem 0 X.succ)
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have s := u.left (of_decide_eq_true rfl)
  have n := AddAdvance.isSuccNumber (E.next p) (x:=x.succ) (AddSeed.raise p nx) s
  have b := (n.andI s (of_decide_eq_true rfl)).exFresh (of_decide_eq_true rfl)
  exact (AddAdvance.nextMember nx h).exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem successorAt (a : Data Γ) (nx : Pf Γ (number x) 512) : Pf Γ (succAt x) 732 := by
  let p := induct (0 : Fin (n+1))
  have h : Pf Γ (ex p) 0 := get a.seed
  have b := succIn (a.basis.env.next p) (x:=x.succ) (X:=0)
    (AddSeed.raise p nx) (get List.mem_cons_self)
  exact h.exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem pickSucc (a : Data Γ) (nx : Pf Γ (number x) 512) (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (successor (f x) z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max 732 e + 48) := by
  let w := andF (number 0) (successor x.succ 0)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact (successorAt a nx).exE (use (bind Γ w) (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (room small)

theorem pickZero (a : Data Γ) (small : depth p ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {z : Fin m}, Pf Δ (number z) 24 →
      Pf Δ (empty z) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max 376 e + 48) := by
  let w := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact (zero a).exE (use (bind Γ w) (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (room small)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal
section


/-! # Totality of addition and multiplication in the inner list

Apply the two inductive subset constructions to the graph outputs.
The update proofs are used inside their own calculus, so neither
recursion equation is a background assumption. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

theorem num (h : Force.extend f Γ Δ) (t : Pf Γ (number x) d) : Pf Δ (number (f x)) d :=
  carry h t

theorem succMap (h : Force.extend f Γ Δ) (t : Pf Γ (successor x y) d) :
    Pf Δ (successor (f x) (f y)) d := carry h t

theorem relMap {F : HF.Formula 3} (h : Force.extend f Γ Δ) (t : Pf Γ (rel F x y z) d) :
    Pf Δ (rel F (f x) (f y) (f z)) d := by
  have a := carry h t
  rw [renRel] at a
  exact a

theorem valueRoom {F : HF.Formula 3} (h : depth F ≤ 200) (x y : Fin n) :
    depth (value F x y) ≤ 4000 :=
  (valueSize h x y).trans (by decide)

private theorem addZero (E : Env Γ) (nx : Pf Γ (number x) 512)
    (b : Pf Γ (empty i) 24) : Pf Γ (value symbols.add x i) 862 := by
  have t := Unpair.seedLaw E AddSeed.add.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (plus 1 0 1)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_plus] at a
  have g : Pf Γ (rel symbols.add x i x) 826 := ap (ap a nx) b
  exact emit addSize nx g

private theorem mulZero (E : Env Γ) (nx : Pf Γ (number x) 512)
    (b : Pf Γ (empty i) 24) : Pf Γ (value symbols.mul x i) 862 := by
  have t := Unpair.seedLaw E AddSeed.multiply.initial
  have a := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=.imp (number 1) (.imp (empty 0) (prodF 1 0 0)))
    t (two i x) (fun j => j.elim0) (by decide +kernel)
  rw [rename,Line.rename_number,rename,Line.rename_prod] at a
  have g : Pf Γ (rel symbols.mul x i i) 826 := ap (ap a nx) b
  have nz : Pf Γ (number i) 184 :=
    ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof b
  exact emit mulSize nz g

private theorem stepAdd (a : Data Γ)
    (g : Pf Γ (rel symbols.add x i z) 24)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (successor z v) 24) :
    Pf Γ (rel symbols.add x j v) 1248 := by
  let t := AddAdvance.graph x i z
  have b := (a.basis.push t).sum (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    (get List.mem_cons_self) (extra _ s) (extra _ w)
  exact b.inlineProof g

private theorem stepMul (a : Data Γ)
    (g : Pf Γ (rel symbols.mul x i z) 24)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (rel symbols.add z x v) 24) :
    Pf Γ (rel symbols.mul x j v) 1696 := by
  let p := MulAdvance.product x i z
  let q := AddAdvance.graph z x v
  have b := MulAdvance.nextProduct (x:=x) (y:=i) (c:=z) (v:=j) (w:=v)
    ((a.basis.push p).push q) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (b.inlineProof (extra _ w)).inlineProof g

private theorem addNext (a : Data Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (value symbols.add x i) 51) : Pf Γ (value symbols.add x j) 1380 := by
  apply pick (e:=1332) addSize h (valueRoom addSize x j)
  intro m Δ f g z nz old
  rw [renValue]
  apply pickSucc (e:=1284) (a.map g) (pad nz (by decide)) (valueRoom addSize _ _)
  intro k Θ t l v nv sv
  rw [renValue]
  exact emit addSize nv (stepAdd ((a.map g).map l) (relMap l old)
    (succMap l (succMap g s)) sv)

theorem Data.sum (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value symbols.add x y) 2076 := by
  have cases : Cases Γ (pred symbols.add) x 1380 := by
    refine ⟨(valueSize addSize _ _).trans (by decide),?_,?_⟩
    · intro m Δ f h i e
      rw [testValue]
      exact pad (addZero (a.map h).basis.env (num h nx) e) (by decide)
    · intro m Δ f h i j s t
      rw [testValue] at t ⊢
      exact addNext (a.map h) s t
  rw [← testValue]
  exact cases.induct a.seed a.add ny

private theorem mulNext (a : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (h : Pf Γ (value symbols.mul x i) 51) :
    Pf Γ (value symbols.mul x j) 2172 := by
  apply pick (e:=2124) mulSize h (valueRoom mulSize x j)
  intro m Δ f g z nz old
  rw [renValue]
  have t := (a.map g).sum (pad nz (by decide)) (num g nx)
  apply pick (e:=1732) addSize t (valueRoom mulSize _ _)
  intro k Θ u l v nv sv
  rw [renValue]
  exact emit mulSize nv (stepMul ((a.map g).map l) (relMap l old)
    (succMap l (succMap g s)) sv)

theorem Data.mulAt (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value symbols.mul x y) 2868 := by
  have cases : Cases Γ (pred symbols.mul) x 2172 := by
    refine ⟨(valueSize mulSize _ _).trans (by decide),?_,?_⟩
    · intro m Δ f h i e
      rw [testValue]
      exact pad (mulZero (a.map h).basis.env (num h nx) e) (by decide)
    · intro m Δ f h i j s t
      rw [testValue] at t ⊢
      exact mulNext (a.map h) (num h nx) s t
  rw [← testValue]
  exact cases.induct a.seed a.mul ny

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitPair
section


/-! # Totality of the numerical pair code

Use a classical split on membership. A square and one sum suffice
on the lower side. On the upper side use the other square and two
successive sums. The final sum in each branch supplies the numerical
guard of the resulting code. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

def pair : HF.Formula 3 := pairF 0 1 2

theorem asPair (x y z : Fin n) : rel pair x y z = pairF x y z := by
  rw [rel,pair,Line.rename_pair]
  rfl

theorem pairSize : depth pair ≤ 200 := by decide +kernel

private theorem lower (h : Pf Γ (.mem x y) 0)
    (m : Pf Γ (rel symbols.mul y y u) 24) (s : Pf Γ (rel symbols.add u x z) 24) :
    Pf Γ (rel pair x y z) 97 := by
  have w : Build Γ (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))) K 60 := by
    refine Build.one (d:=48) u ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact (done m).and (done s)
  have a : Build Γ (Unpair.lower x y z) K 84 := (done h).and w
  rw [asPair]
  exact Unpair.left (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    (a (by rw [price,Unpair.lowerDepth]; decide))
    (by rw [Unpair.lowerDepth]; decide) (by rw [Unpair.upperDepth]; decide)

private theorem upper (h : Pf Γ (.imp (.mem x y) .bot) 0)
    (m : Pf Γ (rel symbols.mul x x u) 24) (s : Pf Γ (rel symbols.add u x v) 24)
    (t : Pf Γ (rel symbols.add v y z) 24) : Pf Γ (rel pair x y z) 122 := by
  have w : Build Γ (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
      (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))) K 96 := by
    refine Build.two (d:=72) u v ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact (done m).and ((done s).and (done t))
  have a : Build Γ (Unpair.upper x y z) K 120 := (done h).and w
  rw [asPair]
  exact Unpair.right (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    (a (by rw [price,Unpair.upperDepth]; decide))
    (by rw [Unpair.lowerDepth]; decide) (by rw [Unpair.upperDepth]; decide)

private theorem low (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.mem x y) 0) : Pf Γ (value pair x y) 2916 := by
  apply pick (e:=2310) mulSize (a.mulAt ny ny) (valueRoom pairSize _ _)
  intro m Δ f g u nu square
  rw [renValue]
  have t := (a.map g).sum (pad nu (by decide)) (num g nx)
  apply pick (e:=2262) addSize t (valueRoom pairSize _ _)
  intro l Θ k i z nz sum
  rw [renValue]
  have b : Pf Θ (.mem (k (f x)) (k (f y))) 0 := carry (Force.comp g i) h
  exact pad (emit pairSize nz (lower b (relMap i square) sum)) (by decide)

private theorem high (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.imp (.mem x y) .bot) 0) : Pf Γ (value pair x y) 2916 := by
  apply pick (e:=2400) mulSize (a.mulAt nx nx) (valueRoom pairSize _ _)
  intro m Δ f g u nu square
  rw [renValue]
  have t := (a.map g).sum (pad nu (by decide)) (num g nx)
  apply pick (e:=2352) addSize t (valueRoom pairSize _ _)
  intro l Θ k i v nv first
  rw [renValue]
  have j := Force.comp g i
  have s := (a.map j).sum (pad nv (by decide)) (num j ny)
  apply pick (e:=2304) addSize s (valueRoom pairSize _ _)
  intro b Ξ t h' z nz second
  rw [renValue]
  have r : Pf Ξ (.imp (.mem (t (k (f x))) (t (k (f y)))) .bot) 0 := carry (Force.comp j h') h
  have sq := relMap (Force.comp i h') square
  have fw := relMap h' first
  exact pad (emit pairSize nz (upper r sq fw second)) (by decide)

private theorem byCases (u : Pf (p :: Γ) q 2916) (v : Pf (p.imp .bot :: Γ) q 2916)
    (a : depth p ≤ 100) (b : depth q ≤ 220) : Pf Γ q 3000 := by
  let t := q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have n := ((extra p k).mp (u.weaken (Θ:=p :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp n)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [t,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem Data.pairAt (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value pair x y) 3000 :=
  byCases (p:=.mem x y)
    (low (a.map (Force.addContext _ _)) (extra _ nx) (extra _ ny) (get List.mem_cons_self))
    (high (a.map (Force.addContext _ _)) (extra _ nx) (extra _ ny) (get List.mem_cons_self))
    (by rw [depth]; decide) (valueSize pairSize x y)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderReach
section


/-! # Arithmetic sufficient for a path with one marked point

Use c(i)=J(0,J(i,J(0,0))) and write b(i)=1+M(c(i)+1). The four
arithmetic inputs concern bounds on c, common multiples, products
b(r) times one and cancellation of divisors of such a product.
None refers to paths or inference steps.

Choose l>c(r), a positive common multiple M for the interval up to l,
and the product d=b(r) times one. Then r is marked. If i is marked,
b(i) divides d and therefore i=r by cancellation. The last clause
of reach asks for a step only given a proof of the compiled strict
comparison 0<0 in this case. Open the two numeral witnesses and use
emptiness of the upper witness to rule out that comparison.

The proof first works at slots d,M,l,r with i added at the front in
the last clause. Both occurrences of r in the original two-slot
definition of reach use the same slot here. The four numerical
inputs still require arithmetic deductions in the caller's context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

def bound (r l : Fin n) : HF.Formula n :=
  (Formula.lt (addr 0) (.var 1)).compile (two r l)

def multiple (l M : Fin n) : HF.Formula n := (mult 0 1).compile (two l M)

def product (q r M d : Fin n) : HF.Formula n :=
  (Formula.eq (.mul (.succ (.mul (.var 2) (.succ (addr 1)))) (.var 0))
    (.var 3)).compile (Decoder.four q r M d)

def factor (r M d : Fin (n+1)) : HF.Formula (n+1) :=
  andF (number 0) (product 0 r M d)

def divides (r M d : Fin n) : HF.Formula n :=
  ex (factor r.succ M.succ d.succ)

def output (r M d : Fin n) : HF.Formula n :=
  ex (andF (numeralF 0 1) (factor r.succ M.succ d.succ))

def limit : HF.Formula 0 :=
  .all (.imp (number 0) (ex (andF (number 0) (bound 1 0))))

def common : HF.Formula 0 :=
  .all (.imp (number 0) (ex (andF (number 0) (multiple 1 0))))

def unit : HF.Formula 0 :=
  .all (.all (.imp (number 1) (.imp (number 0)
    (ex (andF (number 0) (output 2 1 0))))))

def unique : HF.Formula 4 :=
  .all (.imp (number 0) (.imp (bound 0 3) (.imp (divides 0 2 1) (.eq 0 4))))

def cancelAt : HF.Formula 4 :=
  .imp (number 3) (.imp (number 2) (.imp (number 1) (.imp (number 0)
    (.imp (bound 3 2) (.imp (multiple 2 1) (.imp (output 3 1 0) unique))))))

def cancel : HF.Formula 0 := .all (.all (.all (.all cancelAt)))

def arithmetic : List (HF.Formula 0) := [limit,common,unit,cancel]

def point (r l M d : Fin n) := andF (bound r l) (divides r M d)

def zeroLt : HF.Formula 5 := (Formula.lt (.lit 0) (.lit 0)).compile id
def same : HF.Formula 5 := (Formula.eq (.var 0) (.var 4)).compile id
def onward : HF.Formula 5 :=
  (Formula.some (.and (follows 1 0) (marked 4 3 2 0))).compile id

def step : HF.Formula 4 :=
  .all (.imp (number 0) (.imp (point 0 3 2 1) (.imp (same.imp zeroLt) onward)))

def row : HF.Formula 4 :=
  andF (multiple 2 1) (andF (point 3 2 1 0) (andF (point 3 2 1 0) step))

def guard (p : HF.Formula (n+1)) : HF.Formula n := ex (andF (number 0) p)

theorem exactReach : reflexive = HF.Formula.all (.imp (number 0) (guard (guard (guard row)))) :=
  rfl

theorem ax (h : p ∈ Γ) : D Γ p 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem pad (a : D Γ p d) (h : d ≤ e) : D Γ p e := a.enlarge le_rfl h

theorem ap (a : D Γ (.imp p q) d) (b : D Γ p e) : D Γ q (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) le_rfl

theorem push (q : HF.Formula n) (a : D Γ p d) : D (q :: Γ) p d :=
  a.weaken fun _ i => .tail _ i

theorem next (q : HF.Formula (n+1)) (a : D Γ p d) :
    D (q :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  push _ (a.subst Fin.succ)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderReach

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachCert
section


/-! # Certifying the one-point path

The antecedent for a successor and uniqueness of the marked point
give the compiled comparison of zero with itself. Elimination opens
its pair of witnesses. Even in a nonstandard model, the upper witness
has no members. The resulting contradiction gives the required step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

private theorem fourthDepth {a b c d e : HF.Formula 4}
    (h : depth (andF a (andF b (andF c (andF d e)))) ≤ 2000) :
    depth d ≤ 2000 := by
  rw [depth_and,depth_and,depth_and,depth_and] at h
  omega

private theorem peelDepth (u : HF.Formula 1) (r : HF.Formula 4)
    (c : depth u ≤ 2000)
    (e : HF.Formula.all (.imp (number 0) u) =
      HF.Formula.all (.imp (number 0) (guard (guard (guard r))))) :
    depth r ≤ 2048 := by
  have h : depth (HF.Formula.all (.imp (number 0) u)) ≤ 2048 := by
    have a : depth (number (0 : Fin 1)) ≤ 20 := by decide +kernel
    rw [depth,depth]
    omega
  rw [e,depth,depth] at h
  simp only [guard,depth_ex,depth_and] at h
  omega

theorem rowSize : depth row ≤ 2048 := by
  have b : depth (pairAt reach (0 : Fin 4) 0) ≤ 2000 := fourthDepth Prepared.parsedSize
  have c := depth_rename (fun _ => (0 : Fin 1)) (pairAt reach (0 : Fin 4) 0)
  rw [Children.renamePairAt] at c
  exact peelDepth (pairAt reach (0 : Fin 1) 0) row (c.le.trans b) exactReach

theorem stepSize : depth step ≤ 2048 := by
  have h := rowSize
  rw [row,depth_and,depth_and,depth_and] at h
  omega

theorem uniqueSize : depth unique ≤ 2060 := by
  have h := stepSize
  rw [step,depth,depth,depth,point,depth_and] at h
  rw [unique,depth,depth,depth,depth,depth]
  omega

theorem outputSize : depth (output (3 : Fin 4) 1 0) ≤ 2060 := by
  have h := rowSize
  rw [row,depth_and,depth_and,point,depth_and,divides,depth_ex] at h
  have b : depth (numeralF (0 : Fin 5) 1) ≤ 100 := by decide +kernel
  rw [output,depth_ex,depth_and]
  omega

private theorem impossible {Ξ : List (HF.Formula 5)} (h : D Ξ zeroLt 256) :
    D Ξ .bot 384 := by
  let w : HF.Formula 7 := andF (empty 1) (andF (empty 0) (.mem 1 0))
  let Δ := w :: Ξ.map (rename (Prepared.shiftSlots 5 2))
  have a : D Δ w 0 := ax List.mem_cons_self
  have b := a.right (of_decide_eq_true rfl)
  have no : D Δ (.imp (.mem 1 0) .bot) 50 :=
    ((b.left (by decide +kernel)).allE 1).enlarge (by decide) le_rfl
  have bad := ap no (b.right (by decide +kernel))
  have t : D Ξ (Prepared.telescope 5 2 w) 256 := by
    unfold zeroLt at h
    rw [Formula.compile,Term.compile,Term.compile,numeralF,numeralF] at h
    exact h
  exact pad (Prepared.openBlock (n:=5) (v:=.bot) (u:=w) (m:=2) t bad (by decide +kernel)
    (by decide)) (by decide)

private theorem contradictory {Θ : List (HF.Formula 5)}
    (r : D Θ (.eq 0 0) 165) (eq : D Θ (.eq 0 4) 165) :
    D (same.imp zeroLt :: Θ) .bot 384 := by
  have x : Trace Θ id cap 165 (.var 0) 0 := .var 0 r
  have y : Trace Θ id cap 165 (.var 4) 0 := .var 4 eq
  have test : D Θ same 201 := x.equal y (by decide +kernel)
  have f : D (same.imp zeroLt :: Θ) (same.imp zeroLt) 0 := ax List.mem_cons_self
  exact impossible (pad (ap f (push _ test)) (by decide))

private theorem conclude {Ξ : List (HF.Formula 4)}
    {a b c h v : HF.Formula 5}
    (u : D Ξ (.all (.imp a (.imp b (.imp c (.eq 0 4))))) 160)
    (refl : D Ξ (.all (.eq 0 0)) 0)
    (us : depth (.all (.imp a (.imp b (.imp c (.eq 0 4))))) ≤ 2060)
    (sm : depth (.all (.imp a (.imp (andF b c) (.imp h v)))) ≤ 2048)
    (bad : ∀ {Θ : List (HF.Formula 5)}, D Θ (.eq 0 0) 165 → D Θ (.eq 0 4) 165 →
      D (h :: Θ) .bot 384) :
    D Ξ (.all (.imp a (.imp (andF b c) (.imp h v)))) 416 := by
  let Δ := a :: Ξ.map (rename Fin.succ)
  let Θ := andF b c :: Δ
  have i : D Δ a 0 := ax List.mem_cons_self
  have j : D Θ (andF b c) 0 := ax List.mem_cons_self
  have g : D Δ (.imp a (.imp b (.imp c (.eq 0 4)))) 162 :=
    push _ (u.fresh.enlarge (max_le le_rfl (by unfold price cap; omega)) le_rfl)
  simp only [depth] at sm
  have room : price (andF b c) ≤ cap := by unfold price cap; omega
  have eq := ap (ap (push (andF b c) (ap g i)) (j.left room)) (j.right room)
  have r : D Θ (.eq 0 0) 165 :=
    push _ (push _ (refl.fresh.enlarge (by decide) (by decide)))
  have yes : D (h :: Θ) v 394 := by
    apply (push (v.imp .bot) (bad r eq)).impI.classical.enlarge _ le_rfl
    simp only [price,depth,cap]
    omega
  apply yes.impI.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,cap]
  omega

private theorem toStep {Ξ : List (HF.Formula 4)}
    (u : D Ξ unique 160) (refl : D Ξ (.all (.eq 0 0)) 0) : D Ξ step 416 :=
  conclude (a:=number 0) (b:=bound 0 3) (c:=divides 0 2 1)
    (h:=same.imp zeroLt) (v:=onward) u refl uniqueSize stepSize contradictory

private theorem dividesHere {Ξ : List (HF.Formula 4)}
    (h : D Ξ (output 3 1 0) 128) : D Ξ (divides 3 1 0) 176 := by
  let q : HF.Formula 5 := andF (numeralF 0 1) (factor 4 2 1)
  have a : D (q :: Ξ.map (rename Fin.succ)) q 0 := ax List.mem_cons_self
  have small : depth q ≤ 2060 := by
    have h := outputSize
    change depth (ex q) ≤ 2060 at h
    rw [depth_ex] at h
    omega
  have s : price q ≤ cap := by unfold price cap; omega
  have b : price (ex q)+64 ≤ cap := by rw [price,depth_ex]; unfold cap; omega
  have c : price (ex (factor (4 : Fin 5) 2 1))+64 ≤ cap := by
    rw [price,depth_ex]
    rw [show q = andF (numeralF 0 1) (factor 4 2 1) from rfl,depth_and] at small
    unfold cap
    omega
  exact h.exE ((a.right s).exFresh ((Nat.le_add_right ..).trans c)) b c

theorem room {k : Nat} (s : depth p ≤ k) (h : 24 + 4*k ≤ cap) :
    price p ≤ cap :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left 4 s) 24).trans h

theorem certificate {Ξ : List (HF.Formula 4)}
    (refl : D Ξ (.all (.eq 0 0)) 0)
    (c : D Ξ cancelAt 8)
    (r : D Ξ (number 3) 128) (l : D Ξ (number 2) 128)
    (m : D Ξ (number 1) 128) (d : D Ξ (number 0) 128)
    (a : D Ξ (bound 3 2) 128) (b : D Ξ (multiple 2 1) 128)
    (o : D Ξ (output 3 1 0) 128) : D Ξ row 512 := by
  have u := ap (ap (ap (ap (ap (ap (ap c r) l) m) d) a) b) o
  have s := toStep (pad u (by decide)) refl
  have p := (done a).and (done (dividesHere o))
  have block : Build Ξ row cap 488 := (done b).and (p.and (p.and (done s)))
  exact pad (block (room rowSize (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachCert
