import Hub.CodeAddSeedMul
import Hub.CodeSetOrderPairs
import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules
import Hub.CodeUnionAgreement
import Hub.CodeChainActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairCut
section


/-! # Induction on the output of a numerical pair

Separate the representable elements of one inductive set. The initial
and successor deductions make the separated set inductive, so the
definition of a number suffices even if the original set had extra
elements. No transitivity assumption on the set is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)

def predicate : HF.Formula 5 := hit 0
def separation : HF.Formula 0 := RawSeparate.sepF predicate

def part (X i : Fin n) := andF (.mem i X) (hit i)
def row (X B i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part X i)) ((part X i).imp (.mem i B))
def subsetLaw (X B : Fin n) : HF.Formula n := .all (row X.succ B.succ 0)
def subset (X : Fin n) := ex (subsetLaw X.succ 0)

open CodeInduction
open private Line.rename_and Line.rename_number Line.rename_pair Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {m : Nat}

theorem renRow (f : Fin n → Fin m) (X B i : Fin n) :
    rename f (row X B i) = row (f X) (f B) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameHit]

theorem renLaw (f : Fin n → Fin m) (X B : Fin n) :
    rename f (subsetLaw X B) = subsetLaw (f X) (f B) := by
  rw [subsetLaw,rename,renRow]
  rfl

theorem raiseClosed {v : HF.Formula 0} (p : HF.Formula (n+1))
    (b : Pf Γ (Order.closed n v) d) :
    Pf (p :: Γ.map (rename Fin.succ)) (Order.closed (n+1) v) d := by
  have h := AddSeed.raise p b
  unfold Order.closed at h ⊢
  rw [Line.rename_comp,show (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (n+1)) = Fin.elim0
    from funext (fun i => i.elim0)] at h
  exact h

theorem subsetShape : separation = Atoms.Equation.closeFive (subset 0) := by
  unfold separation RawSeparate.sepF predicate
  rw [renameHit]
  rfl

theorem partDepth (X i : Fin n) : depth (part X i) = 156 := by
  rw [part,depth_and,depth,hitDepth]
  rfl

theorem rowDepth (X B i : Fin n) : depth (row X B i) = 160 := by
  simp only [row,depth_and,depth,partDepth]
  rfl

theorem lawDepth (X B : Fin n) : depth (subsetLaw X B) = 161 := by
  rw [subsetLaw,depth,rowDepth]

theorem subDepth (X : Fin n) : depth (subset X) = 164 := by
  rw [subset,depth_ex,lawDepth]

theorem atSet (s : Order.closed n separation ∈ Γ) (X : Fin n) : Pf Γ (subset X) 10 := by
  rw [subsetShape] at s
  have r := Iteration.applyFive (k:=K) (p:=subset 0) s (by rw [price,subDepth]; decide) (fun _ => X)
  rw [subset,Line.rename_ex,renLaw] at r
  exact r

structure Cut (Γ : List (HF.Formula n)) (X B : Fin n) (d : Nat) : Prop where
  law : Pf Γ (subsetLaw X B) 0
  domain : Pf Γ (induct X) 0
  base : Pf Γ (Order.closed n first) d
  step : Pf Γ (Order.closed n nextF) d

theorem Cut.next (s : Cut Γ X B d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) X.succ B.succ d := by
  have l := AddSeed.raise p s.law
  rw [renLaw] at l
  exact ⟨l,AddSeed.raise p s.domain,raiseClosed p s.base,raiseClosed p s.step⟩

theorem Cut.atRow (a : Cut Γ X B d) (i : Fin n) : Pf Γ (row X B i) 2 := by
  have r := (a.law.allE i).enlarge (max_le le_rfl
    (show price (subsetLaw X B) ≤ K by rw [price,lawDepth]; decide)) le_rfl
  rw [renRow] at r
  exact r

theorem rowPrice (X B i : Fin n) : price (row X B i) ≤ K := by
  rw [price,rowDepth]
  decide

theorem partPrice (X i : Fin n) : price (part X i) ≤ K := by
  rw [price,partDepth]
  decide

theorem Cut.write (a : Cut Γ X B d) (m : Pf Γ (.mem i X) 24)
    (h : Pf Γ (hit i) (d+80)) : Pf Γ (.mem i B) (d+105) := by
  exact pad (ap ((a.atRow i).right (rowPrice ..)) (m.andI h (partPrice ..))) (by omega)

theorem Cut.read (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (part X i) 27 :=
  ap ((a.atRow i).left (rowPrice ..)) m

theorem Cut.zero (a : Cut Γ X B d) (u : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+141) := by
  have h : Pf Γ ((empty i).imp (hit i)) (d+2) := by
    have r := Deriv.specialiseBlock (n:=0) (m:=1) (ρ:=Fin.elim0)
      (p:=.imp (empty 0) (hit 0)) a.base (fun _ => i) (fun j => j.elim0)
      (by simp only [price,depth,hitDepth]; exact of_decide_eq_true rfl)
    rw [rename,renameHit] at r
    exact r
  have e := u.left (of_decide_eq_true rfl)
  have b := a.write (u.right (of_decide_eq_true rfl)) (pad (ap h e) (by omega))
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

theorem Cut.stepAt (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0)
    (u : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+141) := by
  have h : Pf Γ ((successor i j).imp ((hit i).imp (hit j))) (d+4) := by
    have r := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
      (p:=.imp (successor 1 0) ((hit 1).imp (hit 0))) a.step
      (SetArithmetic.two j i) (fun k => k.elim0)
      (by simp only [price,depth,hitDepth]; exact of_decide_eq_true rfl)
    rw [rename,rename,renameHit,renameHit] at r
    exact r
  have e := u.left (of_decide_eq_true rfl)
  have p := (a.read m).right (partPrice ..)
  have b := a.write (u.right (of_decide_eq_true rfl)) (pad (ap (ap h e) p) (by omega))
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpair
section



/-! # The decoder split from one Separation instance and a successor proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)

private theorem Cut.begins (a : Cut Γ X B d) : Pf Γ (starts B) (d+189) := by
  let p := zeroMem X.succ 0
  have b := (a.next p).zero (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.moves (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+189) := by
  have h : Pf Γ (closed X) 24 := a.domain.right (of_decide_eq_true rfl)
  have f : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (h.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap f ((a.read m).left (partPrice ..))
  let p := stepMem X.succ i.succ 0
  have b := (a.next p).stepAt (i:=i.succ) (j:=0) (AddSeed.raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) t b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.inductiveProof (a : Cut Γ X B d) : Pf Γ (induct B) (d+219) := by
  have c := (a.next (.mem 0 B.succ)).moves (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+195) := c.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (a.begins.andI f (of_decide_eq_true rfl)) (by omega)

private theorem Cut.result (a : Cut Γ X B d) (m : Pf Γ (number z) 0) :
    Pf Γ (hit z) (d+245) := by
  have f : Pf Γ ((induct B).imp (.mem z B)) 2 :=
    (m.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have h := ap f a.inductiveProof
  have r := ap ((a.atRow z).left (rowPrice ..)) h
  exact pad (r.right (partPrice ..)) (by omega)

theorem atNumber (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (b : Pf Γ (Order.closed n first) d) (s : Pf Γ (Order.closed n nextF) d)
    (m : Pf Γ (number z) 0) : Pf Γ (hit z) (d+341) := by
  let p := induct (0 : Fin (n+1))
  let q := subsetLaw (1 : Fin (n+2)) 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have x : Pf Δ p 0 := get List.mem_cons_self
  have t := atSet (Γ:=Δ) (.tail _ (freshLaw sep)) 0
  have c : Cut Θ 1 0 d :=
    ⟨get List.mem_cons_self,AddSeed.raise q x,raiseClosed q (raiseClosed p b),
      raiseClosed q (raiseClosed p s)⟩
  have h := c.result (z:=z.succ.succ) (AddSeed.raise q (AddSeed.raise p m))
  have zf : Pf Θ (rename Fin.succ (hit z.succ)) (d+245) := by
    rw [renameHit]
    exact h
  have l := Deriv.exE (p:=q) (q:=hit z.succ) t zf
    (by change price (subset (0 : Fin (n+1))) + 64 ≤ K; rw [price,subDepth]; decide)
    (by rw [price,hitDepth]; decide)
  have r : Pf Γ (ex p) 0 := get seed
  have zl : Pf Δ (rename Fin.succ (hit z)) (max 10 (d+245) + 48) := by
    rw [renameHit]
    exact l
  exact pad (Deriv.exE (p:=p) (q:=hit z) r zl
    (of_decide_eq_true rfl) (by rw [price,hitDepth]; decide)) (by omega)

theorem byInduction (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (b : Pf Γ (Order.closed n first) d) (s : Pf Γ (Order.closed n nextF) d) :
    Pf Γ (Order.closed n unpair) (d+347) := by
  let p := number (0 : Fin (n+1))
  have t := atNumber (Γ:=p :: Γ.map (rename Fin.succ)) (z:=0) (.tail _ (freshLaw seed))
    (.tail _ (freshLaw sep)) (raiseClosed p b) (raiseClosed p s) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (hit 0)))) (d+347)
  rw [rename,rename,renameHit]
  apply t.impI.allI.enlarge _ le_rfl
  simp only [p,price,depth,hitDepth]
  exact of_decide_eq_true rfl

/-- Both arithmetic seeds are proved in the same set environment. -/
theorem seedLaw {v : HF.Formula 0} (E : Env Γ) (a : Pf AddSeed.theory v 820) :
    Pf Γ (Order.closed n v) 820 := by
  apply (a.subst (Fin.elim0 : Fin 0 → Fin n)).weaken
  intro u h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  simp only [AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact E.r
  · exact E.s
  · exact E.t
  · exact E.m
  · exact E.ext
  · exact E.pair

theorem firstFromSets (E : Env Γ) : Pf Γ (Order.closed n first) 1158 := by
  let a := Order.closed n GroundMatrix.Terms.Addition.seedF
  let b := Order.closed n GroundMatrix.Terms.Multiplication.seedF
  have u := beginAt ((E.push a).push b) (.tail _ List.mem_cons_self) List.mem_cons_self
  apply u.supplyAll (e:=820) le_rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact seedLaw E AddSeed.multiply.initial
  rcases List.mem_cons.mp hp with rfl | hp
  · exact seedLaw E AddSeed.add.initial
  exact get hp

/-- The remaining arithmetic premise is the successor computation.
    In particular no seed or uniqueness laws for the two graphs are
    required as extra hypotheses of the parser. -/
theorem split (E : Env Γ) (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (step : Pf Γ (Order.closed n nextF) (2^224)) : Closed Γ unpair :=
  (byInduction (d:=2^224) seed sep (pad (firstFromSets E) (by decide)) step).enlarge
    (by decide) (by decide)

theorem forParser {Λ : List (HF.Formula 1)} (E : Env Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (sep : closedAtInput separation ∈ Λ)
    (step : Pf Λ (closedAtInput nextF) (2^224)) :
    Closed (Prepared.inputs Λ) unpair :=
  Deriv.weaken (Θ:=Prepared.inputs Λ) (split E seed sep step) (fun _ h => .tail _ (.tail _ h))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchEntries
section


/-! # Inserting the new pair and preserving all other keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def row (i a q g : Fin n) := andF (ordered i a q) (.mem q g)

theorem rowDepth (i a q g : Fin n) : depth (row i a q g) = 21 := rfl

theorem rowParts (u : Pf Γ (row i a q g) 0) :
    Pf Γ (ordered i a q) 24 ∧ Pf Γ (.mem q g) 24 := by
  have z : price (row i a q g) ≤ K := by rw [price,rowDepth]; decide
  exact ⟨u.left z,u.right z⟩

theorem writeEntry (u : Pf Γ (ordered i a q) 24) (m : Pf Γ (.mem q g) d)
    (pos : 24 ≤ d) : Pf Γ (entry g i a) (d+36) := by
  have r : Pf Γ (row i a q g) (d+24) := by
    apply pad (u.andI m (by change price (row i a q g) ≤ K; rw [price,rowDepth]; decide))
    omega
  exact Deriv.exI q r (by change price (entry g i a) ≤ K; rw [price,entryDepth]; decide)

private theorem acceptSelf (e : Env Γ) (g p v : Fin n) : Pf Γ (eligible p p g v) 246 := by
  let bad := neg (.eq p p)
  let a := andF (.mem p g) (neg (key v p))
  have r : Pf (bad :: Γ) bad 0 := get List.mem_cons_self
  have t := ap r ((e.push bad).refl p)
  exact (extra (neg a) t).impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem State.newEntry (k : State Γ g v w p A h) : Pf Γ (entry h v w) 307 :=
  writeEntry k.code (k.write (pad k.point (by decide)) (acceptSelf k.env g p v)) (by decide)

private theorem reverseNe (e : Env Γ) (b : Pf Γ (neg (.eq i v)) 0) :
    Pf Γ (neg (.eq v i)) 8 := by
  have u : Pf (.eq v i :: Γ) (.eq v i) 0 := get List.mem_cons_self
  exact (ap (extra _ b) ((e.push _).symm u)).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem State.keepRow (k : State Γ g v w p A h) (b : Pf Γ (neg (.eq i v)) 0)
    (u : Pf Γ (row i a q g) 0) : Pf Γ (entry h i a) 307 := by
  obtain ⟨d,m⟩ := rowParts u
  have no := notKeyOf k.env d (reverseNe k.env b)
  have hit := m.andI no (of_decide_eq_true rfl)
  have a : Pf Γ (eligible q p g v) 246 :=
    (extra (neg (.eq q p)) hit).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact writeEntry d (k.write (k.original m) a) (by decide)

private theorem State.keepEntry (k : State Γ g v w p A h) (b : Pf Γ (neg (.eq i v)) 0)
    (u : Pf Γ (entry g i a) 0) : Pf Γ (entry h i a) 355 := by
  let z := row i.succ a.succ 0 g.succ
  have r : Pf (z :: Γ.map (rename Fin.succ)) z 0 := get List.mem_cons_self
  have d := (k.next z).keepRow (i:=i.succ) (AddSeed.raise z b) r
  exact Deriv.exE (p:=z) (q:=entry h i a) u d
    (by rw [price,depth_ex]; unfold z; rw [rowDepth]; decide)
    (by rw [price,entryDepth]; decide)

theorem State.retained (k : State Γ g v w p A h) : Pf Γ (retain g h v) 367 := by
  let u := neg (HF.Formula.eq 1 v.succ.succ)
  let z := entry g.succ.succ 1 0
  have i := (k.fresh.fresh.push u).push z
  have d := i.keepEntry (i:=1) (a:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply d.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,z,u,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchEntries

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchCompare
section


/-! # Classifying entries in the new graph

At the chosen key, a surviving pair must equal the new code. At any
other key the same code already proves an entry in the old graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open SetArithmetic (two)
open private AddSeed.compare from Hub.CodeAddSeedBase

private theorem State.atKey (k : State Γ g v w p A h) (e : Pf Γ (.eq v i) 0)
    (u : Pf Γ (row i a q h) 0) : Pf Γ (.eq q p) 256 := by
  obtain ⟨d,m⟩ := rowParts u
  have yes := keyOf k.env d (pad e (by decide))
  have r : Pf (neg (.eq q p) :: Γ) (neg (.eq q p)) 0 := get List.mem_cons_self
  have no := (ap (extra _ (k.read m)) r).right (of_decide_eq_true rfl)
  have bad := ap no (extra _ yes)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem moveKey (e : Env Γ) (d : Pf Γ (.eq q p) 0) (v : Fin n) :
    Pf Γ (.imp (key v p) (key v q)) 93 := by
  have a : AddAdvance.Agree Γ (two p v) (two q v) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact ⟨e.symm d, pad d (by decide)⟩
    · exact ⟨pad (e.refl v) (by decide), pad (e.refl v) (by decide)⟩
  exact AddAdvance.congrFull e (key (1 : Fin 2) 0) (by decide) _ _ a (by decide)

private theorem State.offKey (k : State Γ g v w p A h) (e : Pf Γ (neg (.eq v i)) 0)
    (u : Pf Γ (row i a q h) 0) : Pf Γ (entry g i a) 285 := by
  obtain ⟨d,m⟩ := rowParts u
  have no := notKeyOf k.env d (pad e (by decide))
  have yes := keyOf k.env k.code (pad (k.env.refl v) (by decide))
  have t : Pf (.eq q p :: Γ) (.eq q p) 0 := get List.mem_cons_self
  have z := ap (moveKey (k.env.push _) t v) (extra _ yes)
  have b : Pf Γ (neg (.eq q p)) 224 :=
    (ap (extra _ no) z).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have old := (ap (k.read m) b).left (of_decide_eq_true rfl)
  exact writeEntry d old (by decide)

private theorem State.sameCode (k : State Γ g v w p A h) (e : Pf Γ (.eq v i) 0)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 435 := by
  have t := k.env.trans (k.atKey e l) (k.env.symm (k.atKey e r'))
  let d := HF.Formula.eq q r
  have c := AddSeed.compare (k.env.push d)
    (extra d (rowParts l).1) (extra d (rowParts r').1) (get List.mem_cons_self)
  exact (t.cut c).enlarge (of_decide_eq_true rfl) le_rfl

private theorem oldFunction (u : Pf Γ (functional g) 0) (i a b : Fin n) :
    Pf Γ (.imp (entry g i a) (.imp (entry g i b) (.eq a b))) 6 := by
  apply (((u.allE i).allE a).allE b).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

private theorem State.bothOld (k : State Γ g v w p A h) (e : Pf Γ (neg (.eq v i)) 0)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 287 :=
  ap (ap (oldFunction k.func i a b) (k.offKey e l)) (k.offKey e r')

theorem State.compareRows (k : State Γ g v w p A h)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 459 := by
  let t := HF.Formula.eq v i
  have e : Pf (neg t :: Γ) (neg t) 0 := get List.mem_cons_self
  have split : Pf Γ (orF t (neg t)) 2 := e.impI.enlarge (of_decide_eq_true rfl) le_rfl
  have s := (k.push t).sameCode (get List.mem_cons_self) (extra t l) (extra t r')
  have u := (k.push (neg t)).bothOld e (extra _ l) (extra _ r')
  exact AddAdvance.choose split s u
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchFunctional
section


/-! # Functionality, insertion and retention for the selected set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

private theorem State.values (k : State Γ g v w p A h)
    (l : Pf Γ (entry h i a) 0) (r : Pf Γ (entry h i b) 0) :
    Pf Γ (.eq a b) 555 := by
  let u := row i.succ a.succ 0 h.succ
  let z := row i.succ.succ b.succ.succ 0 h.succ.succ
  let Δ := u :: Γ.map (rename Fin.succ)
  let Θ := z :: Δ.map (rename Fin.succ)
  have left : Pf Θ (row i.succ.succ a.succ.succ 1 h.succ.succ) 0 :=
    AddSeed.raise z (get (Γ:=Δ) (p:=u) (d:=0) List.mem_cons_self)
  have right : Pf Θ z 0 := get List.mem_cons_self
  have c := ((k.next u).next z).compareRows left right
  have j : Pf Δ (ex z) 0 := AddSeed.raise u r
  have d := Deriv.exE (p:=z) (q:=.eq a.succ b.succ) j c
    (by rw [price,depth_ex]; unfold z; rw [rowDepth]; decide) (of_decide_eq_true rfl)
  exact Deriv.exE (p:=u) (q:=.eq a b) l d
    (by rw [price,depth_ex]; unfold u; rw [rowDepth]; decide) (of_decide_eq_true rfl)

theorem State.functional (k : State Γ g v w p A h) : Pf Γ (functional h) 571 := by
  let l := entry h.succ.succ.succ 2 1
  let r := entry h.succ.succ.succ 2 0
  have u := ((k.fresh.fresh.fresh.push l).push r).values (i:=2) (a:=1) (b:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply u.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,l,r,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

theorem State.finish (k : State Γ g v w p A h) : Pf Γ (patched g v w h) 595 := by
  have u := k.newEntry.andI k.retained
    (by rw [price,depth_and,entryDepth,AddAdvance.retainDepth]; decide)
  exact k.functional.andI u
    (by change price (patched g v w h) ≤ K; rw [price,AddAdvance.patchedDepth]; decide)

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchFunctional

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchBound
section


/-! # A set containing the old graph and the new pair

The separating domain is the union of {g,{p}}. Only the two inclusions
are used. The spare parameter of the separation instance is set to w.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open Atoms.Equation (join joinIn)

structure Basis (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  sets : Order.closed n (PureZFCore.sentence .union) ∈ Γ
  sep : Order.closed n (RawSeparate.sepF P) ∈ Γ

theorem Basis.push (k : Basis Γ) (u : HF.Formula n) : Basis (u :: Γ) :=
  ⟨k.env.push u,.tail _ k.sets,.tail _ k.sep⟩

theorem Basis.fresh (k : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨k.env.fresh,List.mem_map_of_mem (f:=rename Fin.succ) k.sets,
    List.mem_map_of_mem (f:=rename Fin.succ) k.sep⟩

theorem Basis.next (k : Basis Γ) (u : HF.Formula (n+1)) :
    Basis (u :: Γ.map (rename Fin.succ)) := k.fresh.push u

theorem Basis.union (k : Basis Γ) (C : Fin n) : Pf Γ (ex (join C.succ 0)) 2 := by
  have t : Deriv Γ (.all (ex (join 1 0))) 0 0 := .hyp k.sets
  exact (t.allE C).enlarge (of_decide_eq_true rfl) le_rfl

theorem Basis.separation (k : Basis Γ) (p g v A w : Fin n) :
    Pf Γ (separate p g v A) 10 := by
  have t : Deriv Γ (.all (.all (.all (.all (.all (separate 1 2 3 0)))))) 0 0 := .hyp k.sep
  apply (((((t.allE w).allE v).allE g).allE p).allE A).enlarge _ le_rfl
  simp only [price,depth_rename,depth,sepDepth,K,cap]
  decide

theorem inUnion (u : Pf Γ (join C A) 0) (l : Pf Γ (.mem x C) 80)
    (r : Pf Γ (.mem q x) 80) : Pf Γ (.mem q A) 117 := by
  have t : Pf Γ (andF ((HF.Formula.mem q A).imp (joinIn C q))
      ((joinIn C q).imp (.mem q A))) 2 :=
    (u.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  have j : Pf Γ (joinIn C q) 116 :=
    Deriv.exI x (l.andI r (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact ap (t.right (of_decide_eq_true rfl)) j

theorem cover (u : Pf Γ (join C A) 0) (l : Pf Γ (.mem g C) 80) :
    Pf Γ (covers g A) 123 := by
  let m := HF.Formula.mem 0 g.succ
  have d := inUnion (C:=C.succ) (A:=A.succ) (q:=0) (x:=g.succ)
    (AddSeed.raise m u) (AddSeed.raise m l) (get List.mem_cons_self)
  exact d.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchBuild
section



/-! # Opening and closing the five set witnesses

Select the new graph inside the union of the old graph and the singleton
of the new code. Discharge the graph, union, doubleton, singleton and
ordered pair witnesses in that order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open Atoms.Equation (join)

private theorem room (g v w : Fin n) : price (patch g v w) + 64 ≤ K := by
  rw [price, AddAdvance.patchDepth]
  decide

private theorem Basis.atBound (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (m : Pf Γ (.mem p A) 117) (c : Pf Γ (covers g A) 123) :
    Pf Γ (patch g v w) 655 := by
  let u := selected p.succ g.succ v.succ A.succ 0
  have s : State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ 0 :=
    ⟨k.env.next u,AddSeed.raise u f,AddSeed.raise u d,AddSeed.raise u m,AddSeed.raise u c,
     get List.mem_cons_self⟩
  have z : price (patch g v w) ≤ K := (Nat.le_add_right _ _).trans (room g v w)
  have a := Deriv.exFresh (p:=patched g.succ v.succ w.succ 0) s.finish z
  exact Deriv.exE (p:=u) (q:=patch g v w) (k.separation p g v A w) a
    (by change price (separate p g v A) + 64 ≤ K; rw [price,sepDepth]; decide) (room g v w)

private theorem Basis.atBoth (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (l : Pf Γ (doubleton p p S) 48)
    (r : Pf Γ (doubleton g S C) 48) : Pf Γ (patch g v w) 703 := by
  let u := join C.succ 0
  let Δ := u :: Γ.map (rename Fin.succ)
  have t : Pf Δ u 0 := get List.mem_cons_self
  have m := inUnion (x:=S.succ) (q:=p.succ) t
    (AddSeed.raise u (k.env.rightMem r)) (AddSeed.raise u (k.env.rightMem l))
  have c := cover (g:=g.succ) t (AddSeed.raise u (leftMem k.env r))
  have a := (k.next u).atBound (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (AddSeed.raise u f) (AddSeed.raise u d) m c
  exact Deriv.exE (p:=u) (q:=patch g v w) (k.union C) a (of_decide_eq_true rfl) (room g v w)

private theorem Basis.atSingle (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (l : Pf Γ (doubleton p p S) 48) :
    Pf Γ (patch g v w) 751 := by
  let u := doubleton g.succ S.succ 0
  have a := (k.next u).atBoth (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (S:=S.succ) (C:=0) (AddSeed.raise u f) (AddSeed.raise u d)
    (AddSeed.raise u l) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (AddSeed.make k.env.pair g S) a
    (of_decide_eq_true rfl) (room g v w)

private theorem Basis.atCode (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) : Pf Γ (patch g v w) 799 := by
  let u := doubleton p.succ p.succ 0
  have a := (k.next u).atSingle (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (S:=0) (AddSeed.raise u f) (AddSeed.raise u d) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (AddSeed.make k.env.pair p p) a
    (of_decide_eq_true rfl) (room g v w)

theorem Basis.build (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (v w : Fin n) : Pf Γ (patch g v w) 847 := by
  let u := ordered v.succ w.succ 0
  have a := (k.next u).atCode (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=0)
    (AddSeed.raise u f) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (makePairs k.env.pair v w) a
    (of_decide_eq_true rfl) (room g v w)

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatch
section


/-! # Updating a functional graph from one bounded separation instance

The pure deduction has height 861. The ground equality, pairing and
union proofs are already available. Supplying separation at height 16323
gives the graph update at 17184 and addition at a successor at 18434.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def assumptions := RawSeparate.sepF P :: PureZFCore.sentence .union :: AddSeed.theory

private theorem baseLaws : Basis assumptions :=
  ⟨(AddSeed.env.push (PureZFCore.sentence .union)).push (RawSeparate.sepF P),
    .tail _ List.mem_cons_self, List.mem_cons_self⟩

theorem purePatch : Pf assumptions patchF 861 := by
  have k := baseLaws.fresh.fresh.fresh.push (functional 2)
  have u := k.build (g:=2) (get List.mem_cons_self) 1 0
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,functionalDepth,AddAdvance.patchDepth,K,cap]
  decide

private theorem supply (sep : Fact start (RawSeparate.sepF P) 16323) :
    Supply start Fin.elim0 assumptions cap 16323 := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact sep
  rcases List.mem_cons.mp hp with rfl | hp
  · exact unionAtSetup.enlarge (by decide) (by decide)
  exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)

theorem update (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start patchF 17184 :=
  purePatch.transport le_rfl (supply sep)

theorem priced (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start advanceF 18434 :=
  AddAdvance.priced (d:=14200)
    (AddAdvance.Cycle.asymmetry.enlarge (by decide) le_rfl) (update sep)

theorem bySeparation (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start advanceF cap :=
  AddAdvance.Cycle.byPatch ((update sep).enlarge le_rfl (by decide))

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceOpen
section




/-! # Three witnesses for the product graph

Both an arithmetic iteration and a single multiplication step open three
witnesses. Their continuations use exactly the same renaming and incur
three existential eliminations. The outer three witnesses are the graph,
the empty index, and the empty initial value. The inner witnesses are
the previous product, the next index, and the next product.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

abbrev up (p : HF.Formula n) : HF.Formula (n+3) :=
  rename Fin.succ (rename Fin.succ (rename Fin.succ p))

abbrev liftSlot (i : Fin n) := i.succ.succ.succ

def scope (Γ : List (HF.Formula n)) (u : HF.Formula (n+3)) :=
  u :: (ex u :: (ex (ex u) :: Γ.map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)

theorem carry (a : Pf Γ p d) (u : HF.Formula (n+3)) :
    Pf (scope Γ u) (up p) d :=
  AddSeed.raise u (AddSeed.raise (ex u) (AddSeed.raise (ex (ex u)) a))

theorem witness (Γ : List (HF.Formula n)) (u : HF.Formula (n+3)) :
    Pf (scope Γ u) u 0 := get List.mem_cons_self

theorem openThree {u : HF.Formula (n+3)} (a : Pf Γ (ex (ex (ex u))) d)
    (b : Pf (scope Γ u) (up p) e) (hu : depth u ≤ 128) (hp : depth p ≤ 128) :
    Pf Γ p (max d e + 144) := by
  let Δ := ex (ex u) :: Γ.map (rename Fin.succ)
  let Θ := ex u :: Δ.map (rename Fin.succ)
  have l : Pf Δ (ex (ex u)) 0 := get List.mem_cons_self
  have r : Pf Θ (ex u) 0 := get List.mem_cons_self
  have h := r.exE (q:=rename Fin.succ (rename Fin.succ p)) b
    (by rw [price,depth_ex]; unfold K cap; omega)
    (by simp only [price,depth_rename,K,cap]; omega)
  have s := l.exE (q:=rename Fin.succ p) h
    (by simp only [price,depth_ex,K,cap]; omega)
    (by simp only [price,depth_rename,K,cap]; omega)
  exact pad (a.exE (q:=p) s (by simp only [price,depth_ex,K,cap]; omega)
    (by unfold price K cap; omega)) (by omega)

theorem packThree {u : HF.Formula (n+3)} (i j k : Fin n) (hu : depth u ≤ 128)
    (a : Pf Γ (rename (atSlot k)
      (rename (Fin.cases 0 (Fin.succ ∘ atSlot j))
      (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot i))) u))) d) :
    Pf Γ (ex (ex (ex u))) (d+36) := by
  let x := rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot i))) u
  let y := rename (Fin.cases 0 (Fin.succ ∘ atSlot j)) x
  have b : Pf Γ (ex y) (d+12) := Deriv.exI k a
    (by simp only [price,depth_ex,y,x,depth_rename,K,cap]; omega)
  have c : Pf Γ (ex (ex x)) (d+24) := Deriv.exI j b
    (by simp only [price,depth_ex,x,depth_rename,K,cap]; omega)
  exact Deriv.exI i c (by simp only [price,depth_ex,K,cap]; omega)

end Q5Bounds.Frontend.SetProof.MulAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceStep
section


/-! # Preserving a multiplication step

The addition formula relates the old product a, the fixed argument x,
and the new product b, in this order. Only the entry tests change graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open AddAdvance (graph)

def node (g x i a j b : Fin n) : HF.Formula n :=
  andF (entry g i a) (andF (successor i j) (andF (graph a x b) (entry g j b)))

def body (g x i : Fin n) := node (liftSlot g) (liftSlot x) (liftSlot i) 2 1 0
def one (g x i : Fin n) := ex (ex (ex (body g x i)))
def steps (g x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 y.succ) (one g.succ x.succ 0))

theorem nodeDepth (g x i a j b : Fin n) : depth (node g x i a j b) = 85 := by
  simp only [node,depth_and,entryDepth,succDepth,graphDepth]
  rfl

theorem bodyDepth (g x i : Fin n) : depth (body g x i) ≤ 128 :=
  (nodeDepth ..).le.trans (by decide)

theorem oneDepth (g x i : Fin n) : depth (one g x i) = 94 := by
  simp only [one,body,depth_ex,nodeDepth]

theorem stepsDepth (g x y : Fin n) : depth (steps g x y) = 96 := by
  simp only [steps,depth,oneDepth]
  rfl

private theorem assemble (l : Pf Γ (entry h i a) 522) (s : Pf Γ (successor i j) 256)
    (t : Pf Γ (graph a x b) 256) (r : Pf Γ (entry h j b) 522) :
    Pf Γ (node h x i a j b) 594 := by
  have u := t.andI r (by rw [price,depth_and,graphDepth,entryDepth]; decide)
  have z := s.andI u (by simp only [price,depth_and,succDepth,graphDepth,entryDepth]; decide)
  exact l.andI z (by change price (node h x i a j b) ≤ K; rw [price,nodeDepth]; decide)

theorem makeStep (l : Pf Γ (entry h i a) 522) (s : Pf Γ (successor i j) 256)
    (t : Pf Γ (graph a x b) 256) (r : Pf Γ (entry h j b) 522) :
    Pf Γ (one h x i) 630 := by
  refine packThree (u:=body h x i) (d:=594) a j b (bodyDepth ..) ?_
  change Pf Γ (node h x i a j b) 594
  exact assemble l s t r

private theorem replay (k : Keep Γ g h y v)
    (m : Pf Γ (.mem i y) 0) (u : Pf Γ (node g x i a j b) 0) :
    Pf Γ (one h x i) 630 := by
  have z : price (node g x i a j b) ≤ K := by rw [price,nodeDepth]; decide
  have km : price (andF (successor i j) (andF (graph a x b) (entry g j b))) ≤ K :=
    by simp only [price,depth_and,succDepth,graphDepth,entryDepth]; decide
  have kr : price (andF (graph a x b) (entry g j b)) ≤ K :=
    by rw [price,depth_and,graphDepth,entryDepth]; decide
  have d := u.right z
  have r := d.right km
  have s := pad (d.left km) (show 48 ≤ 256 by decide)
  exact makeStep (k.copy (pad (k.asymm m) (by decide)) (pad (u.left z) (by decide))) s
    (pad (r.left kr) (by decide)) (k.copy (k.before m s) (pad (r.right kr) (by decide)))

theorem oldStep (k : Keep Γ g h y v) (m : Pf Γ (.mem i y) 0)
    (u : Pf Γ (one g x i) 128) : Pf Γ (one h x i) 774 := by
  let t := body g x i
  have a := ((k.next (ex (ex t))).next (ex t)).next t
  have b : Pf (scope Γ t) (.mem (liftSlot i) (liftSlot y)) 0 := carry m t
  have d : Pf (scope Γ t) (one (liftSlot h) (liftSlot x) (liftSlot i)) 630 :=
    replay a b (witness Γ t)
  have b' : Pf (scope Γ t) (up (one h x i)) 630 := by
    change Pf _ (one (liftSlot h) (liftSlot x) (liftSlot i)) 630
    exact d
  exact openThree (p:=one h x i) (u:=t) (e:=630) u b' (bodyDepth ..)
    ((oneDepth ..).le.trans (by decide))

/-! # The terminal multiplication step

The new literals are at y and v. An index equal to y receives this final
step by the common congruence theorem at depth 94. Old indices are covered
by the preceding replay lemma.
-/
open SetArithmetic (three)
open AddAdvance (graph Agree congrFull)

private theorem moveLast (a : Env Γ) (t : Pf Γ (one h x y) 630)
    (e : Pf Γ (.eq i y) 0) : Pf Γ (one h x i) 1198 := by
  have d : Agree Γ (three h x y) (three h x i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))
    · exact ⟨pad (a.refl h) (by decide),pad (a.refl h) (by decide)⟩
    · exact ⟨pad (a.refl x) (by decide),pad (a.refl x) (by decide)⟩
    · exact ⟨a.symm e,pad e (by decide)⟩
  have f := congrFull a (one (0 : Fin 3) 1 2) (by rw [oneDepth]; decide) _ _ d (by decide)
  rw [oneDepth] at f
  have k : Pf Γ (.imp (one h x y) (one h x i)) 1197 := f
  exact ap k t

private theorem atIndex (k : Keep Γ g h y v)
    (s : Pf Γ (successor y v) 256) (old : Pf Γ (steps g x y) 120)
    (last : Pf Γ (one h x y) 630) (m : Pf Γ (.mem i v) 0) :
    Pf Γ (one h x i) 1222 := by
  let p := HF.Formula.mem i y
  let q := HF.Formula.eq i y
  have bound : price (steps g x y) ≤ K := by rw [price,stepsDepth]; decide
  have f : Pf Γ (.imp p (one g x i)) 122 := (old.allE i).enlarge (max_le le_rfl bound) le_rfl
  have u : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have l := oldStep (k.push p) u (pad (ap (extra _ f) u) (by decide))
  have r := moveLast (k.env.push q) (i:=i) (extra q last) (get List.mem_cons_self)
  exact choose (ap (successorTest s i).1 m) l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [oneDepth]; decide)

theorem extend (k : Keep Γ g h y v) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (old : Pf Γ (steps g x y) 120)
    (l : Pf Γ (entry g y c) 128) (r : Pf Γ (entry h v w) 522) :
    Pf Γ (steps h x v) 1228 := by
  have last := makeStep (k.copy (pad k.notSelf (by decide)) l) s t r
  let m := HF.Formula.mem 0 v.succ
  have f := atIndex (i:=0) (x:=x.succ) (k.next m)
    (AddSeed.raise m s) (AddSeed.raise m old) (AddSeed.raise m last) (get List.mem_cons_self)
  apply f.impI.allI.enlarge _ le_rfl
  simp only [price,depth,oneDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.MulAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceGraph
section


/-! # Updating the product iteration

The same graph update used for addition keeps the two witnesses of
emptiness. Its entry at the empty key is preserved by Keep.initial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open AddAdvance (graph)
variable {o : Fin n}

def state (g x y c o b : Fin n) := andF (empty o) (andF (empty b)
  (andF (entry g o b) (andF (entry g y c) (andF (functional g) (steps g x y)))))

def record (x y c : Fin n) := state 2 (liftSlot x) (liftSlot y) (liftSlot c) 1 0
def run (x y c : Fin n) := ex (ex (ex (record x y c)))

theorem stateDepth (g x y c o b : Fin n) : depth (state g x y c o b) = 111 := by
  simp only [state,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]
  rfl

theorem recordDepth (x y c : Fin n) : depth (record x y c) ≤ 128 :=
  (stateDepth ..).le.trans (by decide)

theorem runDepth (x y c : Fin n) : depth (run x y c) = 120 := by
  simp only [run,record,depth_ex,stateDepth]

private theorem publish (u : Pf Γ (state h x v w o b) 1348) : Pf Γ (run x v w) 1384 := by
  refine packThree (u:=record x v w) (d:=1348) h o b (recordDepth ..) ?_
  change Pf Γ (state h x v w o b) 1348
  exact u

private theorem replaceGraph (p : AddAdvance.Parts Γ g h y v w)
    (s : Pf Γ (successor y v) 256) (t : Pf Γ (graph c x w) 256)
    (u : Pf Γ (state g x y c o b) 0) : Pf Γ (run x v w) 1384 := by
  have room : price (state g x y c o b) ≤ K := by rw [price,stateDepth]; decide
  have z := u.left room
  have m := u.right room
  have e := m.left (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have r := m.right (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have i := r.left (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have j := r.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have l := j.left (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have f := j.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have old := f.right (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have first := p.keep.initial z (pad i (by decide))
  have all := extend p.keep s t old (pad l (by decide)) (pad p.last (by decide))
  have a := p.func.andI all (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have b' := p.last.andI a (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have c' := first.andI b' (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have d := e.andI c' (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  exact publish (o:=o) (b:=b) (h:=h) (z.andI d
    (by change price (state h x v w o b) ≤ K; rw [price,stateDepth]; decide))

private theorem atState (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (u : Pf Γ (state g x y c o b) 0) :
    Pf Γ (run x v w) 1432 := by
  have a := u.right (show price (state g x y c o b) ≤ K by rw [price,stateDepth]; decide)
  have d := a.right (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have e := d.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have f := e.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have funG := f.left (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  let p := AddAdvance.patched g.succ v.succ w.succ 0
  have fresh : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have sy : Pf (p :: Γ.map (rename Fin.succ)) (successor y.succ v.succ) 256 :=
    AddSeed.raise p s
  have next := replaceGraph (x:=x.succ) (c:=c.succ) (o:=o.succ) (b:=b.succ)
    ((k.next p).parts sy fresh) sy (AddSeed.raise p t) (AddSeed.raise p u)
  exact Deriv.exE (p:=p) (q:=run x v w) (k.make funG v w) next
    (by rw [price,depth_ex]; unfold p; rw [AddAdvance.patchedDepth]; decide)
    (by rw [price,runDepth]; decide)

open private Line.rename_comp from Hub.ClassCost

set_option maxHeartbeats 260000 in
theorem update (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (u : Pf Γ (run x y c) 72) : Pf Γ (run x v w) 1576 := by
  let r := record x y c
  have e := ((k.next (ex (ex r))).next (ex r)).next r
  have d := atState (x:=liftSlot x) (y:=liftSlot y) (c:=liftSlot c)
    (v:=liftSlot v) (w:=liftSlot w) (g:=2) (o:=1) (b:=0) e
    (carry s r) (carry t r) (witness Γ r)
  have result : Pf (scope Γ r) (up (run x v w)) 1432 := by
    unfold up
    rw [Line.rename_comp,Line.rename_comp]
    exact d
  exact openThree (p:=run x v w) (u:=r) (e:=1432) u result (recordDepth ..)
    ((runDepth ..).le.trans (by decide))

end Q5Bounds.Frontend.SetProof.MulAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance
section


/-! # Closed successor rule for multiplication

The fixed argument appears on the right of the sum in each product
update. The new product's number predicate comes directly from this sum.
The same two set laws used for the addition update are discharged here.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open AddAdvance (graph premises)
open private AddAdvance.basis AddAdvance.five from Hub.CodeAddSeedMul

def product (x y c : Fin n) :=
  andF (number x) (andF (number y) (andF (number c) (run x y c)))

theorem productDepth (x y c : Fin n) : depth (product x y c) = 129 := by
  simp only [product,depth_and,numDepth,runDepth]
  rfl

private theorem third (a : Pf Γ (graph c x w) 0) : Pf Γ (number w) 72 := by
  have l := a.right (show price (graph c x w) ≤ K by rw [price,graphDepth]; decide)
  have r := l.right (by simp only [price,depth_and,numDepth,AddAdvance.runDepth]; decide)
  exact r.left (by rw [price,depth_and,numDepth,AddAdvance.runDepth]; decide)

theorem nextProduct (k : Basis Γ) (a : Pf Γ (product x y c) 0)
    (s : Pf Γ (successor y v) 24) (t : Pf Γ (graph c x w) 0) :
    Pf Γ (product x v w) 1648 := by
  have r : price (product x y c) ≤ K := by rw [price,productDepth]; decide
  have b := a.right r
  have z : price (andF (number y) (andF (number c) (run x y c))) ≤ K := by
    simp only [price,depth_and,numDepth,runDepth]
    decide
  have ny := isSuccNumber k.env (pad (b.left z) (by decide)) s
  have run₀ := (b.right z).right (by rw [price,depth_and,numDepth,runDepth]; decide)
  have run₁ := update k (pad s (by decide)) (pad t (by decide)) run₀
  have u := (third t).andI run₁ (by rw [price,depth_and,numDepth,runDepth]; decide)
  have j := ny.andI u (by simp only [price,depth_and,numDepth,runDepth]; decide)
  exact (a.left r).andI j (by change price (product x v w) ≤ K; rw [price,productDepth]; decide)

private theorem close {a b c d : HF.Formula 5} (u : Pf (c :: b :: a :: AddAdvance.five) d 1648)
    (ha : depth a ≤ 129) (hb : depth b ≤ 129) (hc : depth c ≤ 129) (hd : depth d ≤ 129) :
    Pf premises (.all (.all (.all (.all (.all (a.imp (b.imp (c.imp d)))))))) 1674 := by
  unfold AddAdvance.five at u
  apply u.impI.impI.impI.allI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

set_option maxHeartbeats 320000 in
theorem pureAdvance : Pf premises advanceF 1674 := by
  let a := product (4 : Fin 5) 3 2
  let b := successor (3 : Fin 5) 1
  let c := graph (2 : Fin 5) 4 0
  have k : Basis (c :: b :: a :: AddAdvance.five) :=
    ((AddAdvance.basis.fresh.fresh.fresh.fresh.fresh.push a).push b).push c
  have u := nextProduct (x:=4) (y:=3) (c:=2) (v:=1) (w:=0) k
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have t := close (a:=a) (b:=b) (c:=c) (d:=product 4 1 0) u (productDepth ..).le
    ((succDepth ..).le.trans (by decide)) ((graphDepth ..).le.trans (by decide)) (productDepth ..).le
  exact t

theorem priced : Fact start advanceF 18858 := by
  have s : Supply start Fin.elim0 premises cap 17184 := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact AddAdvance.Cycle.asymmetry.enlarge (by decide) (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Patch.update Patch.separation
    exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)
  exact pureAdvance.transport le_rfl s

theorem advance : Fact start advanceF cap := priced.enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.MulAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePathSeparateOwner
section




/-! # Ground Separation for the history path predicates

The element is slot 0 of the predicate. The open scheme uses slot 0
for the bounding set, followed by the remaining predicate arguments.

The parameter δ measures additional predicate depth beyond 1000.
Each such layer costs at most four ranks and twelve steps of equality
transport. Setting δ to zero recovers the original small-instance bounds.
-/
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

def select (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a x : Idx F) :=
  (lit x a).conj (atArg P σ x)

def point (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a b x : Idx F) :=
  (lit x b).iff (select P σ a x)

def owner (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  (point P (up ∘ σ) (up a) (up b) .here).forallFreeTop Kind.raw

def law (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff (select P (up ∘ σ) (up a) .here)).forallFreeTop Kind.raw

def result (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) :=
  owner P (up ∘ σ) (up a) .here

theorem argRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (atArg P σ x) ≤ (4018+4*δ) :=
  (ambientCost P _).trans (by omega)

theorem selectRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a x : Idx F) :
    formulaRank (select P σ a x) ≤ (4020+4*δ) := by
  have h := argRank p σ x
  simp only [select,formulaRank,litRank]
  omega

theorem pointRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a b x : Idx F) :
    formulaRank (point P σ a b x) ≤ (4030+4*δ) := by
  have h := selectRank p σ a x
  simp only [point,formulaRank,litRank]
  omega

theorem ownerRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ (4032+4*δ) := by
  have r := pointRank p (up ∘ σ) (up a) (up b) .here
  rw [owner,formulaRank_all]; omega

theorem rSelect (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a x : Idx F) :
    (select P σ a x).renameFree ρ = select P (fun i => ρ (σ i)) (ρ a) (ρ x) := by
  refine congrArg₂ Formula.conj rfl ?_
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (atArg P σ x)).symm ?_
  change inst (ambient P (Fin.cases (nm x) (nm ∘ σ))) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

theorem rPoint (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a b x : Idx F) :
    (point P σ a b x).renameFree ρ =
      point P (fun i => ρ (σ i)) (ρ a) (ρ b) (ρ x) := by
  rw [point,rIff,rSelect]; rfl

theorem rOwner (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a b : Idx F) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,rPoint]; rfl

theorem rLaw (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a : Idx F) (l : C F) :
    (law P σ a l).renameFree ρ = law P (fun i => ρ (σ i)) (ρ a) (ρ l) := by
  rw [law,rename_forall,rIff,rSelect]; rfl

theorem pushMax (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem lawAt (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l)) (x : Idx F) :
    Deduction Γ ((belongs (nm x) (.fvar l)).iff (select P σ a x)) (6000+4*δ) 1 := by
  have h := Deduction.hyp cl
  unfold law at h
  have i := h.allE (nm x)
  rw [atRaw,rIff,rSelect] at i
  apply i.enlarge _ le_rfl
  have t := selectRank p (up ∘ σ) (up a) .here
  simp only [formulaRank,rank_belongs,pushMax,max_le_iff]; omega

private theorem pointAt (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l))
    (f : Ref Γ (packet a l l b)) (o : RawUnion.OrderTests Γ 160) (x : Idx F) :
    Deduction Γ (point P σ a b x) (6000+4*δ) 180 := by
  have m := memberAt f x
  unfold RawCollect.unary at m
  have w := lawAt p cl x
  have su := selectRank p σ a x
  have out : Deduction Γ ((lit x b).imp (select P σ a x)) (6000+4*δ) 20 := by
    have h : Deduction (lit x b :: Γ) (lit x b) 0 0 := .hyp .here
    have z := ((fwd m).weaken (lit x b)).mp h
    apply (((fwd w).weaken _).mp z.right).intro.enlarge _ (by decide)
    simp only [formulaRank,rank_belongs,lowerRank,litRank,pushMax,max_le_iff]; omega
  have inn : Deduction Γ ((select P σ a x).imp (lit x b)) (6000+4*δ) 175 := by
    have s : Deduction (select P σ a x :: Γ) (select P σ a x) 0 0 := .hyp .here
    have y : Deduction Γ ((lit x a).imp (lower x a)) 5961 162 := by
      apply ((o.down.allEBound (nm a)).allEBound (nm x)).enlarge <;> exact of_decide_eq_true rfl
    have z : Deduction Γ ((lower x a).imp ((lower a b).imp (lower x b))) 5961 163 := by
      apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm x)).enlarge
        <;> exact of_decide_eq_true rfl
    have ab : Deduction Γ (lower a b) 100 1 := by
      have u := Deduction.hyp f
      unfold packet at u
      apply u.left.enlarge _ le_rfl
      simp only [formulaRank,RawCollect.membersRank,RawCollect.oneRank,lowerRank]
      decide
    have v := ((z.weaken _).mp ((y.weaken _).mp s.left)).mp (ab.weaken _)
    have t := (w.backward.weaken _).mp s
    apply ((m.backward.weaken _).mp (v.andI t)).intro.enlarge _ (by decide)
    have r := argRank p σ x
    simp only [formulaRank,rank_belongs,lowerRank,litRank,select,pushMax,max_le_iff]; omega
  apply (iffIntro out inn).enlarge _ (by decide)
  simp only [formulaRank,litRank,pushMax,max_le_iff]; omega

private theorem issueOwner (h : Inputs Γ d) (ed : d ≤ 40)
    (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l)) :
    Deduction Γ ((result P σ a).existsFreeTop Kind.raw) (6000+4*δ) 192 := by
  let q := packet (up a) (up l) (up l) (.here : Idx (.raw :: F))
  let Δ := q :: liftHyps .raw Γ
  have r := raiseRef cl
  rw [Compose.weaken,rLaw] at r
  have o := (h.push .raw q).order.lift
  have u : RawUnion.OrderTests (liftHyps .raw Δ) 160 :=
    ⟨o.down.enlarge le_rfl (by omega),o.trans.enlarge le_rfl (by omega)⟩
  have i : Ref Δ (law P (up ∘ σ) (up a) (up l)) := .there r
  have j := raiseRef i
  rw [Compose.weaken,rLaw] at j
  have k : Ref Δ q := .here
  have t := pointAt p j (RawCollect.raisePacket k) u .here
  have g : Deduction Δ (result P σ a) (6000+4*δ) 181 := by
    apply t.allI.enlarge _ le_rfl
    have s := pointRank p (up ∘ (up ∘ σ)) (up (up a)) (up (.here : Idx (.raw :: F))) .here
    exact max_le le_rfl ((Nat.add_le_add_right s 2).trans (by omega))
  obtain ⟨x,xr,xh⟩ := g
  have rk : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
  have y : Deduction Δ (((result P σ a).existsFreeTop Kind.raw : Form F).weakenFree Kind.raw)
      (6000+4*δ) 182 := by
    refine ⟨x.exIHere,?_,?_⟩
    · erw [rank_exIHere]; simp only [sortRank,pushMax,max_le_iff]; omega
    · erw [height_exIHere]; omega
  have v := RawCollect.issueAt h.issue a l l
  unfold RawCollect.issue at v
  apply (v.exE (q:=(result P σ a).existsFreeTop Kind.raw) y).enlarge _ (by omega)
  have r : formulaRank q ≤ 100 := RawCollect.packetRank ..
  unfold q at r
  rw [formulaRank_ex]
  simp only [sortRank,pushMax,max_le_iff]; omega

/-- The fresh literal set contains exactly the selected children. -/
theorem restrict (h : Inputs Γ d) (ed : d ≤ 38)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a : Idx F) :
    Deduction Γ ((result P σ a).existsFreeTop Kind.raw) (6000+4*δ) 196 := by
  let body := select P (up ∘ σ) (up a) .here
  have c : classLaw body = law P (liftC ∘ σ) (liftC a) .here := by
    unfold body
    rw [classLaw,underParam,rSelect]; rfl
  have w : Deduction (classLaw body :: liftHyps .cls Γ)
      (((result P σ a).existsFreeTop Kind.raw : Form F).weakenFree Kind.cls) (6000+4*δ) 192 := by
    rw [c,Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,result,rOwner]
    exact issueOwner (h.push .cls _) (by omega) p (l:=.here) (a:=liftC a)
      (σ:=liftC ∘ σ) .here
  obtain ⟨t,r,e⟩ := w
  refine ⟨Proof.classCase body t,?_,?_⟩
  · apply (rank_classCase t).trans
    have x : formulaRank body ≤ (4020+4*δ) := selectRank p _ _ _
    have y : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
    rw [formulaRank_ex]
    simp only [sortRank,pushMax,max_le_iff]; omega
  · rw [height_classCase]; omega


end Q5Bounds.Frontend.SetProof.PathSeparate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePathSeparateOwner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePathSeparateTransfer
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

/-! ## Quotient membership -/

open private Line.read_imp from Hub.ClassCost
open private Line.Gen.wkGuard from Hub.CodeForcedFinish
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder
open RawSeparate (matrix selectArg slots readAt)
open SetProof.Order (EqEnv)

private theorem changeArg (P : HF.Formula (n+1)) (small : depth P ≤ (1000+δ))
    (i j : Fin (n+2)) (e : Deriv (matrix n) (.eq i j) (32768+4*δ) 5) :
    Deriv (matrix n) ((SetArithmetic.rename (selectArg n i) P).imp
      (SetArithmetic.rename (selectArg n j) P)) (32768+4*δ) (12074+12*δ) := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have agree : Order.AtRank.Agree (32768+4*δ) (matrix n) (selectArg n i) (selectArg n j) 10 := by
    refine Fin.cases ⟨e.enlarge le_rfl (by omega),Order.AtRank.symm (by omega) h e⟩ ?_
    intro s
    have r := Order.AtRank.refl (k:=(32768+4*δ)) (by omega) h s.succ.succ
    exact ⟨r.enlarge le_rfl (by omega),r.enlarge le_rfl (by omega)⟩
  exact (Order.AtRank.congr h P (by omega) _ _ agree (by omega)).enlarge
    le_rfl (by omega)

theorem agreement (p : depth P ≤ (1000+δ))
    (a : Supply Γ (slots σ x y) (matrix n) (32768+4*δ) 15000) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ y)) (32768+4*δ) (27074+12*δ) ∧
    Deduction Γ ((atArg P σ y).imp (atArg P σ x)) (32768+4*δ) (27074+12*δ) := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have u : Deriv (matrix n) (.eq 0 1) (32768+4*δ) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (by omega) le_rfl
  have f := (changeArg P p 0 1 (u.enlarge le_rfl (by omega))).transport le_rfl a
  have r := (changeArg P p 1 0 (Order.AtRank.symm (by omega) h u)).transport le_rfl a
  rw [Line.read_imp,readAt P σ x y 0 x rfl,readAt P σ x y 1 y rfl,← Nat.add_assoc] at f r
  exact ⟨f,r⟩

def Live (Γ : Assumptions F) (x : Idx F) := Nonempty (Ref Γ (guard (nm x)))

theorem Live.proof (h : Live Γ x) : Deduction Γ (guard (nm x)) 100 0 := by
  obtain ⟨r⟩ := h
  exact (Deduction.hyp r).enlarge (by omega) le_rfl

theorem Live.lift (h : Live Γ x) : Live (liftHyps .raw Γ) (up x) := by
  obtain ⟨r⟩ := h
  have u := raiseRef r
  rw [Line.Gen.wkGuard] at u
  exact ⟨u⟩

theorem Live.weaken (h : Live Γ x) (p : Form F) : Live (p :: Γ) x := by
  obtain ⟨r⟩ := h
  exact ⟨.there r⟩

theorem Live.push (h : Live Γ x) (p : Form (.raw :: F)) :
    Live (p :: liftHyps .raw Γ) (up x) :=
  h.lift.weaken _

def target (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a x : Idx F) :=
  both (mem x a) (atArg P σ x)

theorem targetRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a x : Idx F) :
    formulaRank (target P σ a x) ≤ (4030+4*δ) := by
  have u := argRank p σ x
  have v := memRank x a
  simp only [target,both,formulaRank]; omega

theorem bothAt {p q : Form F} (rp : formulaRank p ≤ (4100+4*δ)) (rq : formulaRank q ≤ (4100+4*δ))
    (h : Deduction Γ p (32768+4*δ) d) (i : Deduction Γ q (32768+4*δ) d) :
    Deduction Γ (both p q) (32768+4*δ) (d+4) := by
  have r : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (h.weaken _)).mp (i.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem readOwner (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b)) (x : Idx F) :
    Deduction Γ (point P σ a b x) (5961+4*δ) 1 := by
  have f := Deduction.hyp r
  unfold owner at f
  have v := f.allE (nm x)
  rw [atRaw,rPoint] at v
  apply v.enlarge _ le_rfl
  have t := pointRank p (up ∘ σ) (up a) (up b) .here
  omega

def raiseOwner (r : Ref Γ (owner P σ a b)) :
    Ref (liftHyps .raw Γ) (owner P (up ∘ σ) (up a) (up b)) := by
  have t := raiseRef r
  rw [Compose.weaken,rOwner] at t
  exact t

theorem fromPoint (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b))
    (i : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (lit t a) (5961+4*δ) 7 ∧ Deduction Γ (atArg P σ t) (6000+4*δ) 7 := by
  have c := readOwner p r t
  unfold point at c
  have y := (fwd c).mp i
  have z := argRank p σ t
  unfold select at y
  constructor
  · apply y.left.enlarge _ (by omega)
    simp only [formulaRank,litRank]; omega
  · apply y.right.enlarge _ (by omega)
    simp only [formulaRank,litRank]; omega

private theorem liveChild (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 0)
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) : Deduction Γ (guard (nm t)) (5961+4*δ) 66 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 64 := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm t)).mp m).enlarge _ le_rfl
  apply max_le le_rfl _
  exact Nat.le_trans (of_decide_eq_true rfl) (Nat.le_add_right 5961 _)

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)}
    {σ : Fin n → Idx (.raw :: F)}
    (p : depth P ≤ (1000+δ)) (small : F.length+2 ≤ 20) (short : Ξ.length+1 ≤ 20)
    (i : Ref Ξ (owner P σ a .here)) (ga : Live Ξ a) :
    Deduction Ξ (guard top) (6000+4*δ) 80 := by
  let z := lit .here (up (.here : Idx (.raw :: F)))
  let Δ := z :: liftHyps .raw Ξ
  have m : Deduction Δ z 100 1 := (Deduction.hyp .here).enlarge (by omega) (by decide)
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up .here)) := .there (raiseOwner i)
  have l := (fromPoint p j m).1
  have live := liveChild (by simpa using small)
    (by simpa only [Δ,List.length_cons,liftHyps,List.length_map] using short)
    (ga.push z).proof l
  have c : Deduction Ξ (Local.RankStep.guardedChildren F) (6000+4*δ) 68 := by
    apply live.intro.allI.enlarge _ le_rfl
    simp only [z,formulaRank,guardRank,litRank]; omega
  have r : Deduction (Local.RankStep.guardedChildren F :: Ξ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by omega) (by decide))
  apply (c.cut r).enlarge _ (by decide)
  have d : formulaRank (Local.RankStep.guardedChildren F) ≤ 100 := of_decide_eq_true rfl
  rw [formulaRank,guardRank]; omega

private theorem supply (l : RawSeparate.Laws Γ d) (len : d ≤ 15000) (σ : Fin n → Idx F) (h : RawSeparate.Live Γ σ)
    (gx : Deduction Γ (guard (nm x)) 100 100)
    (gy : Deduction Γ (guard (nm y)) (5961+4*δ) 100)
    (e : Deduction Γ (ep x y) 100 1) : Supply Γ (slots σ x y) (matrix n) (32768+4*δ) 15000 := by
  constructor
  · refine Fin.cases (gx.enlarge (by omega) (by decide))
      (Fin.cases (gy.enlarge (by omega) (by decide)) ?_)
    intro i
    exact (h i).enlarge (by omega) (by decide)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Line.read_ambient]
      change Deduction Γ (RawEventualHeredity.nameEquality (nm x) (nm y)) _ _
      rw [Quot.Move.eqAt]
      exact e.enlarge (by omega) (by decide)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show slots σ x y ∘ (Fin.elim0 : Fin 0 → Fin (n+2)) = Fin.elim0 from
        funext fun i => i.elim0]
    exact (l _ hq).enlarge (by omega) len

theorem transfer (p : depth P ≤ (1000+δ))
    (laws : RawSeparate.Laws Γ d) (le : d ≤ 15000)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) (e : Deduction Γ (ep x t) 100 1) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ t)) (32768+4*δ) (27074+12*δ) ∧
    Deduction Γ ((atArg P σ t).imp (atArg P σ x)) (32768+4*δ) (27074+12*δ) := by
  have v := liveChild small short ga.proof m
  exact agreement p (supply (δ:=δ) laws le σ (fun j => (hσ j).proof)
    (gx.proof.enlarge le_rfl (by omega)) (v.enlarge le_rfl (by omega)) e)

theorem put (b x : Idx F) {Ξ : Assumptions (.raw :: F)}
    (m : Deduction Ξ (lit .here (up b)) (32768+4*δ) (27077+12*δ))
    (e : Deduction Ξ (ep (up x) .here) 100 1) :
    Deduction Ξ ((mem x b).weakenFree Kind.raw) (32768+4*δ) (27080+12*δ) := by
  rw [memOpen]
  have v : Deduction Ξ (Quot.pick x b) (32768+4*δ) (27079+12*δ) := by
    apply (m.andI e).enlarge _ (by omega)
    have z := epRank (up x) (.here : Idx (.raw :: F))
    simp only [formulaRank,litRank]; omega
  obtain ⟨u,ur,uh⟩ := v
  refine ⟨u.exIHere,?_,?_⟩
  · erw [rank_exIHere]
    have a := pickRank x b
    simp only [sortRank] at ur ⊢
    omega
  · erw [height_exIHere]; omega

theorem pointIn (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b))
    (m : Deduction Γ (lit t a) 100 1) (v : Deduction Γ (atArg P σ t) (32768+4*δ) (27075+12*δ)) :
    Deduction Γ (lit t b) (32768+4*δ) (27077+12*δ) := by
  have i := readOwner p r t
  unfold point at i
  apply (i.backward.mp (m.andI v)).enlarge _ (by omega)
  have u := argRank p σ t
  simp only [formulaRank,litRank,select]; omega

section
variable (p : depth P ≤ (1000+δ))
  (laws : RawSeparate.Laws Γ d) (le : d+3 ≤ 15000)
  (small : F.length+1 ≤ 20) (short : Γ.length+2 ≤ 20)
  (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
  (r : Ref Γ (owner P σ a b))

include p laws le small short ga gx hσ r

theorem outgoing :
    Deduction Γ ((mem x b).imp (target P σ a x)) (32768+4*δ) (27089+12*δ) := by
  let q := mem x b
  let Δ := Quot.pick x b :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (mem x b) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  obtain ⟨l,y⟩ := fromPoint p j m
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x b)
  have t := transfer p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) l e
  have a' := (t.2.mp y).enlarge (show _ ≤ (32768+4*δ) from by omega) (show _ ≤ (27080+12*δ) from by omega)
  have b' := put (δ:=δ) a x (l.enlarge (by omega) (by omega)) e
  have u : Deduction Δ ((target P σ a x).weakenFree Kind.raw) (32768+4*δ) (27084+12*δ) := by
    change Deduction Δ (both ((mem x a).weakenFree Kind.raw)
      ((atArg P σ x).weakenFree Kind.raw)) _ _
    rw [argShift]
    refine (bothAt (δ:=δ) ?_ ((argRank p _ _).trans (by omega)) b' a').enlarge le_rfl (by omega)
    rw [formulaRank_weaken]
    exact (memRank ..).trans (by omega)
  rw [memOpen] at g
  apply (g.exE (q:=target P σ a x) (b:=Quot.pick x b) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x b
  have k := memRank x b
  simp only [q,formulaRank]; omega

theorem incoming :
    Deduction Γ ((target P σ a x).imp (mem x b)) (32768+4*δ) (27089+12*δ) := by
  let q := target P σ a x
  let Δ := Quot.pick x a :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (target P σ a x) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  obtain ⟨h₁,h₂⟩ := ForcedFinish.Link.Convert.get (p:=mem x a) (q:=atArg P σ x)
    (show formulaRank (target P σ a x)+16 ≤ (32768+4*δ) from
      (Nat.add_le_add_right (targetRank p σ a x) 16).trans (by omega)) g
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x a)
  have t := transfer p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) (m.enlarge (by omega) (by decide)) e
  have z := (h₂.lift .raw).weaken (Quot.pick x a)
  rw [argShift] at z
  have l := pointIn p j m ((t.1.mp z).enlarge (by omega) (by omega))
  have u := put (δ:=δ) b x l e
  rw [memOpen] at h₁
  apply (h₁.exE (q:=mem x b) (b:=Quot.pick x a) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x a
  have k := memRank x b
  simp only [q,formulaRank]; omega

end


end Q5Bounds.Frontend.SetProof.PathSeparate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePathSeparateTransfer
