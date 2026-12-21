import Hub.CodeGroundFrame
import Hub.CodeAddSeedBase
import Hub.CodeCheckSuccessor
import Hub.ForcingHierarchyTable
import Hub.CodeOwnerBinary
import Hub.CodeGroundUniversal
import Hub.ForcingGraphIndexScope
import Hub.CodeComposeRank
import Hub.ForcingJointLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowRules
section



/-! # The closed inputs of the check bound, all paid in Critical.context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open Source.Forcing.Realize.Critical (context)
open GroundRules (Rule Ready Funded)
open GraphKit (ambient)

private def closedRule (p : HF.Formula 0) (s : depth p ≤ 100)
    (h : Source.Deduction context (ambient p Fin.elim0) 32768 15000) : Rule :=
  ⟨0,p,by decide,by omega,32768,15000,h,by decide,by decide⟩

private def equalityRule (p : HF.Formula 0) (s : depth p ≤ 100)
    (h : Source.Deduction context (Line.read p Fin.elim0) 16000 14140) : Rule :=
  closedRule p s (by rw [← Line.read_ambient]; exact h.enlarge (by decide) (by decide))

def algebra : List Rule :=
  [equalityRule Order.eqRefl (by decide) Hierarchy.laws.refl,
   equalityRule Order.eqSymm (by decide) Hierarchy.laws.symm,
   equalityRule Order.eqTrans (by decide) Hierarchy.laws.trans,
   equalityRule Order.eqMem (by decide) Hierarchy.laws.mem,
   equalityRule GroundMatrix.Equality.extF (by decide) Hierarchy.laws.ext,
   closedRule (PureZFCore.sentence .pairing) (by decide)
    (Pairing.ground.enlarge (by decide) (by decide)),
   closedRule powerLaw (by decide) (Hierarchy.Power.ground.enlarge le_rfl (by decide)),
   closedRule intersection (by decide) (RawMeet.ground.enlarge le_rfl (by decide))]

def schemes : List Rule :=
  [Rule.induct Order.Compose.Q (by decide) (Qdepth.trans (by decide)),
   Rule.induct Ordinals.outer (by decide) ((Ordinals.claimDepth 0).trans (by decide)),
   Rule.induct Ordinals.inner (by decide) (by decide),
   Rule.induct CheckUnique.predicate (by decide) ((CheckUnique.claimDepth 0).trans (by decide)),
   Rule.induct leastP (by decide) ((seekDepth 0 1 (2 : Fin 3)).trans (by decide)),
   Rule.induct lowP (by decide) ((claimDepth 0 1 (2 : Fin 3)).trans (by decide)),
   Rule.separate tableP (by decide) ((testDepth 0 1 (2 : Fin 3)).trans (by decide))]

def rules := algebra ++ schemes

theorem basis (r : Ready Γ rules) : Basis Γ := by
  have a : Ready Γ algebra := fun _ h => r _ (List.mem_append_left _ h)
  have b : Ready Γ schemes := fun _ h => r _ (List.mem_append_right _ h)
  have eq : Order.EqEnv Γ :=
    ⟨a _ (.head _),a _ (.tail _ (.head _)),a _ (.tail _ (.tail _ (.head _))),
      a _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ :=
    a _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have g : Ground Γ :=
    ⟨eq,a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
      levelsOf (b _ (.head _))⟩
  have o : Ordinals.Inputs Γ :=
    ⟨g,ext,b _ (.tail _ (.head _)),b _ (.tail _ (.tail _ (.head _)))⟩
  have c : CheckUnique.Small Γ := CheckUnique.derive eq ext (b _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact ⟨o,c,a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

/-- There are at most two external slots in every registered induction. -/
theorem paidAtInput : Funded context rules (2^253+4640) := by
  intro r i
  apply r.proof.enlarge (r.rankOk.trans (by decide))
  rcases List.mem_append.mp i with i | i
  · simp only [algebra,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [schemes,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem paid : Funded GraphCollect.opened rules (2^253+4644) :=
  ((paidAtInput.fresh _).fresh _)

/-- At the first ordinal we need only its regularity and the level computed
there. The check receipts themselves can be given after this deduction. -/
theorem lowAt (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 24)
    (lev : Pf Γ (level κ L) 24) : Pf Γ (low κ L) (T+2298) :=
  derive (basis r) ⟨(basis r).ords.ground,reg,lev⟩

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow
section


/-! # Every checked smaller ordinal is fixed in the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open GroundRules (Ready)
variable {E : Fin n}

def fixed (E L : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 L.succ).imp (entry E.succ 0 0))

def fixedLow (E κ : Fin n) := HF.Formula.all
  ((HF.Formula.mem 0 κ.succ).imp (.all ((checkAt 0 1).imp (entry E.succ.succ 0 0))))

def family (E κ L : Fin n) := andF (low κ L) (fixedLow E κ)

def uniform (E : Fin n) := HF.Formula.all (.all
  ((regularF 1).imp ((level 1 0).imp ((fixed E.succ.succ 0).imp (family E.succ.succ 1 0)))))

theorem renFixed (f : Fin n → Fin m) (E L : Fin n) :
    rename f (fixed E L) = fixed (f E) (f L) := by
  simp only [fixed,rename,Graph.entryEq]
  rfl

theorem lowDepth (κ L : Fin n) : depth (low κ L) ≤ 53 := by
  have a := claimDepth 0 κ.succ L.succ
  rw [low,depth]
  omega

theorem fixedDepth (E L : Fin n) : depth (fixed E L) ≤ 62 := by
  have a := Graph.entDepth E.succ 0 0
  simp only [fixed,depth]
  omega

theorem familyDepth (E κ L : Fin n) : depth (family E κ L) ≤ 70 := by
  have a := Graph.entDepth E.succ.succ 0 0
  have b := lowDepth κ L
  simp only [family,depth_and,fixedLow,depth,CheckSeparation.checkHeight]
  omega

theorem uniformDepth (E : Fin n) : depth (uniform E) ≤ 205 := by
  have a := regDepth (1 : Fin (n+2))
  have b := levelDepth (1 : Fin (n+2)) 0
  have c := fixedDepth E.succ.succ 0
  have d := familyDepth E.succ.succ 1 0
  simp only [uniform,depth]
  omega

theorem atLevel (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 24)
    (lev : Pf Γ (level κ L) 24) (fx : Pf Γ (fixed E L) 24) :
    Pf Γ (family E κ L) (T+2400) := by
  let P := HF.Formula.mem 0 κ.succ
  let Q := checkAt (0 : Fin (n+2)) 1
  have a := Hit.mk (lowAt r reg lev) (small (lowDepth ..))
  have b := a.fresh.start.fresh.start
  have z := ((Hit.mk fx (small (fixedDepth ..))).push P).push Q
  rw [renFixed,renFixed] at z
  have m := z.atSlot 0
  rw [rename,rename,Graph.entryEq] at m
  have k := m.ap b.pf
  have p : Goal Γ (fixedLow E κ) (T+2317) := (done k.pf).imp.all.imp.all
  exact ((done a.pf).leftRight p).raise (by decide) (small (familyDepth ..))

/-- The fixed segment is exactly the one in the eight-slot graph premise. -/
theorem fromPremise (r : Ready Γ rules) {α : Fin 8 → Fin n}
    (reg : Pf Γ (regularF (α 1)) 24)
    (fx : Pf Γ (rename α GraphKit.Premise.fixed) 0) :
    Pf Γ (family (α 0) (α 1) (α 7)) (T+2400) := by
  rw [GraphKit.Premise.fixed,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at fx
  change Pf Γ (andF (level (α 1) (α 7)) (fixed (α 0) (α 7))) 0 at fx
  have a := Hit.mk fx (by
    have b := levelDepth (α 1) (α 7)
    have c := fixedDepth (α 0) (α 7)
    rw [depth_and]
    omega)
  exact atLevel r reg a.left.pf a.right.pf

theorem renFamily (f : Fin n → Fin m) (E κ L : Fin n) :
    rename f (family E κ L) = family (f E) (f κ) (f L) := by
  simp only [family,Line.rename_and,low,fixedLow,rename,renClaim,renCheck,Graph.entryEq]
  rfl

theorem atCheck {i j : Nat} (p : Pf Γ (family E κ L) e)
    (h : Pf Γ (.mem d κ) i) (k : Pf Γ (checkAt t d) j) :
    Pf Γ (entry E t t) (max (max e i) j + 30) := by
  have b := (Hit.mk p (small (familyDepth ..))).right.atSlot d
  simp only [rename,renCheck,Graph.entryEq] at b
  have u := (b.ap h).atSlot t
  rw [rename,renCheck,Graph.entryEq] at u
  exact pad (u.ap k).pf (by omega)

theorem uniformAt (r : Ready Γ rules) (E : Fin n) :
    Pf Γ (uniform E) (T+2414) := by
  let Ξ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let Δ := fixed E.succ.succ 0 :: level 1 0 :: regularF 1 :: Ξ
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro p h
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))))
  have p : Pf Δ (family E.succ.succ 1 0) (T+2400) :=
    atLevel (r.map i) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done p).imp.imp.imp.all.all (small (uniformDepth E))

/-- Directly consume the three projections of the first hierarchy matrix. -/
theorem projected (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 1200)
    (lev : Pf Γ (level κ L) 1200) (fx : Pf Γ (fixed E L) 1200) :
    Pf Γ (family E κ L) (T+4096) := by
  have a := (Hit.mk (uniformAt r E) (small (uniformDepth ..))).atSlot κ
  simp only [rename,renReg,renLevel,renFixed,renFamily] at a
  have b := a.atSlot L
  simp only [rename,renReg,renLevel,renFixed,renFamily] at b
  exact pad (((b.ap reg).ap lev).ap fx).pf (by decide)

open Q5Bounds.Q5
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
open GraphCollect (opened roster classKey rosterRank)
open GraphKit (ambient)

private theorem live : Deduction opened (guard top) K (2^253+4644) := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

/-- With the graph in the newest raw slot this requires no extra hypotheses. -/
theorem atOpened :
    Deduction opened (ambient (uniform 0) (fun _ : Fin 1 => top)) K (2^253+T+8740) := by
  have b : Supply opened (fun _ : Fin 1 => top) [] K (2^253+4644) :=
    ⟨fun _ => live,fun _ h => (List.not_mem_nil h).elim⟩
  exact (paid.run b (uniformAt (GroundRules.ready rules []) 0)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound
section



/-! # An absolute bound for the empty-tag pairs of a check row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g x t y z v : Fin n}

open Atoms.Equation (Covers joinIn)
variable {p : Fin n}

def covers (U x : Fin n) := allIn x (ex (entry U.succ.succ 1 0))

theorem includeGraph (un : Pf Γ (join S U) 0) (m : Pf Γ (.mem g S) 24) :
    Pf Γ (sub g U) 67 := by
  have i := Order.added (.mem 0 g.succ) Γ
  have u : Pf _ (join S.succ U.succ) 0 := carry i un
  have b := joinIntro (x:=g.succ) (z:=0) u (carry i m) (get (d:=0) List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem inSource (un : Pf Γ (join S U) 0) (m : Pf Γ (.mem p U) 24) :
    Pf Γ (joinIn S p) 27 := by
  have t : Hit Γ (iffF (.mem p U) (joinIn S p)) 2 :=
    (Hit.mk un (of_decide_eq_true rfl)).atSlot p
  exact (t.left.ap m).pf

theorem renCovers (f : Fin n → Fin m) (U x : Fin n) :
    rename f (covers U x) = covers (f U) (f x) := rfl

open private pairMem from Hub.ForcingHierarchyTable
variable {A D F : Fin n}

/-- From an entry U(y,v) the four links enter U, its pair, the right
    doubleton, then the output v. -/
theorem subOfEntry (E : Order.EqEnv Γ) (c : Covers Γ U B)
    (r : Hit Γ (entry U y v) 24) : Pf Γ (sub v B) 341 := by
  let P := andF (ordered y.succ v.succ 0) (.mem 0 U.succ)
  let Q := andF (doubleton y.succ.succ.succ y.succ.succ.succ 1)
    (andF (doubleton y.succ.succ.succ v.succ.succ.succ 0) (doubleton 1 0 2))
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := comp (Order.added (ex Q) Δ) (Order.added Q _)
  have k := comp i j
  have t : Hit Δ (ex (ex Q)) 24 := r.opened.left
  have u := t.opened.opened.right
  have p := (E.map k).rightMem u.right.pf
  have m := (E.map k).rightMem u.left.pf
  have h : Pf _ (.mem 2 U.succ.succ.succ) 24 := carry j r.opened.right.pf
  have l := Order.added (.mem 0 v.succ.succ.succ.succ) (Q :: (ex Q :: Δ.map (rename Fin.succ)).map (rename Fin.succ))
  have a := c (comp k l) 3 1 v.succ.succ.succ.succ 0
    (pad (carry l h) (by decide)) (carry l p) (carry l m) (get List.mem_cons_self)
  refine r.elim (e:=293) ?_ (of_decide_eq_true rfl)
  refine t.elim (e:=245) ?_
  refine t.opened.elim (e:=197) ?_
  exact (done a).imp.all

private theorem emptySub (h : Pf Γ (empty y) 24) (B : Fin n) :
    Pf Γ (sub y B) 43 := by
  let p := HF.Formula.mem 0 y.succ
  let q := HF.Formula.mem 0 B.succ
  have bad : Pf (p :: Γ.map (rename Fin.succ)) .bot 27 :=
    (Hit.mk h (of_decide_eq_true rfl)).fresh.start.pf
  have out : Pf (p :: Γ.map (rename Fin.succ)) q 37 :=
    (Order.extra (Force.N q) bad).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  exact (done out).imp.all (of_decide_eq_true rfl)

private theorem inPower (p : Pf Γ (pow B A) 0) (s : Pf Γ (sub v B) 341) :
    Pf Γ (.mem v A) 342 := by
  have t : Hit Γ (iffF (.mem v A) (sub v B)) 2 :=
    (Hit.mk p (of_decide_eq_true rfl)).atSlot v
  exact ap t.right.pf s

structure Bound (Γ : List (HF.Formula n)) (U B A D F : Fin n) : Prop where
  cover : Covers Γ U B
  base : Pf Γ (pow B A) 0
  first : Pf Γ (pow A D) 0
  second : Pf Γ (pow D F) 0

theorem Bound.map (a : Bound Γ U B A D F) (i : Force.extend f Γ Δ) :
    Bound Δ (f U) (f B) (f A) (f D) (f F) :=
  ⟨Covers.map a.cover i,carry i a.base,carry i a.first,carry i a.second⟩

theorem Bound.tag (a : Bound Γ U B A D F) (E : Order.EqEnv Γ)
    (r : Hit Γ (entry U y v) 24) (h : Hit Γ (Graph.tag v z) 24) :
    Pf Γ (.mem z F) 568 := by
  let P := andF (empty 0) (ordered v.succ 0 z.succ)
  have i := Order.added P Γ
  have b := a.map i
  have u := inPower a.base (subOfEntry E a.cover r)
  have t := inPower (v:=0) b.base (pad (emptySub h.opened.left.pf B.succ) (by decide))
  have k := pairMem (x:=v.succ) (y:=0) (z:=z.succ) (E.map i) b.first b.second
    h.opened.right (carry i u) t
  exact h.elim (e:=520) (done k) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewBase
section



/-! # One recursion graph for ranks, levels and check names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

def tag (k : Operation) (u t : Fin n) := rename (two t u) (relation k)
def contributes (k : Operation) (u z : Fin n) : HF.Formula n :=
  .all (.imp (tag k u.succ 0) (.mem 0 z.succ))
def provided (k : Operation) (h b z : Fin n) :=
  ex (andF (entry h.succ b.succ 0) (contributes k 0 z.succ))
def value (k : Operation) (g b t : Fin n) := ex (andF (entry g.succ b.succ 0) (tag k 0 t.succ))
def reason (k : Operation) (g a t : Fin n) := ex (andF (.mem 0 a.succ) (value k g.succ 0 t.succ))
def firstRow (k : Operation) (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (reason k g.succ a.succ 0))
def secondRow (k : Operation) (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (provided k g.succ 0 z.succ))
def rows (k : Operation) (g a z : Fin n) := andF (firstRow k g a z) (secondRow k g a z)
def good (k : Operation) (g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (rows k g.succ.succ 1 0)))
def result (k : Operation) (x z : Fin n) :=
  ex (andF (good k 0) (entry 0 x.succ z.succ))
def available (k : Operation) (x : Fin n) := ex (result k x.succ 0)

theorem resultEq (k : Operation) (x z : Fin n) :
    result k x z = rename (two z x) (computation (relation k)) := by
  cases k <;> rfl

theorem tagMap (f : Fin n → Fin m) (u t : Fin n) :
    rename f (tag k u t) = tag k (f u) (f t) := by
  cases k <;> rfl

theorem contributesMap (f : Fin n → Fin m) (u z : Fin n) :
    rename f (contributes k u z) = contributes k (f u) (f z) := by
  cases k <;> rfl

theorem providedMap (f : Fin n → Fin m) (h b z : Fin n) :
    rename f (provided k h b z) = provided k (f h) (f b) (f z) := by
  cases k <;> rfl

theorem valueMap (f : Fin n → Fin m) (g b t : Fin n) :
    rename f (value k g b t) = value k (f g) (f b) (f t) := by
  cases k <;> rfl

theorem reasonMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (reason k g a t) = reason k (f g) (f a) (f t) := by
  cases k <;> rfl

theorem rowsMap (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (rows k g a z) = rows k (f g) (f a) (f z) := by
  cases k <;> rfl

theorem goodMap (f : Fin n → Fin m) (g : Fin n) :
    rename f (good k g) = good k (f g) := by
  cases k <;> rfl

theorem resultMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (result k x z) = result k (f x) (f z) := by
  cases k <;> rfl

theorem availableMap (f : Fin n → Fin m) (x : Fin n) :
    rename f (available k x) = available k (f x) := by
  cases k <;> rfl

theorem rowsDepth (k : Operation) (g a z : Fin n) : depth (rows k g a z) ≤ 44 := by
  have h := depth_rename (three g a z) (rows k 0 1 2)
  rw [rowsMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem reasonDepth (k : Operation) (g a t : Fin n) : depth (reason k g a t) ≤ 37 := by
  have h := depth_rename (three g a t) (reason k 0 1 2)
  rw [reasonMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem goodDepth (k : Operation) (g : Fin n) : depth (good k g) ≤ 44 := by
  have h := depth_rename (fun _ : Fin 1 => g) (good k 0)
  rw [goodMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem availableDepth (k : Operation) (x : Fin n) : depth (available k x) ≤ 52 := by
  have h := depth_rename (fun _ : Fin 1 => x) (available k 0)
  rw [availableMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem contributesDepth (k : Operation) (u z : Fin n) : depth (contributes k u z) ≤ 32 := by
  have h := depth_rename (two u z) (contributes k 0 1)
  rw [contributesMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewMono
section


/-! # Retaining all child witnesses under inclusion of recursion graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open private Decide.Graph.sameWitness Decide.Graph.transferOutput
  from Hub.CodeNumericCheck

theorem rowsAt (o : Pf Γ (good k g) d) (e' : Pf Γ (entry g a z) e) :
    Pf Γ (rows k g a z) (max (d+4) e+1) := by
  have v := (Hit.mk o (small (goodDepth ..))).atSlot a
  rw [rename,rename,entryEq,rowsMap] at v
  have l := v.atSlot z
  rw [rename,entryEq,rowsMap] at l
  exact ap l.pf e'

theorem reasonMono (u : Pf Γ (sub g h) d) (r : Hit Γ (reason k g a t) e) :
    Goal Γ (reason k h a t) (max d e+340) := by
  apply Goal.raise (Decide.Graph.sameWitness (e:=max d 24+252) r ?_) (by omega)
  intro Δ i l
  have v := Decide.Graph.transferOutput (b:=0) (carrySub i u) l.right
  exact Goal.raise ((done l.left.pf).leftRight v) (by omega)

theorem rowsMono (u : Pf Γ (sub g h) d) (r : Pf Γ (rows k g a z) e) :
    Pf Γ (rows k h a z) (max d e+420) := by
  have old := Hit.mk r (small (rowsDepth ..))
  have one : Goal Γ (firstRow k h a z) (max d e+380) := by
    have l := old.left.fresh.start
    have m := reasonMono (a:=a.succ) (t:=0) (carrySub (Order.added (.mem 0 z.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  have two : Goal Γ (secondRow k h a z) (max d e+380) := by
    have l := old.right.fresh.start
    have m := Decide.Graph.transferOutput (b:=0) (carrySub (Order.added (.mem 0 a.succ) Γ) u) l
    exact Goal.raise m.imp.all (by omega)
  exact pad (one.leftRight two (small (rowsDepth ..))) (by omega)

theorem relabelRows (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered a z p) d) (s : Pf Γ (ordered x y p) e)
    (r : Pf Γ (rows k h a z) j) :
    Pf Γ (rows k h x y) (max d (max e j)+1200) := by
  let D := ordered x y p :: ordered a z p :: Γ
  have E' : Order.EqEnv D := (E.push (ordered a z p)).push (ordered x y p)
  obtain ⟨ax,zy⟩ := E'.injective (x:=a) (y:=z) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have equate : ∀ i, Pf D (.eq (three h a z i) (three h x y i)) 496 :=
    Fin.cases (pad (E'.refl h) (by decide))
      (Fin.cases ax (Fin.cases zy (fun i => i.elim0)))
  have cost : depth (rows k (0 : Fin 3) 1 2) ≤ 44 := rowsDepth ..
  have u := E'.substitute (rows k (0 : Fin 3) 1 2) (cost.trans (by decide))
    (three h a z) (three h x y) equate
  rw [rowsMap,rowsMap] at u
  have u' : Pf D ((rows k h a z).imp (rows k h x y)) 1093 :=
    pad u (Nat.add_le_add_left (Nat.mul_le_mul_left 12 cost) (496+69))
  apply (((u'.impI.impI.mp l).mp s).mp r).enlarge _ (by omega)
  have a' := ordDepth a z p
  have b' := ordDepth x y p
  have c' := rowsDepth k h a z
  have d' := rowsDepth k h x y
  simp only [depth,price,K]; omega

private theorem atPair (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) (s : Pf Γ (ordered x y t) 24)
    (m : Pf Γ (.mem t h) 24) :
    Pf Γ (rows k h x y) (d+2000) := by
  have split := (atAdjoin aj t).left.ap m
  have left : Pf (HF.Formula.mem t g :: Γ) (rows k h x y) (d+600) := by
    let b := HF.Formula.mem t g
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have ent := entryIntro (Order.extra b s) fresh
    have w := rowsAt (Order.extra b old) ent
    exact pad (rowsMono (Order.extra b (subsetOfAdjoin aj)) w) (by omega)
  have right : Pf (HF.Formula.eq t p :: Γ) (rows k h x y) (d+1600) := by
    let b := HF.Formula.eq t p
    have fresh : Pf (b :: Γ) b 0 := get List.mem_cons_self
    have w := changePair (E.push b) (Order.extra b s) fresh
    exact pad (relabelRows (E.push b) (Order.extra b ord) w (Order.extra b row)) (by omega)
  exact pad (casesOr split (small (rowsDepth ..)) left right) (by omega)

theorem adjoinRows (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) (e' : Pf Γ (entry h x y) 0) :
    Pf Γ (rows k h x y) (d+2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 h.succ)
  have i := Order.added P Γ
  have ent := Hit.mk e' ((entDepth ..).trans (by decide))
  have older := carry i old
  have l := carry i ord
  have r := carry i row
  rw [goodMap] at older
  rw [orderedEq] at l
  rw [rowsMap] at r
  have v := atPair (E.map i) older (mapAdjoin i aj) l r ent.opened.left.pf ent.opened.right.pf
  apply pad (d:=max 0 (d+2000)+48) _ (by omega)
  refine ent.elim (e:=d+2000) ?_ (small (rowsDepth ..))
  rw [rowsMap]
  exact done v

/-- Abstract the two coordinates of an arbitrary graph entry. -/
theorem goodOf (k : Operation) (g : Fin n)
    (rowsAtEntry : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x y, Pf Δ (entry (f g) x y) 0 → Pf Δ (rows k (f g) x y) d) :
    Pf Γ (good k g) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := rowsAtEntry i 1 0 (get List.mem_cons_self)
  have b := small (goodDepth k g)
  rw [good] at b ⊢
  exact (done v).imp.all.all b

/-- Old entries keep their witnesses. The two equations for the new
entry are the only additional row assumptions. -/
theorem adjoinGood (E : Order.EqEnv Γ) (old : Pf Γ (good k g) d)
    (aj : Pf Γ (adjoin g p h) d) (ord : Pf Γ (ordered a z p) d)
    (row : Pf Γ (rows k h a z) d) : Pf Γ (good k h) (d+4096) := by
  apply pad (goodOf (d:=d+2048) k h ?_) (by omega)
  intro m Δ f i x y r
  have older := carry i old
  have l := carry i ord
  have t := carry i row
  rw [goodMap] at older
  rw [orderedEq] at l
  rw [rowsMap] at t
  exact adjoinRows (E.map i) older (mapAdjoin i aj) l t r

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewMono

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewExtension
section


/-! # Appending the value at a new argument -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

theorem resultDepth (k : Operation) (x z : Fin n) : depth (result k x z) ≤ 100 := by
  rw [result,depth_ex,depth_and]
  have := goodDepth k (0 : Fin (n+1))
  have := entDepth 0 x.succ z.succ
  omega

theorem compute (A : Pf Γ (good k g) d) (B : Pf Γ (entry g a z) e) :
    Pf Γ (result k a z) (max d e+36) := by
  refine Goal.witness (P:=andF (good k 0) (entry 0 a.succ z.succ)) g ?_ (small (resultDepth ..))
  rw [Line.rename_and,goodMap,entryEq]
  exact (done A).leftRight (done B)

theorem extend (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (old : Pf Γ (good k g) 593) (row : Pf Γ (rows k g a z) 451) :
    Pf Γ (result k a z) 5099 := by
  let P := ordered a.succ z.succ 0
  let Q := adjoin g.succ.succ 1 0
  let Λ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Order.added Q Λ
  have po : Hit Γ (ex P) 228 := ⟨Order.makePairs pair a z,by
    rw [depth_ex]
    have c : depth P ≤ 60 := ordDepth ..
    omega⟩
  have ga : Hit Λ (ex Q) 600 :=
    ⟨adjoinExists (E.map i) (i _ pair) (union.map i) g.succ 0,of_decide_eq_true rfl⟩
  have u := carry (comp i j) old
  have w := carry j po.opened.pf
  rw [goodMap] at u
  unfold P at w
  rw [orderedEq] at w
  have t := carry (comp i j) row
  rw [rowsMap] at t
  have A := adjoinGood (d:=871) (E.map (comp i j)) (pad u (by decide))
    (pad ga.opened.pf (by decide)) (pad w (by decide))
    (rowsMono (subsetOfAdjoin ga.opened.pf) t)
  have B := adjoinEntry (E.map (comp i j)) ga.opened.pf w
  have ans := compute A B
  have y : Goal Λ (result k a.succ z.succ) 5051 := by
    refine ga.elim (e:=5003) ?_
    rw [resultMap]
    exact done ans
  refine po.elim (e:=5051) ?_ (small (resultDepth ..))
  rw [resultMap]
  exact y

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewExtension

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnion
section


/-! # Combining the collected child graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open FirstHead.CheckLow.Build (includeGraph inSource covers renCovers)
def child (k : Operation) (g y : Fin n) := andF (good k g) (ex (entry g.succ y.succ 0))

def collected (k : Operation) (x C : Fin n) := forEach x C (child k 0 1)

def filter (k : Operation) (C S : Fin n) := HF.Formula.all
  (iffF (.mem 0 S.succ) (andF (.mem 0 C.succ) (good k 0)))

theorem renFilter (f : Fin n → Fin m) (C S : Fin n) :
    rename f (filter k C S) = filter k (f C) (f S) := by
  simp only [filter,iffF,Line.rename_and,rename,goodMap]
  rfl

theorem filterDepth (k : Operation) (C S : Fin n) : depth (filter k C S) ≤ 100 := by
  have a := goodDepth k (0 : Fin (n+1))
  simp only [filter,iffF,depth_and,depth]
  omega

theorem atFilter (f : Pf Γ (filter k C S) 0) (g : Fin n) :
    Hit Γ (iffF (.mem g S) (andF (.mem g C) (good k g))) 2 := by
  have a := (Hit.mk f (small (filterDepth ..))).atSlot g
  simp only [iffF,Line.rename_and,rename,goodMap] at a
  exact a

theorem unionRows (f : Pf Γ (filter k C S) 0) (un : Pf Γ (join S U) 0)
    (e : Pf Γ (entry U x y) 0) : Pf Γ (rows k U x y) 583 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 U.succ)
  let Q := andF (.mem 0 S.succ.succ) (.mem 1 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have ext := comp i j
  have r := Hit.mk e (small (entDepth ..))
  have a := r.opened
  have m := inSource (S:=S.succ) (U:=U.succ) (p:=0) (carry i un) a.right.pf
  have b := Hit.mk m (of_decide_eq_true rfl)
  have q := b.opened
  have z := carry ext f
  rw [renFilter] at z
  have h := ((atFilter z 0).left.ap q.left.pf).right
  have w := includeGraph (g:=0) (S:=S.succ.succ) (U:=U.succ.succ) (carry ext un) q.left.pf
  have t := entryIntro (x:=x.succ.succ) (y:=y.succ.succ) (t:=1) (h:=0)
    (carry j a.left.pf) q.right.pf
  have u := rowsMono w (rowsAt h.pf t)
  refine r.elim (e:=535) ?_ (small (rowsDepth ..))
  rw [rowsMap]
  refine b.elim (e:=487) ?_
  rw [rowsMap]
  exact done u

theorem unionGood (f : Pf Γ (filter k C S) 0) (un : Pf Γ (join S U) 0) :
    Pf Γ (good k U) 593 := by
  refine goodOf k U ?_
  intro m Δ σ i x y e
  have a := carry i f
  rw [renFilter] at a
  exact unionRows a (carry i un) e

theorem renCollected (f : Fin n → Fin m) (x C : Fin n) :
    rename f (collected k x C) = collected k (f x) (f C) := by
  simp only [collected,forEach,allIn,child,rename,Line.rename_ex,Line.rename_and,
    goodMap,entryEq]
  rfl

theorem childDepth (k : Operation) (g y : Fin n) : depth (child k g y) ≤ 46 := by
  have a := depth_rename (two g y) (child k 0 1)
  simp only [child,Line.rename_and,Line.rename_ex,goodMap,entryEq] at a
  exact a.le.trans (by cases k <;> decide +kernel)

theorem collectedDepth (k : Operation) (x C : Fin n) : depth (collected k x C) ≤ 100 := by
  have a := childDepth k (0 : Fin (n+2)) 1
  simp only [collected,forEach,allIn,depth,depth_ex,depth_and]
  omega

private theorem copied (a : Pf Γ (.mem g C) 24) (b : Pf Γ (child k g y) 24)
    (h : Pf Γ (filter k C S) 0) (j : Pf Γ (join S U) 0) :
    Pf Γ (ex (entry U.succ y.succ 0)) 296 := by
  have r := Hit.mk b (small (childDepth ..))
  have gs := (atFilter h g).right.ap ((done a).leftRight (done r.left.pf)
    (by rw [depth_and,depth]; have := goodDepth k g; omega))
  have subU : Pf Γ (sub g U) 116 := by
    have i := Order.added (.mem 0 g.succ) Γ
    have u : Pf _ (join S.succ U.succ) 0 := carry i j
    have v := joinIntro (x:=g.succ) (z:=0) u (carry i gs.pf) (get (d:=0) List.mem_cons_self)
    exact (done v).imp.all (of_decide_eq_true rfl)
  have e := r.right
  have m := entryMono (carrySub (Order.added _ Γ) subU) e.opened.pf
  refine e.elim (e:=248) ?_ (by rw [depth_ex]; have := entDepth U.succ y.succ 0; omega)
  rw [Line.rename_ex,entryEq]
  refine Goal.witness 0 ?_
  rw [entryEq]
  exact done m

theorem coversAt (a : Pf Γ (collected k x C) 0) (h : Pf Γ (filter k C S) 0)
    (j : Pf Γ (join S U) 0) : Pf Γ (covers U x) 370 := by
  have w := (Hit.mk a (small (collectedDepth ..))).fresh.start
  let P := HF.Formula.mem 0 x.succ
  let Q := andF (.mem 0 C.succ.succ) (child k 0 1)
  have i := comp (Order.added P Γ) (Order.added Q (P :: Γ.map (rename Fin.succ)))
  have f := carry i h
  rw [renFilter] at f
  have t := copied (U:=U.succ.succ) w.opened.left.pf w.opened.right.pf f (carry i j)
  have target : Goal Γ (covers U x) 350 := by
    refine Goal.all (Goal.imp (w.elim (e:=296) ?_))
    rw [Line.rename_ex,entryEq]
    exact done t
  exact target.raise (by decide) (by
    have := entDepth U.succ.succ 1 0
    simp only [covers,allIn,depth,depth_ex]
    omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewCollect
section


/-! # Collecting well-formed child graphs from the induction hypothesis -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

def collectP (k : Operation) : HF.Formula 2 := child k 0 1
def goodP (k : Operation) : HF.Formula 1 := good k 0

def produced (k : Operation) (y : Fin n) := ex (child k 0 y.succ)
def ready (k : Operation) (x : Fin n) := allIn x (available k 0)
def foundGraphs (k : Operation) (x : Fin n) := allIn x (produced k 0)

theorem renChild (f : Fin n → Fin m) (g y : Fin n) :
    rename f (child k g y) = child k (f g) (f y) := by
  simp only [child,Line.rename_and,Line.rename_ex,goodMap,entryEq]
  rfl

theorem renProduced (f : Fin n → Fin m) (y : Fin n) :
    rename f (produced k y) = produced k (f y) := by
  rw [produced,Line.rename_ex,renChild]
  rfl

theorem producedDepth (k : Operation) (y : Fin n) : depth (produced k y) ≤ 49 := by
  rw [produced,depth_ex]
  exact Nat.add_le_add_right (childDepth ..) _

theorem exposeGraph (a : Hit Γ (available k y) 3) : Pf Γ (produced k y) 168 := by
  have t := a.opened
  unfold result at t
  have h := t.opened
  refine a.elim (e:=120) ?_ (small (producedDepth ..))
  rw [renProduced]
  refine t.elim (e:=72) ?_
  rw [renProduced]
  refine Goal.witness 0 ?_
  rw [renChild]
  unfold child
  refine Goal.leftRight (e:=36) (done h.left.pf) ?_
  refine Goal.witness 1 ?_
  rw [entryEq]
  exact done h.right.pf

theorem foundOf (a : Pf Γ (ready k x) 0) : Pf Γ (foundGraphs k x) 174 := by
  have t := Hit.mk a (by
    have := availableDepth k (0 : Fin (n+1))
    simp only [ready,allIn,depth]
    omega)
  exact (done (exposeGraph t.fresh.start)).imp.all (by
    have := producedDepth k (0 : Fin (n+1))
    simp only [depth]
    omega)

theorem collectAt (h : Order.closed n (Hierarchy.collectF (collectP k)) ∈ Γ) (x : Fin n) :
    Pf Γ ((foundGraphs k x).imp (ex (collected k x.succ 0))) 8 := by
  let P : HF.Formula 6 := rename (two 0 1) (collectP k)
  have hx : depth P ≤ 90 := (depth_rename ..).le.trans
    ((childDepth k (0 : Fin 2) 1).trans (by decide))
  have u := Foundation.reopenAt (p:=RawCollect.sentenceAt 0 P)
    (fun _ : Fin 4 => x) (by have := RawCollect.sentenceDepth hx (0 : Fin 4); omega) h
  simp only [RawCollect.sentenceAt,forEach,allIn,P,Line.rename_ex,Line.rename_and,
    rename,collectP,renChild] at u
  exact u

theorem filterAt (law : Order.closed n (PathSeparate.sepF (goodP k)) ∈ Γ) (C : Fin n) :
    Pf Γ (ex (filter k C.succ 0)) 2 := by
  have t := PathSeparate.reopen (goodP k) (by decide) ((goodDepth k (0 : Fin 1)).trans (by decide))
    C Fin.elim0 law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,
    goodP,goodMap] at t
  exact t

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewCollect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewRow
section


/-! # Obtaining an output from a set of all contributions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open FirstHead.CheckLow.Build (covers renCovers)
theorem reasonIntro (m : Pf Γ (.mem x a) d) (r : Pf Γ (entry h x y) e)
    (w : Pf Γ (tag k y t) j) : Pf Γ (reason k h a t) (max d (max e j+36)+36) := by
  have u : Goal Γ (value k h x t) (max e j+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,tagMap]
    exact (done r).leftRight (done w)
  have goal : Goal Γ (reason k h a t) (max d (max e j+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,valueMap]
    exact (done m).leftRight u
  exact goal (small (reasonDepth ..))

theorem providedIntro (v : Pf Γ (entry h b y) d) (w : Pf Γ (contributes k y z) e) :
    Pf Γ (provided k h b z) (max d e+36) := by
  have u : Goal Γ (provided k h b z) (max d e+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,contributesMap]
    exact (done v).leftRight (done w)
  exact u (by
    have := entDepth h.succ b.succ 0
    have := contributesDepth k 0 z.succ
    rw [provided,depth_ex,depth_and]
    omega)

def tags (k : Operation) (U x t : Fin n) :=
  HF.Formula.all (iffF (.mem 0 t.succ) (reason k U.succ x.succ 0))

theorem renTags (f : Fin n → Fin m) (U x t : Fin n) :
    rename f (tags k U x t) = tags k (f U) (f x) (f t) := by
  simp only [tags,iffF,rename,Line.rename_and,reasonMap]
  rfl

theorem tagsDepth (k : Operation) (U x t : Fin n) : depth (tags k U x t) ≤ 100 := by
  have a := reasonDepth k U.succ x.succ 0
  simp only [tags,iffF,depth,depth_and]
  omega

private theorem contributesOf (h : Pf Γ (tags k U x t) 0) (m : Pf Γ (.mem y x) 0)
    (e : Pf Γ (entry U y v) 0) : Pf Γ (contributes k v t) 79 := by
  have i := Order.added (tag k v.succ 0) Γ
  have r := carry i e
  rw [entryEq] at r
  have q := reasonIntro (k:=k) (t:=0) (a:=x.succ) (x:=y.succ) (d:=0)
    (carry i m) r (get (d:=0) List.mem_cons_self)
  have p := (Hit.mk h (small (tagsDepth ..))).fresh.right
  have k := ap (Order.extra _ p.pf) q
  exact (done k).imp.all (small (contributesDepth ..))

theorem rowsOf (c : Pf Γ (covers U x) 370) (h : Pf Γ (tags k U x t) 0) :
    Pf Γ (rows k U x t) 451 := by
  have a : Goal Γ (firstRow k U x t) 30 :=
    (done (Hit.mk h (small (tagsDepth ..))).fresh.left.pf).all
  have u := entDepth U.succ.succ 1 0
  have p := (Hit.mk c (by simp only [covers,allIn,depth,depth_ex]; omega)).fresh.start
  let P := HF.Formula.mem 0 x.succ
  let Q := entry U.succ.succ 1 0
  have i := comp (Order.added P Γ) (Order.added Q (P :: Γ.map (rename Fin.succ)))
  have b := carry i h
  rw [renTags] at b
  have e : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) (.mem 1 x.succ.succ) 0 :=
    get (.tail _ (List.mem_map_of_mem (f:=rename Fin.succ) (show P ∈ P :: _ from List.mem_cons_self)))
  have point := providedIntro p.opened.pf (contributesOf b e p.opened.pf)
  have r : Goal Γ (secondRow k U x t) 427 := by
    change Goal Γ (.all (.imp P (provided k U.succ 0 t.succ))) 427
    refine Goal.all (Goal.imp (p.elim (e:=115) ?_))
    rw [providedMap]
    exact done point
  exact a.leftRight r (small (rowsDepth ..))

theorem fromTags (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (f : Pf Γ (filter k C S) 0) (j : Pf Γ (join S U) 0)
    (a : Pf Γ (collected k x C) 0) (w : Pf Γ (ex (tags k U.succ x.succ 0)) 1134) :
    Pf Γ (available k x) 5159 := by
  refine openOne (e:=5111) w (by rw [depth_ex]; have := tagsDepth k U.succ x.succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ i h
  have g := carry i (unionGood f j)
  have c := carry i (coversAt a f j)
  rw [goodMap] at g
  rw [renCovers] at c
  have k := extend (E.map i) (i _ pair) (un.map i) g (rowsOf (t:=0) c h)
  rw [availableMap]
  refine Goal.witness 0 ?_ (small (availableDepth ..))
  rw [resultMap]
  exact done k

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLimit
section


/-! # Contribution bounds for the three graph recursions

Four unions of the graph give a set B containing every member of every
output v. A rank contribution is either a member of B or v itself.
A level contribution is a subset of v. Both kinds lie in B ∪ 𝒫(B).
For a check name the contribution is the pair (v, ∅), which lies
in 𝒫(𝒫(𝒫(B))). Each bound uses two further set operations. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf pad get ap carry comp)
open Order.Compose (Hit Goal done sub iffF)
open Decide.Graph (casesOr)
open Atoms.Equation (join joinIntro Covers)
open FirstHead (pow)
open FirstHead.CheckLow.Build (subOfEntry)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U B A D F x y z v : Fin n} {k : Operation}

private def extraBounds (k : Operation) (B A D F : Fin n) : HF.Formula n × HF.Formula n :=
  match k with
  | .check => (pow A D, pow D F)
  | _ => (doubleton B A D, join D F)

structure Bound (k : Operation) (Γ : List (HF.Formula n)) (U B A D F : Fin n) : Prop where
  cover : Covers Γ U B
  power : Pf Γ (pow B A) 0
  first : Pf Γ (extraBounds k B A D F).1 0
  second : Pf Γ (extraBounds k B A D F).2 0

theorem Bound.map (a : Bound k Γ U B A D F) (i : Force.extend f Γ Δ) :
    Bound k Δ (f U) (f B) (f A) (f D) (f F) := by
  cases k <;> exact ⟨Covers.map a.cover i,carry i a.power,carry i a.first,carry i a.second⟩

private theorem viaPower (E : Order.EqEnv Γ) (p : Pf Γ (pow B A) 0)
    (d₁ : Pf Γ (doubleton B A D) 0) (d₂ : Pf Γ (join D F) 0)
    (s : Pf Γ (sub z B) d) : Pf Γ (.mem z F) (max d 80+38) := by
  have t : Hit Γ (iffF (.mem z A) (sub z B)) 2 :=
    (Hit.mk p (of_decide_eq_true rfl)).atSlot z
  exact pad (joinIntro d₂ (E.rightMem (pad d₁ (by decide))) (ap t.right.pf s))
    (by omega)

private theorem Bound.tagged (a : Bound k Γ U B A D F) (E : Order.EqEnv Γ)
    (r : Hit Γ (entry U y v) 24) (h : Hit Γ (tag k v z) 24) :
    Pf Γ (.mem z F) 568 := by
  have u : Hit Γ (sub v B) 341 := ⟨subOfEntry E a.cover r,of_decide_eq_true rfl⟩
  cases k with
  | check =>
    have b : FirstHead.CheckLow.Build.Bound Γ U B A D F :=
      ⟨a.cover,a.power,a.first,a.second⟩
    exact b.tag E r h
  | rank =>
    change Hit Γ (orF (.mem z v) (.eq z v)) 24 at h
    have left : Pf (.mem z v :: Γ) (.mem z F) 381 :=
      joinIntro (Order.extra _ a.second)
        (Order.extra _ (E.leftMem (pad a.first (by decide)))) (u.atSlot z).start.pf
    have right : Pf (.eq z v :: Γ) (.mem z F) 380 := by
      have T := E.push (.eq z v)
      have q : Pf (.eq z v :: Γ) (.eq z v) 0 := get List.mem_cons_self
      exact ap (T.mem (T.symm q) (T.refl F)) (Order.extra _ (viaPower E a.power a.first a.second u.pf))
    exact pad (casesOr h (of_decide_eq_true rfl) left right) (by decide)
  | level =>
    change Hit Γ (sub z v) 24 at h
    have s : Pf Γ (sub z B) 350 :=
      (done (ap (Order.extra _ u.fresh.pf) h.fresh.start.pf)).imp.all (of_decide_eq_true rfl)
    exact pad (viaPower E a.power a.first a.second s) (by decide)

theorem Bound.contains (a : Bound k Γ U B A D F) (E : Order.EqEnv Γ)
    (h : Hit Γ (reason k U x z) 0) : Pf Γ (.mem z F) 664 := by
  let P := andF (.mem 0 x.succ) (value k U.succ 0 z.succ)
  let Q := andF (entry U.succ.succ 1 0) (tag k 0 z.succ.succ)
  have i := comp (Order.added P Γ) (Order.added Q _)
  have b := h.opened.right
  have t := (a.map i).tagged (y:=1) (v:=0) (z:=z.succ.succ) (E.map i)
    b.opened.left b.opened.right
  exact h.elim (e:=616) (b.elim (e:=568) (done t)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTags
section



/-! # Filtering the contribution bound using the recorded graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open Atoms.Equation (Covers flatten makeSet)
open FirstHead (pow powerLaw)
open private FirstHead.makePower from Hub.ForcingHierarchyTable
open private FirstHead.simplifyAt from Hub.ForcingHierarchyTable
variable {A D F : Fin n}

def tagP (k : Operation) : HF.Formula 3 := reason k 1 2 0

def select (k : Operation) (F U x t : Fin n) :=
  HF.Formula.all (iffF (.mem 0 t.succ) (andF (.mem 0 F.succ) (reason k U.succ x.succ 0)))

theorem selectDepth (k : Operation) (F U x t : Fin n) : depth (select k F U x t) ≤ 100 := by
  have a := reasonDepth k U.succ x.succ 0
  simp only [select,iffF,depth_and,depth]
  omega

theorem chooseTags (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ) (F U x : Fin n) :
    Pf Γ (ex (select k F.succ U.succ x.succ 0)) 6 := by
  have a := PathSeparate.reopen (tagP k) (by decide)
    ((reasonDepth k 1 2 (0 : Fin 3)).trans (by decide)) F (two U x) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at a
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases F (two U x))) : Fin 5 → Fin (n+2)) ∘
      PathSeparate.indices 2 = three 0 U.succ.succ x.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [e,tagP,reasonMap] at a
  exact a

private theorem exactTags (E : Order.EqEnv Γ) (a : Bound k Γ U B A D F)
    (h : Pf Γ (select k F U x t) 0) : Pf Γ (tags k U x t) 784 := by
  let p := reason k U.succ x.succ 0
  have i := Order.added p Γ
  have m := (a.map i).contains (k:=k) (x:=x.succ) (z:=0) (E.map i)
    ⟨get List.mem_cons_self,small (reasonDepth ..)⟩
  have b : Pf Γ (.all (p.imp (.mem 0 F.succ))) 670 :=
    (done m).imp.all (by have := reasonDepth k U.succ x.succ 0; unfold p; simp only [depth]; omega)
  have j := (Hit.mk h (small (selectDepth ..))).fresh.pf
  have u := FirstHead.simplifyAt (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((reasonDepth ..).trans (by decide)) j
    ((Hit.mk b (by have := reasonDepth k U.succ x.succ 0; unfold p; simp only [depth]; omega)).fresh.pf)
  exact (done u).all (small (tagsDepth ..))

def made (k : Operation) (U x : Fin n) := ex (tags k U.succ x.succ 0)

theorem madeDepth (k : Operation) (U x : Fin n) : depth (made k U x) ≤ 256 := by
  rw [made,depth_ex]
  have := tagsDepth k U.succ x.succ 0
  omega

theorem renMade (f : Fin n → Fin m) (U x : Fin n) :
    rename f (made k U x) = made k (f U) (f x) := by
  rw [made,Line.rename_ex,renTags]
  rfl

private theorem boundedTags (E : Order.EqEnv Γ) (a : Bound k Γ U B A D F)
    (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ) (x : Fin n) :
    Pf Γ (made k U x) 844 := by
  refine openOne (e:=796) (chooseTags law F U x)
    (by rw [depth_ex]; have := selectDepth k F.succ U.succ x.succ 0; omega) (madeDepth ..) ?_
  intro Δ i h
  have w := exactTags (x:=x.succ) (t:=0) (E.map i) (a.map i) h
  rw [renMade]
  refine Goal.witness 0 ?_ (small (madeDepth ..))
  rw [renTags]
  exact done w

theorem makeTags (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (pw : Order.closed n powerLaw ∈ Γ) (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ)
    (U x : Fin n) : Pf Γ (made k U x) 1134 := by
  refine flatten (d:=988) un U (madeDepth ..) ?_
  intro m Δ f i B c
  rw [renMade]
  have p := DecoderArithmetic.Values.closedMap i pw
  refine openOne (e:=940) (FirstHead.makePower p B) (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₁ j a
  rw [renMade]
  by_cases h : k = .check
  · subst k
    have p' := DecoderArithmetic.Values.closedMap j p
    refine openOne (e:=892) (FirstHead.makePower p' 0)
      (of_decide_eq_true rfl) (madeDepth ..) ?_
    intro Δ₂ u b
    rw [renMade]
    refine openOne (e:=844) (FirstHead.makePower (DecoderArithmetic.Values.closedMap u p') 0)
      (of_decide_eq_true rfl) (madeDepth ..) ?_
    intro Δ₃ l t
    rw [renMade]
    let e := comp j (comp u l)
    have bd : Bound .check Δ₃ (f U).succ.succ.succ B.succ.succ.succ 2 1 0 :=
      ⟨Covers.map c e,carry (comp u l) a,carry l b,t⟩
    exact boundedTags (E.map (comp i e)) bd (DecoderArithmetic.Values.closedMap (comp i e) law) _
  refine openOne (e:=892) (makeSet (comp i j _ pair) B.succ 0)
    (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₂ u b
  rw [renMade]
  refine openOne (e:=844) ((un.map (comp i (comp j u))).give 0)
    (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₃ l t
  rw [renMade]
  let e := comp j (comp u l)
  have bd : Bound k Δ₃ (f U).succ.succ.succ B.succ.succ.succ 2 1 0 := by
    cases k with
    | check => contradiction
    | rank | level => exact ⟨Covers.map c e,carry (comp u l) a,carry l b,t⟩
  exact boundedTags (E.map (comp i e)) bd (DecoderArithmetic.Values.closedMap (comp i e) law) _

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTags

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTotal
section



/-! # Totality of ranks and levels in the setup context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open Line.Ground (inductionF progressiveF beforeF depth_induction)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Source.Forcing.Realize.Critical (context)
open FirstHead (powerLaw)

theorem progressAt (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (pw : closed n powerLaw ∈ Γ)
    (cl : closed n (Hierarchy.collectF (collectP k)) ∈ Γ)
    (fil : closed n (PathSeparate.sepF (goodP k)) ∈ Γ)
    (tag : closed n (PathSeparate.sepF (tagP k)) ∈ Γ)
    (a : Pf Γ (ready k x) 0) : Pf Γ (available k x) 5303 := by
  have t := ap (collectAt cl x) (foundOf a)
  refine openOne (e:=5255) t (by rw [depth_ex]; have := collectedDepth k x.succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ₁ i c
  rw [availableMap]
  have filt := filterAt (DecoderArithmetic.Values.closedMap i fil) 0
  refine openOne (e:=5207) filt (by rw [depth_ex]; have := filterDepth k (0 : Fin (n+1)).succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ₂ j h
  rw [availableMap]
  refine openOne (e:=5159) ((un.map (comp i j)).give 0)
    (of_decide_eq_true rfl) ((availableDepth ..).trans (by decide)) ?_
  intro Δ₃ l r
  rw [availableMap]
  have e := comp (comp i j) l
  have u := carry l h
  have v := carry (comp j l) c
  rw [renFilter] at u
  rw [renCollected] at v
  have b := E.map e
  have d := un.map e
  have m := makeTags b (e _ pair) d (DecoderArithmetic.Values.closedMap e pw)
    (DecoderArithmetic.Values.closedMap e tag) 0 x.succ.succ.succ
  exact fromTags (U:=0) b (e _ pair) d u r v m

def predicate (k : Operation) : HF.Formula 1 := available k 0
def total (k : Operation) : HF.Formula 0 := .all (predicate k)
def laws (k : Operation) : List (HF.Formula 0) :=
  inductionF (predicate k) :: Hierarchy.collectF (collectP k) :: PathSeparate.sepF (goodP k) ::
  PathSeparate.sepF (tagP k) :: powerLaw :: PureZFCore.sentence .union ::
  PureZFCore.sentence .pairing :: RawSeparate.laws

theorem predicateDepth (k : Operation) : depth (predicate k) ≤ 52 := availableDepth k _

theorem construct (k : Operation) : Pf (laws k) (total k) 5310 := by
  let Δ := beforeF (predicate k) :: (laws k).map (rename Fin.succ)
  have u (p) (i : p ∈ (laws k)) : closed 1 p ∈ Δ := by
    have e : (Fin.succ : Fin 0 → Fin 1) = Fin.elim0 := funext fun i => i.elim0
    rw [closed,← e]
    exact .tail _ (List.mem_map_of_mem i)
  have w (p) (i : p ∈ RawSeparate.laws) := u p
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))))
  have E : Order.EqEnv Δ :=
    ⟨w _ (.head _),w _ (.tail _ (.head _)),w _ (.tail _ (.tail _ (.head _))),
      w _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have h : Pf Δ (beforeF (predicate k)) 0 := get List.mem_cons_self
  rw [beforeF,predicate,availableMap] at h
  have f : Pf Δ (predicate k) 5303 :=
    progressAt (k:=k) (x:=0) E (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (u _ (.tail _ (.head _))) (u _ (.tail _ (.tail _ (.head _))))
      (u _ (.tail _ (.tail _ (.tail _ (.head _))))) h
  have p : Pf (laws k) (progressiveF (predicate k)) 5309 :=
    (done f).imp.all (by
      have := (predicateDepth k)
      simp only [beforeF,depth,depth_rename]
      omega)
  have ind : Pf (laws k) (inductionF (predicate k)) 0 := get List.mem_cons_self
  exact ap ind p

theorem supply (k : Operation) : Supply context Fin.elim0 (laws k) K (2^253+4636) := by
  refine ⟨fun i => i.elim0,?_⟩
  intro p hp
  rw [Line.read_ambient]
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (Hierarchy.inductionGround (predicate k) ((predicateDepth k).trans (by decide))).enlarge
      (by decide) le_rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (Hierarchy.give (p:=collectP k) ((childDepth k (0 : Fin 2) 1).trans (by decide))).1.enlarge
      le_rfl (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (PathSeparate.sepGround (goodP k) (by decide) ((goodDepth ..).trans (by decide))).enlarge
      (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (PathSeparate.sepGround (tagP k) (by decide) ((reasonDepth ..).trans (by decide))).enlarge
      (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Hierarchy.Power.ground.enlarge (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Pairing.ground.enlarge (by decide) (by decide)
  exact (RawSeparate.startLaws p hp).enlarge (by decide) (by decide)

theorem atSetup (k : Operation) :
    Source.Deduction context (GraphKit.ambient (total k) Fin.elim0) K (2^253+9946) := by
  have u := (construct k).transport le_rfl (supply k)
  rw [Line.read_ambient] at u
  exact u

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewAvail
section



/-! # Opening the two rank computations before introducing their witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
namespace DC

open private DC.carryClosed from Hub.ForcingHierarchyTable
open ForcedFinish.Link (quantified)
open private Stored.downNew from Hub.ForcingGraphDownBase

theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 3000)
    (u : D Γ (quantified p) (ceiling-1)) :
    D Γ (((guard top).conj p).existsFreeTop Kind.raw) ceiling := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]; omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]; omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p)
    (by decide) rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank,K]
  omega

open Hierarchy.Compute
open private renameId from Hub.CodeSetBlock
private theorem atArg (op : Hierarchy.Operation) {Δ : List (HF.Formula 1)}
    (i : Pf Δ (Order.closed 1 (Hierarchy.Compute.total op)) 0) :
    Pf Δ (ex (GraphKit.computation (Hierarchy.relation op))) 2 := by
  rw [Order.closed,Hierarchy.Compute.total,rename,Hierarchy.Compute.predicate,availableMap] at i
  have sz : depth (.all (available op 0) : HF.Formula 1) ≤ 430 := by
    have := availableDepth op (0 : Fin 2)
    rw [depth]
    omega
  have j := (Order.Compose.Hit.mk
    (show Pf Δ (.all (available op 0)) 0 from i) sz).atSlot 0
  have a : Pf Δ (available op 0) 2 := by
    rw [availableMap] at j
    exact j.pf
  rw [available,resultEq,
    show two (0 : Fin 2) (Fin.succ (0 : Fin 1)) = id from
      funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)), renameId] at a
  exact a

theorem availableAt (op : Hierarchy.Operation) :
    Pf [Order.closed 1 (Hierarchy.Compute.total op)]
      (ex (GraphKit.computation (Hierarchy.relation op))) 2 :=
  atArg op (get List.mem_cons_self)

abbrev levelTotalType := Hierarchy.Compute.total .level

theorem levelTotal : D scope (ambient levelTotalType Fin.elim0) (ceiling-1000000) :=
  Stored.grow (atRanks (Hierarchy.Compute.atSetup .level))

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewAvail

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNew
section


/-! # Opening the two rank computations before introducing their witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
namespace DC

open private DC.carryClosed from Hub.ForcingHierarchyTable
open ForcedFinish.Link (quantified)
open private Stored.downNew from Hub.ForcingGraphDownBase

private theorem rankAt {x : Idx (.raw :: env)} (live : H Third.scope x (ceiling-3)) :
    D Third.scope (existsRank x) ceiling := by
  let σ := fun _ : Fin 1 => x
  have h : Stored.S Third.scope σ [Order.closed 1 (Hierarchy.Compute.total .rank)] (ceiling-3) := by
    refine ⟨fun _ => live,?_⟩
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (DC.carryClosed (DC.carryClosed (DC.carryClosed (DC.carryClosed
      (DC.carryClosed (Hierarchy.Compute.atSetup .rank))))))
  have u := (availableAt .rank).transport le_rfl h
  rw [Line.read_ambient,Hierarchy.rankSyntax,Stored.readExists,
    show nm ∘ Stored.downNew σ = two top (nm (up x)) from
      funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))] at u
  exact expose (priceValue .here (up x)) u

theorem existence : Existence :=
  ⟨rankAt (Stored.grow ((liveL.lift .raw).weaken Third.law)),rankAt (Stored.grow Third.live)⟩

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNew

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdLeft
section



/-! # Every member of an ordinal's computed rank belongs to the ordinal

Read the trace backwards at the given member. The child computation has
an ordinal input, so the induction hypothesis identifies its output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf get ap pad)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {s t x w : Fin n}

private theorem belowChild (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (.mem t s) 24) (same : Pf Γ (.eq w t) 160)
    (sx : Pf Γ (step x w) 24) : Pf Γ (.mem x s) 256 := by
  have a := eq.push (.mem x w)
  have m := ap (a.mem (a.refl x) (extra _ same)) (get (d:=0) List.mem_cons_self)
  have l := trans (extra (.mem x w) o) (extra _ h) m
  have b := eq.push (.eq x w)
  have e := b.trans (get (d:=0) List.mem_cons_self) (extra _ same)
  have r := ap (b.mem (b.symm e) (b.refl s)) (extra _ h)
  exact pad (Order.orCases sx l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem fixedPoint : FixedPoint := by
  intro n Γ s u x eq ih o a xu
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j o
  rw [renPrev] at h
  rw [renOrd] at k
  have L := C.opened.right.opened
  have same := prevEq h k (C.opened.left.push E).pf (output J L.left.pf)
  have got := belowChild (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    k (C.opened.left.push E).pf same L.right.pf
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdLeft

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexBound
section





/-! # Bound all stages of W by the chosen second rank

The three slots in the pure deduction are W, its enclosing section Y
and the rank of Y. The section proof and the rank equation are supplied
in this same context. Induction and extensionality are closed laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open Source.Forcing.Realize.Critical
open RawUnion (Idx)
open Graph (up)
open SetArithmetic (two three)
open Stored (H D)
open Measure.Pinned (binary)
open Order.Compose (sub)
open Order.Compose
open private Stored.grow from Hub.ForcingGraphEntrySet
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember from Hub.ForcingGraphDownBase

private def positions : Fin 3 → Idx frame := three (arrive W) target lambda

private theorem cutInputs : Stored.S scope positions cutFrame (2^253+4650) := by
  have hw := (((((liveW.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hy := (((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  have live : ∀ i, H scope (positions i) (2^253+4650) :=
    Fin.cases (Stored.grow hw) (Fin.cases (Stored.grow hy)
      (Fin.cases (Stored.grow ht) fun i => i.elim0))
  have e := Stored.init eqLaws (d:=2^253+4650) (by decide) positions live
  refine ⟨live,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · have i := belowImage
      rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
          from (SetArithmetic.two_map ..).symm] at i
      rw [sub,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readMember] at i ⊢
      exact Stored.grow i
    · rw [Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      exact Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ positions) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
      have i := Hierarchy.inductionGround (Rho.F 0) ((Rho.fSize _).trans (by decide))
      exact atRanks (i.enlarge (by decide) le_rfl)
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ positions) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
      exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  · exact e.facts _ h

theorem cutBound (a : Rho.FixedPoint) (b : Rho.Contained) :
    D scope (boundLaw (arrive W) lambda) ceiling := by
  have t := (cutOf a b).transport le_rfl cutInputs
  rw [Line.read_ambient,bound,Stored.readAll,Stored.readImp,Stored.readImp,
    Stored.readMember,Stored.readMember,GraphKit.Premise.atIndex,Local.ambientRename] at t
  exact Stored.grow t

theorem allStagesBelow : D scope (boundLaw (arrive W) lambda) ceiling :=
  cutBound Rho.fixedPoint Rho.contained

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
section


/-! # Ordinal comparison from equality, extensionality and two set inductions

The outer induction proves that each ordinal avoids itself and is
comparable with every ordinal. It needs no facts about the rank hierarchy.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
open Ordinals (gap against comparable priorY inner renAgainst)

def claim (x : Fin n) :=
  (ordinalFormula x).imp (andF (N (.mem x x)) (comparable x))

def priorX (x : Fin n) := HF.Formula.all ((HF.Formula.mem 0 x.succ).imp (claim 0))
def outer : HF.Formula 1 := claim 0

theorem claimDepth (x : Fin n) : depth (claim x) ≤ 100 := by
  have i := ordDepth x
  have j := ordDepth (0 : Fin (n+1))
  simp only [claim,comparable,against,gap,N,depth_and,depth]
  omega

theorem priorDepth (x : Fin n) : depth (priorX x) ≤ 104 := by
  have h := claimDepth (0 : Fin (n+1))
  simp only [priorX,depth]
  omega

theorem renClaim (f : Fin n → Fin m) (x : Fin n) :
    rename f (claim x) = claim (f x) := by
  simp only [claim,comparable,N,rename,Line.rename_and,renOrd,renAgainst]
  rfl

theorem renPriorX (f : Fin n → Fin m) (x : Fin n) :
    rename f (priorX x) = priorX (f x) := by
  rw [priorX,rename,rename,renClaim]
  rfl

structure Inputs (Γ : List (HF.Formula n)) : Prop where
  equality : EqEnv Γ
  ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ
  left : closed n (close (inductionF outer)) ∈ Γ
  right : closed n (close (inductionF inner)) ∈ Γ

theorem Inputs.map (h : Inputs Γ) (j : Force.extend f Γ Δ) : Inputs Δ := by
  have c (u : HF.Formula 0) (i : closed n u ∈ Γ) : closed m u ∈ Δ := by
    have v := j _ i
    rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun t => t.elim0)] at v
    exact v
  exact ⟨h.equality.map j,c _ h.ext,c _ h.left,c _ h.right⟩

theorem priorAt (h : Pf Γ (priorX x) 0) (ox : Pf Γ (ordinalFormula x) 0)
    (u : Pf Γ (.mem y x) 24) :
    Hit Γ (andF (N (.mem y y)) (comparable y)) 129 := by
  have l := (Hit.mk h (small (priorDepth ..))).atSlot y
  rw [rename,renClaim] at l
  exact (l.ap u).ap (ordinalDown ox u)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
