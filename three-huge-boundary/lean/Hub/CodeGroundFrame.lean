import Hub.ForcingHierarchyGuard
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen
import Hub.ForcingHierarchyTable
import Hub.ForcingJointLift
import Hub.CodeSearchAdjoinPatch
import Hub.CodeFamilyCheckFirst
import Hub.CodeNumericCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundFrame
section



/-! # Carrying the same registrations into the two open graph scopes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical (context)
open CodeInduction
open CodeInduction.ForcedFinish.Link.Accept.Natural (shift)
open GraphKit (ambient)
open Force (K Pf)

variable {F : Ctx} {Δ : Assumptions F} {n d h : Nat}
  {Γ : List (HF.Formula n)} {rs : List Rule} {ρ : Fin n → Raw F}

def Funded (Δ : Assumptions F) (rs : List Rule) (h : Nat) : Prop :=
  ∀ r ∈ rs, Deduction Δ (ambient r.sentence Fin.elim0) K h

theorem atInput (rs : List Rule) : Funded context rs (2^253+4700) := by
  intro r _
  exact r.proof.enlarge (r.rankOk.trans (by decide)) r.heightOk

theorem Funded.fresh (a : Funded Δ rs h) (p : Form (.raw :: F)) :
    Funded (p :: liftHyps .raw Δ) rs (h+2) := by
  intro r i
  have t := (a r i).lift .raw
  rw [shift] at t
  have e : (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 := funext fun i => i.elim0
  rw [e] at t
  exact t.weaken _

theorem opened (rs : List Rule) : Funded GraphCollect.opened rs (2^253+4704) :=
  ((atInput rs).fresh _).fresh _

def extendBy (rs : List Rule) (Γ : List (HF.Formula n)) :=
  rs.map (fun r => Order.closed n r.sentence) ++ Γ

theorem ready (rs : List Rule) (Γ : List (HF.Formula n)) : Ready (extendBy rs Γ) rs :=
  fun _ hr => List.mem_append_left _ (List.mem_map_of_mem
    (f:=fun r => Order.closed n r.sentence) hr)

/-- The pure proof may use all of the new laws and all of the original
hypotheses under the very same assignment. -/
theorem Funded.supply (a : Funded Δ rs h) (b : Supply Δ ρ Γ K d) :
    Supply Δ ρ (extendBy rs Γ) K (max h d) := by
  refine ⟨fun j => (b.live j).enlarge le_rfl (le_max_right ..), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with i | i
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp i
    rw [Order.closed, Line.read_rename, Line.read_ambient,
      show ρ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    exact (a r hr).enlarge le_rfl (le_max_left ..)
  · exact (b.facts _ i).enlarge le_rfl (le_max_right ..)

theorem Funded.run {X : HF.Formula n} {e : Nat}
    (a : Funded Δ rs h) (b : Supply Δ ρ Γ K d)
    (p : Pf (extendBy rs Γ) X e) : Deduction Δ (ambient X ρ) K (max h d + e) := by
  rw [← Line.read_ambient]
  exact p.transport le_rfl (a.supply b)

end Q5Bounds.Frontend.SetProof.GroundRules
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBase
section







/-! # The least bound on members of a check, and its table -/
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

def minimal (u b : Fin n) :=
  andF (Order.Compose.bounded u b) (.all (.imp (.mem 0 b.succ) (N (Order.Compose.bounded u.succ 0))))

def found (u κ : Fin n) := ex (andF (.mem 0 κ.succ) (minimal u.succ 0))

def seek (s u κ : Fin n) :=
  (HF.Formula.mem s κ).imp ((Order.Compose.bounded u s).imp (found u κ))

def claim (d κ L : Fin n) :=
  (HF.Formula.mem d κ).imp (.all ((checkAt 0 d.succ).imp (.mem 0 L.succ)))

def value (j b κ : Fin n) :=
  andF (.mem b κ) (ex (andF (checkAt 0 j.succ) (minimal 0 b.succ)))

def recordAt (z d κ j b : Fin n) :=
  andF (.mem j d) (andF (ordered j b z) (value j b κ))

def test (z d κ : Fin n) := ex (ex (recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0))

def spec (R C d κ : Fin n) := HF.Formula.all
  (iffF (.mem 0 R.succ) (andF (.mem 0 C.succ) (test 0 d.succ κ.succ)))

def leastP : HF.Formula 3 := seek 0 1 2
def lowP : HF.Formula 3 := claim 0 1 2
def tableP : HF.Formula 3 := test 0 1 2

theorem renMin (f : Fin n → Fin m) (u b : Fin n) :
    rename f (minimal u b) = minimal (f u) (f b) := by
  simp only [minimal,Line.rename_and,rename,N,renBounded]
  rfl

theorem renFound (f : Fin n → Fin m) (u κ : Fin n) :
    rename f (found u κ) = found (f u) (f κ) := by
  simp only [found,Line.rename_ex,Line.rename_and,rename,renMin]
  rfl

theorem renSeek (f : Fin n → Fin m) (s u κ : Fin n) :
    rename f (seek s u κ) = seek (f s) (f u) (f κ) := by
  simp only [seek,rename,renBounded,renFound]

theorem renClaim (f : Fin n → Fin m) (d κ L : Fin n) :
    rename f (claim d κ L) = claim (f d) (f κ) (f L) := by
  simp only [claim,rename,renCheck]
  rfl

theorem renValue (f : Fin n → Fin m) (j b κ : Fin n) :
    rename f (value j b κ) = value (f j) (f b) (f κ) := by
  simp only [value,Line.rename_ex,Line.rename_and,rename,renCheck,renMin]
  rfl

theorem renRecord (f : Fin n → Fin m) (z d κ j b : Fin n) :
    rename f (recordAt z d κ j b) = recordAt (f z) (f d) (f κ) (f j) (f b) := by
  simp only [recordAt,Line.rename_and,rename,Graph.orderedEq,renValue]

theorem renTest (f : Fin n → Fin m) (z d κ : Fin n) :
    rename f (test z d κ) = test (f z) (f d) (f κ) := by
  simp only [test,Line.rename_ex,renRecord]
  rfl

theorem renSpec (f : Fin n → Fin m) (R C d κ : Fin n) :
    rename f (spec R C d κ) = spec (f R) (f C) (f d) (f κ) := by
  simp only [spec,iffF,Line.rename_and,rename,renTest]
  rfl

theorem minDepth (u b : Fin n) : depth (minimal u b) ≤ 68 := by
  have a := boundedDepth u b
  have c := boundedDepth u.succ 0
  simp only [minimal,depth_and,depth,N]
  omega

theorem foundDepth (u κ : Fin n) : depth (found u κ) ≤ 74 := by
  have a := minDepth u.succ 0
  simp only [found,depth_ex,depth_and,depth]
  omega

theorem seekDepth (s u κ : Fin n) : depth (seek s u κ) ≤ 76 := by
  have a := foundDepth u κ
  have c := boundedDepth u s
  simp only [seek,depth]
  omega

theorem claimDepth (d κ L : Fin n) : depth (claim d κ L) ≤ 52 := by
  simp only [claim,depth,CheckSeparation.checkHeight]
  decide

theorem valueDepth (j b κ : Fin n) : depth (value j b κ) ≤ 77 := by
  have a := minDepth (0 : Fin (n+1)) b.succ
  simp only [value,depth_and,depth_ex,depth,CheckSeparation.checkHeight]
  omega

theorem testDepth (z d κ : Fin n) : depth (test z d κ) ≤ 89 := by
  have a := valueDepth (1 : Fin (n+2)) 0 κ.succ.succ
  simp only [test,depth_ex,recordAt,depth_and,depth,CheckSeparation.orderedHeight]
  omega

theorem specDepth (R C d κ : Fin n) : depth (spec R C d κ) ≤ 100 := by
  have a := testDepth 0 d.succ κ.succ
  simp only [spec,iffF,depth_and,depth]
  omega

theorem point (a : Pf Γ (spec R C d κ) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z R) (andF (.mem z C) (test z d κ))) 2 := by
  have t := (Hit.mk a (small (specDepth ..))).atSlot z
  simp only [iffF,Line.rename_and,rename,renTest] at t
  exact t

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTable
section


/-! # A set of codes for the least member bounds of checked children -/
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

open Q5Bounds.Frontend.SetProof.Order (added)
open private pairMem makePower from Hub.ForcingHierarchyTable

structure Table (Γ : List (HF.Formula n)) (R C A d κ : Fin n) : Prop where
  first : Pf Γ (pow κ A) 0
  second : Pf Γ (pow A C) 0
  law : Pf Γ (spec R C d κ) 0

theorem Table.map (a : Table Γ R C A d κ) (i : Force.extend f Γ Δ) :
    Table Δ (f R) (f C) (f A) (f d) (f κ) := by
  have t := carry i a.law
  rw [renSpec] at t
  exact ⟨carry i a.first,carry i a.second,t⟩

private theorem putTest (jd : Pf Γ (.mem j d) 24)
    (ord : Pf Γ (ordered j b z) 0) (ck : Pf Γ (checkAt u j) 512)
    (bk : Pf Γ (.mem b κ) 24) (mi : Pf Γ (minimal u b) 24) :
    Pf Γ (test z d κ) 644 := by
  refine Goal.witness (P:=ex (recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0)) j ?_
    (small (testDepth ..))
  rw [Line.rename_ex,renRecord]
  apply Goal.witness b
  rw [renRecord]
  change Goal Γ (recordAt z d κ j b) 620
  have l : Goal Γ (ex (andF (checkAt 0 j.succ) (minimal 0 b.succ))) 548 := by
    apply Goal.witness u
    rw [Line.rename_and,renMin,renCheck]
    exact (done ck).leftRight (done mi)
  exact (done jd).leftRight ((done ord).leftRight ((done bk).leftRight l))

theorem Table.enter (a : Table Γ R C A d κ) (q : CheckRank.Frame Γ κ L)
    (pair : Order.pairLaw n ∈ Γ) (dk : Pf Γ (.mem d κ) 24)
    (jd : Pf Γ (.mem j d) 24) (ck : Pf Γ (checkAt u j) 512)
    (bk : Pf Γ (.mem b κ) 24) (mi : Pf Γ (minimal u b) 24) :
    Pf Γ (entry R j b) 753 := by
  let P := ordered j.succ b.succ 0
  have i := added P Γ
  have c := a.map i
  have r := carry i ck
  rw [renCheck] at r
  have m := carry i mi
  rw [renMin] at m
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have k := trans (ordOfReg q.reg) dk jd
  have z := pairMem (q.map i).ground.equality c.first c.second
    (x:=j.succ) (y:=b.succ) (z:=0)
    (Hit.mk (pad h (by decide)) (small (Graph.ordDepth ..))) (carry i k)
    (pad (carry i bk) (by decide))
  have t := putTest (j:=j.succ) (z:=0) (b:=b.succ) (carry i jd) h r (carry i bk) m
  have w := (point c.law 0).right
  have u : Pf _ (.mem 0 R.succ) 669 := (w.ap ((done z).leftRight (done t)
    (by have l := testDepth 0 d.succ κ.succ; simp only [depth_and,depth]; omega))).pf
  have o := Graph.entryIntro (x:=j.succ) (y:=b.succ) (t:=0) h u
  exact (Order.makePairs pair j b).exE (q:=entry R j b) (e:=705) o
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem separate (law : Order.closed n (PathSeparate.sepF tableP) ∈ Γ) (C d κ : Fin n) :
    Pf Γ (ex (spec 0 C.succ d.succ κ.succ)) 6 := by
  have a := PathSeparate.reopen tableP (by decide)
    ((testDepth 0 1 (2 : Fin 3)).trans (by decide)) C (two d κ) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at a
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases C (two d κ))) : Fin 5 → Fin (n+2)) ∘
      PathSeparate.indices 2 = three 0 d.succ.succ κ.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [e,tableP,renTest] at a
  exact a

theorem withTable (pw : Order.closed n powerLaw ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF tableP) ∈ Γ) (d κ : Fin n)
    {X : HF.Formula n} (sm : depth X ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R C A, Table Δ R C A (f d) (f κ) → Pf Δ (rename f X) e) :
    Pf Γ X (max 6 e+144) := by
  let P := pow κ.succ 0
  let B := pow (1 : Fin (n+2)) 0
  let D := spec (0 : Fin (n+3)) 1 d.succ.succ.succ κ.succ.succ.succ
  let Γ₁ := P :: Γ.map (rename Fin.succ)
  let Γ₂ := B :: Γ₁.map (rename Fin.succ)
  let Γ₃ := D :: Γ₂.map (rename Fin.succ)
  have i := added P Γ
  have j := added B Γ₁
  have l := added D Γ₂
  have m : Pf Γ₁ P 0 := get List.mem_cons_self
  have r : Pf Γ₂ B 0 := get List.mem_cons_self
  have t : Table Γ₃ 0 1 2 d.succ.succ.succ κ.succ.succ.succ :=
    ⟨carry (comp j l) m,carry l r,get List.mem_cons_self⟩
  have b := go (comp (comp i j) l) 0 1 2 t
  have r₀ := makePower pw κ
  have r₁ := makePower (DecoderArithmetic.Values.closedMap i pw) 0
  have r₂ := separate (DecoderArithmetic.Values.closedMap (comp i j) sep) 0 d.succ.succ κ.succ.succ
  have s₁ : depth (rename Fin.succ X) ≤ 430 := (depth_rename ..).le.trans sm
  have s₂ : depth (rename Fin.succ (rename Fin.succ X)) ≤ 430 := (depth_rename ..).le.trans s₁
  have s₃ : depth (ex D) ≤ 430 := by
    have h := specDepth (0 : Fin (n+3)) 1 d.succ.succ.succ κ.succ.succ.succ
    rw [depth_ex]
    unfold D
    omega
  have z : Pf Γ₃ (rename Fin.succ (rename Fin.succ (rename Fin.succ X))) e := by
    rw [Line.rename_comp,Line.rename_comp]
    exact b
  have y : Pf Γ₂ (rename Fin.succ (rename Fin.succ X)) (max 6 e+48) :=
    r₂.exE z (Order.room s₃) (Order.room s₂)
  have x : Pf Γ₁ (rename Fin.succ X) (max 2 (max 6 e+48)+48) :=
    r₁.exE y (of_decide_eq_true rfl) (Order.room s₁)
  exact pad (r₀.exE x (of_decide_eq_true rfl) (Order.room sm)) (by omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowLeast
section


/-! # A least member bound inside a regular level -/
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
open Q5Bounds.Frontend.SetProof.Order (extra added)
open Foundation (close reopenAt)

private def priorBound (s u κ : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (seek 0 u.succ κ.succ))

private theorem priorSize (s u κ : Fin n) : depth (priorBound s u κ) ≤ 78 := by
  have a := seekDepth 0 u.succ κ.succ
  simp only [priorBound,depth]
  omega

private theorem choose (r : Pf Γ (regularF κ) 24) (ih : Pf Γ (priorBound s u κ) 0)
    (sk : Pf Γ (.mem s κ) 0) (p : Pf Γ (Order.Compose.bounded u s) 0)
    (no : Pf Γ (N (found u κ)) 0) : Pf Γ (found u κ) 149 := by
  let A := HF.Formula.mem 0 s.succ
  let B := Order.Compose.bounded u.succ 0
  let Δ := B :: A :: Γ.map (rename Fin.succ)
  have js : Pf Δ A 0 := get (.tail _ List.mem_cons_self)
  have i : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have y := carry i (ordOfReg r)
  rw [renOrd] at y
  have jk : Pf Δ (.mem 0 κ.succ) 78 := trans y (carry i sk) js
  have b : Pf Δ B 0 := get List.mem_cons_self
  have t := (Hit.mk ih (small (priorSize ..))).fresh
  have earlier := (t.under A).under B
  have m : Pf Δ (found u.succ κ.succ) 80 := ap (ap (ap earlier.pf js) jk) b
  have neg := carry i no
  rw [N,rename,renFound] at neg
  have bad : Pf Δ .bot 81 := ap neg m
  have smallAt : Goal Γ (minimal u s) 113 :=
    (done p).leftRight (done bad).imp.imp.all
  refine Goal.witness (P:=andF (.mem 0 κ.succ) (minimal u.succ 0)) s ?_
    (small (foundDepth ..))
  rw [Line.rename_and,rename,renMin]
  exact (done sk).leftRight smallAt

private theorem advanceLeast (r : Pf Γ (regularF κ) 24) (ih : Pf Γ (priorBound s u κ) 0) :
    Goal Γ (seek s u κ) 164 := by
  let A := HF.Formula.mem s κ
  let B := Order.Compose.bounded u s
  let Q := N (found u κ)
  let Δ := B :: A :: Γ
  have no : Pf (Q :: Δ) Q 0 := get List.mem_cons_self
  have t := choose (extra Q (extra B (extra A r))) (extra Q (extra B (extra A ih)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) no
  have y : Pf Δ (found u κ) 160 := by
    apply (ap no t).impI.classical.enlarge _ le_rfl
    have f := foundDepth u κ
    simp only [price,K,depth,Q]
    omega
  exact (done y).imp.imp

theorem least (a : CheckRank.Frame Γ κ L) (u : Fin n)
    (law : Order.closed n (close (inductionF leastP)) ∈ Γ)
    (l : Pf Γ (.mem u L) 24) : Hit Γ (found u κ) (2^100+105) := by
  let P := priorBound 0 u.succ κ.succ
  have m := seekDepth 0 u.succ κ.succ
  have j := priorSize 0 u.succ κ.succ
  have adv := advanceLeast (u:=u.succ) (s:=0) (a.map (added P Γ)).reg
    (get List.mem_cons_self)
  have g : Pf Γ (.all (P.imp (seek 0 u.succ κ.succ))) 170 :=
    adv.imp.all (by simp only [P,depth]; omega)
  have h := reopenAt (p:=inductionF leastP) (two u κ)
    (by rw [depth_induction,leastP]; have w := seekDepth (0 : Fin 3) 1 2; omega) law
  simp only [leastP,inductionF,progressiveF,beforeF,rename,renSeek] at h
  have b : Pf Γ ((HF.Formula.all (P.imp (seek 0 u.succ κ.succ))).imp
      (.all (seek 0 u.succ κ.succ))) 4 := h
  have y := (Hit.mk (ap b g) (by rw [depth]; omega)).fresh
  have t := a.bound l
  have r := (y.under _).ap t.opened.left.pf
  refine ⟨t.elim (e:=175) ?_ (small (foundDepth ..)),small (foundDepth ..)⟩
  rw [renFound]
  exact done (r.ap t.opened.right.pf).pf

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowLeast

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowStep
section



/-! # One bound for all tags in the check of the current ordinal -/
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

open Q5Bounds.Frontend.SetProof.Order (added extra)
open Foundation (close)
open DecoderArithmetic.Values (closedMap)

def previous (d κ L : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 d.succ).imp (claim 0 κ.succ L.succ))

theorem previousDepth (d κ L : Fin n) : depth (previous d κ L) ≤ 54 := by
  have a := claimDepth 0 κ.succ L.succ
  simp only [previous,depth]
  omega

theorem renPrevious (f : Fin n → Fin m) (d κ L : Fin n) :
    rename f (previous d κ L) = previous (f d) (f κ) (f L) := by
  simp only [previous,rename,renClaim]
  rfl

structure Stage (Γ : List (HF.Formula n)) (d κ L : Fin n) : Prop where
  frame : CheckRank.Frame Γ κ L
  pair : Order.pairLaw n ∈ Γ
  law : Order.closed n (close (inductionF leastP)) ∈ Γ
  dk : Pf Γ (.mem d κ) 24
  old : Pf Γ (previous d κ L) 0

theorem Stage.map (a : Stage Γ d κ L) (i : Force.extend f Γ Δ) :
    Stage Δ (f d) (f κ) (f L) := by
  have t := carry i a.old
  rw [renPrevious] at t
  exact ⟨a.frame.map i,Graph.carryPair i a.pair,closedMap i a.law,carry i a.dk,t⟩

theorem Stage.child (a : Stage Γ d κ L) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) :
    Hit Γ (found u κ) (2^100+108) := by
  have k := trans (ordOfReg a.frame.reg) a.dk jd
  have l := (Hit.mk a.old (small (previousDepth ..))).atSlot j
  rw [rename,renClaim] at l
  have p := (((l.ap jd).ap k).atSlot u)
  rw [rename,renCheck] at p
  have m : Pf Γ (.mem u L) 513 := (p.ap ck).pf
  have i := Force.addContext Γ (HF.Formula.mem u L)
  have r := least (a.frame.map i) u (closedMap i a.law) (get List.mem_cons_self)
  have size := foundDepth u κ
  refine ⟨(m.cut r.pf).enlarge ?_ (by decide),small size⟩
  simp only [price,depth,K,id_eq]
  omega

structure Band (Γ : List (HF.Formula n)) (d κ L R C A h s k U : Fin n) : Prop where
  step : Stage Γ d κ L
  table : Table Γ R C A d κ
  lev : Pf Γ (level d U) 24
  rule : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.clause R U κ h) 24
  hk : Pf Γ (.mem h κ) 24
  sk : Pf Γ (.mem s κ) 24
  kk : Pf Γ (.mem k κ) 24
  hs : Pf Γ (.mem h s) 24
  up : Pf Γ (.mem s k) 24

theorem Band.map (a : Band Γ d κ L R C A h s k U) (i : Force.extend f Γ Δ) :
    Band Δ (f d) (f κ) (f L) (f R) (f C) (f A) (f h) (f s) (f k) (f U) := by
  have m := carry i a.lev
  rw [renLevel] at m
  exact ⟨a.step.map i,a.table.map i,m,a.rule.map i,carry i a.hk,carry i a.sk,
    carry i a.kk,carry i a.hs,carry i a.up⟩

theorem Band.atBound (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (bk : Pf Γ (.mem b κ) 24)
    (mi : Pf Γ (minimal u b) 24) : Pf Γ (.mem b h) (2^100+36) := by
  have q := a.step
  have r := a.table.enter q.frame q.pair q.dk jd ck bk mi
  have jU := (((q.frame.below q.dk).unif.values a.lev).left.atSlot j).ap jd
  exact (((((a.rule.atSlot j).atSlot b).ap jU.pf).ap bk).ap r).pf

private theorem Band.useTag (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (bk : Pf Γ (.mem b κ) 24)
    (mi : Pf Γ (minimal u b) 24) (tag : Pf Γ (Graph.tag u z) 24) :
    Pf Γ (inLevelF z k) (2^100+1710) := by
  let B := HF.Formula.mem b h
  let M := Order.Compose.bounded u b
  have q := a.atBound jd ck bk mi
  have m : Pf Γ M 48 := (Hit.mk mi (small (minDepth ..))).left.pf
  have i : Force.extend id Γ (M :: B :: Γ) := Atoms.EqLogic.keep fun _ r => .tail _ (.tail _ r)
  have r := a.map i
  have c := r.step.frame
  have y : Pf (M :: B :: Γ) (inLevelF z k) (2^100+1704) :=
    (CheckRank.tagAt (b:=b) (y:=u) (t:=z) (c.below r.hk) (c.below r.sk) (c.below r.kk)
      (get (.tail _ List.mem_cons_self)) r.hs r.up (get List.mem_cons_self)
      (extra M (extra B tag))).2
  have l := dep_in z k
  have w := boundedDepth u b
  apply (q.cut ((extra B m).cut y)).enlarge _ (by decide)
  simp only [price,K,depth,M]
  omega

theorem Band.tag (a : Band Γ d κ L R C A h s k U) (jd : Pf Γ (.mem j d) 24)
    (ck : Pf Γ (checkAt u j) 512) (tag : Pf Γ (Graph.tag u z) 24) :
    Pf Γ (inLevelF z k) (2^100+1758) := by
  let P := andF (.mem 0 κ.succ) (minimal u.succ 0)
  have i := added P Γ
  have r := a.step.child jd ck
  have m := carry i ck
  rw [renCheck] at m
  have y := (a.map i).useTag (j:=j.succ) (z:=z.succ) (b:=0)
    (carry i jd) m r.opened.left.pf r.opened.right.pf (carry i tag)
  refine r.elim (e:=2^100+1710) ?_ (small (dep_in ..))
  rw [renIn]
  exact done y

theorem Band.member (a : Band Γ d κ L R C A h s k U) (good : Pf Γ (Graph.good g) 24)
    (row : Pf Γ (entry g d t) 24) (mem : Pf Γ (.mem z t) 0) :
    Pf Γ (inLevelF z k) (2^100+1854) := by
  let P := andF (.mem 0 d.succ) (Graph.value g.succ 0 z.succ)
  let Q := andF (entry g.succ.succ 1 0) (Graph.tag 0 z.succ.succ)
  have i := added P Γ
  have o := added Q (P :: Γ.map (rename Fin.succ))
  have h := comp i o
  have t' := Graph.justify (pad good (by decide)) (pad row (by decide)) (pad mem (by decide))
  have smallR : depth (Graph.reason g d z) ≤ 430 := of_decide_eq_true rfl
  have l := Hit.mk t' smallR
  have r := l.opened.right
  have y := r.opened
  have ck := Graph.childCheck (b:=1) (u:=0) (g:=g.succ.succ) (carry h good) y.left.pf
  have w := (a.map h).tag (j:=1) (z:=z.succ.succ) (carry o l.opened.left.pf) ck y.right.pf
  refine l.elim (e:=2^100+1806) ?_ (small (dep_in ..))
  rw [renIn]
  refine r.elim (e:=2^100+1758) ?_
  rw [renIn]
  exact done w

theorem Band.low (a : Band Γ d κ L R C A h s k U) (ck : Pf Γ (checkAt t d) 0) :
    Pf Γ (.mem t L) (2^100+2036) := by
  let P := andF (Graph.good 0) (entry 0 d.succ t.succ)
  let Q := HF.Formula.mem 0 t.succ.succ
  have i := added P Γ
  have o := added Q (P :: Γ.map (rename Fin.succ))
  have m := Hit.mk ck (small (checkDepth ..))
  rw [Graph.checkEq] at m
  have r := (a.map (comp i o)).member (t:=t.succ.succ) (g:=1) (z:=0)
    (carry o m.opened.left.pf) (carry o m.opened.right.pf) (get List.mem_cons_self)
  have b : Pf (P :: Γ.map (rename Fin.succ)) (Order.Compose.bounded t.succ k.succ)
      (2^100+1860) := (done r).imp.all (small (boundedDepth ..))
  have y := (a.map i).step.frame.into (carry i a.kk) b
  refine m.elim (p:=.mem t L) (e:=2^100+1988) ?_ (of_decide_eq_true rfl)
  rw [rename]
  exact (done y).raise (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowDecode
section


/-! # The table of least bounds is functional on all entries

Decode the supplied pair witness against the pair selected by Separation.
Check uniqueness then puts the two minimality clauses on the same name.
-/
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

private theorem selected (E : Order.EqEnv Γ)
    (p : Pf Γ (ordered j b z) 24) (r : Hit Γ (recordAt z d κ x y) 0) :
    Pf Γ (value j b κ) 1568 := by
  have l := ((E.push (ordered j b z)).push (ordered x y z)).injective
    (x:=x) (y:=y) (u:=j) (v:=b) (w:=z) List.mem_cons_self (.tail _ List.mem_cons_self)
  have q := Order.extra (ordered j b z) r.right.left.pf
  have a := (l.1.inlineProof q).inlineProof p
  have c := (l.2.inlineProof q).inlineProof p
  have u : ∀ i, Pf Γ (.eq (three x y κ i) (three j b κ i)) 568 := by
    refine Fin.cases a (Fin.cases c (Fin.cases ?_ (fun i => i.elim0)))
    exact pad (E.refl κ) (by decide)
  have s := valueDepth (0 : Fin 3) 1 2
  have t := E.substitute (value (0 : Fin 3) 1 2) (s.trans (by decide))
    (three x y κ) (three j b κ) u
  rw [renValue,renValue] at t
  exact pad (ap t r.right.right.pf) (by omega)

private theorem fromPair (E : Order.EqEnv Γ)
    (a : Pf Γ (spec R C d κ) 0) (p : Hit Γ (andF (ordered j b z) (.mem z R)) 0) :
    Pf Γ (value j b κ) 1670 := by
  have u := ((point a z).left.ap p.right.pf).right
  let q := recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0
  have t : Hit Γ (ex (ex q)) 51 := u
  have i := comp (Order.added (ex q) Γ) (Order.added q _)
  have v := carry i p.left.pf
  rw [Graph.orderedEq] at v
  have w := selected (E.map i) v t.opened.opened
  have e : Goal (ex q :: Γ.map (rename Fin.succ)) (value j.succ b.succ κ.succ) (1568+48) := by
    apply t.opened.elim
    rw [renValue]
    exact done w
  apply pad (d:=1616+48) _ (by decide)
  refine Hit.elim (e:=1616) t ?_ (small (valueDepth ..))
  rw [renValue]
  exact e

theorem decode (E : Order.EqEnv Γ) (a : Pf Γ (spec R C d κ) 0)
    (e : Pf Γ (entry R j b) 0) : Pf Γ (value j b κ) 1740 := by
  let p := andF (ordered j.succ b.succ 0) (HF.Formula.mem 0 R.succ)
  have t : Hit Γ (ex p) 0 := ⟨e,of_decide_eq_true rfl⟩
  have i := Order.added p Γ
  have s := carry i a
  rw [renSpec] at s
  apply pad (d:=1670+48) _ (by decide)
  refine Hit.elim (e:=1670) t ?_ (small (valueDepth ..))
  rw [renValue]
  exact done (fromPair (E.map i) s t.opened)

private theorem shiftMinimum (E : Order.EqEnv Γ) (eq : Pf Γ (.eq v u) T)
    (p : Pf Γ (minimal v b) 24) : Pf Γ (minimal u b) (T+900) := by
  have i : ∀ j, Pf Γ (.eq (two v b j) (two u b j)) T := by
    refine Fin.cases eq (Fin.cases ?_ (fun j => j.elim0))
    exact pad (E.refl b) (by decide)
  have s := minDepth (0 : Fin 2) 1
  have a := E.substitute (minimal (0 : Fin 2) 1) (s.trans (by decide)) (two v b) (two u b) i
  rw [renMin,renMin] at a
  apply pad (ap a p)
  unfold T
  omega

private theorem avoid (a : Pf Γ (minimal u b) (T+900)) (c : Pf Γ (minimal u s) (T+900)) :
    Pf Γ (N (.mem b s)) (T+930) := by
  have i := (Hit.mk a (small (minDepth ..))).left
  have k := (Hit.mk c (small (minDepth ..))).right.atSlot b
  simp only [rename,renBounded] at k
  have bot := ((k.under (.mem b s)).ap (get (d:=0) List.mem_cons_self)).ap
    (Order.extra _ i.pf)
  apply bot.pf.impI.enlarge _ (by decide)
  simp only [price,K,depth]; decide

private theorem agreeChecks (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (gap : Pf Γ (Ordinals.gap b s) (2^110+54))
    (l : Hit Γ (andF (checkAt u j) (minimal u b)) 0)
    (r : Hit Γ (andF (checkAt v j) (minimal v s)) 0) :
    Pf Γ (.eq b s) (T+932) := by
  have vu := ch (Force.sameContext Γ) j v u (pad r.left.pf (by decide)) (pad l.left.pf (by decide))
  have a := pad (e:=T+900) l.right.pf (by decide)
  have c := shiftMinimum o.ground.equality vu r.right.pf
  exact ap (ap gap (avoid a c)) (avoid c a)

private theorem agreeValues (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24)
    (l : Hit Γ (value j b κ) 0) (r : Hit Γ (value j s κ) 0) : Pf Γ (.eq b s) (T+1028) := by
  have a := ordOfReg reg
  have gap := o.compare (pad (ordinalDown a l.left.pf) (by decide))
    (pad (ordinalDown a r.left.pf) (by decide))
  let p := andF (checkAt 0 j.succ) (minimal 0 b.succ)
  let q := andF (checkAt 0 j.succ.succ) (minimal 0 s.succ.succ)
  have i := Order.added p Γ
  let Ξ := p :: Γ.map (rename Fin.succ)
  have k := Order.added q Ξ
  have a' := l.right.opened
  have b' := r.map i
  rw [renValue] at b'
  have u := a'.map k
  rw [Line.rename_and,renCheck,renMin] at u
  have g := comp i k
  have eq := agreeChecks (o.map g) (ch.map g) (carry g gap) u b'.right.opened
  have h := b'.right.pf.exE (q:=.eq b.succ s.succ) eq (Order.room b'.right.size)
    (of_decide_eq_true rfl)
  exact l.right.pf.exE (q:=.eq b s) h (Order.room l.right.size) (of_decide_eq_true rfl)

private theorem entriesAgree (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24) (a : Pf Γ (spec R C d κ) 0)
    (l : Pf Γ (entry R j b) 0) (r : Pf Γ (entry R j s) 0) : Pf Γ (.eq b s) (T+1034) := by
  have i := comp (Force.addContext Γ (value j b κ)) (Force.addContext _ (value j s κ))
  have u := agreeValues (j:=j) (b:=b) (s:=s) (κ:=κ) (o.map i) (ch.map i)
    (Order.extra _ (Order.extra _ reg))
    ⟨get (.tail _ List.mem_cons_self),small (valueDepth ..)⟩
    ⟨get List.mem_cons_self,small (valueDepth ..)⟩
  have h := decode o.ground.equality a l
  have t := decode o.ground.equality a r
  apply (h.cut ((Order.extra _ t).cut u)).enlarge _ (by decide)
  have hl := valueDepth j b κ
  have hr := valueDepth j s κ
  simp only [price,depth,K]
  omega

theorem functionalTable (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24) (a : Pf Γ (spec R C d κ) 0) :
    Pf Γ (functional R) (T+2048) := by
  let l := entry R.succ.succ.succ 2 1
  let r := entry R.succ.succ.succ 2 0
  have fresh (k : Nat) (A : List (HF.Formula k)) :
      Force.extend Fin.succ A (A.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := comp (comp (comp (fresh _ Γ) (fresh _ _)) (fresh _ _))
    (comp (Force.addContext _ l) (Force.addContext _ r))
  have v := carry e reg
  have w := carry e a
  rw [renReg] at v
  rw [renSpec] at w
  have t := entriesAgree (j:=2) (b:=1) (s:=0) (o.map e) (ch.map e) v w
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have out : Goal Γ (functional R) (T+1034+16) :=
    (done t).imp.imp.all.all.all
  have u (x y z : Fin (n+3)) : depth (entry x y z) = 24 := rfl
  exact pad (out (by simp only [functional,depth,u]; decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowAdvance
section



/-! # Regularity and induction put every checked smaller ordinal in the first level -/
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

open Q5Bounds.Frontend.SetProof.Order (added extra)
open Foundation (close reopenAt)
open DecoderArithmetic.Values (closedMap)
open Search.Reflection.Operation.Forward.Joint.Live (requestOf)

def allChecks (d L : Fin n) := HF.Formula.all ((checkAt 0 d.succ).imp (.mem 0 L.succ))

theorem allDepth (d L : Fin n) : depth (allChecks d L) ≤ 51 := by
  simp only [allChecks,depth,CheckSeparation.checkHeight]
  decide

theorem renAll (f : Fin n → Fin m) (d L : Fin n) :
    rename f (allChecks d L) = allChecks (f d) (f L) := by
  simp only [allChecks,rename,renCheck]
  rfl

private theorem Band.all (a : Band Γ d κ L R C A h s k U) :
    Pf Γ (allChecks d L) (2^100+2042) := by
  let P := checkAt 0 d.succ
  have p := (a.map (added P Γ)).low (t:=0) (get List.mem_cons_self)
  exact (done p).imp.all (small (allDepth ..))

private theorem grow (a : Stage Γ d κ L) (r : Table Γ R C A d κ)
    (lev : Pf Γ (level d U) 24) (rule : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.clause R U κ h) 24)
    (hk : Pf Γ (.mem h κ) 24) :
    Pf Γ (allChecks d L) (2^100+2138) := by
  let P := andF (.mem h.succ 0) (.mem 0 κ.succ)
  let Q := andF (.mem 1 0) (.mem 0 κ.succ.succ)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i j
  have t := a.frame.limit hk
  have v := (a.map i).frame.limit t.opened.right.pf
  have l := carry g lev
  rw [renLevel] at l
  have b : Band (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      d.succ.succ κ.succ.succ L.succ.succ R.succ.succ C.succ.succ
      A.succ.succ h.succ.succ 1 0 U.succ.succ :=
    ⟨a.map g,r.map g,l,rule.map g,carry g hk,carry j t.opened.right.pf,
      v.opened.right.pf,carry j t.opened.left.pf,v.opened.left.pf⟩
  refine t.elim (e:=2^100+2090) ?_ (small (allDepth ..))
  rw [renAll]
  refine v.elim (e:=2^100+2042) ?_
  rw [renAll]
  exact done b.all

theorem byRegular (a : Stage Γ d κ L) (r : Table Γ R C A d κ)
    (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ) :
    Pf Γ (allChecks d L) (T+2145) := by
  let P := andF (level d.succ 0) (Search.Reflection.Operation.Forward.Joint.Live.test 0 κ.succ)
  let Q := andF (.mem 0 κ.succ.succ) (Search.Reflection.Operation.Forward.Joint.Live.clause R.succ.succ 1 κ.succ.succ 0)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have e := comp i j
  have u := requestOf a.frame a.dk
  have f := functionalTable o ch a.frame.reg r.law
  have m := u.opened.right.atSlot R.succ
  rw [rename,Search.Reflection.Operation.Forward.Joint.Live.bound,
    Line.rename_comp,SetArithmetic.three_map] at m
  have b : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) (T+2049) :=
    m.ap (carry i f)
  have l := carry j u.opened.left.pf
  rw [renLevel] at l
  have k := grow (a.map e) (r.map e) l b.opened.right b.opened.left.pf
  refine u.elim (e:=T+2097) ?_ (small (allDepth ..))
  rw [renAll]
  refine b.elim (e:=2^100+2138) ?_
  rw [renAll]
  exact done k

structure Basis (Γ : List (HF.Formula n)) : Prop where
  ords : Ordinals.Inputs Γ
  unique : CheckUnique.Small Γ
  pair : Order.pairLaw n ∈ Γ
  power : Order.closed n powerLaw ∈ Γ
  sep : Order.closed n (PathSeparate.sepF tableP) ∈ Γ
  leastLaw : Order.closed n (close (inductionF leastP)) ∈ Γ
  lowLaw : Order.closed n (close (inductionF lowP)) ∈ Γ

theorem Basis.map (h : Basis Γ) (i : Force.extend f Γ Δ) : Basis Δ :=
  ⟨h.ords.map i,CheckUnique.Small.map h.unique i,Graph.carryPair i h.pair,closedMap i h.power,
    closedMap i h.sep,closedMap i h.leastLaw,closedMap i h.lowLaw⟩

theorem advance (p : Basis Γ) (a : CheckRank.Frame Γ κ L)
    (old : Pf Γ (previous d κ L) 0) (dk : Pf Γ (.mem d κ) 0) :
    Pf Γ (allChecks d L) (T+2289) := by
  have t : Stage Γ d κ L := ⟨a,p.pair,p.leastLaw,pad dk (by decide),old⟩
  apply pad (withTable (e:=T+2145) p.power p.sep d κ (small (allDepth d L)) ?_) (by decide)
  intro m Δ f i R C A r
  rw [renAll]
  exact byRegular (t.map i) r (p.ords.map i) (CheckUnique.Small.map p.unique i)

def low (κ L : Fin n) := HF.Formula.all (claim 0 κ.succ L.succ)

/-- Every check of a member of κ belongs to its level L. -/
theorem derive (p : Basis Γ) (a : CheckRank.Frame Γ κ L) :
    Pf Γ (low κ L) (T+2298) := by
  let P := previous 0 κ.succ L.succ
  let Q := HF.Formula.mem 0 κ.succ
  have i : Force.extend Fin.succ Γ (Q :: P :: Γ.map (rename Fin.succ)) :=
    fun _ r => .tail _ (.tail _ (List.mem_map_of_mem r))
  have v := advance (p.map i) (a.map i) (d:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have j := previousDepth 0 κ.succ L.succ
  have k := allDepth 0 L.succ
  have g : Pf Γ (.all (P.imp (claim 0 κ.succ L.succ))) (T+2297) :=
    (done v).imp.imp.all (by simp only [P,Q,depth]; omega)
  have q := reopenAt (p:=inductionF lowP) (two κ L)
    (by rw [depth_induction,lowP]; have w := claimDepth (0 : Fin 3) 1 2; omega) p.lowLaw
  simp only [lowP,inductionF,progressiveF,beforeF,rename,renClaim] at q
  have r : Pf Γ ((HF.Formula.all (P.imp (claim 0 κ.succ L.succ))).imp (low κ L)) 4 := q
  exact ap r g

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowAdvance
