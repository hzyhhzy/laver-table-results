import Hub.CodeSearchProject
import Hub.CodeDecoderExchange
import Hub.CodeDecoderReachOpen
import Hub.CodeDecideChecks
import Hub.CodePathSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchZero
section


/-! # A ground set is empty iff its check is forced empty

If the set has a member, the parent graph supplies that member's check.
Its active occurrence makes it a legitimate argument to the forced
emptiness statement. This works without induction on a ground number. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Zero
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (memAt activeDepth)
open private Force.trRename from Hub.CodeSiteTagRank
open private Decide.readMem from Hub.CodeNumericCheck
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x y a b : Fin n} {τ : Fin 1 → Fin n}

attribute [local irreducible] Force.tr checkAt

private theorem rule (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (s : Pf Γ (child w p y (τ 0)) J) :
    Pf Γ .bot (H+30) := by
  let D := child w p y (τ 0) :: Γ
  have i := addContext Γ (child w p y (τ 0))
  have z : Pf D (child w p y (τ 0)) 512 := get List.mem_cons_self
  have name : Pf D (named w y) H := c i p (τ 0) y (carryValid i v) (carry i l) z
  have u := Force.allE (u:=N (.mem 0 (1 : Fin 2))) (of_decide_eq_true rfl)
    (Order.extra (child w p y (τ 0)) h) name
  have m := childMember (r.map i).data (carryValid i v) z
  have t : Pf D (tr w p (Fin.cases y τ) (.mem 0 1)) (T+24) := by
    rw [Decide.readMem]
    exact pad m (by decide)
  have link := Force.self (r.map i).data.order (pad (carryValid i v) (by decide))
  have bad : Pf D .bot (H+20) := by
    have b := Force.mp (e:=T+24) (of_decide_eq_true rfl) u
      (pad (carryValid i v) (by decide)) (pad link (by decide)) t
    unfold tr at b
    exact pad b (by decide)
  apply (s.cut bad).enlarge _ (by decide)
  have := activeDepth w p y (τ 0)
  simp only [child,price,depth,K]; omega

private theorem excludeMember (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (chk : Pf Γ (checkAt (τ 0) a) 512)
    (mem : Pf Γ (.mem b a) 512) : Pf Γ .bot (H+130) := by
  apply pad (Decide.Graph.withContribution (q:=.bot) (d:=H+30) chk mem
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i y cy _
  have s := r.realise i (f p) (f (τ 0)) (f a) (f b) y (carryValid i v)
    (carryCheck i chk) (carry i mem) cy
  exact rule (τ:=f ∘ τ) (r.map i) (c.map i) (carryValid i v) (carry i l) (carryTr i h) s

private theorem descend (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (chk : Pf Γ (checkAt (τ 0) a) 512) :
    Pf Γ (empty a) (H+140) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 a.succ)
  have b := excludeMember (b:=0) (a:=a.succ) (τ:=Fin.succ ∘ τ) (r.map i) (c.map i) (carryValid i v) (carry i l)
    (carryTr i h) (carryCheck i chk) (get List.mem_cons_self)
  exact b.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem ascend (r : CheckRules Γ w) (τ : Fin 1 → Fin n) (p : Fin n)
    (z : Pf Γ (empty a) 256) (chk : Pf Γ (checkAt (τ 0) a) 512) :
    Pf Γ (tr w p τ (empty 0)) (H+200) := by
  change Pf Γ (tr w p τ (rename (fun _ : Fin 3 => 0) (empty 0))) _
  rw [Force.trRename]
  exact forceEmpty _ r.data p (emptyCheck (Decide.children r.eq w) chk z)

private theorem compare (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w (τ 0)) T)
    (chk : Pf Γ (checkAt (τ 0) a) T) :
    Pf Γ ((empty a).imp (tr w p τ (empty 0))) (H+256) ∧
    Pf Γ ((tr w p τ (empty 0)).imp (empty a)) (H+256) := by
  let u := tr w p τ (empty 0)
  let q := checkAt (τ 0) a
  have t := lowTr w p τ (a:=empty 0) (of_decide_eq_true rfl)
  have b := checkDepth (τ 0) a
  have e : depth (empty a) ≤ 8 := of_decide_eq_true rfl
  constructor
  · have i : Force.extend id Γ (empty a :: q :: Γ) :=
      Atoms.EqLogic.keep fun _ i => .tail _ (.tail _ i)
    have z : Pf (empty a :: q :: Γ) u (H+200) := ascend (a:=a) (r.map i) τ p
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    apply (chk.cut z.impI).enlarge _ (by decide)
    change depth q ≤ 430 at b
    change depth u ≤ 2^248 at t
    simp only [price,depth,K,q] at b ⊢; omega
  · let D := u :: q :: named w (τ 0) :: Force.valid w p :: Γ
    have i : Force.extend id Γ D :=
      Atoms.EqLogic.keep fun _ i => .tail _ (.tail _ (.tail _ (.tail _ i)))
    have z : Pf D (empty a) (H+140) := descend (p:=p) (τ:=τ) (r.map i) (c.map i)
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
      (get (.tail _ List.mem_cons_self))
    apply (((z.impI.impI.impI.impI.mp v).mp l).mp chk).enlarge _ (by decide)
    change depth u ≤ 2^248 at t
    change depth q ≤ 430 at b
    simp only [price,depth,Force.valid,named,K]; omega

theorem run (r : CheckRules Γ w) (c : NameClosure Γ w) :
    Agrees Γ w ArithmeticPath.canonical.zero := by
  intro _ m Δ f i p σ τ v a
  obtain ⟨up,dn⟩ := compare (τ:=τ) (r.map i) (c.map i) v (a.live 0) (a.check 0)
  constructor
  · exact pad up (by decide)
  · exact pad dn (by decide)

theorem setup {Ω : List (HF.Formula 1)} (i : Atoms.Equation.Instances Ω) :
    Agrees (atSite (setupTheory Ω)) progressSite ArithmeticPath.canonical.zero :=
  run (setupChecks i (setupFamily Ω)) (NameClosure.atSite (orderInputs Ω))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Zero
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueSeed
section



/-! # The forced inductive set in an arbitrary verifier extension

Use the family already constructed for numerical decisions. Its live
name U is forced inductive below every condition, which refutes any
forced universal denial of the existence of such a name. The two
ground witnesses W and U can then be discharged together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth_and)
open Force Decide
open Decide.Numericity (CheckRules)
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}

open Prepared (telescope openBlock shiftSlots telescopeDepth)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Decide.Family.atNumber Decide.Family.pair Decide.Family.bound
  from Hub.CodeCheckSuccessor
open private Force.trRename from Hub.CodeSiteTagRank

attribute [local irreducible] Force.tr

private def test : HF.Formula 1 := LaverWA0.VonNeumannArithmetic.inductiveSet 0

/-- The final parameter of Decide.ind is unused. Discard it for the
    closed sentence asserting existence of the inductive set. -/
private theorem assigned (U q : Fin n) (σ : Fin 0 → Fin n) :
    tr w q (Fin.cases U σ) test = tr w q (env U q) ind := by
  rw [show ind = rename (fun _ : Fin 1 => (0 : Fin 2)) test from rfl,Force.trRename]
  have h : Fin.cases U σ = env U q ∘ (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [h]

private theorem witness {U : Fin n} (L : Laws Γ w) (p : Fin n)
    (live : Pf Γ (named w U) 512) (family : InductiveAt Γ w U) :
    Pf Γ (tr w p Fin.elim0 NumberSetup.seed) (2^247+20) := by
  refine belowI (a:=.all (N test)) (b:=.bot) (d:=2^247+10)
    (NumberSetup.seedDepth.le.trans (by decide)) ?_
  intro m Δ f i q vq _ no
  have u := family i q q vq
  rw [← assigned (σ:=f ∘ Fin.elim0)] at u
  have l : Pf Δ (named (w.map f) (f U)) 512 := carry i live
  have refl := Force.self (Force.Laws.map L i) (pad vq (by decide))
  unfold tr
  exact forbid (u:=test) (by decide +kernel) no l vq refl u

private theorem openFamily (h : Pf Γ (telescope n 2 (Decide.Family.pair w)) T)
    (r : CheckRules Γ w) (s : GroundNaturals Γ) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 NumberSetup.seed) (2^247+119) := by
  let g := shiftSlots n 2
  let D := Decide.Family.pair w :: Γ.map (rename g)
  have i : Force.extend g Γ D := fun _ a => .tail _ (List.mem_map_of_mem a)
  have b := Decide.Family.bound w
  have size : price (telescope n 2 (Decide.Family.pair w)) + 64 ≤ K := by unfold price K; omega
  rw [telescopeDepth] at b
  have cap : price (Decide.Family.pair w) ≤ K := by unfold price K; omega
  have inn : price (andF (numbers (1 : Fin (n+2))) (checkAt 0 1)) ≤ K := by
    rw [Decide.Family.pair,depth_and] at b
    unfold price K
    omega
  have given : Pf D (Decide.Family.pair w) 0 := get List.mem_cons_self
  have right := given.right cap
  have k : FamilyRules D (w.map g) 0 1 :=
    ⟨s.map i,r.map i,right.left inn,right.right inn⟩
  have a : InductiveAt D (w.map g) 0 := forceInd successorLaw k.checks.data k.zero k.step
  have live : Pf D (named (w.map g) 0) 512 := pad (given.left cap) (by decide)
  have u : Pf D (rename g (tr w p Fin.elim0 NumberSetup.seed)) (2^247+20) := by
    rw [tr,Line.Ground.renameTranslate,
      show g ∘ Fin.elim0 = Fin.elim0 from funext (fun j => j.elim0)]
    have result := witness k.checks.data.order (g p) live a
    unfold tr at result
    exact result
  have small := lowTr (a:=NumberSetup.seed) w p Fin.elim0 (NumberSetup.seedDepth.le.trans (by decide))
  exact openBlock (m:=2) (u:=Decide.Family.pair w) (v:=tr w p Fin.elim0 NumberSetup.seed) h u size
    (by unfold price K; omega)

variable {Ω : List (HF.Formula 1)}

theorem seed {g : Fin 12 → Fin n} (a : Atoms.Equation.Instances Ω)
    (i : Force.extend g (atSite (setupTheory Ω)) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 NumberSetup.seed) (2^247+119) := by
  have F := setupFamily Ω
  exact openFamily (Decide.Family.atNumber F i p) ((setupChecks a F).map i)
    ((setupGround Ω).map i) p

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchOpsSetup
section






/-! # Operation comparisons in the common verifier context

The only new ground inputs are the check equality induction and the
five sentences already sufficient for the decoder's arithmetic. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

open DecoderArithmetic.Values (extras)
variable {Ω : List (HF.Formula 1)}

abbrev base (Ω : List (HF.Formula 1)) := Same.augment (extras Ω)
abbrev theory (Ω : List (HF.Formula 1)) := setupTheory (withCollection (base Ω))
abbrev site (Ω : List (HF.Formula 1)) := atSite (theory Ω)

theorem background (h : Background Ω) : Background (base Ω) :=
  Same.insert (DecoderArithmetic.Values.provided h)

theorem data (Ω : List (HF.Formula 1)) : Data (theory Ω) :=
  DecoderArithmetic.Values.ofExtras (Ω:=Ω) fun _ h => collectionKept (.tail _ h)

theorem siteData (Ω : List (HF.Formula 1)) : Data (site Ω) :=
  (data Ω).map (f:=fun _ => Fin.last 11) fun _ h => .tail _ (List.mem_map_of_mem h)

theorem checks (Ω : List (HF.Formula 1)) : CheckRules (site Ω) progressSite :=
  setupChecks (collectionInputs (base Ω)) (setupFamily _)

theorem compareChecks (Ω : List (HF.Formula 1)) :
    Pf (site Ω) (Same.allChecks progressSite) (2^246+31) :=
  Same.run (checks Ω) (setupGround _)
    (.tail _ (Order.Compose.source (k:=11) (setupKept (collectionKept List.mem_cons_self))))

theorem succAt (Ω : List (HF.Formula 1)) :
    Agrees (site Ω) progressSite ArithmeticPath.canonical.succ :=
  successor (siteData Ω) (checks Ω) (setupNumbers (checks Ω)).closed (compareChecks Ω)

/-- Comparison of both verifier matrices reduces to forward transport
of sum and product and their two uniqueness laws. -/
theorem symbolsAt
    (plus : Above (site Ω) progressSite symbols.add)
    (times : Above (site Ω) progressSite symbols.mul)
    (one : Uniqueness (site Ω) progressSite) :
    SymbolTests (site Ω) progressSite :=
  ⟨Same.built (extras Ω), Zero.setup (collectionInputs (base Ω)), succAt Ω,
    add (siteData Ω) (checks Ω) (compareChecks Ω) plus one,
    mul (siteData Ω) (checks Ω) (compareChecks Ω) times one⟩

theorem equations
    (plus : Above (site Ω) progressSite symbols.add)
    (times : Above (site Ω) progressSite symbols.mul)
    (one : Uniqueness (site Ω) progressSite) :
    Equations (site Ω) progressSite := by
  intro B₀ j s x y
  exact NumberLaws.atSetup (Ω:=base Ω) (symbolsAt plus times one) s x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchOpsSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchGroundAt
section


/-! # Computing the actual ground output of an arithmetic graph at zero

These specializations take the graph as a proof in the verifier's
environment. They do not assume the output is a particular variable
or even distinct from either of the other two slots. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt

def law (R : HF.Formula 3) : HF.Formula 4 :=
  .imp (rel R 3 2 1) (.imp (rel R 3 2 0) (.eq 1 0))

def allUnique (R : HF.Formula 3) : HF.Formula 0 := .all (.all (.all (.all (law R))))

private theorem fromClosed {P : HF.Formula 0}
    (s : Iteration.Opening.Data Γ) (q : AddSeed.Pf Iteration.assumptions P d) :
    Pf Γ (Order.closed n P) d := by
  refine ((q.subst (Fin.elim0 : Fin 0 → Fin n)).weaken ?_).enlarge (by decide) le_rfl
  intro u h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.seed
  · exact s.sep
  · exact s.env.r
  · exact s.env.s
  · exact s.env.t
  · exact s.env.m
  · exact s.env.ext
  · exact s.env.pair

theorem commonValue {e : Nat} (s : Iteration.Opening.Data Γ) (small : depth R ≤ 200)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (u₀ : Pf Γ (rel R a b u) e) (out : Pf Γ (rel R a b c) T) :
    Pf Γ (.eq u c) (max (max (d+8) e) T+2) := by
  let ρ : Fin 4 → Fin n := Fin.cases c (three u b a)
  have j : price (law R) + 4*4 ≤ K := by
    simp only [price,law,rel,depth,depth_rename,K]
    omega
  have q := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0) (p:=law R)
    (fromClosed s unique) ρ (fun i => i.elim0) j
  rw [law,rename,rename,renRel,renRel,rename] at q
  have h : Pf Γ ((rel R a b u).imp ((rel R a b c).imp (.eq u c))) (d+8) := q
  exact pad (ap (ap h u₀) out) (by omega)

def start (R : HF.Formula 3) (j : Fin 2) : HF.Formula 2 :=
  (number 1).imp ((empty 0).imp (rel R 1 0 j))

private theorem beginAt (s : AddSeed.Env Γ) (small : depth R ≤ 200) (j : Fin 2)
    (seed : AddSeed.Pf AddSeed.theory (.all (.all (start R j))) 820)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0) :
    Pf Γ (rel R a b (two b a j)) (T+2) := by
  have h := DecoderArithmetic.Unpair.seedLaw s seed
  have j₀ : price (start R j) + 4*2 ≤ AddSeed.K := by
    have e : depth (empty (0 : Fin 2)) ≤ 10 := by decide
    have k : depth (number (1 : Fin 2)) ≤ 100 := by decide
    simp only [start,price,depth,rel,depth_rename,AddSeed.K,Addition.cap]
    omega
  have u := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=start R j) h (two b a) (fun i => i.elim0) j₀
  rw [start,rename,CodeInduction.Line.rename_number,rename,renRel] at u
  have t : Pf Γ ((number a).imp ((empty b).imp (rel R a b (two b a j)))) 824 :=
    u.enlarge (by decide) le_rfl
  exact pad (ap (ap t num) z₀) (by decide)

theorem zeroAdd (s : Iteration.Opening.Data Γ)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0)
    (out : Pf Γ (rel symbols.add a b c) T) : Pf Γ (.eq a c) (T+4) := by
  have h := DecoderArithmetic.Values.addSize
  have l := beginAt s.env h 1 AddSeed.add.initial num z₀
  exact pad (commonValue s h (Iteration.pureAdd Iteration.addNext) l out) (by decide)

theorem zeroMul (s : Iteration.Opening.Data Γ)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0)
    (out : Pf Γ (rel symbols.mul a b c) T) : Pf Γ (.eq b c) (T+4) := by
  have h := DecoderArithmetic.Values.mulSize
  have l := beginAt s.env h 0 AddSeed.multiply.initial num z₀
  exact pad (commonValue s h ForcedUnique.productProof l out) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchGroundAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBase
section




/-! # Forward transfer by induction on the ground second argument

Fix a condition and the first argument with its live check. Quantify over
the second check and over the entire output, so recursive calls can use
any live checks supplied by ground totality.

At zero use the ground seed and uniqueness to identify the output with
the first argument for addition, or with zero for multiplication. At a
successor choose the preceding ground value. The ground advance and
uniqueness identify the claimed output with the next value. To use the
forced advance transfer that last step by the successor comparison for
addition, and by the already established addition comparison for
multiplication. This avoids choosing iteration graphs in the forcing
extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.Ground.depth_bound from Hub.ClassCost

private abbrev up (a : Fin n) := a.succ.succ.succ

def test (R : HF.Formula 3) (w : Site n) (p a x b y c z : Fin n) :=
  (number b).imp ((named w y).imp ((checkAt y b).imp
    ((number c).imp ((named w z).imp ((checkAt z c).imp
      ((rel R a b c).imp (tr w p (three x y z) R)))))))

def claim (R : HF.Formula 3) (w : Site n) (p a x b : Fin n) : HF.Formula n :=
  .all (.all (.all (test R (w.map up) (up p) (up a) (up x) (up b) 2 1 0)))

def earlier (R : HF.Formula 3) (w : Site n) (p a x b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (claim R (w.map Fin.succ) p.succ a.succ x.succ 0))

def stage (R : HF.Formula 3) (w : Site n) (p a x : Fin n) : HF.Formula n :=
  .all (.imp (earlier R (w.map Fin.succ) p.succ a.succ x.succ 0)
    (claim R (w.map Fin.succ) p.succ a.succ x.succ 0))

def allChecks (R : HF.Formula 3) (w : Site n) (p a x : Fin n) : HF.Formula n :=
  .all (claim R (w.map Fin.succ) p.succ a.succ x.succ 0)

theorem renTest (f : Fin n → Fin m) (w : Site n) (p a x b y c z : Fin n) :
    rename f (test R w p a x b y c z) =
    test R (w.map f) (f p) (f a) (f x) (f b) (f y) (f c) (f z) := by
  simp only [test,rename,Line.rename_number,renCheck,named,renRel,
    tr,Line.Ground.renameTranslate,SetArithmetic.three_map]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p a x b : Fin n) :
    rename f (claim R w p a x b) = claim R (w.map f) (f p) (f a) (f x) (f b) := by
  rw [claim,rename,rename,rename,renTest]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p a x b : Fin n) :
    rename f (earlier R w p a x b) = earlier R (w.map f) (f p) (f a) (f x) (f b) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem trDepth (s : depth R ≤ 200) (w : Site n) (p : Fin n) (τ : Fin 3 → Fin n) :
    depth (tr w p τ R) ≤ 1000 := by
  have h : depth (tr w p τ R) ≤ 86+4*depth R := by unfold tr; exact Line.Ground.depth_bound ..
  omega

theorem testDepth (s : depth R ≤ 200) (w : Site n) (p a x b y c z : Fin n) :
    depth (test R w p a x b y c z) ≤ 1010 := by
  have u := checkDepth y b
  have v := checkDepth z c
  have g := trDepth s w p (three x y z)
  have h : depth (number b) ≤ 1000 := of_decide_eq_true rfl
  have j : depth (number c) ≤ 1000 := of_decide_eq_true rfl
  simp only [test,rel,depth_rename,named,depth]
  omega

theorem claimDepth (s : depth R ≤ 200) (w : Site n) (p a x b : Fin n) :
    depth (claim R w p a x b) ≤ 1013 := by
  have h := testDepth s (w.map up) (up p) (up a) (up x) (up b) 2 1 0
  simp only [claim,depth]
  omega

theorem room {P : HF.Formula n} (h : depth P ≤ 10000) : price P ≤ K := by
  unfold price K
  omega

theorem useClaim (s : depth R ≤ 200) (u : Pf Γ (claim R w p a x b) d)
    (k : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel R a b c) T) :
    Pf Γ (tr w p (three x y z) R) (max d T+13) := by
  have h := (((u.allE y).allE c).allE z)
  simp only [rename,renTest] at h
  have q : Pf Γ (test R w p a x b y c z) (d+6) := by
    apply h.enlarge _ le_rfl
    refine max_le (max_le (max_le le_rfl ?_) ?_) ?_
    · exact room ((claimDepth s w p a x b).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right (testDepth s ..) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (testDepth s ..) 1).trans (by decide))
  have l := pad (e:=max d T+9) (ap (ap (ap q (k.num 1)) (k.live 1)) (k.check 1)) (by omega)
  exact pad (ap (ap (ap (ap l (k.num 2)) (k.live 2)) (k.check 2)) g) (by omega)

theorem useEarlier {i j v u : Fin n} (s : depth R ≤ 200)
    (h : Pf Γ (earlier R w p a x b) 0) (m : Pf Γ (.mem i b) T)
    (k : Args Γ w (three a i v) (three x j u)) (g : Pf Γ (rel R a i v) T) :
    Pf Γ (tr w p (three x j u) R) (T+16) := by
  have t := claimDepth s (w.map Fin.succ) p.succ a.succ x.succ 0
  have q := (h.allE i).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  have y : Pf Γ (claim R w p a x i) (T+1) := ap q m
  exact pad (useClaim s y k g) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardSeed
section



/-! # The two seed laws on live checks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open GroundMatrix.Terms
open GroundMatrix.Translation (S)
open private Force.trRename from Hub.CodeSiteTagRank
variable {h : Nat}

theorem forceSeedAdd (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : ForcedUnique.Inputs Γ w p h) (e : ForcedUnique.Equalities Γ w p h) (large : 3*T ≤ h) :
    Pf Γ (tr w p Fin.elim0 Addition.seedF) (h+16400) :=
  ForcedUnique.forceProof (d:=820) L v a e large (AddSeed.add.initial.weaken fun _ i =>
    .tail _ (.tail _ i))

theorem forceSeedMul (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : ForcedUnique.Inputs Γ w p h) (e : ForcedUnique.Equalities Γ w p h) (large : 3*T ≤ h) :
    Pf Γ (tr w p Fin.elim0 Multiplication.seedF) (h+16400) :=
  ForcedUnique.forceProof (d:=820) L v a e large (AddSeed.multiply.initial.weaken fun _ i =>
    .tail _ (.tail _ i))

private def initial (R : HF.Formula 3) (i : Fin 2) : HF.Formula 0 :=
  .all (.all (.imp (rename (fun _ : Fin 1 => 1) (number 0))
    (.imp (rename (fun _ : Fin 1 => 0) (empty 0)) (rename (three 1 0 i) R))))

private theorem specializeSeed (s : depth R ≤ 200) (i : Fin 2)
    (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 (initial R i)) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y (Fin.cases y (Fin.cases x Fin.elim0) i)) R)
      (max h (80*T)+16) := by
  let τ : Fin 2 → Fin n := Fin.cases y (Fin.cases x (Fin.elim0 : Fin 0 → Fin n))
  let a : HF.Formula 2 := rename (fun _ : Fin 1 => 1) (number 0)
  let b : HF.Formula 2 := rename (fun _ : Fin 1 => 0) (empty 0)
  let c := rename (three 1 0 i) R
  have ha : depth a ≤ 200 := of_decide_eq_true rfl
  have hb : depth b ≤ 200 := of_decide_eq_true rfl
  have hc : depth c ≤ 200 := by rw [show c = rename (three 1 0 i) R from rfl,depth_rename]; exact s
  have l : Pf Γ (tr w p Fin.elim0 (.all (.all (a.imp (b.imp c))))) h := law
  have u := Force.allE (by simp only [depth,B]; omega) l hx
  have t := Force.allE (by simp only [depth,B]; omega) u hy
  have x₀ : Pf Γ (tr w p τ a) (80*T) := by
    dsimp only [a]
    rw [Force.trRename]
    exact num
  have y₀ : Pf Γ (tr w p τ b) (80*T) := by
    dsimp only [b]
    rw [Force.trRename]
    exact emp
  have m := Force.mp (σ:=τ) (a:=a) (b:=b.imp c) (e:=80*T)
    (by simp only [depth,B]; omega) t (pad v (by decide)) (pad (Force.self L v) (by decide)) x₀
  have o := Force.mp (σ:=τ) (a:=b) (b:=c) (e:=80*T)
    (by simp only [depth,B]; omega) m (pad v (by decide)) (pad (Force.self L v) (by decide)) y₀
  dsimp only [c] at o
  rw [Force.trRename,SetArithmetic.three_map] at o
  exact pad o (by unfold T; omega)

theorem seedAdd (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 Addition.seedF) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y x) S.add) (max h (80*T)+16) :=
  specializeSeed (R:=S.add) ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    1 L v hx hy law num emp

theorem seedMul (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.seedF) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y y) S.mul) (max h (80*T)+16) :=
  specializeSeed (R:=S.mul) ((MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide))
    0 L v hx hy law num emp

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardRun
section


/-! # Closing the ground induction for an operation on live checks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)


private theorem peel {P Q : HF.Formula n} (h : depth (P.imp Q) ≤ 10000) :
    depth Q ≤ 10000 := by rw [depth] at h; omega

def Step (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (earlier R (w.map f) p a x b) 0 → Pf Δ (number b) 512 →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (tr (w.map f) p (three x y z) R) d

theorem progress (s : depth R ≤ 200) (r : Step Γ w R d)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (lx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x a) T) :
    Pf Γ (stage R w p a x) (d+32) := by
  let w' := w.map Fin.succ
  let W := w'.map up
  let P := up p.succ
  let A := up a.succ
  let X := up x.succ
  let E := earlier R w' p.succ a.succ x.succ 0
  let D := E :: Γ.map (rename Fin.succ)
  let U := D.map (rename Fin.succ)
  let V := U.map (rename Fin.succ)
  let Θ := rel R A 3 1 :: checkAt 0 1 :: named W 0 :: number 1 :: checkAt 2 3 ::
    named W 2 :: number 3 :: V.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ D U := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ U V := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ V Θ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))))))
  have h : Force.extend up D Θ := Force.comp j (Force.comp k l)
  have e := Force.comp i h
  have old := carry h (get (u:=E) (d:=0) (Γ:=D) List.mem_cons_self)
  rw [show E = earlier R w' p.succ a.succ x.succ 0 from rfl,renEarlier] at old
  have old' : Pf Θ (earlier R W P A X 3) 0 := old
  have n₀ := carry e na
  rw [Line.rename_number] at n₀
  have c₀ := carry e cx
  rw [renCheck] at c₀
  have b : Pf Θ (number 3) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have g : Args Θ W (three A 3 1) (three X 2 0) := by
    constructor
    · exact Fin.cases n₀ (Fin.cases (pad b (by decide)) (Fin.cases
        (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) fun i => i.elim0))
    · exact Fin.cases (carry e lx) (Fin.cases
        (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
        (Fin.cases (get (.tail _ (.tail _ List.mem_cons_self))) fun i => i.elim0))
    · exact Fin.cases c₀ (Fin.cases (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
        (Fin.cases (get (.tail _ List.mem_cons_self)) fun i => i.elim0))
  have u : Pf Θ (tr W P (three X 2 0) R) d := r e (carryValid e v) old' b g (get List.mem_cons_self)
  have t : Pf (V.map (rename Fin.succ)) (test R W P A X 3 2 1 0) (d+14) := by
    apply u.impI.impI.impI.impI.impI.impI.impI.enlarge _ le_rfl
    have g : depth (test R W P A X 3 2 1 0) ≤ 10000 :=
      (testDepth s W P A X 3 2 1 0).trans (by decide)
    have g₁ := peel g
    have g₂ := peel g₁
    have g₃ := peel g₂
    have g₄ := peel g₃
    have g₅ := peel g₄
    have g₆ := peel g₅
    exact max_le (max_le (max_le (max_le (max_le (max_le (max_le le_rfl
      (room g₆)) (room g₅)) (room g₄)) (room g₃)) (room g₂)) (room g₁)) (room g)
  have b : Pf D (claim R w' p.succ a.succ x.succ 0) (d+26) := by
    apply t.allI.allI.allI.enlarge _ le_rfl
    have u := testDepth s W P A X 3 2 1 0
    simp only [price,K,depth]
    omega
  apply b.impI.allI.enlarge _ le_rfl
  have u := claimDepth s w' p.succ a.succ x.succ 0
  have z := claimDepth s (w'.map Fin.succ) p.succ.succ a.succ.succ x.succ.succ 0
  simp only [price,E,earlier,K,depth]
  omega

def predicate (R : HF.Formula 3) : HF.Formula 7 :=
  claim R ⟨1,2,3⟩ 4 5 6 0

def ax (R : HF.Formula 3) : HF.Formula 0 := close (inductionF (predicate R))

theorem predDepth (s : depth R ≤ 200) : depth (predicate R) ≤ 1013 := claimDepth s ..

theorem insert {Ω : List (HF.Formula 1)} (s : depth R ≤ 200) (b : Background Ω) :
    Background (closedAtInput (ax R) :: Ω) :=
  b.consClosed (Foundation.ordinary (predicate R) (by decide)
    ((predDepth s).trans (by decide))) le_rfl le_rfl

theorem run (s : depth R ≤ 200) (r : Step Γ w R d) (law : Order.closed n (ax R) ∈ Γ)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (lx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x a) T) :
    Pf Γ (allChecks R w p a x) (d+33) := by
  let f : Fin 6 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (three p a x)))
  have h := reopenAt (p:=inductionF (predicate R)) f
    (by rw [depth_induction]; have := predDepth s; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage R w p a x).imp (allChecks R w p a x)) 12 := h
  exact ap k (progress s r v na lx cx)

theorem forward {σ τ : Fin 3 → Fin n}
    (s : depth R ≤ 200) (r : Step Γ w R d) (law : Order.closed n (ax R) ∈ Γ)
    (v : Pf Γ (Force.valid w p) T) (g : Args Γ w σ τ) (u : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (max d T+48) := by
  have a := run s r law v (g.num 0) (g.live 0) (g.check 0)
  have t := claimDepth s (w.map Fin.succ) p.succ (σ 0).succ (τ 0).succ 0
  have q := (a.allE (σ 1)).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  have h : Pf Γ (claim R w p (σ 0) (τ 0) (σ 1)) (d+35) := q
  have slots (f : Fin 3 → Fin n) : three (f 0) (f 1) (f 2) = f :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))
  have k : Args Γ w (three (σ 0) (σ 1) (σ 2)) (three (τ 0) (τ 1) (τ 2)) := by
    rwa [slots,slots]
  have e : Pf Γ (rel R (σ 0) (σ 1) (σ 2)) T := by rwa [rel,slots]
  have z := useClaim s h k e
  rw [slots] at z
  exact pad z (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardRun

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardCases
section


/-! # Zero and successor obligations for transfer by ground induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Decide.Numericity (Decompose part partDepth)

structure Cases (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) (d : Nat) : Prop where
  zero : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z}, Pf Δ (Force.valid (w.map f) p) T →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (empty b) 0 → Pf Δ (tr (w.map f) p (three x y z) R) d
  next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z i}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (earlier R (w.map f) p a x b) 0 →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (.mem i b) 512 → Pf Δ (number i) 512 → Pf Δ (VonNeumannArithmetic.successor i b) 512 →
      Pf Δ (tr (w.map f) p (three x y z) R) d

theorem mapArgs (h : Force.extend f Γ Δ) (u : Args Γ w (three a b c) (three x y z)) :
    Args Δ (w.map f) (three (f a) (f b) (f c)) (three (f x) (f y) (f z)) := by
  have t := u.map h
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at t
  exact t

theorem mapRel (h : Force.extend f Γ Δ) (u : Pf Γ (rel R a b c) d) :
    Pf Δ (rel R (f a) (f b) (f c)) d := by
  have t := carry h u
  rw [renRel] at t
  exact t

theorem mapEarlier (h : Force.extend f Γ Δ) (u : Pf Γ (earlier R w p a x b) d) :
    Pf Δ (earlier R (w.map f) (f p) (f a) (f x) (f b)) d := by
  have t := carry h u
  rw [renEarlier] at t
  exact t

theorem Cases.step (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ) :
    Step Γ w R (max d (2^248)+72) := by
  intro m Δ f i p a x b y t z vp old nb u g
  let A := tr (w.map f) p (three x y z) R
  let D := N A :: Δ
  let E := empty b :: D
  have v : depth A ≤ 1000 := trDepth s _ _ _
  have L := addContext Δ (N A)
  have M : Force.extend id Δ E := Force.comp L (addContext D (empty b))
  have z₀ : Pf E A d :=
    c.zero (Force.comp i M) (carryValid M vp) (mapArgs M u) (mapRel M g) (get List.mem_cons_self)
  have no : Pf D (N A) 0 := get List.mem_cons_self
  have n₀ : Pf D (N (empty b)) (d+3) := by
    apply (ap (Order.extra (empty b) no) z₀).impI.enlarge (of_decide_eq_true rfl) (by omega)
  have q := ap (Order.extra (N A) (k i b nb)) n₀
  let F := part 0 b.succ :: D.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ F := Force.comp L (Atoms.Mem.bind (Γ:=D))
  have B : Pf F (part 0 b.succ) 0 := get List.mem_cons_self
  have h := partDepth 0 b.succ
  have l := room (h.trans (by decide))
  have H := B.right l
  have j₀ : price (andF (number 0) (VonNeumannArithmetic.successor 0 b.succ)) ≤ K := by
    rw [part,depth_and] at h
    exact room (by omega)
  have vp' := carryValid j vp
  have old' := mapEarlier j old
  have u' := mapArgs j u
  have g' := mapRel j g
  have out := c.next (Force.comp i j) (p:=p.succ) (a:=a.succ) (x:=x.succ)
    (b:=b.succ) (y:=y.succ) (c:=t.succ) (z:=z.succ) (i:=0)
    vp' old' u' g' (pad (B.left l) (by decide))
    (pad (H.left j₀) (by decide)) (pad (H.right j₀) (by decide))
  have use : Pf F (rename Fin.succ A) d := by
    rw [show A = tr (w.map f) p (three x y z) R from rfl,tr,
      Line.Ground.renameTranslate,SetArithmetic.three_map]
    unfold tr at out
    exact out
  have yes := q.exE (q:=A) use (by rw [price,depth_ex]; unfold K; omega)
    (by unfold price K; omega)
  apply (ap no yes).impI.classical.enlarge _ (by omega)
  simp only [price,depth,K]
  omega

theorem Cases.forward {σ τ : Fin 3 → Fin n}
    (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ)
    (law : Order.closed n (ax R) ∈ Γ) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (u : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (max d (2^248)+120) :=
  pad (Forward.forward s (c.step s k) law v g u) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardOrigin
section




/-! # Zero case for the ground induction on the two arithmetic graphs

The forced seed law uses the check of the left operand (for a sum) or
of zero (for a product). Ground uniqueness identifies that operand with
the given output. Congruence changes the name in the output position
alone, including when two of the three ground slots coincide. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel



theorem moveOutput {i : Fin n}
    (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (small : depth R ≤ 200) (args : Args Γ w (three a b c) (three x y z))
    (l : Pf Γ (named w u) T) (chk : Pf Γ (checkAt u i) T)
    (eq : Pf Γ (.eq i c) (T+4))
    (start₀ : Pf Γ (tr w p (three x y u) R) (max (80*T) (80*T)+16)) :
    Pf Γ (tr w p (three x y z) R) (85*T) := by
  have h := pad v (Nat.le_add_right T 64)
  have m := ap (Same.fromGround r v chk (show Pf Γ (checkAt z c) T from args.check 2)) eq
  have e : Congruence Γ w := r.data.congruence
  have l₂ : ∀ i, Pf Γ (named w (three x y z i)) (T+64) :=
    fun i => pad (args.live i) (by decide)
  have l₁ : ∀ i, Pf Γ (named w (three x y u i)) (T+64) :=
    Fin.cases (l₂ 0) (Fin.cases (l₂ 1) (Fin.cases (pad l (by decide)) fun i => i.elim0))
  have link : ∀ i, Pf Γ (eqAt w p (three x y u i) (three x y z i)) (2^248) :=
    Fin.cases (Congruence.refl e h (l₂ 0)) (Fin.cases (Congruence.refl e h (l₂ 1))
      (Fin.cases (pad m (by decide)) fun i => i.elim0))
  have a₀ := e.relate h l₁ l₂ link
  have q := a₀.transfer r.data.order e le_rfl h (u:=R) (small.trans (by decide))
  exact pad (ap q start₀) (by unfold T; omega)

theorem initialAdd (s : Iteration.Opening.Data Γ)
    (r : CheckRules Γ w) (h : Decide.Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (args : Args Γ w (three a b c) (three x y z)) (out : Pf Γ (rel symbols.add a b c) T)
    (b₀ : Pf Γ (empty b) 0) (seed : Pf Γ (tr w p Fin.elim0 Addition.seedF) (80*T)) :
    Pf Γ (tr w p (three x y z) symbols.add) (85*T) := by
  have num := NumberLaws.readCheck h v (args.num 0) (args.check 0) (args.live 0)
  have cmp := Zero.compare (a:=b) (τ:=fun _ : Fin 1 => y) r h.closed v (args.live 1) (args.check 1)
  have emp := ap cmp.1 b₀
  have k := seedAdd (x:=x) (y:=y) r.data.order v (args.live 0) (args.live 1)
    seed num (pad emp (by decide))
  exact moveOutput (i:=a) (u:=x) r v DecoderArithmetic.Values.addSize args
    (args.live 0) (args.check 0) (zeroAdd s (args.num 0) b₀ out) k

theorem initialMul (s : Iteration.Opening.Data Γ)
    (r : CheckRules Γ w) (h : Decide.Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (args : Args Γ w (three a b c) (three x y z)) (out : Pf Γ (rel symbols.mul a b c) T)
    (b₀ : Pf Γ (empty b) 0) (seed : Pf Γ (tr w p Fin.elim0 Multiplication.seedF) (80*T)) :
    Pf Γ (tr w p (three x y z) symbols.mul) (85*T) := by
  have num := NumberLaws.readCheck h v (args.num 0) (args.check 0) (args.live 0)
  have cmp := Zero.compare (a:=b) (τ:=fun _ : Fin 1 => y) r h.closed v (args.live 1) (args.check 1)
  have emp := ap cmp.1 b₀
  have k := seedMul (x:=x) (y:=y) r.data.order v (args.live 0) (args.live 1)
    seed num (pad emp (by decide))
  exact moveOutput (i:=b) (u:=y) r v DecoderArithmetic.Values.mulSize args
    (args.live 1) (args.check 1) (zeroMul s (args.num 0) b₀ out) k

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardOrigin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNextBase
section


/-! # Opening both checks needed by an arithmetic successor step

Choose the old ground value, then choose checks for its index and for
the value itself. Discharge both liveness receipts inside the respective
check binders. This keeps the induction hypothesis applicable at its
original height. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Decide.Numericity (CheckRules)
open DecoderArithmetic.Values (value valueSize)
open private Line.rename_comp from Hub.ClassCost
variable {i j u t : Fin n} {P : HF.Formula n} {G : HF.Formula 3}

structure Point (Γ : List (HF.Formula n)) (w : Site n) (a x : Fin n) : Prop where
  num : Pf Γ (number a) T
  live : Pf Γ (named w x) T
  check : Pf Γ (checkAt x a) T

theorem Point.map (k : Point Γ w a x) (h : Force.extend f Γ Δ) :
    Point Δ (w.map f) (f a) (f x) := by
  have u := carry h k.num
  rw [Line.rename_number] at u
  have c := carry h k.check
  rw [renCheck] at c
  exact ⟨u,carry h k.live,c⟩

theorem Point.args (u : Point Γ w a x) (v : Point Γ w b y) (q : Point Γ w c z) :
    Args Γ w (three a b c) (three x y z) := by
  constructor
  · exact Fin.cases u.num (Fin.cases v.num (Fin.cases q.num fun i => i.elim0))
  · exact Fin.cases u.live (Fin.cases v.live (Fin.cases q.live fun i => i.elim0))
  · exact Fin.cases u.check (Fin.cases v.check (Fin.cases q.check fun i => i.elim0))

theorem withPoint (r : CheckRules Γ w) (na : Pf Γ (number a) 512)
    (s : depth P ≤ 1000) (l : J ≤ d)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Point Δ (w.map f) (f a) x → Pf Δ (rename f P) d) :
    Pf Γ P (d+51) := by
  let D := checkAt 0 a.succ :: Γ.map (rename Fin.succ)
  let E := named (w.map Fin.succ) 0 :: D
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ Γ E :=
    Force.comp i (addContext D (named (w.map Fin.succ) 0))
  have t := carry i na
  rw [Line.rename_number] at t
  have y := r.live i a.succ 0 t (get List.mem_cons_self)
  have h := k j 0 ⟨pad (Order.extra _ t) (by decide),get List.mem_cons_self,
    get (.tail _ List.mem_cons_self)⟩
  have out : Pf D (rename Fin.succ P) (d+3) := by
    apply (y.cut h).enlarge _ (by omega)
    simp only [price,K,depth,named,depth_rename]
    omega
  have m := r.total (sameContext Γ) a na
  apply pad (m.exE (q:=P) out ?_ ?_) (by omega)
  · have := checkDepth 0 a.succ
    rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

theorem withPrior (r : CheckRules Γ w) (s : depth R ≤ 200)
    (ni : Pf Γ (number i) 512) (old : Pf Γ (value R a i) (2^250))
    (size : depth P ≤ 1000) (l : 2^250 ≤ d)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v j u, Pf Δ (rel R (f a) (f i) v) 24 →
        Point Δ (w.map f) (f i) j → Point Δ (w.map f) v u → Pf Δ (rename f P) d) :
    Pf Γ P (d+150) := by
  let B := andF (number 0) (rel R a.succ i.succ 0)
  let D := B :: Γ.map (rename Fin.succ)
  have h : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have giv : Pf D B 0 := get List.mem_cons_self
  have b := valueSize s a i
  change depth (ex B) ≤ 220 at b
  rw [depth_ex] at b
  have cap : price B ≤ K := by unfold price K; omega
  have nv : Pf D (number 0) 512 := pad (giv.left cap) (by decide)
  have g : Pf D (rel R a.succ i.succ 0) 24 := giv.right cap
  have n₀ := carry h ni
  rw [Line.rename_number] at n₀
  change Pf Γ (ex B) (2^250) at old
  have out : Pf D (rename Fin.succ P) (d+102) := by
    apply withPoint (d:=d+51) (r.map h) n₀ ((depth_rename ..).le.trans size) (by unfold J; omega)
    intro m Δ f e j ij
    have t := carry e nv
    rw [Line.rename_number] at t
    rw [Line.rename_comp]
    apply withPoint (d:=d) ((r.map h).map e) t ((depth_rename ..).le.trans size) (by unfold J; omega)
    intro q Θ ρ z u vu
    have link := Force.comp e z
    have graph := mapRel link g
    have ij' := ij.map z
    rw [Line.rename_comp]
    have result := k (Force.comp h link) (ρ (f 0)) (ρ j) u graph ij' vu
    exact result
  apply pad (old.exE (q:=P) out ?_ ?_) (by omega)
  · rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNextBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardAdvance
section



/-! # Instantiating the two forced advance laws

The predecessor check and its value check may be newly opened. The final
comparison uses the successor graph for addition and the sum graph with
the fixed argument on the right for multiplication. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open GroundMatrix.Terms
open GroundMatrix.Translation (S)
open private Force.trRename from Hub.CodeSiteTagRank
variable {h : Nat} {i u : Fin n} {G : HF.Formula 3}

private def arithmeticStep (R G : HF.Formula 3) : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.imp (rename (three 4 3 2) R)
    (.imp (rename (three 3 4 1) Successor.R)
      (.imp (rename (three 2 4 0) G) (rename (three 4 1 0) R))))))))

private theorem reindex (τ : Fin 5 → Fin n) (a b c : Fin 5)
    (t : Pf Γ (tr w p (three (τ a) (τ b) (τ c)) R) d) :
    Pf Γ (tr w p τ (rename (three a b c) R)) d := by
  rw [Force.trRename,SetArithmetic.three_map]
  exact t

private theorem addThree {a t b k : Nat} (l : a ≤ b+k) (r : t ≤ b) :
    max a t+3 ≤ b+(k+3) :=
  Nat.add_le_add_right (max_le l (r.trans (Nat.le_add_right b k))) 3

private theorem addFive {a b k : Nat} (l : a ≤ b+k) :
    max a b+5 ≤ b+(k+5) :=
  Nat.add_le_add_right (max_le l (Nat.le_add_right b k)) 5

private theorem applyAdvance (s : depth R ≤ 200) (k : depth G ≤ 200)
    (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 (arithmeticStep R G)) h)
    (prev : Pf Γ (tr w p (three x i u) R) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) G) d) :
    Pf Γ (tr w p (three x y z) R) (max (max h (T+1)) d + 30) := by
  let τ : Fin 5 → Fin n := Fin.cases z (Fin.cases y (Fin.cases u (Fin.cases i
    (Fin.cases x Fin.elim0))))
  let a : HF.Formula 5 := rename (three 4 3 2) R
  let b : HF.Formula 5 := rename (three 3 4 1) Successor.R
  let c : HF.Formula 5 := rename (three 2 4 0) G
  let r : HF.Formula 5 := rename (three 4 1 0) R
  have ha : depth a ≤ 200 := (depth_rename ..).le.trans s
  have hb : depth b ≤ 200 := of_decide_eq_true rfl
  have hc : depth c ≤ 200 := (depth_rename ..).le.trans k
  have hr : depth r ≤ 200 := (depth_rename ..).le.trans s
  have size : depth (a.imp (b.imp (c.imp r))) ≤ 203 := by simp only [depth]; omega
  have l : Pf Γ (tr w p Fin.elim0 (.all (.all (.all (.all (.all
      (a.imp (b.imp (c.imp r))))))))) h := law
  have a₁ := Force.allE (by rw [depth,depth,depth,depth,depth]; unfold B; omega) l hx
  have a₂ := Force.allE (by rw [depth,depth,depth,depth]; unfold B; omega) a₁ hi
  let D := max (max h (T+1)) d
  have a₃ := Force.allE (by rw [depth,depth,depth]; unfold B; omega) a₂ hu
  have a₄ := Force.allE (by rw [depth,depth]; unfold B; omega) a₃ hy
  have a₅ := Force.allE (by rw [depth]; unfold B; omega) a₄ hz
  have h₀ : h ≤ D + 0 := (le_max_left ..).trans (le_max_left ..)
  have t₀ : T+1 ≤ D := (le_max_right ..).trans (le_max_left ..)
  have t₁ : T ≤ D := (Nat.le_succ _).trans t₀
  have all : Pf Γ (tr w p τ (a.imp (b.imp (c.imp r)))) (D+15) :=
    pad a₅ (addThree (addThree (addThree (addThree (addThree h₀ t₁) t₁) t₁) t₁) t₁)
  have v := pad vp t₁
  have t := pad (Force.self L vp) t₀
  have o := Force.mp (σ:=τ) (a:=a) (b:=b.imp (c.imp r)) (size.trans (by decide))
    all v t (pad (reindex (R:=R) τ 4 3 2 prev) (le_max_right ..))
  have q := Force.mp (σ:=τ) (a:=b) (b:=c.imp r) (by simp only [depth,B]; omega)
    o v t (pad (reindex (R:=Successor.R) τ 3 4 1 index) (le_max_right ..))
  have out := Force.mp (σ:=τ) (a:=c) (b:=r) (by simp only [depth,B]; omega)
    q v t (pad (reindex (R:=G) τ 2 4 0 last) (le_max_right ..))
  dsimp only [r] at out
  rw [Force.trRename,SetArithmetic.three_map] at out
  exact pad out (addFive (addFive (addFive (le_refl (D+15)))))

theorem advanceAdd (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 Addition.advanceF) h)
    (prev : Pf Γ (tr w p (three x i u) S.add) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) Successor.R) d) :
    Pf Γ (tr w p (three x y z) S.add) (max (max h (T+1)) d + 30) :=
  applyAdvance (R:=S.add) (G:=Successor.R)
    ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)) (of_decide_eq_true rfl)
    L vp hx hi hu hy hz law prev index last

theorem advanceMul (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.advanceF) h)
    (prev : Pf Γ (tr w p (three x i u) S.mul) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) S.add) d) :
    Pf Γ (tr w p (three x y z) S.mul) (max (max h (T+1)) d + 30) :=
  applyAdvance (R:=S.mul) (G:=S.add)
    ((MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide))
    ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    L vp hx hi hu hy hz law prev index last

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNext
section



/-! # Using the ground predecessor in the forced advance

The only operation-specific ground step left here is to identify the
output of the final successor or sum. Its proof can use the ground
advance and uniqueness. The intermediate checks need no equality
assumptions beyond those already in CheckRules. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Decide.Numericity (CheckRules)
open DecoderArithmetic.Values (value valueSize)
open private Line.rename_comp from Hub.ClassCost
variable {i j u t : Fin n} {P : HF.Formula n} {G : HF.Formula 3}

open GroundMatrix.Terms
open GroundMatrix.Translation (S)

/-- Identify the final edge from the old graph, the new graph and the index step. -/
def Peel (Γ : List (HF.Formula n)) (R G : HF.Formula 3) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a i b v c}, Pf Δ (number a) T → Pf Δ (number v) T →
      Pf Δ (rel R a i v) 24 → Pf Δ (VonNeumannArithmetic.successor i b) 512 → Pf Δ (rel R a b c) T →
      Pf Δ (rel G v a c) (2^250)

/-- Forward comparison for the final edge of the update. -/
def Transfer (Γ : List (HF.Formula n)) (w : Site n) (G : HF.Formula 3) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
      Pf Δ (rename σ G) T → Pf Δ (tr (w.map f) p τ G) d

theorem Transfer.last (t : Transfer Γ w G d) (s : depth G ≤ 200) (l : 2^250 ≤ d)
    (e : Force.extend f Γ Δ) {p : Fin m} {σ τ : Fin 3 → Fin m}
    (vp : Pf Δ (Force.valid (w.map f) p) T) (a : Args Δ (w.map f) σ τ)
    (g : Pf Δ (rename σ G) (2^250)) : Pf Δ (tr (w.map f) p τ G) (d+3) := by
  have j := addContext Δ (rename σ G)
  have out : Pf (rename σ G :: Δ) (tr (w.map f) p τ G) d :=
    t (Force.comp e j) (Order.extra _ vp) (a.map j) (get List.mem_cons_self)
  apply (g.cut out).enlarge _ (by omega)
  have u := trDepth s (w.map f) p τ
  simp only [price,depth,K,depth_rename]; omega

private def Advance (Γ : List (HF.Formula n)) (w : Site n) (R G : HF.Formula 3)
    (p : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x j u y z}, Pf Δ (Force.valid (w.map f) (f p)) T →
      Pf Δ (named (w.map f) x) T → Pf Δ (named (w.map f) j) T →
      Pf Δ (named (w.map f) u) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (named (w.map f) z) T →
      Pf Δ (tr (w.map f) (f p) (three x j u) R) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three j x y) Successor.R) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three u x z) G) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three x y z) R) (d+33)

private theorem applyNext (r : CheckRules Γ w) (s : depth R ≤ 200)
    (k : depth G ≤ 200) (l : 2^250 ≤ d) (peel : Peel Γ R G) (last : Transfer Γ w G d)
    (adv : Advance Γ w R G p d) (old : Pf Γ (value R a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier R w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel R a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) R) (d+183) := by
  apply withPrior (d:=d+33) r s ni old (trDepth s _ _ _) (by omega)
  intro m Δ f e v j u graph ij vu
  have q := mapArgs e args
  have ax : Point Δ (w.map f) (f a) (f x) := ⟨q.num 0,q.live 0,q.check 0⟩
  have by' : Point Δ (w.map f) (f b) (f y) := ⟨q.num 1,q.live 1,q.check 1⟩
  have cz : Point Δ (w.map f) (f c) (f z) := ⟨q.num 2,q.live 2,q.check 2⟩
  have v₀ := carryValid e vp
  have e₀ := mapEarlier e ih
  have i₀ : Pf Δ (.mem (f i) (f b)) 512 := carry e ib
  have s₀ : Pf Δ (VonNeumannArithmetic.successor (f i) (f b)) 512 := carry e sb
  have prev := useEarlier s e₀ (pad i₀ (by decide)) (ax.args ij vu) (pad graph (by decide))
  have index := Successor.low (r.map e) v₀ (ij.args ax by') (pad s₀ (by decide))
  have edge := peel e ax.num vu.num graph s₀ (mapRel e g)
  rw [rel] at edge
  have out := last.last k l e v₀ (vu.args ax cz) edge
  have z₀ := adv e v₀ ax.live ij.live vu.live by'.live cz.live
    (pad prev (by unfold T; omega)) (pad index (by omega)) out
  rw [tr,Line.Ground.renameTranslate,SetArithmetic.three_map]
  unfold tr at z₀
  exact z₀

theorem nextAdd (r : CheckRules Γ w) (peel : Peel Γ S.add Successor.R)
    (law : Pf Γ (tr w p Fin.elim0 Addition.advanceF) (84*T))
    (old : Pf Γ (value S.add a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier S.add w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel S.add a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) S.add) (86*T) := by
  have size : depth S.add ≤ 200 :=
    (AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have small : depth Successor.R ≤ 200 := of_decide_eq_true rfl
  have last : Transfer Γ w Successor.R (84*T) := by
    intro m Δ f e p σ τ v a t
    exact pad (Successor.low (r.map e) v a t) (by decide)
  have adv : Advance Γ w S.add Successor.R p (84*T) := by
    intro m Δ f e x j u y z v hx hj hu hy hz prev idx out
    have t := carryTr e law
    rw [show f ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] at t
    exact pad (advanceAdd (r.map e).data.order v hx hj hu hy hz t prev idx out) (by decide)
  exact pad (applyNext r size small (by decide) peel last adv old vp ih args g ib ni sb) (by decide)

theorem nextMul (r : CheckRules Γ w) (peel : Peel Γ S.mul S.add)
    (last : Transfer Γ w S.add (90*T))
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.advanceF) (84*T))
    (old : Pf Γ (value S.mul a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier S.mul w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel S.mul a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) S.mul) (94*T) := by
  have size : depth S.mul ≤ 200 :=
    (MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have small : depth S.add ≤ 200 :=
    (AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have adv : Advance Γ w S.mul S.add p (90*T) := by
    intro m Δ f e x j u y z v hx hj hu hy hz prev idx out
    have t := carryTr e law
    rw [show f ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] at t
    exact pad (advanceMul (r.map e).data.order v hx hj hu hy hz t prev idx out) (by decide)
  exact pad (applyNext r size small (by decide) peel last adv old vp ih args g ib ni sb) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBoth
section



/-! # Closing both inductions on the second numerical argument

Carry the induction hypothesis through every extension of the site.
The multiplication update uses the previously obtained sum at its lower
height. Both transfers therefore fit the common comparison allowance. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open Decide.Numericity (Decompose)
open DecoderArithmetic.Values (closedMap addSize mulSize value)
open private Operation.supplyNumbers from Hub.CodeDecoderExchange
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel

variable {f : Fin n → Fin m} {G : HF.Formula 3}

theorem Cases.map (c : Cases Γ w R d) (j : Force.extend f Γ Δ) : Cases Δ (w.map f) R d :=
  ⟨fun i => c.zero (Force.comp j i),fun i => c.next (Force.comp j i)⟩

theorem Cases.transfer {e : Nat} (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ)
    (law : Order.closed n (ax R) ∈ Γ) (budget : max d (2^248)+120 ≤ e) :
    Transfer Γ w R e := by
  intro m Δ f i p σ τ v g h
  have k' : Decompose Δ := fun j => k (Force.comp i j)
  exact pad ((c.map i).forward s k' (closedMap i law) v g h) budget

theorem transferMap (t : Transfer Γ w R d) (i : Force.extend f Γ Δ) :
    Transfer Δ (w.map f) R d := fun j => t (Force.comp i j)

theorem peelMap (t : Peel Γ R G) (i : Force.extend f Γ Δ) :
    Peel Δ R G := fun j => t (Force.comp i j)

structure Steps (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  ground : Data Γ
  separate : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ
  rules : CheckRules Γ w
  names : Decide.Numericity.Facts Γ w
  decompose : Decompose Γ
  plus : Order.closed n (ax symbols.add) ∈ Γ
  times : Order.closed n (ax symbols.mul) ∈ Γ

theorem Steps.atZero (s : Steps Γ w) (i : Force.extend f Γ Δ) : Iteration.Opening.Data Δ :=
  ⟨(s.ground.map i).basis.env,(s.ground.map i).seed,closedMap i s.separate⟩

def AtEach (Γ : List (HF.Formula n)) (w : Site n) (P : HF.Formula 0) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p}, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (tr (w.map f) p Fin.elim0 P) d

theorem Steps.sum (s : Steps Γ w) (peel : Peel Γ symbols.add Successor.R)
    (initial : AtEach Γ w Addition.seedF (80*T))
    (advance : AtEach Γ w Addition.advanceF (84*T)) :
    Transfer Γ w symbols.add (90*T) := by
  refine Cases.transfer (w:=w) (d:=86*T) (e:=90*T) ?_ addSize s.decompose s.plus (by decide)
  constructor
  · intro m Δ f j p a x b y c z v g out b₀
    exact pad (initialAdd (s.atZero j) (s.rules.map j) (s.names.map j) v g out b₀
      (initial j v)) (by decide)
  · intro m Δ f j p a x b y c z i v ih g out ib ni sb
    have old : Pf Δ (value symbols.add a i) (2^250) :=
      Operation.supplyNumbers (s.ground.map j) (g.num 0) (pad ni (by decide))
        (fun k u t => AddSeed.pad (k.sum u t) (by decide))
    exact nextAdd (s.rules.map j) (peelMap peel j) (advance j v) old v ih g out ib ni sb

theorem Steps.product (s : Steps Γ w) (prior : Transfer Γ w symbols.add (90*T))
    (peel : Peel Γ symbols.mul symbols.add)
    (initial : AtEach Γ w Multiplication.seedF (80*T))
    (advance : AtEach Γ w Multiplication.advanceF (84*T)) :
    Transfer Γ w symbols.mul (96*T) := by
  refine Cases.transfer (w:=w) (d:=94*T) (e:=96*T) ?_ mulSize s.decompose s.times (by decide)
  constructor
  · intro m Δ f j p a x b y c z v g out b₀
    exact pad (initialMul (s.atZero j) (s.rules.map j) (s.names.map j) v g out b₀
      (initial j v)) (by decide)
  · intro m Δ f j p a x b y c z i v ih g out ib ni sb
    have old : Pf Δ (value symbols.mul a i) (2^250) :=
      Operation.supplyNumbers (s.ground.map j) (g.num 0) (pad ni (by decide))
        (fun k u t => AddSeed.pad (k.mulAt u t) (by decide))
    exact nextMul (s.rules.map j) (peelMap peel j) (transferMap prior j) (advance j v) old v ih g out ib ni sb

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBoth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchPeelBase
section



/-! # Recovering the last ground step of a numerical graph

Choose a last output by totality of successor or addition. The ordinary
advance constructs a graph with that output. Ground uniqueness compares
it to the supplied graph. Substituting equals in the last edge and
discharging the existential yields the edge with the requested output.
No intermediate graph is selected from the given forcing assertion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open DecoderArithmetic.Values (Data value valueSize closedMap)
variable {G : HF.Formula 3} {i v t : Fin n}

def LastTotal (G : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {v a : Fin n}, Data Γ →
    AddSeed.Pf Γ (number v) 512 → AddSeed.Pf Γ (number a) 512 →
    AddSeed.Pf Γ (value G v a) 3000

def GroundStep (R G : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {a i v b t : Fin n}, Data Γ →
    AddSeed.Pf Γ (rel R a i v) 24 → AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24 →
    AddSeed.Pf Γ (rel G v a t) 24 → AddSeed.Pf Γ (rel R a b t) 2000

private theorem changeValue (E : Order.EqEnv Γ) (s : depth G ≤ 200)
    (eq : Pf Γ (.eq t c) (T+2)) (step : AddSeed.Pf Γ (rel G v a t) 24) :
    Pf Γ (rel G v a c) (T+3000) := by
  have e : ∀ j, Pf Γ (.eq (three v a t j) (three v a c j)) (T+2) :=
    Fin.cases (pad (E.refl v) (by decide))
      (Fin.cases (pad (E.refl a) (by decide)) (Fin.cases eq fun j => j.elim0))
  have u := E.substitute G (s.trans (by decide)) (three v a t) (three v a c) e
  have g : Pf Γ (rename (three v a t) G) 24 := by
    rw [rel] at step
    exact step.enlarge (by decide) le_rfl
  rw [rel]
  exact pad (ap u g) (by omega)

private theorem identify (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200) (l : d ≤ 10000)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (advance : GroundStep R G)
    (old : AddSeed.Pf Γ (rel R a i v) 24) (index : AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24)
    (result : Pf Γ (rel R a b c) T) (step : AddSeed.Pf Γ (rel G v a t) 24) :
    Pf Γ (rel G v a c) (T+3000) := by
  have u := advance r old index step
  have next : Pf Γ (rel R a b t) 2000 := u.enlarge (by decide) le_rfl
  have eq := commonValue ⟨r.basis.env, r.seed, h⟩ s unique next result
  exact changeValue r.basis.env.toEqEnv k (pad eq (by unfold T; omega)) step

private theorem chooseLast (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200) (l : d ≤ 10000)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (advance : GroundStep R G)
    (old : AddSeed.Pf Γ (rel R a i v) 24) (index : AddSeed.Pf Γ (VonNeumannArithmetic.successor i b) 24)
    (result : Pf Γ (rel R a b c) T) (last : AddSeed.Pf Γ (value G v a) 3000) :
    Pf Γ (rel G v a c) (T+3048) := by
  let B := andF (number 0) (rel G v.succ a.succ 0)
  let D := B :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have b₀ := valueSize k v a
  change depth (ex B) ≤ 220 at b₀
  rw [depth_ex] at b₀
  have size : price B ≤ AddSeed.K := by
    unfold price AddSeed.K GroundMatrix.Terms.Addition.cap
    omega
  have old' := DecoderArithmetic.Values.relMap j old
  have index' := DecoderArithmetic.Values.succMap j index
  have result' := mapRel j result
  have step : AddSeed.Pf D B 0 := AddSeed.get List.mem_cons_self
  have out := identify (r.map j) (closedMap j h) s k l unique advance old' index' result'
    (step.right size)
  have g : Pf Γ (ex B) 3000 := last.enlarge (by decide) le_rfl
  apply pad (g.exE (e:=T+3000) (q:=rel G v a c) ?_ ?_ ?_) (by decide)
  · rw [renRel]
    exact out
  · rw [price,depth_ex]; unfold K; omega
  · rw [price,rel,depth_rename]; unfold K; omega

theorem peelOfStep (r : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ)
    (s : depth R ≤ 200) (k : depth G ≤ 200)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d) (l : d ≤ 10000)
    (total : LastTotal G) (advance : GroundStep R G) : Peel Γ R G := by
  intro m Δ f j a i b v c na nv old index result
  let D := rel R a i v :: VonNeumannArithmetic.successor i b :: number v :: number a :: Δ
  have m₀ : Force.extend id Δ D :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ (.tail _ (.tail _ z)))
  have e := Force.comp j m₀
  have k₀ := r.map e
  have t : AddSeed.Pf D (value G v a) 3000 := total k₀
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have g : Pf D (rel R a b c) T := mapRel m₀ result
  have out := chooseLast (i:=i) k₀ (closedMap e h) s k l unique advance
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self)) g t
  apply pad (out.supplyAll (e:=T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | hz
  · exact pad old (by decide)
  · exact pad index (by decide)
  · exact nv
  · exact na
  · exact get hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchPeelBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchPeel
section


/-! # The last edge of addition and multiplication

Adding one more index takes the successor of the old sum. Multiplying
at the next index adds the fixed input on the right of the old product.
Both laws reuse the ground graph update at its original rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open DecoderArithmetic.Values (Data addSize mulSize successorAt)
open private DecoderArithmetic.Values.stepAdd DecoderArithmetic.Values.stepMul
  from Hub.CodePathSeparate
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem peelAdd (s : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ) :
    Peel Γ symbols.add Successor.R := by
  apply peelOfStep s h addSize (of_decide_eq_true rfl)
    (Iteration.pureAdd Iteration.addNext) (by decide)
  · intro m Δ v a r nv _
    exact AddSeed.pad (successorAt r nv) (by decide)
  · intro m Δ a i v b t r old index last
    exact AddSeed.pad (DecoderArithmetic.Values.stepAdd r old index last) (by decide)

theorem peelMul (s : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ) :
    Peel Γ symbols.mul symbols.add := by
  apply peelOfStep s h mulSize addSize ForcedUnique.productProof (by decide)
  · intro m Δ v a r nv na
    exact AddSeed.pad (r.sum nv na) (by decide)
  · intro m Δ a i v b t r old index last
    exact AddSeed.pad (DecoderArithmetic.Values.stepMul r old index last) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchPeel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardLaws
section



/-! # Supply the induction and reuse the two graph update deductions

All ground laws here have proofs at the verifier input. On the forced
side we use three fixed sentences for both seeds and updates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open Decide.Numericity (Decompose)
open DecoderArithmetic.Values (closedMap addSize mulSize value)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel

open private setupSeparate from Hub.CodeSearchProject
variable {Ω : List (HF.Formula 1)}

def extra (Ω : List (HF.Formula 1)) :=
  closedAtInput (ax symbols.add) :: closedAtInput (ax symbols.mul) ::
  closedAtInput (RawSeparate.sepF Iteration.P) :: Ω

theorem extraBackground (b : Background Ω) : Background (extra Ω) :=
  insert addSize (insert mulSize (b.consClosed Iteration.separation (by decide) (by decide)))

theorem extraAt {P : HF.Formula 0} (h : closedAtInput P ∈ Ω) :
    Order.closed 12 P ∈ site Ω := by
  have k : closedAtInput P ∈ base Ω := .tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ h)))))
  exact .tail _ (Order.Compose.source (k:=11) (setupKept (collectionKept k)))

theorem available (Ω : List (HF.Formula 1)) : Steps (site (extra Ω)) progressSite := by
  have r := checks (extra Ω)
  exact ⟨siteData _,extraAt (.tail _ (.tail _ List.mem_cons_self)),r,setupNumbers r,
    Decide.Numericity.fromGround r.eq (setupSeparate _) (setupGround _).seed,
    extraAt List.mem_cons_self,extraAt (.tail _ List.mem_cons_self)⟩

/-- The three fixed sentences still requiring deductions on the forcing side. -/
structure Fixed (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  pair : AtEach Γ w (PureZFCore.sentence .pairing) (72*T)
  cycle : AtEach Γ w AddAdvance.noCycle (72*T)
  patch : AtEach Γ w AddAdvance.patchF (72*T)

private theorem small : ∀ u ∈ AddAdvance.premises, depth u ≤ 2^238 := by
  intro u h
  simp only [AddAdvance.premises,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact of_decide_eq_true rfl

theorem advance {P : HF.Formula 0} (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Pf Γ (tr w p Fin.elim0 (PureZFCore.sentence .pairing)) (72*T)) (e : ForcedUnique.Equalities Γ w p (72*T))
    (c : Pf Γ (tr w p Fin.elim0 AddAdvance.noCycle) (72*T))
    (k : Pf Γ (tr w p Fin.elim0 AddAdvance.patchF) (72*T))
    (h : AddSeed.Pf AddAdvance.premises P d) : Pf Γ (tr w p Fin.elim0 P) (72*T+20*d) := by
  apply forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    h (by decide) small r.data.order v (fun i => i.elim0) _ (by decide)
  intro u i
  simp only [AddAdvance.premises,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c
  · exact k
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext
  · exact a

theorem Fixed.update {P : HF.Formula 0} {e : Nat} (h : Fixed (site Ω) progressSite)
    (q : AddSeed.Pf AddAdvance.premises P d) (l : 72*T+20*d ≤ e) :
    AtEach (site Ω) progressSite P e := by
  intro m Δ f i p v
  have s := (setupNumbers (checks Ω)).map i
  have a := advance ((checks Ω).map i) v (h.pair i v)
    (ForcedUnique.equalities s.data s.closed v (by decide)) (h.cycle i v) (h.patch i v) q
  exact pad a l

theorem Fixed.seed {P : HF.Formula 0} (h : Fixed (site Ω) progressSite)
    (q : AddSeed.Pf AddSeed.theory P 820) :
    AtEach (site Ω) progressSite P (80*T) :=
  h.update (q.weaken (fun _ i => .tail _ (.tail _ i))) (by decide)

theorem combine (h : Fixed (site (extra Ω)) progressSite)
    (one : Uniqueness (site (extra Ω)) progressSite) :
    Equations (site (extra Ω)) progressSite := by
  have s := available Ω
  have add : Transfer (site (extra Ω)) progressSite symbols.add (90*T) :=
    s.sum (peelAdd s.ground s.separate) (h.seed AddSeed.add.initial)
      (h.update AddAdvance.pureAdvance (by decide))
  have mul : Transfer (site (extra Ω)) progressSite symbols.mul (96*T) :=
    s.product add (peelMul s.ground s.separate) (h.seed AddSeed.multiply.initial)
      (h.update MulAdvance.pureAdvance (by decide))
  intro B r σ a b
  refine Operation.equations (Ω:=extra Ω) ?_ mul one σ a b
  intro m Δ f i p σ τ v g q
  exact pad (add i v g q) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueIndex
section


/-! # Advancing a forced comparison at a checked index

Fix the endpoint Y and both graphs, without assuming any of them is a
check name. Apply the two forced clauses at the current condition. An
empty check gives the base case. Two consecutive checks give the step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}
open private Decide.succAt from Hub.CodeNumericCheck
open private Line.Ground.depth_bound from Hub.ClassCost

def test : HF.Formula 4 := Iteration.test 1 2 3 0
def base : HF.Formula 3 := .all (.imp (empty 0) test)
def now : Fin 4 → Fin 5 := Fin.cases 0 (fun i => i.succ.succ)
def advance : HF.Formula 3 :=
  .all (.all (.imp (successor 1 0) (.imp (rename Fin.succ test) (rename now test))))

theorem baseEq : base = Iteration.first 0 1 2 := rfl
theorem advanceEq : advance = Iteration.advance 0 1 2 := rfl

theorem depthTest : depth test = 29 := Iteration.testDepth ..
theorem depthBase : depth base ≤ 64 := by simp only [base,depth,depthTest]; decide
theorem depthAdvance : depth advance ≤ 64 := by
  simp only [advance,depth,depth_rename,depthTest]
  decide

def target (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (x : Fin n) :=
  tr w p (Fin.cases x σ) test

theorem targetDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (x : Fin n) :
    depth (target w p σ x) ≤ 202 := by
  have t : depth (target w p σ x) ≤ 86 + 4 * depth test := by
    unfold target tr
    exact Line.Ground.depth_bound ..
  rw [depthTest] at t
  exact t

theorem renTarget (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n)
    (x : Fin n) :
    rename f (target w p σ x) = target (w.map f) (f p) (f ∘ σ) (f x) := by
  rw [target,tr,Line.Ground.renameTranslate,target,tr,
    show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
  rfl

structure Rules (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : Prop where
  data : Foundation.Data Γ w
  cases : Cases Γ w
  valid : Pf Γ (Force.valid w p) 512
  first : Pf Γ (tr w p σ base) 512
  step : Pf Γ (tr w p σ advance) 512

theorem Rules.map (r : Rules Γ w p σ) (i : Force.extend f Γ Δ) :
    Rules Δ (w.map f) (f p) (f ∘ σ) :=
  ⟨r.data.map i,Numericity.Cases.map r.cases i,carryValid i r.valid,
    carryTr i r.first,carryTr i r.step⟩

theorem start (r : Rules Γ w p σ) (live : Pf Γ (named w x) 512) (z : EmptyAt Γ w x) :
    Pf Γ (target w p σ x) (2^249) := by
  have emp : Pf Γ (tr w p (Fin.cases x σ) (empty 0)) (Decide.H+200) := by
    change Pf Γ (tr w p (Fin.cases x σ) (rename (fun _ : Fin 3 => 0) (empty 0))) _
    rw [Force.trRename]
    exact forceEmpty (fun _ => x) r.data p z
  have law := Force.allE (u:=.imp (empty 0) test) (depthBase.trans (by decide)) r.first live
  have link := Force.self r.data.order (pad r.valid (by decide))
  have sm : depth (.imp (empty (0 : Fin 4)) test) ≤ B+4 := by
    have h := depthBase
    rw [base,depth] at h
    unfold B; omega
  exact pad (Force.mp sm law (pad r.valid (by decide)) (pad link (by decide)) emp) (by decide)

theorem next (r : Rules Γ w p σ) (lx : Pf Γ (named w x) 512)
    (ly : Pf Γ (named w y) 512) (u : Extension Γ w x y)
    (old : Pf Γ (target w p σ x) 1024) : Pf Γ (target w p σ y) (2^249) := by
  let ρ : Fin 5 → Fin n := Fin.cases y (Fin.cases x σ)
  let Q := (rename Fin.succ test).imp (rename now test)
  let R := (successor 1 0).imp Q
  have sm : depth (.all (.all R)) ≤ 64 := depthAdvance
  have l := Force.allE (u:=.all R) (sm.trans (by decide)) r.step lx
  have s₁ : depth (.all R) ≤ B+4 := by rw [depth] at sm; unfold B; omega
  have s₂ : depth R ≤ B+4 := by rw [depth,depth] at sm; unfold B; omega
  have s₃ : depth Q ≤ B+4 := by
    simp only [R,depth] at sm
    unfold B; omega
  have t := Force.allE (u:=R) s₁ l ly
  have succ : Pf Γ (tr w p ρ (successor 1 0)) Fh := by
    let slots : Fin 4 → Fin 5 := Fin.cases 0 (fun _ => 1)
    change Pf Γ (tr w p ρ (rename slots (successor 1 0))) _
    rw [Force.trRename]
    exact Decide.succAt (ρ ∘ slots) r.data r.valid u
  have link := Force.self r.data.order (pad r.valid (by decide))
  have k := Force.mp (a:=successor 1 0) (b:=Q) s₂ t
    (pad r.valid (by decide)) (pad link (by decide)) succ
  have a : Pf Γ (tr w p ρ (rename Fin.succ test)) Fh := by
    rw [Force.trRename]
    exact pad old (by decide)
  have b := Force.mp (a:=rename Fin.succ test) (b:=rename now test) s₃ k
    (pad r.valid (by decide)) (pad link (by decide)) a
  rw [Force.trRename,show ρ ∘ now = Fin.cases y σ from funext (Fin.cases rfl fun _ => rfl)] at b
  exact pad b (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueIndex
