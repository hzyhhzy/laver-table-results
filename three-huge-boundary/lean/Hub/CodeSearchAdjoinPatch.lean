import Hub.ForcingHierarchyGuard
import Hub.CodeDecoderUnpairCut
import Hub.CodeAddSeedMul
import Hub.CodeSetupArithmetic
import Hub.CodeForcedUniqueInduction
import Hub.CodeSetExtractInput
import Hub.CodeRowInputBook
import Hub.CodeNumericCheck
import Hub.CodeFamilyCheckFirst
import Hub.CodeSetOrderPairs
import Hub.CodeDecideChecks
import Hub.CodeSearchZero
import Hub.CodeFamilyCleanValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchAdjoinPatch
section





/-! # One filtered adjunction gives the two set operations

First form A = g ∪ {p}. The second conjunct chooses a subset of A
for each key v. The first projection alone gives ordinary adjunction,
even for sets without any graph structure. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Patch (covers separate selected)
open AddAdvance (patch patched patchF)
variable {n d : Nat} {Γ : List (HF.Formula n)} {g v w p A q : Fin n}

open private AddSeed.orLeft AddSeed.orRight from Hub.CodeAddSeedBase

def strong (g p A : Fin n) :=
  andF (insertAt g p A) (.all (separate p.succ g.succ 0 A.succ))

def choose (g p : Fin n) := ex (strong g.succ p.succ 0)
def sentence : HF.Formula 0 := .all (.all (choose 1 0))

private theorem bodyAt (h : Order.closed n sentence ∈ Γ) (g p : Fin n) :
    Pf Γ (choose g p) 4 :=
  Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0) (p:=choose 1 0)
    (get (d:=0) h) (two p g) (fun i => i.elim0) (by decide +kernel)

theorem ordinary : Pf [sentence] adjoinF 96 := by
  let Δ := ([sentence].map (rename Fin.succ)).map (rename Fin.succ)
  have j : Order.closed 2 sentence ∈ Δ :=
    List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
  let B := strong (2 : Fin 3) 1 0
  have b : Pf (B :: Δ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have f := b.left (by decide +kernel)
  have t := Deriv.exFresh (p:=insertAt 2 1 0) f (by decide +kernel)
  have a := Deriv.exE (p:=B) (q:=ex (insertAt 2 1 0)) (bodyAt j 1 0)
    t (by decide +kernel) (by decide +kernel)
  exact a.allI.allI.enlarge (by decide +kernel) (by decide)

private theorem put (h : Pf Γ (insertAt g p A) 24) (q : Fin n) :
    Pf Γ ((orF (.mem q g) (.eq q p)).imp (.mem q A)) 50 := by
  have z := (h.allE q).enlarge (show _ ≤ K by exact of_decide_eq_true rfl) le_rfl
  exact z.right (of_decide_eq_true rfl)

private theorem keep (h : Pf Γ (insertAt g p A) 24) : Pf Γ (covers g A) 123 := by
  let m := HF.Formula.mem 0 g.succ
  have a := put (g:=g.succ) (p:=p.succ) (A:=A.succ) (AddSeed.raise m h) 0
  have b : Pf (m :: Γ.map (rename Fin.succ)) m 0 := get List.mem_cons_self
  have t := ap a (AddSeed.orLeft b (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem room (g v w : Fin n) : price (patch g v w) + 64 ≤ K := by
  rw [price, AddAdvance.patchDepth]
  decide

private theorem select (k : Env Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (VonNeumannArithmetic.ordered v w p) 24) (h : Pf Γ (strong g p A) 0) :
    Pf Γ (patch g v w) 655 := by
  have ins := h.left (of_decide_eq_true rfl)
  have e := h.right (of_decide_eq_true rfl)
  have sub : Pf Γ (separate p g v A) 26 := (e.allE v).enlarge (of_decide_eq_true rfl) le_rfl
  have m := ap (put ins p) (AddSeed.orRight (k.refl p) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
  let u := selected p.succ g.succ v.succ A.succ 0
  have s : Patch.State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ 0 :=
    ⟨k.next u,AddSeed.raise u f,AddSeed.raise u d,
      AddSeed.raise u (pad m (by decide)),AddSeed.raise u (keep ins),get List.mem_cons_self⟩
  have z : price (patch g v w) ≤ K := (Nat.le_add_right _ _).trans (room g v w)
  have a := Deriv.exFresh (p:=patched g.succ v.succ w.succ 0) s.finish z
  exact Deriv.exE (p:=u) (q:=patch g v w) sub a (of_decide_eq_true rfl) (room g v w)

private theorem code (k : Env Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (VonNeumannArithmetic.ordered v w p) 24) (a : Order.closed n sentence ∈ Γ) :
    Pf Γ (patch g v w) 703 := by
  let B := strong g.succ p.succ 0
  have s := select (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ) (A:=0) (k.next B)
    (AddSeed.raise B f) (AddSeed.raise B d) (get List.mem_cons_self)
  exact Deriv.exE (p:=B) (q:=patch g v w) (bodyAt a g p) s
    (of_decide_eq_true rfl) (room g v w)

private theorem make (k : Env Γ) (f : Pf Γ (functional g) 0) (v w : Fin n)
    (a : Order.closed n sentence ∈ Γ) : Pf Γ (patch g v w) 751 := by
  let u := VonNeumannArithmetic.ordered v.succ w.succ 0
  have j : Order.closed (n+1) sentence ∈ u :: Γ.map (rename Fin.succ) :=
    .tail _ (Iteration.Opening.freshLaw a)
  have b := code (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=0)
    (k.next u) (AddSeed.raise u f) (get List.mem_cons_self) j
  exact Deriv.exE (p:=u) (q:=patch g v w) (makePairs k.pair v w) b
    (of_decide_eq_true rfl) (room g v w)

theorem graphUpdate : Pf (sentence :: AddSeed.theory) patchF 765 := by
  have k := (AddSeed.env.push sentence).fresh.fresh.fresh.push (functional 2)
  have base : Order.closed 0 sentence ∈ sentence :: AddSeed.theory := List.mem_cons_self
  have j := Iteration.Opening.freshLaw (Iteration.Opening.freshLaw (Iteration.Opening.freshLaw base))
  have q := make (g:=2) k (get List.mem_cons_self) 1 0 (.tail _ j)
  apply q.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,functionalDepth,AddAdvance.patchDepth,K,cap]
  decide

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchAdjoinPatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycleStep
section



/-! # No cycles at a single condition

Induct on the right endpoint x. Pass to a lower condition with an active
child z of x equal to the left endpoint y. Transport both memberships
from y to z. The induction at z applies even when z is not a live name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Foundation Foundation.AtomicInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic (memAt eqAt renMem keep)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

open private Foundation.membership from Hub.CodeForceCongruence

def pair (w : Site n) (p x y : Fin n) :=
  (Force.valid w p).imp ((memAt w p y x).imp ((memAt w p x y).imp .bot))

theorem pairDepth (w : Site n) (p x y : Fin n) : depth (pair w p x y) ≤ 89 := by
  have h : depth (memAt w p y x) ≤ 86 := Atoms.Mem.memDepth ..
  have k : depth (memAt w p x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [pair,depth,Force.valid]
  omega

theorem renPair (f : Fin n → Fin m) :
    rename f (pair w p x y) = pair (w.map f) (f p) (f x) (f y) := by
  simp only [pair,rename,renMem]
  rfl

def allPairs (w : Site n) (x : Fin n) :=
  HF.Formula.all (.all (pair ((w.map Fin.succ).map Fin.succ) 1 x.succ.succ 0))

def predicate : Predicate where
  test := allPairs
  move f w x := by rw [allPairs,rename,rename,renPair]; rfl
  small w x := by
    have h := pairDepth ((w.map Fin.succ).map Fin.succ) 1 x.succ.succ 0
    simp only [allPairs,depth]
    omega

theorem specialize (h : Pf Γ (predicate.test w x) d) (p y : Fin n) :
    Pf Γ (pair w p x y) (d+4) := by
  have a := (h.allE p).enlarge
    (max_le le_rfl (Atoms.Mem.cap (predicate.small w x) (by decide))) le_rfl
  rw [rename,renPair] at a
  have b := pairDepth (w.map Fin.succ) p.succ x.succ 0
  have c := (a.allE y).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ b) (by decide))) le_rfl
  rw [renPair] at c
  exact c

theorem descend (a : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) 512) (m : Pf Γ (memAt w p x y) 512) :
    Pf Γ (memAt w q x y) (T+4) :=
  pad (ap (ap (ap (ap ((Force.Laws.here a.order).down (.mem 0 1) p q (two x y)) vp) vq) l) m) (by decide)

theorem useChild (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (v : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p z x) 512) (eq : Pf Γ (eqAt w p y z) 512)
    (l : Pf Γ (memAt w p y x) (T+4)) (r : Pf Γ (memAt w p x y) (T+4)) :
    Pf Γ .bot (2^248+10) := by
  have refl := ap (a.here.refl p x) v
  have h := Foundation.membership a (pad v (by decide)) y z x x
  have k := Foundation.membership a (pad v (by decide)) x x y z
  have zx := ap (ap (ap h eq) refl) l
  have xz := ap (ap (ap k refl) eq) r
  have no := specialize (atChild ih act) p x
  exact pad (ap (ap (ap no v) xz) zx) (by decide)

theorem contradiction (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (memAt w p y x) 512) (r : Pf Γ (memAt w p x y) 512) :
    Pf Γ .bot (2^248+170) := by
  have self := Force.self a.order (pad v (by decide))
  apply pad (witness (k:=2^248+10) l (pad v (by decide)) self ?_) (by decide)
  intro m Δ f i q z vq le act eq
  have b := a.map i
  exact useChild b (carryIH i ih) vq act eq
    (descend b (carryValid i v) vq le (carryMem i l))
    (descend b (carryValid i v) vq le (carryMem i r))

theorem atPair (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (p y : Fin n) : Pf Γ (pair w p x y) (2^248+176) := by
  let Δ := memAt w p x y :: memAt w p y x :: Force.valid w p :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have h := contradiction (p:=p) (y:=y) (x:=x) (a.map i) (carryIH i ih)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have d := pairDepth w p x y
  apply h.impI.impI.impI.enlarge _ le_rfl
  simp only [pair,depth,price,K] at d ⊢
  omega

theorem step (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512) :
    Pf Γ (predicate.test w x) (2^248+184) := by
  let Δ := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ u => List.mem_map_of_mem u
  have j : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) := fun _ u => List.mem_map_of_mem u
  have k := Force.comp i j
  have h := atPair (a.map k) (carryIH k ih) 1 0
  have b := pairDepth (w.map (Fin.succ ∘ Fin.succ)) 1 x.succ.succ 0
  apply h.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,Function.comp_def] at b ⊢
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycleStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycle
section


/-! # A single ordinary induction for forced membership asymmetry

The same ordinary input works throughout extensions of the setup site.
Once both forced memberships have been brought to the lower condition,
the conclusion is an instance of the ground assertion for that condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Foundation Foundation.AtomicInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic (memAt eqAt renMem keep)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

open Foundation.Chain (atomic ordinaryInput twice atomicProof)
open Decide (belowI forallI)
open Line.Ground (inductionF depth_induction)

def all (w : Site n) := HF.Formula.all (predicate.test (w.map Fin.succ) 0)

theorem induct (a : Foundation.Data Γ w) (h : Pf Γ (instanceFor predicate w) (2^243)) :
    Pf Γ (all w) (2^248+191) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=childIH predicate (w.map Fin.succ) 0)
  have u := step (a.map i) (get List.mem_cons_self)
  have s : Pf Γ (progressFor predicate w) (2^248+190) := by
    have v := predicate.small (w.map Fin.succ) 0
    have b := ihDepth predicate (w.map Fin.succ) 0
    apply u.impI.allI.enlarge _ le_rfl
    simp only [price,depth,K]
    omega
  exact ap h s

theorem carryAll (i : Force.extend f Γ Δ) (h : Pf Γ (all w) d) :
    Pf Δ (all (w.map f)) d := by
  have t := carry i h
  rw [all,rename,predicate.move] at t
  exact t

theorem atPoint (h : Pf Γ (all w) (2^248+191)) (p x y : Fin n) :
    Pf Γ (pair w p x y) (2^248+197) := by
  have v := predicate.small (w.map Fin.succ) 0
  have j := (h.allE x).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [predicate.move] at j
  exact specialize j p y

theorem lowerConflict (a : Foundation.Data Γ w) (h : Pf Γ (all w) (2^248+191))
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) 512) (xy : Pf Γ (memAt w p x y) 512)
    (yx : Pf Γ (memAt w q y x) 512) : Pf Γ .bot (2^248+200) :=
  ap (ap (ap (atPoint h q y x) vq) (descend a vp vq l xy)) yx

theorem forced (a : Foundation.Data Γ w) (h : Pf Γ (all w) (2^248+191)) :
    AtEach Γ w AddAdvance.noCycle (72*T) := by
  intro k Θ g j t _
  apply pad (forallI (u:=.all (.imp (.mem 1 0) (N (.mem 0 1)))) (d:=2^248+226)
    (by decide) ?_) (by decide)
  intro r Λ e b x _
  refine forallI (u:=.imp (.mem 1 0) (N (.mem 0 1))) (d:=2^248+220) (by decide) ?_
  intro l Ξ u c y _
  refine belowI (a:=.mem 1 0) (b:=N (.mem 0 1)) (d:=2^248+210) (by decide) ?_
  intro s Ψ v k' p vp _ xy
  refine belowI (a:=.mem 0 1) (b:=.bot) (d:=2^248+200) (by decide) ?_
  intro m Δ f i q vq lq yx
  let w' := ((((w.map g).map e).map u).map v).map f
  have m₁ := Force.comp (Force.comp (Force.comp (Force.comp j b) c) k') i
  have m₂ : Foundation.Data Δ w' := a.map m₁
  have m₃ : Pf Δ (all w') (2^248+191) := carryAll (f:=f ∘ v ∘ u ∘ e ∘ g) m₁ h
  have prev : Pf Ψ (memAt ((((w.map g).map e).map u).map v) p (v (u x)) (v y)) 512 := xy
  have l := carryValid i vp
  have old := carryMem i prev
  have last : Pf Δ (memAt w' q (f (v y)) (f (v (u x)))) 512 := yx
  have no := lowerConflict m₂ m₃ l vq lq old last
  exact no

def ax := Foundation.close (inductionF (Chain.box (Chain.box (atomic predicate progressSite))))

theorem size : depth (atomic predicate progressSite) ≤ 2^250 :=
  (predicate.small _ _).trans (by decide)

variable {Ω : List (HF.Formula 1)}
def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem insert (b : Background Ω) : Background (augment Ω) :=
  b.consClosed (ordinary _ (by decide : 12 ≤ 32) (twice size)) le_rfl le_rfl

theorem atSite (h : closedAtInput ax ∈ Ω) :
    AtEach (site Ω) progressSite AddAdvance.noCycle (72*T) := by
  have r := checks Ω
  apply forced r.data
  apply induct r.data
  apply atomicProof predicate r.eq
  refine reopen ?_ (by decide) (extraAt h)
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice size) 5) (by decide)

theorem fromInput (h : closedAtInput ax ∈ Ω) :
    AtEach (site (input Ω)) progressSite AddAdvance.noCycle (72*T) :=
  atSite (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem ready (Ω : List (HF.Formula 1)) :
    AtEach (site (input (augment Ω))) progressSite AddAdvance.noCycle (72*T) :=
  fromInput List.mem_cons_self

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint
section




/-! # One name construction suffices for the two arithmetic inductions

Use the same translation of filtered adjunction for both operations.
The empty set used in ordinary pairing comes from the existing
inductive-set witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Patch (covers separate selected)
open AddAdvance (patch patched patchF)
variable {n d : Nat} {Γ : List (HF.Formula n)} {g v w p A q : Fin n}

def axiomsForBuild : List (HF.Formula 0) :=
  [sentence, NumberSetup.seed, Order.eqRefl, Order.eqSymm, Order.eqTrans,
    Order.eqMem, GroundMatrix.Equality.extF]

theorem pairing : Pf axiomsForBuild (PureZFCore.sentence .pairing) 3096 := by
  apply pair.supplyAll (e:=96) le_rfl
  intro u i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact get (.tail _ List.mem_cons_self)
  · exact ordinary.weaken fun _ h => by
      rcases List.mem_singleton.mp h with rfl
      exact List.mem_cons_self
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem update : Pf axiomsForBuild patchF 3861 := by
  apply graphUpdate.supplyAll (e:=3096) le_rfl
  intro u i
  simp only [AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact get List.mem_cons_self
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  · exact pairing

private theorem small : ∀ u ∈ axiomsForBuild, depth u ≤ 2^238 := by
  intro u i
  simp only [axiomsForBuild,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact of_decide_eq_true rfl

variable {Ω : List (HF.Formula 1)}

theorem translate {P : HF.Formula 0} (h : AtEach (site Ω) Force.progressSite sentence (64*Force.T))
    (a : Pf axiomsForBuild P d) (smallD : d ≤ 4000) :
    AtEach (site Ω) Force.progressSite P (72*Force.T) := by
  intro m Δ f i p v
  have c := (setupNumbers (checks Ω)).map i
  have e := ForcedUnique.equalities c.data c.closed v (h:=64*Force.T) (by decide)
  refine Force.pad (d:=64*Force.T+20*d) ?_ (by unfold Force.T; omega)
  apply Force.forceFromBound (cap:=2^238) (base:=3*Force.T) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) (by decide))
    a (by decide) small c.data.order v (fun i => i.elim0) _ (by decide)
  intro u k
  simp only [axiomsForBuild,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h i v
  · exact Force.pad (ForcedUnique.seed (collectionInputs (base Ω)) i p) (by decide)
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext

abbrev prepared (Ω : List (HF.Formula 1)) := input (NoCycle.augment Ω)

def Supply (Ω : List (HF.Formula 1)) :=
  AtEach (site (prepared Ω)) Force.progressSite sentence (64*Force.T)

theorem fixed (h : Supply Ω) : Fixed (site (prepared Ω)) Force.progressSite :=
  ⟨translate h pairing (by decide), NoCycle.ready Ω, translate h update (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointCombine
section


/-! # Combining adjunction and a single Separation instance

Specialise Separation with the actual set returned by adjunction.
The key is still universally quantified after that witness is chosen. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open AddSeed

def parts : List (HF.Formula 0) := [adjoinF,RawSeparate.sepF Patch.P]

theorem assemble : Pf parts sentence 128 := by
  let Δ := (parts.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Order.closed 2 adjoinF ∈ Δ :=
    List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
  have a : Pf Δ (ex (insertAt 2 1 0)) 4 :=
    Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0) (p:=ex (insertAt 2 1 0))
      (get (d:=0) j) (two 0 1) (fun i => i.elim0) (by decide +kernel)
  let Γ := insertAt (2 : Fin 3) 1 0 :: Δ.map (rename Fin.succ)
  have b : Pf Γ (insertAt 2 1 0) 0 := get List.mem_cons_self
  have c : Order.closed 4 (RawSeparate.sepF Patch.P) ∈ Γ.map (rename Fin.succ) :=
    List.mem_map_of_mem (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem
      (List.mem_map_of_mem (.tail _ List.mem_cons_self)))))
  have s : Pf (Γ.map (rename Fin.succ)) (Patch.separate 2 3 0 1) 10 :=
    Deriv.specialiseBlock (n:=0) (m:=5) (ρ:=Fin.elim0) (p:=Patch.separate 1 2 3 0)
      (get (d:=0) c) (fun i : Fin 5 => (⟨(i.val+1)%4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
      (fun i => i.elim0) (by decide +kernel)
  have t : Pf Γ (strong 2 1 0) 40 :=
    (b.andI s.allI (by decide +kernel)).enlarge (by decide +kernel) (by decide)
  have f := Deriv.exFresh (p:=strong 2 1 0) t (by decide +kernel)
  have e := Deriv.exE (q:=choose 1 0) a f (by decide +kernel) (by decide +kernel)
  exact e.allI.allI.enlarge (by decide +kernel) (by decide)

variable {Ω : List (HF.Formula 1)}

theorem combine (a : AtEach (site (prepared Ω)) Force.progressSite adjoinF (24*Force.T))
    (s : AtEach (site (prepared Ω)) Force.progressSite (RawSeparate.sepF Patch.P) (60*Force.T)) :
    Supply Ω := by
  intro m Δ f i p v
  have c := (setupNumbers (checks (prepared Ω))).map i
  apply Force.pad (d:=60*Force.T+20*128) _ (by decide)
  have small : ∀ u ∈ parts, depth u ≤ 2^238 := by
    intro u k
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl | rfl <;> decide +kernel
  apply Force.forceFromBound (cap:=2^238) (base:=3*Force.T) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) (by decide))
    assemble (by decide) small c.data.order v (fun i => i.elim0) _ (by decide)
  intro u k
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl
  · exact Force.pad (a i v) (by decide)
  · exact s i v

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointCombine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointInsertRows
section





/-! # Active children of a name extended by one empty-tag row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force Decide
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q x z b r s : Fin n} {f : Fin n → Fin m}
open Order.Compose (Hit Goal done)
open private Decide.Graph.activatePair from Hub.CodeFamilyCheckFirst
open private Decide.Graph.sameWitness from Hub.CodeNumericCheck

structure InsertRows (Γ : List (HF.Formula n)) (g p c t A : Fin n) : Prop where
  eq : Order.EqEnv Γ
  zero : Pf Γ (empty c) 0
  pair : Pf Γ (VonNeumannArithmetic.ordered p c t) 0
  adjoin : Pf Γ (Graph.adjoin g t A) 0

namespace InsertRows

theorem map (a : InsertRows Γ g p c t A) (i : Force.extend f Γ Δ) :
    InsertRows Δ (f g) (f p) (f c) (f t) (f A) := by
  have h := carry i a.pair
  rw [Graph.orderedEq] at h
  exact ⟨a.eq.map i,carry i a.zero,h,Graph.mapAdjoin i a.adjoin⟩

theorem own (a : InsertRows Γ g p c t A) (w : Site n) (q : Fin n) :
    Pf Γ (child w q p A) H :=
  pad (Decide.Graph.activatePair w q a.zero a.pair (Graph.newMember a.eq a.adjoin)) (by decide)

theorem incl (a : InsertRows Γ g p c t A) (old : Pf Γ (child w q x g) 512) :
    Pf Γ (child w q x A) H := by
  have k := Hit.mk old ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  have h : Goal Γ (child w q x A) (max 512 (153+24+12)+48) := by
    apply Decide.Graph.sameWitness (e:=153+24) k
    intro Λ i l
    have v := Graph.entryMono (Graph.carrySub i (Graph.subsetOfAdjoin a.adjoin)) l.left.pf
    exact (done v).leftRight (done l.right.pf)
  exact pad (h ((Atoms.EqLogic.activeDepth ..).trans (by decide))) (by decide)

private theorem comparePair (a : InsertRows Γ g p c t A) (o : Pf Γ (VonNeumannArithmetic.ordered x z b) 24)
    (e : Pf Γ (.eq b t) 0) : Pf Γ (.eq x p) 896 := by
  have h := Graph.changePair a.eq o e
  have l := (a.eq.push (VonNeumannArithmetic.ordered x z t)).push (VonNeumannArithmetic.ordered p c t)
  have k := (l.injective (x:=x) (y:=z) (u:=p) (v:=c) (w:=t)
    (.tail _ List.mem_cons_self) List.mem_cons_self).1
  exact (k.inlineProof (Order.extra _ a.pair)).inlineProof h

/-- An entry outside the old name has the first coordinate of the added row. -/
private theorem lastEntry (a : InsertRows Γ g p c t A)
    (e : Pf Γ (entry A x z) 24) (no : Pf Γ (N (entry g x z)) 0) :
    Pf Γ (.eq x p) 1100 := by
  let P := andF (VonNeumannArithmetic.ordered x.succ z.succ 0) (.mem 0 A.succ)
  let Λ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have k := Hit.mk e ((Graph.entDepth ..).trans (by decide))
  have o : Pf Λ (VonNeumannArithmetic.ordered x.succ z.succ 0) 24 := k.opened.left.pf
  have h : Pf Λ (N (entry g.succ x.succ z.succ)) 0 := carry i no
  have n : Pf Λ (N (.mem 0 g.succ)) 64 := by
    let B := HF.Formula.mem 0 g.succ
    have u := Graph.entryIntro (Order.extra B o) (get (d:=0) List.mem_cons_self)
    exact (ap (Order.extra B h) u).impI.enlarge (of_decide_eq_true rfl) (by decide)
  have j := a.map i
  have l := (Graph.atAdjoin j.adjoin 0).left.ap k.opened.right.pf
  have same := ap l.pf n
  let Q := HF.Formula.eq 0 t.succ
  have v := (j.map (addContext Λ Q)).comparePair (Order.extra Q o) (get List.mem_cons_self)
  exact pad (k.elim (p:=.eq x p) (done (v.inlineProof same)) (of_decide_eq_true rfl)) (by decide)

private def mark (w : Site n) (q z : Fin n) :=
  orF (empty z) (ex (andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))))

private theorem lastChild (a : InsertRows Γ g p c t A)
    (act : Pf Γ (child w q x A) 512) (no : Pf Γ (N (child w q x g)) 0) :
    Pf Γ (.eq x p) 1300 := by
  let P := andF (entry A.succ x.succ 0) (mark (w.map Fin.succ) q.succ 0)
  let Λ := P :: Γ.map (rename Fin.succ)
  let B := entry g.succ x.succ 0
  have i := Order.added P Γ
  have k : Hit Γ (ex P) 512 := ⟨act,(Atoms.EqLogic.activeDepth ..).trans (by decide)⟩
  have n : Pf Λ (N B) 70 := by
    have h : Pf (B :: Λ) B 0 := get List.mem_cons_self
    have v := h.andI (Order.extra B k.opened.right.pf) (of_decide_eq_true rfl)
    have u := v.exFresh (of_decide_eq_true rfl)
    have f := Order.extra B (carry i no)
    exact (ap f u).impI.enlarge (of_decide_eq_true rfl) (by decide)
  have h := ((a.map i).map (addContext Λ (N B))).lastEntry
    (Order.extra (N B) k.opened.left.pf) (get List.mem_cons_self)
  exact pad (k.elim (p:=.eq x p) (done (h.inlineProof n)) (of_decide_eq_true rfl)) (by decide)

/-- The old-child alternative is a ground statement. In the remaining case
the equality of coordinates gives forced equality at the valid condition. -/
theorem split (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w q) 512) (act : Pf Γ (child w q x A) 512) :
    Pf Γ (orF (child w q x g) (eqAt w q x p)) H := by
  have i := addContext Γ (N (child w q x g))
  have h := (a.map i).lastChild (carryActive i act) (get List.mem_cons_self)
  have e : Pf (N (child w q x g) :: Γ) (eqAt w q x p) (J+8000) :=
    toForced (a.eq.map i) (D.map i) (carryValid i v) (pad h (by decide))
  apply e.impI.enlarge _ (by decide)
  have r := Atoms.EqLogic.activeDepth w q x g
  have s := Atoms.EqLogic.eqDepth w q x p
  simp only [child,price,depth,K]; omega

end InsertRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointInsertRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointInsert
section



/-! # Exact forced membership for the empty-tag adjunction

Membership gives an equal active witness densely below each condition.
The distinction between the old and the added rows is made at that
witness. In the reverse direction use membership regularity twice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Decide Force
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q x z b r s : Fin n} {f : Fin n → Fin m}

namespace InsertRows

private def fromEither (w : Site n) (q b g p : Fin n) :=
  tr w q (three b g p) (orF (.mem 0 1) (.eq 0 2))

private theorem excludeOld (D : Foundation.Data Γ w) (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s q) H) (bx : Pf Γ (eqAt w s b x) 512)
    (no : Pf Γ (notMem w q b g) 512) :
    Pf Γ (N (child w s x g)) (H+800) := by
  have i := addContext Γ (child w s x g)
  have a : Pf (child w s x g :: Γ) (child w s x g) H := get List.mem_cons_self
  have v := carryValid i vs
  have m := assignChild (D.map i) v a (carryEq i bx)
  have bad := denyMem v (carryEdge i sq) (carryNotMem i no) m
  apply bad.impI.enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth w s x g
  simp only [price,child,depth,K]; omega

private theorem impossible (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (sq : Pf Γ (edge w s q) H) (sr : Pf Γ (edge w s r) 512)
    (act : Pf Γ (child w s x A) 512) (bx : Pf Γ (eqAt w s b x) 512)
    (no : Pf Γ (notMem w q b g) 512) (ne : Pf Γ (notEq w r b p) 512) :
    Pf Γ .bot (H+900) := by
  have xp := ap (a.split D vs act) (excludeOld D vs sq bx no)
  have bp := ap (ap (ap (D.here.trans s b x p) vs) bx) xp
  exact pad (denyEq vs sr ne bp) (by decide)

private theorem forward (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vz : Pf Γ (Force.valid w z) 512) (m : Pf Γ (memAt w z b A) 512) :
    Pf Γ (fromEither w z b g p) (H+2000) := by
  apply pad (belowI (σ:=three b g p) (a:=N (.mem 0 1)) (b:=.eq 0 2)
    (d:=H+1900) (by decide) ?_) (by decide)
  intro l Λ f i q vq qz no
  have n : Pf Λ (notMem (w.map f) q (f b) (f g)) 512 := no
  apply pad (regular (σ:=two (f b) (f p)) (d:=H+1800) (D.map i) vq (.eq 0 1)
    (by decide) ?_) (by decide)
  intro j Θ h k r vr rq ne
  rw [SetArithmetic.two_map] at ne
  have d := (D.map i).map k
  have v := carryValid k vq
  have zz := carryValid (comp i k) vz
  have rz := Foundation.chain d (pad zz (by decide))
    (pad v (by decide)) (pad vr (by decide)) rq (carryEdge k qz)
  have m' := Foundation.carryMem (comp i k) m
  apply pad (Foundation.witness (k:=H+900) m' (pad vr (by decide)) rz ?_) (by decide)
  intro u Ξ f' i' s x vs sr act bx
  have l := d.map i'
  have sq := Foundation.chain l (pad (carryValid i' v) (by decide))
    (pad (carryValid i' vr) (by decide)) (pad vs (by decide)) sr (carryEdge i' rq)
  have e : Pf Θ (notEq ((w.map f).map h) r (h (f b)) (h (f p))) 512 := ne
  have nm := carryNotMem (comp k i') n
  have ne' := carryNotEq i' e
  exact (a.map (comp (comp i k) i')).impossible l vs (pad sq (by decide)) sr act bx nm ne'

private theorem avoid (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (no : Pf Γ (notMem w q b A) 512) :
    Pf Γ (notMem w q b g) (H+1100) := by
  apply pad (belowI (σ:=two b g) (a:=.mem 0 1) (b:=.bot)
    (d:=H+1000) (by decide) ?_) (by decide)
  intro m Δ f i r vr rq mem
  have d := D.map i
  have h : Pf Δ (memAt (w.map f) r (f b) (f g)) 512 := mem
  have l := Force.self d.order (pad vr (by decide))
  apply pad (Foundation.witness (k:=H+800) h (pad vr (by decide)) l ?_) (by decide)
  intro u Λ h j s x vs sr act bx
  have e := d.map j
  have vv := carryValid (comp i j) vq
  have sq := Foundation.chain e (pad vv (by decide))
    (pad (carryValid j vr) (by decide)) (pad vs (by decide)) sr (carryEdge j rq)
  have own := (a.map (comp i j)).incl act
  have bz := assignChild e vs own bx
  have n := carryNotMem (comp i j) no
  exact pad (denyMem vs sq n bz) (by decide)

private theorem backward (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (vz : Pf Γ (Force.valid w z) 512) (u : Pf Γ (fromEither w z b g p) 512) :
    Pf Γ (memAt w z b A) (H+2100) := by
  apply pad (regular (σ:=two b A) (d:=H+2000) D vz (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qz no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f b) (f A)) 512 := no
  have d := D.map i
  have k := (a.map i).avoid d vq n
  have h := carryTr i u
  rw [SetArithmetic.three_map] at h
  have bp := Force.mp (σ:=three (f b) (f g) (f p)) (a:=N (.mem 0 1)) (b:=.eq 0 2)
    (e:=H+1100) (by decide) h (pad vq (by decide)) (pad qz (by decide)) k
  have bz := assignChild d vq ((a.map i).own (w.map f) q) bp
  have qq := Force.self d.order (pad vq (by decide))
  exact pad (denyMem vq qq n bz) (by decide)

private def left : HF.Formula 4 := .mem 0 1
private def right : HF.Formula 4 := orF (.mem 0 3) (.eq 0 2)

private theorem atName (σ : Fin 4 → Fin n)
    (a : InsertRows Γ (σ 3) (σ 2) c t (σ 1)) (D : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr w q σ (andF (left.imp right) (right.imp left))) (H+13000) := by
  have h : Pf Γ (tr w q σ (left.imp right)) (H+2200) := by
    apply pad (belowI (d:=H+2000) (by decide +kernel) ?_) (by decide)
    intro m Δ f i r vr _ mem
    have l : Pf Δ (memAt (w.map f) r (f (σ 0)) (f (σ 1))) 512 := mem
    exact (a.map i).forward (D.map i) vr l
  have k : Pf Γ (tr w q σ (right.imp left)) (H+2200) := by
    apply pad (belowI (d:=H+2100) (by decide +kernel) ?_) (by decide)
    intro m Δ f i r vr _ u
    have l : Pf Δ (fromEither (w.map f) r (f (σ 0)) (f (σ 3)) (f (σ 2))) 512 := u
    exact (a.map i).backward (D.map i) vr l
  exact pad (both D.order vq (by decide +kernel) (by decide +kernel) h k) (by decide)

private theorem insertEq : insertAt (2 : Fin 3) 1 0 =
    .all (andF (left.imp right) (right.imp left)) := rfl

set_option maxHeartbeats 650000 in
theorem forceAt (σ : Fin 3 → Fin n) (a : InsertRows Γ (σ 2) (σ 1) c t (σ 0))
    (D : Foundation.Data Γ w) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr w q σ (insertAt 2 1 0)) (H+13006) := by
  rw [insertEq]
  apply forallI (d:=H+13000) (u:=andF (left.imp right) (right.imp left)) (by decide +kernel)
  intro m Δ f i b _
  let τ : Fin 4 → Fin m := Fin.cases b (f ∘ σ)
  have k : InsertRows Δ (τ 3) (τ 2) (f c) (f t) (τ 1) := a.map i
  exact atName τ k (D.map i) (carryValid i vq)

end InsertRows

theorem forceInsert (D : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vq : Pf Γ (Force.valid w q) 512) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0) (a : Pf Γ (Graph.adjoin g t A) 0) :
    Pf Γ (tr w q (three A p g) (insertAt 2 1 0)) (16*T) :=
  pad (InsertRows.forceAt (three A p g) ⟨E,e,o,a⟩ D vq) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinSetup
section




/-! # Opening a tagged adjunction at the operation site

Work inside the refutation of a universal denial, so that the outer
conclusion is falsity, independent of all freshly introduced slots.
Open the order data first. Its ground theory gives an empty set c,
the ordered pair t = ⟨p,c⟩, and A obtained by adjoining t to g.
The continuation sees the same level and name-set data at all three
witnesses. Each elimination costs 48 above the larger premise, and
the surrounding family data cost 8723.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q W κ L b M : Fin n} {f : Fin n → Fin m}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr
open private Line.rename_comp from Hub.ClassCost
open private setupLaws from Hub.CodeSearchProject
open Order.Compose (Ground source levelsOf)
open Atoms.Equation (Unions openOne)

namespace Adjoin

private theorem witnesses (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (g p : Fin n)
    (bad : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c t A, FamilySite.Data Δ (w.map f) (f W) (f κ) (f L) (f b) (f M) →
      Order.pairLaw m ∈ Δ → Unions Δ → InsertRows Δ (f g) (f p) c t A → Pf Δ .bot d) :
    Pf Γ .bot (max d 600 + 144) := by
  refine pad (openOne (q:=.bot) (e:=max d 600+96) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i e
  have l := k.map i
  refine pad (openOne (q:=.bot) (e:=max d 600+48) (Order.makePairs l.pair p.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ j o
  have h := l.map j
  refine pad (openOne (q:=.bot) (e:=d)
    (Graph.adjoinExists h.nums.eq h.pair h.unions g.succ.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ r aj
  have u := h.map r
  have v := comp i (comp j r)
  exact bad v 2 1 0 (a.map v) u.pair u.unions
    ⟨u.nums.eq,carry (comp j r) e,carry r o,aj⟩

theorem withRows {f : Fin 12 → Fin n} (i : Force.extend f (site Ω) Γ) (g p : Fin n)
    (bad : ∀ {m} {Δ : List (HF.Formula m)} {h : Fin n → Fin m},
      Force.extend h Γ Δ → ∀ W κ L b M c t A,
      FamilySite.Data Δ ((progressSite.map f).map h) W κ L b M →
      Order.pairLaw m ∈ Δ → Unions Δ → InsertRows Δ (h g) (h p) c t A → Pf Δ .bot d) :
    Pf Γ .bot (max d 600 + 8867) := by
  let U := withCollection (base Ω)
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have s : Pf (site Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i s
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withData (q:=.bot) (w:=progressSite.map f) (d:=max d 600+144)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ h j W κ L b M a
  apply witnesses (d:=d) a ((setupLaws U).map (comp i j)) (h g) (h p)
  intro r Λ l t c z A y
  exact bad (comp j t) _ _ _ _ _ c z A y

end Adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinLogic
section


/-! # Closing the forced adjunction sentence

The existential is a denial. At the refining condition, insert the
liveness deduction by a cut and use the forced membership equivalence
at that same condition. No witness is transferred from a different
condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q W κ L b M : Fin n} {f : Fin n → Fin m}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr

namespace Adjoin

/-- The only rank and hereditary calculation needed here. -/
def LiveRule : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {W κ L b M g p c t A : Fin n},
    FamilySite.Data Γ w W κ L b M → Order.pairLaw n ∈ Γ → Atoms.Equation.Unions Γ →
    Pf Γ (named w g) 512 → Pf Γ (named w p) 512 → InsertRows Γ g p c t A →
    Pf Γ (named w A) (2^142)

private theorem reject (σ : Fin 2 → Fin n) (D : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w q) 512)
    (no : Pf Γ (tr w q σ (.all (N (insertAt 2 1 0)))) 512)
    (a : InsertRows Γ (σ 1) (σ 0) c t A) (l : Pf Γ (named w A) (2^142)) :
    Pf Γ .bot (8*T) := by
  let P := named w A
  have live : Pf (P :: Γ) (named w A) 512 := get List.mem_cons_self
  have u := InsertRows.forceAt (Fin.cases A σ) a D v
  have h := forbid (u:=insertAt 2 1 0) (y:=A) (w:=w) (σ:=σ) (q:=q) (p:=q)
    (by decide +kernel) (Order.extra P no) live (Order.extra P v)
    (Order.extra P (Force.self D.order (pad v (by decide)))) (Order.extra P u)
  exact pad (h.inlineProof l) (by decide)

private theorem refute {f : Fin 12 → Fin n} (law : LiveRule) (i : Force.extend f (site Ω) Γ)
    (σ : Fin 2 → Fin n) (lg : Pf Γ (named (progressSite.map f) (σ 1)) 512)
    (lp : Pf Γ (named (progressSite.map f) (σ 0)) 512)
    (v : Pf Γ (Force.valid (progressSite.map f) q) 512)
    (no : Pf Γ (tr (progressSite.map f) q σ (.all (N (insertAt 2 1 0)))) 512) :
    Pf Γ .bot (9*T) := by
  apply pad (withRows (d:=8*T) i (σ 1) (σ 0) ?_) (by decide)
  intro m Δ h j W κ L b M c t A k pr un a
  have l := law k pr un (carry j lg) (carry j lp) a
  have D := ((checks Ω).data.map i).map j
  exact reject (h ∘ σ) D (carryValid j v) (carryTr j no) a l

/-- Introduce both live parameters before constructing the witness.
The outer validity hypothesis is included in the refining condition. -/
theorem derive (law : LiveRule) (Ω : List (HF.Formula 1)) :
    AtEach (site Ω) progressSite adjoinF (24*T) := by
  intro m Δ f i q _
  apply pad (forallI (d:=9*T+16) (u:=.all (ex (insertAt 2 1 0))) (by decide +kernel) ?_)
    (by decide)
  intro r Λ k j g lg
  apply forallI (d:=9*T+10) (u:=ex (insertAt 2 1 0)) (by decide +kernel)
  intro s Ξ h z p lp
  apply belowI (d:=9*T) (a:=.all (N (insertAt 2 1 0))) (b:=.bot) (by decide +kernel)
  intro l Θ u y t v _ no
  let τ : Fin 2 → Fin l := u ∘ Fin.cases p (h ∘ Fin.cases g (k ∘ Fin.elim0))
  unfold Force.tr
  exact refute law (comp (comp i j) (comp z y)) τ (carry (comp z y) lg) (carry y lp) v no

end Adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRows
section



/-! # Two hereditary clauses for every row of a name

Open a certificate of x at the given height b, then its clean family.
Apply the family law to the given entry of x. The carrier in that proof
and the site carrier are both described by carrierF at b, so a singleton
label lies in the latter as well. NameChild.ofEntry separately gives
liveness of the child using the same certificate and the level bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renCarrier NameChild.atName
  from Hub.CodeFamilyCleanValue
open private Order.spec from Hub.CodeSetOrderPairs

def label (C c : Fin n) : HF.Formula n :=
  .all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ))

private theorem fromFamily (h : Hit Γ (NameChild.family x C) 24) (j : Pf Γ (entry x y c) 0) :
    Pf Γ (label C c) 104 := by
  let P := andF (.mem x.succ 0) (NameChild.clean C.succ 0)
  have l := (h.opened.right.atSlot x.succ).ap h.opened.left.pf
  have r := (l.atSlot y.succ).atSlot c.succ
  have u : Pf (P :: Γ.map (rename Fin.succ)) (entry x.succ y.succ c.succ) 0 :=
    carry (Order.added P Γ) j
  exact h.elim (e:=56) (done (r.ap u).right.pf) (of_decide_eq_true rfl)

private theorem sameLabels (h : Pf Γ (label u c) 104)
    (a : Pf Γ (Order.describes carrierF u b) 24)
    (k : Pf Γ (Order.describes carrierF C b) 0) : Pf Γ (label C c) 162 := by
  let D := doubleton 0 0 c.succ
  have i := Order.added D Γ
  have l : Pf (D :: Γ.map (rename Fin.succ)) (.mem 0 u.succ) 107 :=
    ap (Order.extra D (h.fresh.enlarge (of_decide_eq_true rfl) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have r : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have a' := carry i a
  have k' := carry i k
  rw [← show NameChild.carrier u b = Order.describes carrierF u b from rfl,NameChild.renCarrier] at a'
  rw [← show NameChild.carrier C b = Order.describes carrierF C b from rfl,NameChild.renCarrier] at k'
  have left := (Order.spec (C:=u.succ) (s:=b.succ) (pad a' (by decide)) 0 r).1
  have right := (Order.spec (C:=C.succ) (s:=b.succ) (pad k' (by decide)) 0 r).2
  exact (ap right (ap left l)).impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem oldRow (a : FamilySite.Data Γ w W κ L b M)
    (m : Pf Γ (named w x) 512) (j : Pf Γ (entry x y c) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y c) (2^100+4124) := by
  have known := NameChild.ofEntry a.high.ground (Order.Compose.ordOfReg a.high.reg)
    a.names m (pad j (by decide))
  have h := ((NameChild.atName a.names x).left.ap m).right
  let P := andF (NameChild.carrier 0 b.succ) (NameChild.family x.succ 0)
  have i := Order.added P Γ
  have l := fromFamily (y:=y.succ) (c:=c.succ) h.opened.right (carry i j)
  have t := sameLabels (b:=b.succ) l h.opened.left.pf (a.map i).carrier
  have v : Pf Γ (label w.carrier c) 585 :=
    h.elim (e:=162) (done t) (of_decide_eq_true rfl)
  exact known.andI v (of_decide_eq_true rfl)

/-- The two conditions needed for a new set A. The old name domain
itself need not belong to the final level. -/
def Rows (Γ : List (HF.Formula n)) (w : Site n) (A : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y c, Pf Δ (entry (f A) y c) 0 →
      Pf Δ (Family.entryClauses (f w.carrier) (f w.names) y c) (2^140)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveTable
section


/-! # A functional two-row table for regularity

The doubleton consists of ordered pairs with keys x,y and outputs α,β.
Since the keys differ, two entries with the same key must select the
same row. The outputs need not be distinct.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Force (N)
open Order.Compose
open Atoms.Equation (openOne makeSet)
variable {α β i j k h R U x' y' : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

structure Table (Γ : List (HF.Formula n)) (x y α β u v R : Fin n) : Prop where
  eq : Order.EqEnv Γ
  different : Pf Γ (N (.eq x y)) 512
  first : Pf Γ (opair x α u) 0
  second : Pf Γ (opair y β v) 0
  both : Pf Γ (doubleton u v R) 0

theorem Table.map (a : Table Γ x y α β u v R) (i : Force.extend f Γ Δ) :
    Table Δ (f x) (f y) (f α) (f β) (f u) (f v) (f R) :=
  ⟨a.eq.map i,carry i a.different,carry i a.first,carry i a.second,carry i a.both⟩

def row (x α i j : Fin n) := andF (.eq x i) (.eq α j)
def choices (x y α β i j : Fin n) := orF (row x α i j) (row y β i j)

theorem tableRow (E : Order.EqEnv Γ) (l : Pf Γ (opair x α u) 0)
    (r : Pf Γ (opair i j k) 24) (h : Pf Γ (.eq k u) 0) :
    Pf Γ (row x α i j) 1048 := by
  obtain ⟨a,b⟩ := Atoms.Equation.comparePairs E (pad l (by decide)) (pad r (by decide)) h
  exact a.andI b (of_decide_eq_true rfl)

theorem Table.read (a : Table Γ x y α β u v R) (h : Pf Γ (entry R i j) 0) :
    Pf Γ (choices x y α β i j) 1132 := by
  let P := andF (opair i.succ j.succ 0) (.mem 0 R.succ)
  have b := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have t := a.map (Order.added P Γ)
  have l := Order.doubletonOut (pad t.both (by decide)) b.opened.right.pf
  let I := HF.Formula.eq 0 u.succ
  let J := HF.Formula.eq 0 v.succ
  let p := row x.succ α.succ i.succ j.succ
  let q := row y.succ β.succ i.succ j.succ
  have s := tableRow (t.eq.push I) (Order.extra I t.first)
    (Order.extra I b.opened.left.pf) (get List.mem_cons_self)
  have r := tableRow (t.eq.push J) (Order.extra J t.second)
    (Order.extra J b.opened.left.pf) (get List.mem_cons_self)
  let Δ := P :: Γ.map (rename Fin.succ)
  have pos : Pf (I :: Δ) (orF p q) 1064 := by
    have no : Pf (N p :: I :: Δ) (N p) 0 := get List.mem_cons_self
    have bad := ap no (Order.extra (N p) s)
    exact (Order.extra (N q) bad).impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have neg : Pf (J :: Δ) (orF p q) 1050 :=
    (Order.extra (N p) r).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have split := Graph.casesOr (Hit.mk l (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) pos neg
  exact b.elim (e:=1084) (done split) (of_decide_eq_true rfl)

private theorem same (E : Order.EqEnv Γ)
    (l : Pf Γ (row x α i j) 0) (r : Pf Γ (row x α i k) 0) :
    Pf Γ (.eq j k) 37 :=
  E.trans (E.symm (l.right (of_decide_eq_true rfl))) (r.right (of_decide_eq_true rfl))

private theorem mixed (E : Order.EqEnv Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (row x α i j) 0) (r : Pf Γ (row y β i k) 0) :
    Pf Γ .bot 513 :=
  ap ne (E.trans (l.left (of_decide_eq_true rfl)) (E.symm (r.left (of_decide_eq_true rfl))))

private theorem choose (E : Order.EqEnv Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (choices x y α β i j) 1132) (r : Pf Γ (choices x y α β i k) 1132) :
    Pf Γ (.eq j k) 1172 := by
  let a := row x α i j
  let b := row y β i j
  let c := row x α i k
  let d := row y β i k
  have ll : Pf (c :: a :: Γ) (.eq j k) 37 :=
    same ((E.push a).push c) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have rr : Pf (d :: b :: Γ) (.eq j k) 37 :=
    same ((E.push b).push d) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have lr : Pf (d :: a :: Γ) .bot 513 :=
    mixed ((E.push a).push d) (Order.extra d (Order.extra a ne))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have rl : Pf (c :: b :: Γ) .bot 513 :=
    mixed ((E.push b).push c) (Order.extra c (Order.extra b ne))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  let q := N (.eq j k)
  have lr' : Pf (d :: a :: Γ) (.eq j k) 523 :=
    (Order.extra q lr).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  have rl' : Pf (c :: b :: Γ) (.eq j k) 523 :=
    (Order.extra q rl).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  have right := Hit.mk r (of_decide_eq_true rfl)
  exact Graph.casesOr (Hit.mk l (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (Graph.casesOr (right.under a) (of_decide_eq_true rfl) ll lr')
    (Graph.casesOr (right.under b) (of_decide_eq_true rfl) rl' rr)

theorem Table.func (a : Table Γ x y α β u v R) : Pf Γ (functional R) 1188 := by
  let P := entry R.succ.succ.succ 2 1
  let Q := entry R.succ.succ.succ 2 0
  let Δ := Q :: P :: ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  have p : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have q : Force.extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have r : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) Δ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have t := a.map (comp p (comp q r))
  have l := t.read (i:=2) (j:=1) (get (.tail _ List.mem_cons_self))
  have z := t.read (i:=2) (j:=0) (get List.mem_cons_self)
  have h := choose t.eq t.different l z
  apply h.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,AddSeed.entryDepth,K]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular
section


/-! # Using regularity for a common bound on two indices

Use the last conjunct of regularity at κ ∈ b. The keys are given as
members of the κ level, so they belong to the level supplied by that
conjunct irrespective of the choice of witness. Reading both rows of
the table at the same bound proves α,β ∈ h ∈ b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Force (N)
open Order.Compose
open Atoms.Equation (openOne makeSet)
variable {α β i j k h R U x' y' : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

open GraphKit.Orders (regular regularF boundF)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

def bound (R U b : Fin n) := rename (three R U b) boundF
def test (U b : Fin n) := HF.Formula.all ((functional 0).imp (bound 0 U.succ b.succ))
def request (κ b : Fin n) := ex (andF (level κ.succ 0) (test 0 b.succ))
def common (α β b : Fin n) :=
  ex (andF (.mem 0 b.succ) (andF (.mem α.succ 0) (.mem β.succ 0)))

theorem requestOf (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24) :
    Hit Γ (request κ b) 99 := by
  have r := Hit.mk a.reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot κ
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  exact p.ap lt

theorem tableBound (t : Table Γ x y α β u v R) (s : Hit Γ (test U b) 24) :
    Hit Γ (bound R U b) 1189 := by
  have q := s.atSlot R
  rw [rename,bound,Line.rename_comp,SetArithmetic.three_map] at q
  exact q.ap t.func

def clause (R U b h : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 U.succ.succ)
    (.imp (.mem 0 b.succ.succ) (.imp (entry R.succ.succ 1 0) (.mem 0 h.succ.succ)))))

theorem atEntry (s : Hit Γ (clause R U b h) 24)
    (i : Pf Γ (.mem x U) (2^123)) (j : Pf Γ (.mem α b) 24)
    (e : Pf Γ (entry R x α) 116) : Pf Γ (.mem α h) (2^123+3) := by
  have q := ((s.atSlot x).atSlot α).ap i
  exact ((q.ap j).ap e).pf

theorem Table.common (t : Table Γ x y α β u v R) (s : Hit Γ (test U b) 24)
    (l : Pf Γ (.mem x U) (2^123)) (r : Pf Γ (.mem y U) (2^123))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (Live.common α β b) (2^123+111) := by
  have a : Hit Γ (ex (andF (.mem 0 b.succ) (clause R.succ U.succ b.succ 0))) 1189 :=
    tableBound t s
  let P := andF (.mem 0 b.succ) (clause R.succ U.succ b.succ 0)
  have k := Order.added P Γ
  have tl := Graph.entryIntro t.first (t.eq.leftMem (pad t.both (by decide)))
  have tr := Graph.entryIntro t.second (t.eq.rightMem (pad t.both (by decide)))
  have p := atEntry (x:=x.succ) (α:=α.succ) a.opened.right
    (carry k l) (carry k i) (carry k tl)
  have q := atEntry (x:=y.succ) (α:=β.succ) a.opened.right
    (carry k r) (carry k j) (carry k tr)
  have e := a.opened.left.pf.andI (p.andI q (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  refine a.elim (p:=Live.common α β b) (e:=2^123+63) ?_ (of_decide_eq_true rfl)
  change Goal _ (Live.common α.succ β.succ b.succ) _
  apply Goal.witness (P:=andF (.mem 0 b.succ.succ) (andF (.mem α.succ.succ 0)
    (.mem β.succ.succ 0))) 0
  exact done e

theorem Table.boundBoth (t : Table Γ x y α β u v R)
    (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24)
    (l : Pf Γ (inLevelF x κ) (2^122)) (r : Pf Γ (inLevelF y κ) (2^122))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (Live.common α β b) (2^123+159) := by
  have req := requestOf a lt
  let P := andF (level κ.succ 0) (test 0 b.succ)
  have k := Order.added P Γ
  have un := ((a.below lt).map k).unif
  have left := memOfIn un req.opened.left.pf (Rank.carryIn k l)
  have right := memOfIn un req.opened.left.pf (Rank.carryIn k r)
  have c := (t.map k).common req.opened.right (pad left (by decide)) (pad right (by decide))
    (carry k i) (carry k j)
  exact req.elim (p:=Live.common α β b) (e:=2^123+111) (done c) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveCommon
section


/-! # Constructing the finite witness for regularity

Use the given empty set and its ordered pair with itself for the two
keys. Both are in the lower level by tag closure. The outer doubleton
of the ordered pair has a member, so the keys are distinct.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Force (N)
open Order.Compose
open Atoms.Equation (openOne makeSet)
variable {α β i j k h R U x' y' : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

theorem twoKeys (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24)
    (pair : Order.pairLaw n ∈ Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (inLevelF x κ) (2^122)) (r : Pf Γ (inLevelF y κ) (2^122))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (common α β b) (2^123+303) := by
  refine openOne (q:=common α β b) (e:=2^123+255) (Order.makePairs pair x α)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ s u
  refine openOne (q:=common α.succ β.succ b.succ) (e:=2^123+207)
    (Order.makePairs (Graph.carryPair s pair) y.succ β.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Λ t v
  refine openOne (q:=common α.succ.succ β.succ.succ b.succ.succ) (e:=2^123+159)
    (makeSet (Graph.carryPair (comp s t) pair) 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ z R
  let f := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have k := comp s (comp t z)
  have table : Table Θ (f x) (f y) (f α) (f β) 2 1 0 :=
    ⟨a.ground.equality.map k,carry k ne,carry (comp t z) u,carry z v,R⟩
  exact table.boundBoth (κ:=f κ) (a.map k) (carry k lt) (Rank.carryIn k l) (Rank.carryIn k r)
    (carry k i) (carry k j)

private theorem distinct (E : Order.EqEnv Γ) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (opair c c y) 0) : Pf Γ (N (.eq c y)) 512 := by
  let P := andF (doubleton c.succ.succ c.succ.succ 1)
    (andF (doubleton c.succ.succ c.succ.succ 0) (doubleton 1 0 y.succ.succ))
  have p : Hit Γ (ex (ex P)) 0 := ⟨o,of_decide_eq_true rfl⟩
  have k := comp (Order.added (ex P) Γ) (Order.added P _)
  have m := (E.map k).leftMem p.opened.opened.right.right.pf
  let q := HF.Formula.eq c.succ.succ y.succ.succ
  have z : Pf _ (empty c.succ.succ) 0 := carry k e
  have no : Pf _ (N (.mem 1 c.succ.succ)) 2 :=
    (z.allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (Order.extra q no)
    (((E.map k).push q).back (get List.mem_cons_self) (Order.extra q m))
  have h := bad.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl : price (N q) ≤ K)) le_rfl
  apply pad (d:=180) _ (by decide)
  exact p.elim (p:=N (.eq c y)) (e:=132)
    (p.opened.elim (p:=N (.eq c.succ y.succ)) (e:=84) (done h)) (of_decide_eq_true rfl)

theorem boundTwo (a : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty c) 0)
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (common α β b) (2^123+351) := by
  refine openOne (q:=common α β b) (e:=2^123+303) (Order.makePairs pair c c)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f o
  have k := a.map f
  have l := k.low
  have z : Pf Δ (empty c.succ) 0 := carry f e
  have rr := CheckRank.emptyIn l.ground l.reg l.lev (pad z (by decide))
  have tt := Graph.tagIntro (y:=c.succ) (t:=0) z o
  have r := CheckRank.tagIn l.ground (pad l.reg (by decide)) (pad l.lev (by decide))
    rr (pad tt (by decide))
  exact twoKeys k.high k.rise (Graph.carryPair f pair)
    (distinct (y:=0) l.ground.equality z o)
    (pad (inOfMem l.lev rr) (by decide)) (pad (inOfMem l.lev r) (by decide))
    (carry f i) (carry f j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean
section


/-! # Extending the whole name domain to certify a new name

For a set A satisfying Rows take S = N ∪ {A}. Entries of old members
of S already satisfy the two clauses by oldRow. For A use Rows. The
family S itself does not require a rank bound, only the set A does.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Hub.CodeFamilyCleanValue
open private Line.rename_and from Hub.ClassCost

theorem Rows.map (a : Rows Γ w A) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f A) := fun j => a (comp i j)

private theorem changeParent (E : Order.EqEnv Γ) (j : Pf Γ (entry z y c) 0)
    (m : Pf Γ (.eq z A) 0) : Pf Γ (entry A y c) 400 := by
  have k : ∀ i, Pf Γ (.eq (three z y c i) (three A y c i)) 2 :=
    Fin.cases (pad m (by decide)) (Fin.cases (E.refl y)
      (Fin.cases (E.refl c) (fun i => i.elim0)))
  have q := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three z y c) (three A y c) k
  rw [Graph.entryEq,Graph.entryEq,AddSeed.entryDepth] at q
  exact pad (ap q j) (by decide)

private theorem inFamily (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) (m : Pf Γ (.mem z S) 0)
    (j : Pf Γ (entry z y c) 0) : Pf Γ (Family.entryClauses w.carrier S y c) (2^140+495) := by
  let i := Force.addContext Γ (named w z)
  have l := oldRow (x:=z) (y:=y) (c:=c) (a.map i) (get List.mem_cons_self) (Order.extra _ j)
  let P := HF.Formula.eq z A
  let Q := entry A y c
  have b₀ := changeParent (A:=A) (a.high.ground.equality.push P)
    (Order.extra P j) (get List.mem_cons_self)
  let k : Force.extend id Γ (Q :: P :: Γ) :=
    Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have r := (rows k y c (get List.mem_cons_self)).inlineProof b₀
  have q : Pf Γ (Family.entryClauses w.carrier w.names y c) (2^140+420) :=
    Graph.casesOr ((Graph.atAdjoin aj z).left.ap m) (of_decide_eq_true rfl) l r
  have v := Graph.oldMember aj (q.left (of_decide_eq_true rfl))
  exact v.andI (q.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem clean (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) :
    Pf Γ (NameChild.clean w.carrier S) (2^140+511) := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := inFamily (a.map f) (rows.map f) (Graph.mapAdjoin f aj)
    m (y:=1) (c:=0) (get List.mem_cons_self)
  have goal : Goal Γ (NameChild.clean w.carrier S) (2^140+511) :=
    (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

theorem certified (a : FamilySite.Data Γ w W κ L b M) (rows : Rows Γ w A)
    (aj : Pf Γ (Graph.adjoin w.names A S) 0) (rank : Pf Γ (.mem A M) (2^140)) :
    Pf Γ (named w A) (2^140+608) := by
  have l := Order.Compose.inOfMem a.high.lev rank
  have h := (NameChild.atName a.names A).right
  have mem := Graph.newMember a.high.ground.equality aj
  have cl := clean a rows aj
  have fam : Goal Γ (NameChild.family A w.carrier) (2^140+547) := by
    refine Goal.witness (P:=andF (.mem A.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done mem).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified A b) (2^140+583) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 b.succ) (NameChild.family A.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.carrier).leftRight fam
  have ok := ((done l).leftRight witness) h.assume.size
  exact ap h.pf ok

theorem ofRows (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (rows : Rows Γ w A) (rank : Pf Γ (.mem A M) (2^140)) :
    Pf Γ (named w A) (2^142) := by
  let P := Graph.adjoin w.names.succ A.succ 0
  let i := Order.added P Γ
  have adj : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := certified (a.map i) (rows.map i) adj (carry i rank)
  have e := Graph.adjoinExists a.high.ground.equality pair unions w.names A
  exact pad (e.exE (q:=named w A) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLiveAdjoin
section



/-! # The hereditary clauses for the tagged adjunction

Open the ordered pair in an entry of A. Its membership is inherited
from g or it equals the displayed pair. In the first case rebuild the
entry in g, in the second compare the coordinates and use emptiness
of the new label.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private Family.compareAtPair from Hub.CodeFamilyCleanValue

private theorem oldPair (a : FamilySite.Data Γ w W κ L b M) (lg : Pf Γ (named w g) 512)
    (o : Pf Γ (VonNeumannArithmetic.ordered y r u) 24) (m : Pf Γ (.mem u g) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) (2^100+4184) := by
  let P := entry g y r
  have i := Force.addContext Γ P
  have j := oldRow (x:=g) (y:=y) (c:=r) (a.map i) (Order.extra P lg)
    (get List.mem_cons_self)
  exact j.inlineProof (Graph.entryIntro o m)

theorem newPair (E : Order.EqEnv Γ) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (q : Pf Γ (VonNeumannArithmetic.ordered y r u) 24) (h : Pf Γ (.eq u t) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) 1584 := by
  let P := named w p
  let Q := VonNeumannArithmetic.ordered y r t
  have j : Pf (Q :: P :: Γ) (Family.entryClauses w.carrier w.names y r) 672 :=
    Family.compareAtPair (u:=p) (a:=c) (t:=t) (y:=y) (c:=r)
      ((E.push P).push Q) w.carrier (get (.tail _ List.mem_cons_self))
      (pad (Order.extra Q (Order.extra P e)) (by decide))
      (pad (Order.extra Q (Order.extra P o)) (by decide)) (get List.mem_cons_self)
  exact (j.inlineProof (Order.extra P (Graph.changePair E q h))).inlineProof lp

private theorem onePair (a : FamilySite.Data Γ w W κ L b M)
    (lg : Pf Γ (named w g) 512) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (aj : Pf Γ (Graph.adjoin g t A) 0) (q : Pf Γ (VonNeumannArithmetic.ordered y r u) 24)
    (m : Pf Γ (.mem u A) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) (2^100+4204) := by
  let i := Force.addContext Γ (.mem u g)
  let j := Force.addContext Γ (.eq u t)
  have l := oldPair (g:=g) (u:=u) (a.map i) (carry i lg)
    (y:=y) (r:=r) (carry i q) (get List.mem_cons_self)
  have h := newPair (a.high.ground.equality.map j) (Order.extra _ lp) (Order.extra _ e)
    (Order.extra _ o) (Order.extra _ q) (get List.mem_cons_self)
  exact Graph.casesOr ((Graph.atAdjoin aj u).left.ap m) (of_decide_eq_true rfl) l h

theorem adjoinRows (a : FamilySite.Data Γ w W κ L b M)
    (lg : Pf Γ (named w g) 512) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Rows Γ w A := by
  intro m Δ f i y r h
  let P := andF (VonNeumannArithmetic.ordered y.succ r.succ 0) (.mem 0 (f A).succ)
  have q := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have j := Order.added P Δ
  have k := comp i j
  have yes := onePair (g:=(Fin.succ ∘ f) g) (p:=(Fin.succ ∘ f) p) (c:=(Fin.succ ∘ f) c) (t:=(Fin.succ ∘ f) t)
    (u:=0) (y:=y.succ) (r:=r.succ) (a.map k) (carry k lg) (carry k lp)
    (carry k e) (carry k o) (Graph.mapAdjoin (f:=Fin.succ ∘ f) k aj) q.opened.left.pf q.opened.right.pf
  exact pad (q.elim (e:=2^100+4204) (done yes) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLiveAdjoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLive
section




/-! # A live name for adjunction

First place g and the tagged pair in the high level M. Bound their
members separately, then apply the two-key consequence of regularity
to put both sets at a single level h below b. Every member of A lies
there. The hereditary proof is independent of these bounds.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Force (N)
open Order.Compose
open Atoms.Equation (openOne makeSet)
variable {α β i j k h R U x' y' : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

open private NameChild.atName from Hub.CodeFamilyCleanValue

theorem atBound (a : CheckRank.Frame Γ b M)
    (hb : Pf Γ (.mem h b) 24) (i : Pf Γ (.mem α h) 48) (j : Pf Γ (.mem β h) 48)
    (l : Pf Γ (bounded g α) 24) (r : Pf Γ (bounded t β) 24)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^100+1684) := by
  have s := a.below hb
  have u := fromLower s.ground s.ordinal s.existsLevel (lowerOfBound i l)
  have v := fromLower s.ground s.ordinal s.existsLevel (lowerOfBound j r)
  exact a.into hb (CheckRank.adjoinBound s v u (pad aj (by decide)))

theorem underIndices (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty c) 0) (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24)
    (l : Pf Γ (bounded g α) 24) (r : Pf Γ (bounded t β) 24)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^123+399) := by
  let P := andF (.mem 0 b.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have h := Hit.mk (boundTwo a pair e i j) (of_decide_eq_true rfl)
  have f := Order.added P Γ
  have left := carry f l
  have right := carry f r
  rw [renBounded] at left right
  have q := atBound (a.map f).high h.opened.left.pf h.opened.right.left.pf
    h.opened.right.right.pf left right (Graph.mapAdjoin f aj)
  exact h.elim (p:=.mem A M) (e:=2^100+1684) (done q) (of_decide_eq_true rfl)

theorem bothRanks (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem g M) (2^122)) (r : Pf Γ (.mem t M) (2^122))
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^140) := by
  let P := andF (.mem 0 b.succ) (bounded g.succ 0)
  let Q := andF (.mem 0 b.succ.succ) (bounded t.succ.succ 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := comp i j
  have hl := (a.high.values.character g).left.ap l
  have hr := ((a.map i).high.values.character t.succ).left.ap (carry i r)
  have l' := carry j hl.opened.right.pf
  rw [renBounded] at l'
  have p := underIndices (c:=c.succ.succ) (a.map k) (Graph.carryPair k pair)
    (carry k e) (carry j hl.opened.left.pf) hr.opened.left.pf
    l' hr.opened.right.pf (Graph.mapAdjoin (f:=Fin.succ ∘ Fin.succ) k aj)
  have step := hr.elim (p:=.mem A.succ M.succ) (e:=2^123+399)
    (done p) (of_decide_eq_true rfl)
  refine pad (d:=2^123+495) (hl.elim (p:=.mem A M) (e:=2^123+447)
    ?_ (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact done (pad step (by decide))

theorem toHigh (a : FamilySite.Data Γ w W κ L b M) (l : Pf Γ (named w g) 512) :
    Pf Γ (.mem g M) (2^100+133) :=
  memOfIn (a.high.ground.uniformAt (ordOfReg a.high.reg)) a.high.lev
    ((NameChild.atName a.names g).left.ap l).left.pf

theorem adjoin (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (lg : Pf Γ (named w g) 512)
    (lp : Pf Γ (named w p) 512) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (opair p c t) 0) (aj : Pf Γ (Graph.adjoin g t A) 0) :
    Pf Γ (named w A) (2^142) := by
  have l := toHigh a lg
  have p' := toHigh a lp
  have j := CheckRank.tagIn a.high.ground (pad a.high.reg (by decide))
    (pad a.high.lev (by decide)) p' (pad (Graph.tagIntro e o) (by decide))
  have rank := bothRanks a pair e (pad l (by decide)) (pad j (by decide)) aj
  exact ofRows a pair unions (adjoinRows a lg lp e o aj) rank

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoin
section



/-! # Forced adjunction at every operation site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open LaverWA0
open Force

theorem adjoinAt (Ω : List (HF.Formula 1)) :
    AtEach (site Ω) progressSite adjoinF (24*T) := by
  apply Adjoin.derive
  intro n Γ w W κ L b M g p c t A data pr un lg lp rows
  exact Live.adjoin data pr un lg lp rows.zero rows.pair rows.adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSelect
section


/-! # From an active-child filter to forced separation

The two implications of the membership test share a dense refinement.
Only at the refinement do we know which actual child represents the
queried name. Equality transports the full predicate, including binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {f : Fin n → Fin m}

/- Moving the predicate through a refinement costs at most nine steps
per connective. Stability costs at most eighty. The same bounds also
apply to the local denials used in descent by symmetry. -/
section
variable {r e : Nat} {σ : Fin r → Fin n} {P u : HF.Formula r}

theorem stableAt (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (a : Pf Γ (tr w p σ (N (N P))) d) :
    Pf Γ (tr w p σ P) (max d T + 801000) := by
  have h : depth (N (N P)) ≤ B+4 := by simp only [depth,B]; omega
  have i : depth P ≤ B := s.trans (by decide)
  apply pad (feed (σ:=σ) L (pad v (by decide)) h (i.trans (by omega)) a
    (fun laws live test => Force.stable laws live i test)) (by omega)

theorem conflictAt (sm : depth u ≤ 10000) (v : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) d) (no : Pf Γ (tr w p σ (N u)) 512)
    (h : Pf Γ (tr w q σ u) e) :
    Pf Γ .bot (max (max d e) 512+5) := by
  have cap : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have step := Force.mp (a:=u) (b:=.bot) (e:=max (max d e) 512) cap no
    (pad v (by omega)) (pad l (by omega)) (pad h (by omega))
  exact pad step (by omega)

end

attribute [local irreducible] Force.tr
variable {σ : Fin 4 → Fin n} {P : HF.Formula 5}

def At (w : Site n) (p x : Fin n) (σ : Fin 4 → Fin n) (P : HF.Formula 5) :=
  tr w p (Fin.cases x σ) P

structure Filtered (Γ : List (HF.Formula n)) (w : Site n) (y h : Fin n)
    (σ : Fin 4 → Fin n) (P : HF.Formula 5) : Prop where
  extract : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ r t, Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f h)) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f y)) (12*T) ∧
    Pf Δ (At (w.map f) r t (f ∘ σ) P) (12*T)
  accept : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ r t, Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f y)) 512 →
    Pf Δ (At (w.map f) r t (f ∘ σ) P) (36*T) →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f h)) (42*T)

theorem Filtered.map (a : Filtered Γ w y h σ P) (i : Force.extend f Γ Δ) :
    Filtered Δ (w.map f) (f y) (f h) (f ∘ σ) P :=
  ⟨fun j => a.extract (comp i j), fun j => a.accept (comp i j)⟩

abbrev Live (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin 4 → Fin n) :=
  ∀ i, Pf Γ (named w (σ i)) 512

theorem liveMap (l : Live Γ w σ) (i : Force.extend f Γ Δ) :
    Live Δ (w.map f) (f ∘ σ) := fun t => Foundation.carryName i (l t)

theorem substitute (A : Foundation.Data Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) (T+64)) (ny : Pf Γ (named w y) (T+64))
    (e : Pf Γ (eqAt w p x y) T) (u : Pf Γ (At w p x σ P) (12*T)) :
    Pf Γ (At w p y σ P) (34*T) := by
  have v' := pad v (show 512 ≤ T+64 by decide)
  have E : Congruence Γ w := A.congruence
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x σ i)) (T+64) :=
    Fin.cases nx (fun i => pad (l i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y σ i)) (T+64) :=
    Fin.cases ny (fun i => pad (l i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w p (Fin.cases x σ i) (Fin.cases y σ i)) (2^248) :=
    Fin.cases (pad e (by decide)) (fun i => Congruence.refl E v' (pad (l i) (by decide)))
  have a := Congruence.relate E v' l₀ l₁ e'
  have b := a.transfer A.order E le_rfl v' (s.trans (by decide))
  exact pad (ap b u) (by unfold T; omega)

theorem carryAt (i : Force.extend f Γ Δ) (a : Pf Γ (At w p x σ P) d) :
    Pf Δ (At (w.map f) (f p) (f x) (f ∘ σ) P) d := by
  have b := carryTr i a
  rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at b
  exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSelect
