import Hub.ForcingMeasureSeed
import Hub.CodeSetOrderPairs
import Hub.CodeSitePowerShortCandidate
import Hub.CodeSitePureInduction
import Hub.CodeSiteRankCollection
import Hub.CodeFamilyCleanValue
import Hub.CodeSiteRankUnionProjectionRow
import Hub.ForcingCheckLowRules
import Hub.CodeDecideChecks
import Two.Theory
import Hub.CodeSiteRankOmegaRules
import Hub.CodeFamilyCheckFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSimplify
section



/-! # Reflection from a single missed empty set

Take a fixed empty z missed by the trace. A hit on A ⊆ D puts A in M by
the defining equation. If A is uninhabited, extensionality gives A = z.
Transporting membership in M and using the equation again forces a hit on z.
This uses no assumption of functionality for the trace.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset notF both)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Order.AtRank (extra)
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {M D J s z a : Fin n}

def missEmpty (J s : Fin n) : HF.Formula n :=
  ex (andF (empty 0) (notF (hit J.succ s.succ 0)))

private theorem depthEmpty (a : Fin n) : depth (empty a) = 2 := of_decide_eq_true rfl

theorem missEmptyDepth (J s : Fin n) : depth (missEmpty J s) ≤ 512 := by
  simp only [missEmpty,depth_ex,depth_and,depthEmpty]
  measure_bound

theorem mapMissEmpty (f : Fin n → Fin m) (J s : Fin n) :
    rename f (missEmpty J s) = missEmpty (f J) (f s) := by
  simp only [missEmpty,Line.rename_ex,Line.rename_and,notF,rename,mapHit]
  rfl

private theorem emptyStep (h : Pr Γ (empty a) 24) (z : Fin n) :
    Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) (.mem 0 z.succ)) 39 := by
  let x := HF.Formula.mem 0 a.succ
  let Δ := x :: Γ.map (rename Fin.succ)
  have y : Pr Δ x 0 := take List.mem_cons_self
  have no : Pr Δ (notF x) 26 := (h.fresh.weaken (fun _ i => .tail _ i)).enlarge
    (of_decide_eq_true rfl) le_rfl
  have bad := extra (notF (.mem 0 z.succ)) (ap no y)
  exact bad.impI.classical.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem emptyEqual (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ha : Pr Γ (empty a) 24) (hz : Pr Γ (empty z) 24) : Pr Γ (.eq a z) 68 := by
  have step := (emptyStep ha z).andI (emptyStep hz a) (of_decide_eq_true rfl)
  have same := (step.allI (Δ:=Γ)).enlarge (show _ ≤ R from of_decide_eq_true rfl) le_rfl
  have t : Pr Γ (.all (.all (.imp
      (.all (both (.mem 0 2) (.mem 0 1))) (.eq 1 0)))) 0 := take ext
  have x := specialize t a (of_decide_eq_true rfl)
  exact ap (specialize x z (of_decide_eq_true rfl)) same

private theorem definitionAt (d : Pr Γ (defines M D J s) 0) (a : Fin n) :
    Pr Γ (both (.mem a M) (andF (subset a D) (hit J s a))) 2 := by
  have i := specialize d a (by measure_bound)
  simp only [both,Line.rename_and,mapSub,mapHit,rename] at i
  exact i

private theorem missedOutside (d : Pr Γ (defines M D J s) 0)
    (miss : Pr Γ (notF (hit J s z)) 24) : Pr Γ (notF (.mem z M)) 54 := by
  let x := HF.Formula.mem z M
  have y : Pr (x :: Γ) x 0 := take List.mem_cons_self
  have test := (definitionAt d z).left (by measure_bound)
  have h := (ap (extra x test) y).right (by measure_bound)
  exact (ap (extra x miss) h).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem emptyConflict (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (hz : Pr Γ (empty z) 24)
    (miss : Pr Γ (notF (hit J s z)) 24)
    (ad : Pr Γ (subset a D) 0) (ha : Pr Γ (hit J s a) 0)
    (no : Pr Γ (notF (inhabited a)) 0) : Pr Γ .bot 80 := by
  have emptyA : Pr Γ (empty a) 24 := no.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have eq := emptyEqual ext emptyA hz
  have inside := ap ((definitionAt d a).right (by measure_bound)) (ad.andI ha (by measure_bound))
  have same := Order.AtRank.mem (by decide) e eq (Order.AtRank.refl (by decide) e M)
  exact ap (missedOutside d miss) (ap same inside)

private theorem mapDefinesF (f : Fin n → Fin m) (M D J s : Fin n) :
    rename f (defines M D J s) = defines (f M) (f D) (f J) (f s) := by
  simp only [defines,Line.rename_and,both,mapSub,mapHit,rename]
  rfl

/-- A single named empty witness suffices even before existential discharge. -/
theorem reflectsAtEmpty (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (hz : Pr Γ (empty z) 24)
    (miss : Pr Γ (notF (hit J s z)) 24) : Pr Γ (reflects D J s) 98 := by
  let Δ := notF (inhabited 0) :: hit J.succ s.succ 0 :: subset 0 D.succ ::
    Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have d' := move j d
  have miss' := move j miss
  rw [mapDefinesF] at d'
  rw [notF,rename,mapHit,rename] at miss'
  have bad := emptyConflict (Γ:=Δ) (a:=0) (z:=z.succ) (e.map j) (j _ ext) d' (move j hz) miss'
    (take (.tail _ (.tail _ List.mem_cons_self))) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  exact bad.impI.classical.impI.impI.allI.enlarge (by measure_bound) le_rfl

theorem reflectsOfEmpty (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (u : Pr Γ (missEmpty J s) 0) :
    Pr Γ (reflects D J s) 146 := by
  let f := andF (empty (0 : Fin (n+1))) (notF (hit J.succ s.succ 0))
  let Δ := f :: Γ.map (rename Fin.succ)
  have r : Pr Δ f 0 := take List.mem_cons_self
  have j : Force.extend Fin.succ Γ Δ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have d' := move j d
  rw [mapDefinesF] at d'
  have t := reflectsAtEmpty (z:=0) (e.map j) (j _ ext) d'
    (r.left (by simp only [price,depth_and,depthEmpty]; measure_bound))
    (r.right (by simp only [price,depth_and,depthEmpty]; measure_bound))
  apply u.exE (q:=reflects D J s) _ (by simp only [price,depth_ex,depth_and,depthEmpty]; measure_bound) (by measure_bound)
  simp only [reflects,inhabited,rename,mapSub,mapHit,Line.rename_ex]
  exact t

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSimplify

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureComparePure
section

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF beforeF progressiveF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open private Line.downF from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z t : Fin n}
private def previous (z x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (.imp (.mem 0 y.succ) (.mem 0 x.succ)))

open GraphKit (depth depth_rename depth_and)

local macro "compare_cost" : tactic =>
  `(tactic| (simp only [price, R, contrast, prior, previous, ordinalFormula, transitiveFormula,
    closed, reverseLaw, beforeF, progressiveF, inductionF, outer, inner,
    depth_rename, depth_and, depth]; decide))

private theorem included (o : Pr Γ (ordinalFormula y) 0) (a : Pr Γ (.mem z y) 0)
    (ih : Pr Γ (previous z x y) 0) : Pr Γ (subset z x) 37 := by
  let Δ := HF.Formula.mem 0 z.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mz : Pr Δ (.mem 0 z.succ) 0 := take List.mem_cons_self
  have my := trans (x:=y.succ) (y:=z.succ) (move i o) (move i a) mz
  have p := ap (specialize (move i ih) 0 (by compare_cost)) mz
  exact (ap p my).impI.allI.enlarge (by compare_cost) le_rfl

private theorem reverseInclusion (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (a : Pr Γ (ordinalFormula x) 0) (b : Pr Γ (ordinalFormula y) 0)
    (no : Pr Γ (.imp (.mem x y) .bot) 0) : Pr Γ (subset y x) 200 := by
  let Δ := (HF.Formula.mem 0 x.succ).imp .bot :: HF.Formula.mem 0 y.succ ::
    previous 0 x.succ y.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have outside : Pr Δ (.imp (.mem 0 x.succ) .bot) 0 := take List.mem_cons_self
  have member : Pr Δ (.mem 0 y.succ) 0 := take (.tail _ List.mem_cons_self)
  have old : Pr Δ (previous 0 x.succ y.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have oy : Pr Δ (ordinalFormula y.succ) 0 := move i b
  have oz := memberOrdinal oy member
  have l := included oy member old
  have r := contained (A.map i) (x:=x.succ) (z:=0) (move i h) (move i a) oz outside
  have same := fromSubsets (A.map i) l r
  have bad := ap (move i no) (transfer (A.map i) same member)
  have progress := bad.impI.classical.impI.impI.allI.enlarge (r:=R)
    (by compare_cost) le_rfl
  have ind : Pr Γ (.imp (.all ((previous 0 x.succ y.succ).imp
      (.imp (.mem 0 y.succ) (.mem 0 x.succ)))) (subset y x)) 4 :=
    ((A.ind.allE y).allE x).enlarge (r:=R) (of_decide_eq_true rfl) le_rfl
  exact pad (ap ind progress) (by decide)

private theorem atOrdinal (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (a : Pr Γ (ordinalFormula x) 0) : Pr Γ (.all ((ordinalFormula 0).imp
      (.imp ((HF.Formula.mem x.succ 0).imp .bot)
        (.imp ((HF.Formula.mem 0 x.succ).imp .bot) (.eq x.succ 0))))) 242 := by
  let Δ := (HF.Formula.mem 0 x.succ).imp .bot :: (HF.Formula.mem x.succ 0).imp .bot ::
    ordinalFormula 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have o : Pr Δ (ordinalFormula 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have n : Pr Δ (.imp (.mem x.succ 0) .bot) 0 := take (.tail _ List.mem_cons_self)
  have m : Pr Δ (.imp (.mem 0 x.succ) .bot) 0 := take List.mem_cons_self
  have ih : Pr Δ (prior x.succ) 0 := move i h
  have ox : Pr Δ (ordinalFormula x.succ) 0 := move i a
  have l := contained (A.map i) ih ox (pad o (by decide)) m
  have r := reverseInclusion (A.map i) ih ox o n
  exact (fromSubsets (A.map i) l r).impI.impI.impI.allI.enlarge
    (by compare_cost) (by decide)

private theorem progressAt (A : Logic Γ) (h : Pr Γ (prior x) 0) : Pr Γ (contrast x) 270 := by
  have r : Pr Γ (.imp (.mem x x) .bot) 30 := by
    have i := Force.addContext Γ (.mem x x)
    have t : Pr _ (contrast x) 3 :=
      ap (specialize (move i h) x (by compare_cost)) (take (d:=0) List.mem_cons_self)
    exact (ap (t.left (by compare_cost)) (take (d:=0) List.mem_cons_self)).impI.enlarge
      (by compare_cost) le_rfl
  have i := Force.addContext Γ (ordinalFormula x)
  have t := atOrdinal (A.map i) (x:=x) (move i h) (take (d:=0) List.mem_cons_self)
  exact pad (r.andI (t.impI.enlarge (by compare_cost) le_rfl)
    (by compare_cost)) (by decide)

theorem universal (A : Logic Γ) (h : Pr Γ (rename (two x y) (inductionF outer)) 0) :
    Pr Γ (.all (contrast 0)) 277 := by
  have i := Order.added (prior (0 : Fin (n+1))) Γ
  have t := progressAt (A.map i) (x:=0) (take (d:=0) List.mem_cons_self)
  exact ap h (t.impI.allI.enlarge (by compare_cost) le_rfl)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureComparePure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareTrace
section


/-! # Ordinals in a transitive set fixed by the graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)

def tests : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl,closed 7 Order.eqSymm,closed 7 Order.eqTrans,closed 7 Order.eqMem,
   closed 7 GroundMatrix.Equality.extF,closed 7 reverseLaw,rename (two 0 1) (inductionF outer),
   transitiveFormula 0,uncountableCardinal 1,.mem 1 2,low 0 1,.imp (.mem 1 0) (.eq 1 2)]

private theorem env : Logic tests :=
  ⟨⟨List.get_mem tests (0 : Fin 12),List.get_mem tests (1 : Fin 12),List.get_mem tests (2 : Fin 12),List.get_mem tests (3 : Fin 12)⟩,
    take (List.get_mem tests (4 : Fin 12)),take (List.get_mem tests (5 : Fin 12))⟩

theorem allCases : Pr tests (.all (contrast 0)) 277 :=
  universal (x:=0) (y:=1) env (take (List.get_mem tests (6 : Fin 12)))

private theorem outside : Pr tests (.imp (.mem 1 0) .bot) 310 := by
  have i := Force.addContext tests (.mem 1 0)
  have h : Pr tests (contrast 2) 279 := specialize allCases 2 (by decide)
  have m : Pr tests (.mem 1 2) 0 := take (List.get_mem tests (9 : Fin 12))
  have r : Pr tests (.imp (.mem 1 0) (.eq 1 2)) 0 := take (List.get_mem tests (11 : Fin 12))
  have e : Pr _ (.eq 1 2) 1 := ap (move i r) (take (d:=0) List.mem_cons_self)
  have own := transfer (env.map i) (z:=2) e (move i m)
  exact (ap (move i (h.left (by decide))) own).impI.enlarge (by decide) (by decide)

private theorem upper :
    Pr (ordinalFormula 0 :: tests.map (rename Fin.succ)) (.imp (.mem 0 1) (.mem 0 2)) 420 := by
  let Δ := (HF.Formula.mem (0 : Fin 8) 2).imp .bot :: HF.Formula.mem 0 1 ::
    ordinalFormula 0 :: tests.map (rename Fin.succ)
  have i : Force.extend Fin.succ tests Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have o : Pr Δ (ordinalFormula 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have m : Pr Δ (.mem 0 1) 0 := take (.tail _ List.mem_cons_self)
  have a : Pr Δ (.imp (.mem 0 2) .bot) 0 := take List.mem_cons_self
  have k : Pr tests (uncountableCardinal 1) 0 := take (List.get_mem tests (8 : Fin 12))
  have ok : Pr Δ (ordinalFormula 2) 24 := move i (k.left (by decide))
  have out : Pr Δ (.imp (.mem 2 1) .bot) 310 := move i outside
  have down : Pr tests (transitiveFormula 0) 0 := take (List.get_mem tests (7 : Fin 12))
  have edge : Pr Δ (.imp (.mem 2 0) (.mem 2 1)) 5 :=
    specialize (ap (specialize (move i down) 0 (by decide)) m) 2 (by decide)
  have b : Pr Δ (.imp (.mem 2 0) .bot) 313 := by
    have j := Force.addContext Δ (.mem 2 0)
    exact (ap (move j out) (ap (move j edge) (take (d:=0) List.mem_cons_self))).impI.enlarge
      (by decide) le_rfl
  have c : Pr Δ (contrast 0) 279 := specialize (move i allCases) 0 (by decide)
  have t := ap (c.right (by decide)) o
  have eq : Pr Δ (.eq 0 2) 314 := ap (ap (ap (specialize t 2 (by decide)) ok) a) b
  exact (ap out (transfer (env.map i) eq m)).impI.classical.impI.enlarge (by decide) (by decide)

theorem trace : Pr tests (ordinals 0 1) 512 := by
  have i := Order.added (ordinalFormula (0 : Fin 8)) tests
  have l : Pr tests (low 0 1) 0 := take (List.get_mem tests (10 : Fin 12))
  have t : Pr (ordinalFormula 0 :: tests.map (rename Fin.succ))
      (.imp (.mem 0 2) (.mem 0 1)) 2 := specialize (move i l) 0 (by decide)
  exact (upper.andI t (by decide)).impI.allI.enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareTrace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompare
section



/-! # The height of the lower listing at the common forcing condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Superhuge (uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open Force (Pf T Site tr Bundle)
open GraphKit (depth)
open Search.Reflection
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup
open Prepared.Bearing
open Pinned (targetSite)
open private Line.downF from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {ρ : Fin 7 → Fin n}
  {p W M : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

attribute [local irreducible] Force.tr

private theorem costTests : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem useClosed {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

theorem height (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (E : EqEnv Γ) (r : GroundRules.Ready Γ rules) (v : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (t : Pf Γ (tr w p ρ (transitiveFormula 0)) h)
    (card : Pf Γ (tr w p ρ (uncountableCardinal 1)) h)
    (edge : Pf Γ (tr w p ρ (.mem 1 2)) h)
    (lo : Pf Γ (tr w p ρ (low 0 1)) h)
    (fixedBelow : Pf Γ (tr w p ρ (.imp (.mem 1 0) (.eq 1 2))) h)
    (large : Foundation.D + 42 ≤ h) :
    Pf Γ (tr w p ρ (ordinals 0 1)) (h+10240) := by
  have eq : ForcedUnique.Equalities Γ w p h :=
    ForcedUnique.equalities A C v (le_trans (by decide) large)
  have b : Bundle.Ready Γ w p ρ tests h := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact useClosed eq.refl
    · exact useClosed eq.symm
    · exact useClosed eq.trans
    · exact useClosed eq.mem
    · exact useClosed eq.ext
    · exact Force.pad (innerAt A E r ρ p) large
    · exact Force.pad (outerAt A E r ρ p) (le_trans (by decide) large)
    · exact t
    · exact card
    · exact edge
    · exact lo
    · exact fixedBelow
  exact b.force trace le_rfl costTests A.order (le_trans (by decide) large)

private theorem transpose : Pr [Line.downF] (transitiveFormula 0) 18 := by
  let Δ := HF.Formula.mem (0 : Fin 3) 1 ::
    (HF.Formula.mem 0 1 :: [Line.downF].map (rename Fin.succ)).map (rename Fin.succ)
  have c : Pr Δ (.all (.all (.imp (.mem 1 4) (.imp (.mem 0 1) (.mem 0 4))))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have t : Pr Δ (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))) 4 :=
    specialize (specialize c 1 (by decide)) 0 (by decide)
  have x : Pr Δ (.mem 1 2) 0 := take (.tail _ List.mem_cons_self)
  have y : Pr Δ (.mem 0 1) 0 := take List.mem_cons_self
  exact (ap (ap t x) y).impI.allI.impI.allI.enlarge (by decide) le_rfl

open Order.Compose.Joint.Ordinals (headClosed)

theorem lowerAt (i : Force.extend α (HeadSite.expanded (target (site Ω))) Γ)
    (u : Listing.Universe Γ α (ρ 0) W M) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (2^251+360) := by
  have b : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => ρ 0) [Line.downF] (2^251) := by
    refine ⟨⟨fun q h => ?_⟩,Pinned.validAt i,fun _ => Force.pad u.name (by decide)⟩
    obtain rfl := List.mem_singleton.mp h
    exact Listing.transitivePart Ω i u
  have sm : ∀ q ∈ [Line.downF], depth q ≤ 2^220 := by
    intro q j
    obtain rfl := List.mem_singleton.mp j
    decide
  rw [show transitiveFormula (0 : Fin 7) = rename (fun _ => 0) (transitiveFormula (0 : Fin 1))
    from rfl, Force.trRename]
  exact b.force transpose le_rfl sm (Listing.basis i).order (by decide)

/-- Both ordinal premises of rankAtHeight, retaining the original head.
The two ground induction registrations are needed only in the input theory. -/
theorem heightAt (i : Force.extend α (HeadSite.expanded (target (site Ω))) Γ)
    (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω)
    (u : Listing.Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (Force.named (targetSite α) (ρ j)) T)
    (ck : Pf Γ (Force.checkAt (ρ 1) (α 6)) (318*T))
    (cl : Pf Γ (Force.checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T))
    (lo : Pf Γ (tr (targetSite α) (α 13) ρ (low 0 1)) (319*T))
    (fixedBelow : Pf Γ (tr (targetSite α) (α 13) ρ (.imp (.mem 1 0) (.eq 1 2))) (319*T)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (320*T) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T) := by
  have c := (headClosed (setupTheory (HeadSite.Five.initial (site Ω)))).map i
  have r : GroundRules.Ready Γ rules := fun a h =>
    c _ (setupKept (HeadSite.Five.keptInitial (retained (.tail _ (.tail _ (paid a h))))))
  have t := lowerAt (ρ:=ρ) i u
  have col := collectionInputs (Operation.base (full (Forward.Joint.augment (baseList (site Ω)))))
  have edge := cardEdgeAtHead ρ i col (Pinned.validAt i) ck cl
  exact ⟨Force.pad t (by decide), Force.pad
    (height (Listing.basis i) u.closure u.data.low.ground.equality r (Pinned.validAt i)
      names (Force.pad t (by decide)) card (Force.pad edge (by decide)) lo fixedBelow
        (by decide)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect
section



/-! # A functional trace with a fixed zero reflects inhabitedness

The argument only needs the edge at the empty set and functionality.
Any purported hit on that set gives a second value for the same input,
so functionality and equality transport put the seed into the empty set. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Hub.CodeSiteTagRank

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

open Superhuge (notF)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {z : Fin n}

private theorem noHit (eq : Order.EqEnv Γ) (zero : Pr Γ (empty z) 0)
    (fn : Pr Γ (functional J) 0) (self : Pr Γ (entry J z z) 0) :
    Pr Γ (notF (hit J s z)) 100 := by
  let P := hit J s z
  let A := andF (entry J.succ z.succ 0) (.mem s.succ 0)
  let Δ := A :: (P :: Γ).map (rename Fin.succ)
  have openHit : Pr (P :: Γ) (ex A) 0 := take List.mem_cons_self
  have i := Force.comp (Force.addContext Γ P) (Order.added A (P :: Γ))
  have found : Pr Δ A 0 := take List.mem_cons_self
  have e := eq.map i
  have fn' : Pr Δ (functional J.succ) 0 := move i fn
  have use : Pr Δ (.imp (entry J.succ z.succ 0)
      (.imp (entry J.succ z.succ z.succ) (.eq 0 z.succ))) 6 :=
    specialize (specialize (specialize fn' z.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) z.succ (of_decide_eq_true rfl)
  have same := ap (ap use (found.left (of_decide_eq_true rfl))) (move i self)
  have r := Order.AtRank.refl (k:=Measure.R) (by decide) e s.succ
  have mem := ap (Order.AtRank.mem (by decide) e r same) (found.right (of_decide_eq_true rfl))
  have zero' : Pr Δ (empty z.succ) 0 := move i zero
  have none : Pr Δ (.imp (.mem s.succ z.succ) .bot) 2 :=
    specialize zero' s.succ (of_decide_eq_true rfl)
  have bad := openHit.exE (q:=.bot) (ap none mem)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact bad.impI.enlarge (of_decide_eq_true rfl) (by decide)



private theorem transferAt (eq : Order.EqEnv Γ)
    (same : Pr Γ (.eq x z) 68) (v : Pr Γ (hit J s x) 0) : Pr Γ (hit J s z) 546 := by
  have agree : Order.AtRank.Agree Measure.R Γ (three J s x) (three J s z) 73 := by
    have a := pad (Order.AtRank.refl (k:=Measure.R) (by decide) eq J) (by decide : 2 ≤ 73)
    have b := pad (Order.AtRank.refl (k:=Measure.R) (by decide) eq s) (by decide : 2 ≤ 73)
    exact Fin.cases ⟨a,a⟩ (Fin.cases ⟨b,b⟩ (fun _ =>
      ⟨pad same (by decide),Order.AtRank.symm (by decide) eq same⟩))
  have t := Order.AtRank.congr (k:=Measure.R) (d:=73) eq hitF (by decide +kernel)
    (three J s x) (three J s z) agree (by decide)
  have c : Pr Γ ((hit J s x).imp (hit J s z)) 545 := pad t (by decide +kernel)
  exact ap c v

private theorem conflict (eq : Order.EqEnv Γ)
    (ext : closed n GroundMatrix.Equality.extF ∈ Γ)
    (zero : Pr Γ (empty z) 24) (miss : Pr Γ (notF (hit J s z)) 100)
    (v : Pr Γ (hit J s x) 0) (no : Pr Γ (notF (inhabited x)) 0) : Pr Γ .bot 547 := by
  have vacant : Pr Γ (empty x) 24 := no.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have e := Measure.Seed.emptyEqual ext vacant zero
  exact ap miss (transferAt eq e v)

private theorem transferHit (eq : Order.EqEnv Γ)
    (ext : closed n GroundMatrix.Equality.extF ∈ Γ)
    (zero : Pr Γ (empty z) 0) (fn : Pr Γ (functional J) 0)
    (self : Pr Γ (entry J z z) 0) (s D : Fin n) :
    Pr Γ (reflects D J s) 570 := by
  let Δ := notF (inhabited 0) :: hit J.succ s.succ 0 :: subset 0 D.succ ::
    Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ m => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
  have miss := move i (noHit (s:=s) eq zero fn self)
  rw [notF,rename,mapHit,rename] at miss
  have bad := conflict (x:=0) (z:=z.succ) (s:=s.succ) (J:=J.succ)
    (eq.map i) (i _ ext) (pad (move i zero) (by decide)) miss
    (take (.tail _ List.mem_cons_self)) (take List.mem_cons_self)
  apply (bad.impI.classical.impI.impI.allI (Δ:=Γ)).enlarge _ (by decide)
  simp only [price,depth,subset,inhabited,notF,GraphKit.depth_ex,hit,GraphKit.depth_rename,Measure.R]
  decide +kernel

private def tests : List (HF.Formula 8) :=
  [closed 8 Order.eqRefl, closed 8 Order.eqSymm, closed 8 Order.eqTrans, closed 8 Order.eqMem,
    closed 8 GroundMatrix.Equality.extF, empty 0, functional 6, entry 6 0 0]

private theorem reflect : Pr tests (reflects 5 6 7) 570 := by
  have eq : Order.EqEnv tests :=
    ⟨List.get_mem tests (0 : Fin 8),List.get_mem tests (1 : Fin 8),
      List.get_mem tests (2 : Fin 8),List.get_mem tests (3 : Fin 8)⟩
  exact transferHit (J:=6) (z:=0) eq (List.get_mem tests (4 : Fin 8))
    (take (List.get_mem tests (5 : Fin 8))) (take (List.get_mem tests (6 : Fin 8)))
    (take (List.get_mem tests (7 : Fin 8))) 7 5

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] tr

private theorem closedAt {r : Nat} {σ : Fin r → Fin n} {q : HF.Formula 0}
    (t : Pf Γ (tr w p Fin.elim0 q) h) : Pf Γ (tr w p σ (closed r q)) h := by
  rw [closed,Force.trRename,show σ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun j => j.elim0)]
  exact t

theorem reflectsZero (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (nz : Pf Γ (Force.named w z) T)
    (zero : Pf Γ (tr w p (fun _ => z) (empty (0 : Fin 1))) h)
    (fn : Pf Γ (tr w p (fun _ => ρ 5) (functional (0 : Fin 1))) h)
    (self : Pf Γ (tr w p (two (ρ 5) z) (entry 0 1 1)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p ρ (reflects 4 5 6)) (h+11400) := by
  let σ : Fin 8 → Fin n := Fin.cases z ρ
  have lifted : σ ∘ Fin.succ = ρ := rfl
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nz names⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · exact closedAt eq.ext
    · rw [show empty (0 : Fin 8) = rename (fun _ => 0) (empty (0 : Fin 1)) from rfl,
        Force.trRename]
      exact zero
    · rw [show functional (6 : Fin 8) = rename (fun _ => 6) (functional (0 : Fin 1))
          from rfl,Force.trRename]
      exact fn
    · rw [show entry (6 : Fin 8) 0 0 = rename (two 6 0) (entry 0 1 1) from rfl,
        Force.trRename,SetArithmetic.two_map]
      exact self
  have out := env.force reflect le_rfl small laws room
  rw [show reflects (5 : Fin 8) 6 7 = rename Fin.succ (reflects (4 : Fin 7) 5 6) from rfl,
    Force.trRename,lifted] at out
  exact out

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestZero
section




/-! # The empty check at the common pin

An empty set serves as its own check. It lies in the lower level and
is a live name because zero is a ground number. The ground graph thus
fixes this particular name before any property of the trace is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private setupLaws from Hub.CodeSearchProject
open private Listing.basis from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {U W M z : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

private theorem checked (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Pf Γ (empty z) 0) :
    Pf Γ (named (targetSite α) z) (3*T) ∧
    Pf Γ (tr (targetSite α) (α 13) (fun _ => z) (empty (0 : Fin 1))) (5*T) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have i := comp (Select.headExtension (setupTheory Λ)) e
  have k := (setupLaws Λ).map i
  have r := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have c := Decide.CheckEmpty.check k.nums.eq k.pair a
  let P := Force.checkAt z z
  have j := Force.addContext Γ P
  have h : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have n₀ := (k.map j).nums.isZeroNumber (pad (Order.extra P a) (by decide))
  have live := r.live (comp i j) z z n₀ h
  have vac : Decide.EmptyAt (P :: Γ) (targetSite α) z :=
    Decide.emptyCheck (Decide.children (k.map j).nums.eq (targetSite α)) h
      (pad (Order.extra P a) (by decide))
  constructor
  · apply (c.cut live).enlarge _ (by decide)
    have s := Decide.checkDepth z z
    simp only [price,depth,named,K]
    omega
  · change Pf Γ (tr (targetSite α) (α 13) (fun _ => z)
      (rename (fun _ : Fin 3 => (0 : Fin 1)) (empty 0))) _
    rw [Force.trRename]
    exact pad ((Decide.forceEmpty (fun _ => z) ((Listing.basis e).map j)
      (α 13) vac).inlineProof c) (by decide)

/-- The witness, its ground graph edge and its forced emptiness all
concern the same variable. Both local assumptions disappear on return. -/
theorem withZero {q : HF.Formula n} (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (room : price q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (57+2^120) →
      Pf Δ (entry (f (α 5)) z z) T →
      Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => z) (empty (0 : Fin 1))) (5*T) →
      Pf Δ (rename f q) d) :
    Pf Γ q (max d (3*T) + 51) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have existsZero := Decide.NumberCases.obtainZero k.nums.seed
  let P := empty (0 : Fin (n+1))
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have a : Pf Δ P 0 := get List.mem_cons_self
  obtain ⟨live,vac⟩ := checked (z:=0) (comp e i) a
  let Q := named (targetSite (Fin.succ ∘ α)) 0
  have j := Force.addContext Δ Q
  have l := comp i j
  have low : Inside (Q :: Δ) (targetSite (Fin.succ ∘ α)) (α 12).succ 0 (57+2^120) :=
    ⟨pad ((u.map l).data.low.emptyMember (y:=0) (get (.tail _ List.mem_cons_self))) (by decide),
      get List.mem_cons_self⟩
  have edge := Collection.fixed (comp e l) low
  have result := go l 0 low edge (Order.extra Q vac)
  have out : Pf Δ (rename Fin.succ q) (max d (3*T) + 3) := by
    apply (live.cut result).enlarge _ (by omega)
    simp only [price,depth,GraphKit.depth_rename,named,K] at room ⊢
    omega
  exact pad (existsZero.exE out (of_decide_eq_true rfl) room) (by unfold T; omega)

/-- Only the empty input is needed. The actual ground graph edge is
available when applying the restriction defining the named trace. -/
def ZeroRows (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (57+2^120) →
    Pf Δ (entry (f (α 5)) z z) T →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => z) (empty (0 : Fin 1))) (5*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (three (f J) z z) (entry 0 1 2)) (320*T)

open Measure (Pr specialize take)
open Superhuge (both subset)

private def lastLink : List (HF.Formula 3) := [Power.claim,empty 2]

private theorem belongs : Pr lastLink (.mem 2 0) 48 := by
  have z₀ : Pr lastLink (empty 2) 0 := take (.tail _ List.mem_cons_self)
  have no : Pr (lastLink.map (rename Fin.succ)) (.imp (.mem 0 3) .bot) 2 :=
    z₀.fresh.enlarge (by decide) le_rfl
  have bad := Measure.ap (Order.AtRank.extra (.mem 0 3) no) (take (d:=0) List.mem_cons_self)
  have vac : Pr lastLink (subset 2 1) 24 :=
    (Order.AtRank.extra (.imp (.mem 0 2) .bot) bad).impI.classical.impI.allI.enlarge
      (by decide) (by decide)
  have power : Pr lastLink Power.claim 0 := take List.mem_cons_self
  have atZero : Pr lastLink (both (.mem 2 0) (subset 2 1)) 2 :=
    specialize power 2 (by decide)
  exact Measure.pad (Measure.ap (atZero.right (by decide)) vac) (by decide)

/-- The empty check is a subset of the fourth power. Thus the final
power law places it within the domain of a trace restricted to the fifth. -/
theorem inFifth {L : Fin n} {t : Fin 6 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ) (chain : Upper.Chain Γ α L t)
    (live : Pf Γ (named (targetSite α) z) T)
    (zero : Pf Γ (tr (targetSite α) (α 13) (fun _ => z) (empty (0 : Fin 1))) (5*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) (α 13) z (t 5)) (52*T) := by
  let σ := three (t 5) (t 4) z
  have env : Force.Bundle.Ready Γ (targetSite α) (α 13) σ lastLink (51*T) := by
    refine ⟨⟨fun q h => ?_⟩,validAt e,?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact chain.powerAt e 4 z
      obtain rfl := List.mem_singleton.mp h
      rw [show empty (2 : Fin 3) = rename (fun _ => 2) (empty (0 : Fin 1)) from rfl,
        Force.trRename]
      exact pad zero (by decide)
    · exact Fin.cases (pad (chain.inside 5).live (by decide))
        (Fin.cases (pad (chain.inside 4).live (by decide)) (fun _ => live))
  have sm : ∀ q ∈ lastLink, depth q ≤ 2^220 := by
    simp only [lastLink,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide
  have a := env.force belongs le_rfl sm (Listing.basis e).order (by decide)
  rw [Listing.atomicAt] at a
  exact pad a (by decide)

/-- The reflection test for the actual name assignment at the pin. -/
theorem reflectsAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) T)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (rows : ZeroRows Γ α (ρ 5)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Measure.Seed.reflects 4 5 6)) (320*T+11840) := by
  have sz := lowTr (a:=Measure.Seed.reflects 4 5 6) (targetSite α) (α 13) ρ (by decide)
  refine pad (withZero (d:=320*T+11400) e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i z low fixed zero
  have D := Listing.basis (comp e i)
  have v := validAt (comp e i)
  have same : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f (ρ 5)) z)
      (entry 0 1 1)) (320*T) := by
    rw [show entry (0 : Fin 2) 1 1 = rename (three 0 1 1) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact rows i z low fixed zero
  have r := reflectsZero (ρ:=f ∘ ρ) (z:=z) (h:=320*T) D.order
    (ForcedUnique.equalities D (u.map i).closure v (by decide)) v
    (fun j => carry i (names j)) (pad low.live (by decide))
    (pad zero (by decide)) (Force.carryTr i fn) same (by decide)
  rw [tr,Line.Ground.renameTranslate]
  unfold tr at r
  exact r

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLow
section






/-! # The lower listing contains every forced member of the check of κ -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (rename two)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get ap pad carry carryValid comp checkAt named tr)
open Atoms.EqLogic (memAt eqAt)
open Decide
open Hierarchy.FirstHead.CheckLow (lowAt lowDepth)
open Order.Compose (Hit small)
open private basis from Hub.CodeSiteBuildRows
open private Decide.openChild from Hub.CodeDecideChecks
open private Force.trRename from Hub.CodeSiteTagRank

namespace Checked

variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {k B W M x y p : Fin n} {ρ : Fin 7 → Fin n}

abbrev laws := Hierarchy.FirstHead.CheckLow.rules

attribute [local irreducible] checkAt

/-- The actual active child of k is a check of some ground element of κ.
The rank induction is specialised after this element is supplied. -/
private theorem bound (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512)
    (a : Pf Γ (Atoms.EqLogic.active (targetSite α) p y k) 512) : Pf Γ (.mem y (α 12)) (4*T) := by
  have c : Pf Γ (childAt y (α 6)) J :=
    pad (Graph.decode u.data.low.ground.equality ck a) (by decide)
  refine pad (Decide.openChild (d:=2*T) (P:=.mem y (α 12)) c (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Δ i m v
  have A := (u.map i).data.low
  have h := lowAt (r.map i) A.reg A.lev
  have b := (Hit.mk h (small (lowDepth ..))).atSlot 0
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have t := (b.ap m).atSlot y.succ
  rw [rename,Decide.renCheck] at t
  exact pad (t.ap v).pf (by decide)

private theorem activeMember (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (a : Pf Γ (Atoms.EqLogic.active (targetSite α) p y k) 512)
    (eq : Pf Γ (eqAt (targetSite α) p x y) 512) :
    Pf Γ (memAt (targetSite α) p x B) (16*T) := by
  have i : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  have inside : Inside Γ (targetSite α) (α 12) y (4*T) :=
    ⟨bound u r ck a, u.closure i p k y v nk a⟩
  have m := u.force e inside v
  have A := basis e
  exact pad (Decide.transport A v (A.symmetry v eq) (ap (A.here.refl p B) v) m) (by decide)

private theorem member (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x k) 512) :
    Pf Γ (memAt (targetSite α) p x B) (20*T) := by
  refine pad (regular (d:=18*T) (σ:=two x B) (basis e) v (.mem 0 1) (by decide) ?_)
    (by decide)
  intro j Δ f i q vq l no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=17*T) (Foundation.carryMem i m) vq l ?_) (by decide)
  intro j' Θ g t s y vs sq active' eq
  have a := comp i t
  have ck' := carryCheck a ck
  have nk' := carry a nk
  have h := activeMember (k:=g (f k)) (x:=g (f x)) (comp e a) (u.map a) (r.map a)
    ck' nk' vs active' eq
  exact pad (denyMem vs sq (carryNotMem (x:=f x) (y:=f B) t no) h) (by decide)

/-- Forced inclusion at the original condition, with no graph transfer assumption. -/
theorem low (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : ∀ a ∈ laws, closedAtInput a.sentence ∈ Ω)
    (u : Universe Γ α (ρ 0) W M)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) (nk : Pf Γ (named (targetSite α) (ρ 1)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Measure.low 0 1)) (20*T+16) := by
  have r : GroundRules.Ready Γ laws := fun a h =>
    BoundedName.receipt e (paid a h) a List.mem_cons_self
  unfold Measure.low
  refine Decide.forallI (d:=20*T+10) (by decide) ?_
  intro m Δ f i x _
  refine Decide.belowI (d:=20*T) (by decide) ?_
  intro l Θ g j q v _ h
  have a := comp i j
  have ck' := carryCheck a ck
  have nk' := carry a nk
  exact member (x:=g x) (p:=q) (k:=g (f (ρ 1))) (comp e a) (u.map a) (r.map a)
    ck' nk' v h

end Checked
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFixed
section


/-! # Reducing the ordinal trace to equality transfer on low representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get ap pad comp checkAt named tr carryEdge carryValid)
open Atoms.EqLogic (memAt eqAt)
open Decide
open private basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

namespace Checked

variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {k l B W M x y p : Fin n} {ρ : Fin 7 → Fin n}

/-- The only graph action used in the exclusion of k from the lower listing.
The second argument is the actual representative found in the listing, so the
transfer needs only the fixed part of the graph and the image of k. -/
def Transfer (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (k l : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (targetSite (f ∘ α)) t) 512 →
    Pf Δ (Force.edge (targetSite (f ∘ α)) t (f (α 13))) (2*T) →
    Inside Δ (targetSite (f ∘ α)) (f (α 12)) y (57+2^120) →
    Pf Δ (eqAt (targetSite (f ∘ α)) t (f k) y) 512 →
    Pf Δ (eqAt (targetSite (f ∘ α)) t (f l) y) (317*T)

private theorem same {w : Force.Site n} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p k y) 512)
    (r : Pf Γ (eqAt w p l y) (317*T)) :
    Pf Γ (eqAt w p k l) (318*T+100) := by
  have i := Force.addContext Γ (eqAt w p l y)
  have rev := (A.map i).symmetry (x:=l) (y:=y) (carryValid i v) (get List.mem_cons_self)
  have t := ap (ap (ap (A.here.trans p k y l) v) h) (rev.inlineProof r)
  exact pad t (by decide)

theorem fixed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α (ρ 0) W M)
    (transfer : Transfer Γ α (ρ 1) (ρ 2)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (.imp (.mem 1 0) (.eq 1 2))) (319*T) := by
  refine pad (Decide.belowI (d:=318*T+2000) (by decide) ?_) (by decide)
  intro m Δ f i p vp le mem
  have A := (basis e).map i
  have h : Pf Δ (memAt (targetSite (f ∘ α)) p (f (ρ 1)) (f (ρ 0))) 512 := mem
  rw [show (HF.Formula.eq 1 2 : HF.Formula 7) = rename (two 1 2) (.eq 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map]
  refine pad (regular (d:=318*T+1500) (σ:=two (f (ρ 1)) (f (ρ 2)))
    A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m' Θ g j q vq qp no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=318*T+1000) (Foundation.carryMem j h) vq qp ?_)
    (by decide)
  intro m'' Ξ b t s y vs sq act eq
  have a := comp i (comp j t)
  have r := comp j t
  have D := (basis e).map a
  have vp' := carryValid r vp
  have vq' := carryValid t vq
  have v0 := carryValid a (validAt e)
  have qp' := carryEdge t qp
  have le' := carryEdge r le
  have z := Foundation.chain D (pad vp' (by decide)) (pad vq' (by decide))
    (pad vs (by decide)) sq qp'
  have sp := Foundation.chain D v0 (pad vp' (by decide)) (pad vs (by decide)) z le'
  have av := (u.map a).read (p:=s) (y:=y) act
  have next := transfer a s y vs (pad sp (by decide)) av eq
  have out := same D vs eq next
  exact pad (denyEq vs sq (carryNotEq (x:=g (f (ρ 1))) (y:=g (f (ρ 2))) t no) out) (by decide)

open Measure.Seed.Support.Pick (ordinals)
open Measure.Seed.Support.Pick.Comparison (heightAt)

/-- Both lower-listing hypotheses of rankAtHeight, at its common height. -/
theorem ordinalsAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : ∀ a ∈ laws, closedAtInput a.sentence ∈ Ω)
    (induct : ∀ a ∈ Measure.Seed.Support.Pick.Comparison.rules, closedAtInput a.sentence ∈ Ω)
    (u : Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (cl : Pf Γ (checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (Superhuge.uncountableCardinal 1)) (319*T))
    (transfer : Transfer Γ α (ρ 1) (ρ 2)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Q5Bounds.Theory.transitiveFormula 0)) (320*T) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T) := by
  exact heightAt e induct u (fun j => pad (names j) (by decide)) (pad ck (by decide)) cl card
    (pad (low (ρ:=ρ) e paid u ck (names 1)) (by decide)) (fixed e u transfer)

end Checked
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtLevels
section



/-! # Using both selected names in the proof of the rank sentence -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Two (domain)
open CodeInduction
variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

attribute [local irreducible] Force.tr

open private divide from Hub.ForcingMeasureMonotone

theorem rankAfterSelections
    (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (a : Selections Γ (targetSite α) ρ L R)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (nt : ∀ i, Pf Γ (Force.named (targetSite α) (ρ i)) T)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) h) (cl : Pf Γ (checkAt (ρ 2) (α 8)) h)
    (one : Pf Γ (tr (targetSite α) p (two L (ρ 2)) covers) h)
    (twoLevels : Pf Γ (tr (targetSite α) p (two R (ρ 2)) families) h)
    (enough : 2*T+4700 ≤ h)
    (branch : Bundle.Ready Γ (targetSite α) p ρ [domain 4 1 2, defines 3 4 5 6] (h+6080) →
        Bundle Γ (targetSite α) p ρ remaining (h+6080)) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+6137) := by
  have site := Pinned.siteAt i (setupSite col)
  have dom : Pf Γ (tr (targetSite α) p ρ (domain 4 1 2)) (h+2400) :=
    domainAt site.order v nt a.left a.dom one (by omega)
  have fam := coverDomain site.order v nt a.right dom (Force.pad twoLevels (by omega))
    (by omega)
  have defn : Pf Γ (tr (targetSite α) p ρ (defines 3 4 5 6)) (h+6080) :=
    measureAt site.order v nt a.right a.measure fam (by omega)
  have ready : Bundle.Ready Γ (targetSite α) p ρ [domain 4 1 2, defines 3 4 5 6] (h+6080) := by
    refine ⟨⟨fun b hb => ?_⟩,v,nt⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact Force.pad dom (by omega)
    exact defn
  have all : Bundle.Ready Γ (targetSite α) p ρ residual (h+6080) := by
    refine ⟨⟨fun b hb => ?_⟩,v,nt⟩
    rcases divide b hb with rfl | rfl | hb'
    · exact Force.pad dom (by omega)
    · exact defn
    exact (branch ready).lookup _ hb'
  exact rankAtHead i col all (Force.pad ck (by omega)) (Force.pad cl (by omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionCovers
section


/-! # Two covering sets from the first two links of the power chain

Write l for the check of λ and X, Y for the next two names in the
same chain. At the original condition the first power law says that
every subset of l belongs to X. If all members of a family F are
subsets of l, apply that first law to each member to get F ⊆ X.
The second law gives F ∈ Y. These are exactly the two covering
premises of rankAfterSelections, with separate bounds X and Y.

Slot 0 holds Y, slot 1 holds X and slot 2 holds l. The unused slot
of each power law carries the remaining name. This permits both
deductions in a single bundle with the original name assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Upper
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Measure.Seed.Support.Pick (covers families)
open Measure (Pr specialize take ap)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T pad named tr Bundle)
open Superhuge (subset both)
open private Force.trRename from Hub.CodeSiteTagRank
open private basis from Hub.CodeSiteBuildRows
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {L : Fin n} {t : Fin 6 → Fin n}

private def links : List (HF.Formula 3) :=
  [rename (three 1 2 0) Power.claim, Power.claim]

private theorem subsets : Pr links (rename (two 1 2) covers) 64 := by
  let Δ := subset (0 : Fin 4) 3 :: links.map (rename Fin.succ)
  have law : Pr Δ (.all (both (.mem 0 3) (subset 0 4))) 0 :=
    take (.tail _ List.mem_cons_self)
  have a : Pr Δ (both (.mem 0 2) (subset 0 3)) 2 :=
    specialize law 0 (by decide)
  have b := ap (a.right (by decide)) (take (d:=0) List.mem_cons_self)
  exact b.impI.allI.enlarge (by decide) (by decide)

private theorem collections : Pr links (rename (two 0 2) families) 64 := by
  let Δ := HF.Formula.all (.imp (.mem 0 1) (subset 0 (4 : Fin 5))) :: links.map (rename Fin.succ)
  let Ξ := (HF.Formula.mem 0 1 : HF.Formula 5) :: Δ.map (rename Fin.succ)
  have law : Pr Ξ (.all (both (.mem 0 4) (subset 0 5))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have a : Pr Ξ (both (.mem 0 3) (subset 0 4)) 2 :=
    specialize law 0 (by decide)
  have hyp : Pr Ξ (.all (.imp (.mem 0 2) (subset 0 5))) 0 :=
    take (.tail _ List.mem_cons_self)
  have item : Pr Ξ (.imp (.mem 0 1) (subset 0 4)) 2 :=
    specialize hyp 0 (by decide)
  have b := ap (a.right (by decide)) (ap item (take (d:=0) List.mem_cons_self))
  have sub : Pr Δ (subset 0 2) 33 := b.impI.allI.enlarge (by decide) (by decide)
  have upper : Pr Δ (.all (both (.mem 0 2) (subset 0 3))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have c : Pr Δ (both (.mem 0 1) (subset 0 2)) 2 :=
    specialize upper 0 (by decide)
  exact (ap (c.right (by decide)) sub).impI.allI.enlarge (by decide) (by decide)

attribute [local irreducible] Force.tr

theorem Chain.covering (c : Chain Γ α L t)
    (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 1) (t 0)) covers) (51*T+1280) ∧
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (t 0)) families) (51*T+1280) := by
  let σ := three (t 2) (t 1) (t 0)
  have live (i : Fin 6) : Pf Γ (named (targetSite α) (t i)) T :=
    pad (c.inside i).live (by decide)
  have slots : ∀ i, Pf Γ (named (targetSite α) (σ i)) T :=
    Fin.cases (live 2) (Fin.cases (live 1) (Fin.cases (live 0) (fun i => i.elim0)))
  have r : Bundle.Ready Γ (targetSite α) (α 13) σ links (51*T) := by
    refine ⟨⟨fun q h => ?_⟩,validAt e,slots⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [Force.trRename,SetArithmetic.three_map]
      exact c.powerAt e 0 (t 2)
    obtain rfl := List.mem_singleton.mp h
    exact c.powerAt e 1 (t 0)
  have sm : ∀ q ∈ links, depth q ≤ 2^220 := by
    simp only [links,List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl | rfl <;> decide
  have a := r.force subsets le_rfl sm (basis e).order (by decide)
  have b := r.force collections le_rfl sm (basis e).order (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at a b
  exact ⟨a,b⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Upper
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionCovers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegion
section





/-! # Selecting the domain and measure at the first two power levels

The covering deductions concern the pin used in the ordinal calculation.
Cut the two proofs of liveness into the context once to apply the existing
selection lemmas. After both selections the ordinal cut and lower-rank
proofs use the original slots, as in rankAtHeight.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T pad checkAt named tr Bundle)
open Measure.Seed (defines)
open Measure.Seed.Support.Pick
open Superhuge (uncountableCardinal)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)
open private Force.trRename from Hub.CodeSiteTagRank
open private Line.Ground.depth_bound from Hub.ClassCost
open private Measure.Seed.Support.Pick.separate
  from Hub.ForcingMeasureMonotone
open private basis from Hub.CodeSiteBuildRows
open private setupLaws from Hub.CodeSearchProject
open private atomicAt from Hub.CodeSiteBuildRows
variable {n : Nat} {Γ : List (HF.Formula n)} {ps : List (HF.Formula 5)}
    {α : Fin 19 → Fin n} {L W M X Y : Fin n} {ρ : Fin 7 → Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

/-- All six names are members of the upper listing at the original
condition. In particular, the first one is the check of λ. -/
theorem Upper.Chain.memberAt {H : Fin n} (chain : Upper.Chain Γ α L t)
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (high : Universe Γ (Upper.index α L) H W M) (j : Fin 6) :
    Pf Γ (tr (targetSite α) (α 13) (two H (t j)) (.mem 1 0)) (320*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site (Funded.inputs ps))
  have k := (setupLaws Λ).map (Force.comp (Select.headExtension (setupTheory Λ)) e)
  have active := (chain.inside j).activate high.data high.law k.pair
    (Decide.NumberCases.obtainZero k.nums.seed) (α 13)
  let V := Force.valid (targetSite α) (α 13)
  have i := Force.addContext Γ V
  have v : Pf (V::Γ) V 512 := Force.get List.mem_cons_self
  have mem := Decide.childMember ((basis e).map i) v (Order.extra V active)
  rw [atomicAt]
  exact pad (mem.inlineProof (validAt e)) (by decide)

private theorem selectLevels (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (lx : Pf Γ (named (targetSite α) X) (2^243))
    (ly : Pf Γ (named (targetSite α) Y) (2^243))
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      (∀ j, Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) M D j)) T) →
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f X) (f Y) →
      Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => f (ρ 0)) Measure.inRank)
        (320*T+11897)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank) (320*T+12000) := by
  let Q := tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank
  have depthQ : depth Q ≤ 86 + 4 * depth Measure.inRank := by
    unfold Q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  have room : price Q + 64 ≤ Force.K := by unfold price Force.K; omega
  let A := named (targetSite α) X
  let B := named (targetSite α) Y
  let i := Force.comp (Force.addContext Γ A) (Force.addContext (A::Γ) B)
  have ei := Force.comp e i
  have p : Pf (B::A::Γ) Q (320*T+11993) := by
    refine pad (withSelections (ρ:=ρ) (α:=α) (L:=X) (R:=Y) (d:=320*T+11897)
      (seedOrders [] (endowed (Funded.inputs ps))) Funded.measureFilters ei
      (Force.get (.tail _ List.mem_cons_self)) (Force.get List.mem_cons_self)
      (Force.carry i (names 1)) (Force.carry i (names 2))
      (Force.carry i (names 5)) (Force.carry i (names 6)) room ?_) (by decide)
    intro m Δ f j Z D lZ lD sel
    have k := Force.comp i j
    have slots : ∀ r, Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) Z D r)) T := by
      intro r
      apply pad (d:=512) _ (by decide)
      exact Fin.cases (motive:=fun r =>
        Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) Z D r)) 512)
        (Force.carry k (names 0)) (Fin.cases (Force.carry k (names 1))
        (Fin.cases (Force.carry k (names 2)) (Fin.cases lZ (Fin.cases lD
        (Fin.cases (Force.carry k (names 5)) (Fin.cases (Force.carry k (names 6))
          (fun r => r.elim0))))))) r
    have r := go k Z D slots sel
    unfold Q
    rw [tr,Line.Ground.renameTranslate]
    rw [tr] at r
    exact r
  apply (lx.cut ((Order.extra A ly).cut p)).enlarge _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  omega

/-- Use the exact power chain of the AfterPowers context. The original
check of λ occupies slot 2 of the seven-name assignment. -/
theorem atPowers (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (chain : Upper.Chain Γ α L t) (slot : t 0 = ρ 2)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (cl : Pf Γ (checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T))
    (fixed : Checked.Transfer Γ α (ρ 1) (ρ 2))
    (branch : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f (t 1)) (f (t 2)) →
      Bundle.Ready Δ (targetSite (f ∘ α)) (f (α 13)) (assign (f ∘ ρ) M D)
        [domain 4 1 2, defines 3 4 5 6] (320*T+11840) →
      Bundle Δ (targetSite (f ∘ α)) (f (α 13)) (assign (f ∘ ρ) M D) afterHeight (320*T+11840)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank) (320*T+12000) := by
  obtain ⟨one,twoLevels⟩ := chain.covering e
  rw [slot] at one twoLevels
  obtain ⟨lower,height⟩ := Checked.ordinalsAt (ρ:=ρ) e Funded.checkLowPaid
    Funded.comparisonPaid un names ck cl card fixed
  let Ξ := full (Joint.augment (baseList (site (Funded.inputs ps))))
  have col := collectionInputs (Operation.base Ξ)
  refine selectLevels (ρ:=ρ) e (chain.inside 1).live (chain.inside 2).live names ?_
  intro m Δ f ext Z D live sel
  let σ := assign (f ∘ ρ) Z D
  have lo := Force.carryTr ext one
  have hi := Force.carryTr ext twoLevels
  rw [SetArithmetic.two_map] at lo hi
  refine rankAfterSelections (h:=320*T+5760) (ρ:=σ)
    (Force.comp e ext) col sel (Force.carryValid ext (validAt e)) live
    (pad (Decide.carryCheck ext ck) (by decide)) (pad (Decide.carryCheck ext cl) (by decide))
    (pad lo (by decide)) (pad hi (by decide)) (by decide) ?_
  intro ready
  have trans : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (transitiveFormula 0)) (320*T) := by
    have y := Force.carryTr ext lower
    rw [show transitiveFormula (0 : Fin 7) =
      rename (two 0 1) (transitiveFormula 0) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact y
  have o : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (ordinals 0 1)) (320*T) := by
    have y := Force.carryTr ext height
    rw [show ordinals (0 : Fin 7) 1 =
      rename (two 0 1) (ordinals 0 1) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact y
  have c : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (uncountableCardinal 1)) (320*T) := by
    have y := Force.carryTr ext card
    rw [show uncountableCardinal (1 : Fin 7) =
      rename (two 0 1) (uncountableCardinal 1) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact pad y (by decide)
  obtain ⟨cutoff,low⟩ := ordinalCuts ((basis e).map ext).order
    ready.live ready.names trans o c (by decide)
  refine ⟨fun q z => ?_⟩
  rcases Measure.Seed.Support.Pick.separate q z with rfl | rfl | rfl | hz
  · exact pad cutoff (by decide)
  · exact pad low (by decide)
  · exact pad c (by decide)
  exact (branch ext Z D sel ready).lookup q hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRank
section





/-! # Ground rank obstruction to a low representative of an ordinal check -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small renIn renOrd ordDepth)
open Force (Pf T Site get ap pad carry comp checkAt carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive renEq)
open Decide (carryCheck renCheck)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {p a b x y z u v k : Fin n}
namespace Rank

open Order.Compose (Ground bounded renBounded lowerOfIn lowerDepth ordinalDown)
open private Decide.NameChild.first from Hub.CodeFamilyCheckFirst
open private Decide.Graph.activate from Hub.CodeFamilyCheckFirst
private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ
attribute [local irreducible] inLevelF eqAt memAt Force.checkAt

structure Context (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  ground : Ground Γ
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  data : Foundation.Data Γ w

theorem Context.map (h : Context Γ w) (e : Force.extend f Γ Δ) : Context Δ (w.map f) :=
  ⟨h.ground.map e,Decide.Graph.carryPair e h.pair,carry e h.zero,h.data.map e⟩

/-- An active child is the first component of a pair *in* the parent.
The bound on the parent's members therefore applies already at b. -/
private theorem child (g : Ground Γ) (o : Pf Γ (ordinalFormula b) 512)
    (bound : Pf Γ (bounded y b) 24)
    (act : Pf Γ (Atoms.EqLogic.active w p z y) 512) :
    Pf Γ (inLevelF z b) (2^102) := by
  have t := Hit.mk act (small (Atoms.EqLogic.activeDepth ..))
  have i := opening t
  have j := opening t.opened.left
  have s := comp i j
  have v := carry s bound
  rw [renBounded] at v
  have k := (Hit.mk v (small (Order.Compose.boundedDepth ..))).atSlot 0
  rw [rename,renIn] at k
  have h := carry s o
  rw [renOrd] at h
  have lo := k.ap t.opened.left.opened.right.pf
  have out := Decide.NameChild.first (g.map s) h lo.pf t.opened.left.opened.left
  refine pad (t.elim (p:=inLevelF z b) (e:=2^101+48) ?_ (small (dep_in ..))) (by decide)
  rw [renIn]
  refine Goal.raise (d:=max 24 (2^100+2500)+48) ?_ (by decide)
  refine t.opened.left.elim (e:=2^100+2500) ?_
  rw [renIn]
  exact done (pad out (by decide))

private theorem exclude (h : Pf Γ (claim w a) d)
    (o : Pf Γ (ordinalFormula a) 512)
    (ck : Pf Γ (checkAt k a) 512)
    (lo : Pf Γ (inLevelF y a) (2^121))
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (max d (2^121)+20) := by
  have s := (Hit.mk h (small (claimSize ..))).atSlot k
  simp only [rename,testMap] at s
  have j := s.atSlot y
  simp only [rename,testMap] at j
  have t := j.atSlot p
  rw [testMap] at t
  have u : Hit Γ (test w a k y p) (d+6) := t
  exact pad (((((u.ap o).ap ck).ap lo).ap vp).ap eq).pf (by omega)

private theorem lowerCase (g : Context Γ w)
    (ih : Pf Γ (claim w b) 25)
    (o : Pf Γ (ordinalFormula b) 512)
    (bound : Pf Γ (bounded y b) 24)
    (ck : Pf Γ (checkAt k a) 512)
    (m : Pf Γ (.mem b a) 24)
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (2*T) := by
  refine pad (Decide.Graph.withContribution (q:=.bot) (d:=T+3200)
    ck (pad m (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Δ f i u check tag
  have j := g.map i
  have act := Decide.Graph.activate (y:=u) (w.map f) (f p) j.ground.equality
    j.pair j.zero (pad (j.ground.equality.refl u) (by decide)) tag
  have v := carryValid i vp
  have amb := Decide.childMember j.data v act
  have h := Decide.transport j.data v (ap (j.data.here.refl _ _) v) (carryEq i eq) amb
  have self := Force.self j.data.order (pad v (by decide))
  refine pad (Foundation.witness (k:=2^122) h (pad v (by decide)) self ?_) (by decide)
  intro m Ξ t s r z vr _ active same
  have is' := comp i s
  have o' := carry is' o
  have ih' := carry is' ih
  have b' := carry is' bound
  rw [renOrd] at o'
  rw [claimMap] at ih'
  rw [renBounded] at b'
  have lo := child (g.ground.map is') o' b' active
  have ck' := carryCheck s check
  exact pad (exclude (k:=t u) (y:=z) (p:=r) ih' o' ck' (pad lo (by decide)) vr same) (by decide)

private theorem deny (g : Context Γ w) (ih : Pf Γ (prior w a) 0)
    (o : Pf Γ (ordinalFormula a) 0) (ck : Pf Γ (checkAt k a) 0)
    (lo : Pf Γ (inLevelF y a) 0) (vp : Pf Γ (Force.valid w p) 0)
    (eq : Pf Γ (eqAt w p k y) 0) : Pf Γ .bot (2*T+48) := by
  have l := Hit.mk (lowerOfIn (g.ground.uniformAt o) lo) (small (lowerDepth ..))
  have i := opening l
  have u := carry i ih
  rw [priorMap] at u
  have b := (Hit.mk u (small (priorSize ..))).atSlot 0
  rw [rename,rename,claimMap] at b
  have s := carry i o
  rw [renOrd] at s
  have ord := ordinalDown s l.opened.left.pf
  have bad := lowerCase (b:=0) (g.map i) (b.ap l.opened.left.pf).pf
    (pad ord (by decide)) l.opened.right.pf (pad (carryCheck i ck) (by decide))
    l.opened.left.pf (pad (carryValid i vp) (by decide)) (pad (carryEq i eq) (by decide))
  exact pad (l.elim (p:=.bot) (e:=2*T) (done bad) (of_decide_eq_true rfl)) (by decide)

private theorem produceTest (g : Context Γ w) (ih : Pf Γ (prior w a) 0) (k y p : Fin n) :
    Goal Γ (test w a k y p) (2*T+58) := by
  let H := eqAt w p k y :: Force.valid w p :: inLevelF y a :: checkAt k a :: ordinalFormula a :: Γ
  have e : Force.extend id Γ H := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have u := carry e ih
  rw [priorMap] at u
  have bad := deny (a:=a) (p:=p) (y:=y) (k:=k) (g.map e) u
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done bad).imp.imp.imp.imp.imp

private theorem step (g : Context Γ w) (ih : Pf Γ (prior w a) 0) :
    Pf Γ (claim w a) (2*T+70) := by
  have e := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have u := carry e ih
  rw [priorMap] at u
  have t : Goal Γ (claim w a) (2*T+70) :=
    (produceTest (g.map e) u 2 1 0).all.all.all
  exact t (small (claimSize ..))

def progress (w : Site n) :=
  HF.Formula.all ((prior (w.map Fin.succ) 0).imp (claim (w.map Fin.succ) 0))

private theorem cases (g : Context Γ w) (paid : GroundRules.Ready Γ [rankRule]) :
    Pf Γ (.all (claim (w.map Fin.succ) 0)) (2*T+77) := by
  let P := prior (w.map Fin.succ) 0
  have s := step (a:=0) (g.map (Order.added P Γ)) (get List.mem_cons_self)
  have j : Goal Γ (progress w) (2*T+76) := (done s).imp.all
  have p := j (by
    have a := priorSize (w.map Fin.succ) 0
    have b := claimSize (w.map Fin.succ) 0
    simp only [progress,depth]
    omega)
  have k := paid.induct (k:=3) (P:=claim ⟨1,2,3⟩ 0) (a:=by decide)
    (s:=(claimSize ..).trans (by decide)) List.mem_cons_self (three w.carrier w.order w.names)
  simp only [Line.Ground.inductionF,Line.Ground.progressiveF,Line.Ground.beforeF,rename,claimMap] at k
  have z : Pf Γ ((progress w).imp (.all (claim (w.map Fin.succ) 0))) 6 := k
  exact pad (ap z p) (by decide)

/-- No valid condition can identify a check of an ordinal with a name
strictly below that ordinal in the ground hierarchy. -/
theorem excludes (g : Context Γ w) (paid : GroundRules.Ready Γ [rankRule])
    (o : Pf Γ (ordinalFormula a) 512)
    (ck : Pf Γ (checkAt k a) 512)
    (lo : Pf Γ (inLevelF y a) (2^121))
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (3*T) := by
  have t := (Hit.mk (cases g paid) (by
    have r := claimSize (w.map Fin.succ) 0
    rw [depth]
    omega)).atSlot a
  rw [claimMap] at t
  exact pad (exclude t.pf o ck lo vp eq) (by decide)

end Rank

open Order.Compose.Joint.Ordinals (headClosed)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Hub.CodeSiteBuildRows

set_option maxHeartbeats 460000 in
theorem transfer {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {B W M l : Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput rankRule.sentence ∈ Ω)
    (u : Universe Γ α B W M) (ck : Pf Γ (checkAt k (α 6)) 512) : Transfer Γ α k l := by
  intro m Δ f i t y vt _ hy he
  have xt := comp e i
  have frame := (u.map i).data.low
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map xt
  have pair : Order.pairLaw m ∈ Δ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ := inductionKept (.tail _ (numberSeed _))
  have zero : Pf Δ (ex (empty 0)) 512 := Decide.NumberCases.obtainZero (get (c _ seed))
  have g : Rank.Context Δ (targetSite (f ∘ α)) := ⟨frame.ground,pair,zero,Listing.basis xt⟩
  have ck' := carryCheck i ck
  have bad := Rank.excludes (k:=f k) (p:=t) (y:=y) g (BoundedName.receipt xt paid)
    (pad (Order.Compose.ordOfReg frame.reg) (by decide)) ck'
    (pad (Order.Compose.inOfMem frame.lev hy.low) (by decide)) vt he
  let P := eqAt (targetSite (f ∘ α)) t (f l) y
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by decide)
  have depth₀ := Atoms.EqLogic.eqDepth (targetSite (f ∘ α)) t (f l) y
  simp only [price,depth,Force.K,P];omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardTest
section


/-! # Transfer test for graphs from a predecessor into κ

Only the rows where both coordinates lie below κ have to stay fixed.
No assertion about the image of an arbitrary name is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (bijective)

variable {n : Nat}

def unchanged (g G k : Fin n) : HF.Formula n :=
  .all (.all (.imp (.mem 1 k.succ.succ) (.imp (.mem 0 k.succ.succ)
    (.imp (entry g.succ.succ 1 0) (entry G.succ.succ 1 0)))))

def lifted (a g k l : Fin n) : HF.Formula n :=
  ex (andF (bijective 0 a.succ l.succ) (unchanged g.succ 0 k.succ))

def moves (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ)
    (.all (.imp (bijective 0 1 k.succ.succ)
      (lifted 1 0 k.succ.succ l.succ.succ))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead
section





/-! # Both ordinal checks at the same pin

The anchor gives κ ∈ λ ∈ α(9), so transitivity puts κ below the
regular stage used by the upper listing. Apply the ordinal allocator
at that stage to κ. The check for λ is already the first entry of
the power chain. Cut the two rank and liveness proofs for each name
to local hypotheses, keeping their cost independent of the continuation.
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

open private Collection.riseAt from Hub.CodeSiteRankCollection

structure Head (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n) (B k : Fin n) : Prop where
  origin : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ
  un : Universe Γ α B W M
  high : Universe Γ (Upper.index α L) H W M
  chain : Upper.Chain Γ α L t
  ck : Pf Γ (checkAt k (α 6)) 0
  cl : Pf Γ (checkAt (t 0) (α 8)) 0
  left : Inside Γ (targetSite α) L k 0
  right : Inside Γ (targetSite α) L (t 0) 0

private theorem chainMap {r : Nat} {v : Fin (r+1) → Fin n}
    (a : Upper.Chain Γ α L v) (i : Force.extend f Γ Δ) :
    Upper.Chain Δ (f ∘ α) (f L) (f ∘ v) := by
  refine ⟨fun j => (a.inside j).map i,?_⟩
  intro j
  obtain ⟨Y,b,c⟩ := a.link j
  exact ⟨f Y,b.map i,c.map i⟩

theorem Head.map (a : Head ps Γ α W M L H t B k) (i : Force.extend f Γ Δ) :
    Head ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f B) (f k) :=
  ⟨comp a.origin i,a.un.map i,Upper.move a.high i,chainMap a.chain i,
    Decide.carryCheck i a.ck,Decide.carryCheck i a.cl,a.left.map i,a.right.map i⟩

theorem Head.fixed (a : Head ps Γ α W M L H t B k) : Checked.Transfer Γ α k (t 0) :=
  Checked.transfer a.origin Funded.rankPaid a.un (pad a.ck (by decide))

private theorem shorten {x : Fin n} (a : Inside Γ (targetSite α) L x (2^243))
    (go : ∀ {Δ}, Force.extend id Γ Δ → Inside Δ (targetSite α) L x 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+6) := by
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ p => .tail _ (.tail _ p)
  have b := go i ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  apply (a.low.cut ((Order.extra P a.live).cut b)).enlarge
  · simp only [price,Force.named,depth,Force.K]
    omega
  omega

theorem withHead (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α B W M)
    (high : Universe Γ (Upper.index α L) H W M)
    (check : Pf Γ (checkAt (t 0) (α 8)) 0)
    (chain : Upper.Chain Γ α L t)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k, Head ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f B) k → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^121) := by
  let P := HF.Formula.mem (α 6) (α 9)
  have i := Force.addContext Γ P
  have sm : Pf (P::Γ) P 0 := get List.mem_cons_self
  have r : Pf (P::Γ) .bot (max d T + 12+2500) := by
    refine pad (Upper.withOrdinal (d:=max d T+12) (x:=α 6) (comp e i) (Upper.move high i).data
      Funded.checkPaid Funded.checkLowPaid sm ?_) (by omega)
    intro m Δ f a k ck low
    have ia := comp i a
    refine pad (shorten (d:=max d T+6) low ?_) (by unfold T; omega)
    intro Θ b nk
    have u := comp ia b
    refine pad (shorten (d:=d) (α:=f ∘ α) ((chain.inside 0).map u) ?_)
      (by unfold T; omega)
    intro Ξ c nl
    have v := comp u c
    exact go v k ⟨comp e v,un.map v,Upper.move high v,chainMap chain v,
      Decide.carryCheck (comp b c) ck,Decide.carryCheck v check,nk.map c,nl⟩
  exact pad (r.inlineProof (Collection.riseAt e un)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph
section



/-! # Trace rows at a common pin

The old name domain S, the input name U and the trace name G remain
fixed throughout. A forced entry may use arbitrary names. Opening it
provides an actual old name and its actual image at a refinement.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

def TransferAtom (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n)
    (A : {m : Nat} → Force.Site m → Fin m → Fin m → Fin m → HF.Formula m)
    (back : Bool) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y a b, Pf Δ (Force.valid (targetSite (f ∘ α)) p) T →
      Pf Δ (edge (targetSite (f ∘ α)) p (f (α 13))) (4*T) →
      Pf Δ (.mem x (f S)) T → Pf Δ (.mem y (f S)) T →
      Pf Δ (entry (f (α 5)) x a) T → Pf Δ (entry (f (α 5)) y b) T →
      Pf Δ (A (targetSite (f ∘ α)) p (if back then a else x) (if back then b else y)) (80*T) →
      Pf Δ (A (targetSite (f ∘ α)) p (if back then x else a) (if back then y else b)) (270*T)

structure Atomic (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n) : Prop where
  eq : TransferAtom Γ α S eqAt false
  eqBack : TransferAtom Γ α S eqAt true
  mem : TransferAtom Γ α S memAt false
  memBack : TransferAtom Γ α S memAt true

theorem Atomic.map (a : Atomic Γ α S) (i : Force.extend f Γ Δ) :
    Atomic Δ (f ∘ α) (f S) :=
  ⟨fun j => a.eq (comp i j),fun j => a.eqBack (comp i j),
    fun j => a.mem (comp i j),fun j => a.memBack (comp i j)⟩

def TraceRows (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (targetSite (f ∘ α)) p) T →
      Pf Δ (edge (targetSite (f ∘ α)) p (f (α 13))) (4*T) →
      Pf Δ (.mem x (f S)) T → Pf Δ (named (targetSite (f ∘ α)) x) T →
      Pf Δ (named (targetSite (f ∘ α)) y) T → Pf Δ (entry (f (α 5)) x y) T →
      Pf Δ (memAt (targetSite (f ∘ α)) p x (f U)) (280*T) →
      Pf Δ (tr (targetSite (f ∘ α)) p (three (f G) x y) (entry 0 1 2)) (300*T)

def Resolve (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (targetSite (f ∘ α)) p) 512 →
      Pf Δ (named (targetSite (f ∘ α)) x) T → Pf Δ (named (targetSite (f ∘ α)) y) T →
      Pf Δ (tr (targetSite (f ∘ α)) p (three (f G) x y) (entry 0 1 2)) (60*T) →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ r a b, Pf Ξ (Force.valid (targetSite (g ∘ f ∘ α)) r) 512 →
        Pf Ξ (edge (targetSite (g ∘ f ∘ α)) r (g p)) (2*T) →
        Pf Ξ (.mem a (g (f S))) T → Pf Ξ (entry (g (f (α 5))) a b) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) a) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) b) T →
        Pf Ξ (memAt (targetSite (g ∘ f ∘ α)) r a (g (f U))) (10*T) →
        Pf Ξ (eqAt (targetSite (g ∘ f ∘ α)) r (g x) a) (50*T) →
        Pf Ξ (eqAt (targetSite (g ∘ f ∘ α)) r (g y) b) (50*T) → Pf Ξ .bot d) →
      Pf Δ .bot (max d (100*T) + 2^160)

structure GraphOn (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) G) 512
  fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (functional (0 : Fin 1))) (310*T)
  row : TraceRows Γ α S U G
  resolve : Resolve Γ α S U G

theorem GraphOn.map (a : GraphOn Γ α S U G) (i : Force.extend f Γ Δ) :
    GraphOn Δ (f ∘ α) (f S) (f U) (f G) :=
  ⟨carry i a.live,Force.carryTr i a.fn,fun j => a.row (comp i j),
    fun j => a.resolve (comp i j)⟩

/-- The actual input restriction suffices at the empty name. -/
theorem ZeroRows.ofFifth {ps : List (HF.Formula 5)} {k : Fin n}
    (a : Head ps Γ α W M L H t B k) (dom : Collection.Domain Γ α W M L S)
    (rows : TraceRows Γ α S (t 5) G) : ZeroRows Γ α G := by
  intro m Δ f i z low fixed zero
  have h := a.map i
  have v := validAt h.origin
  have r := Force.self (Listing.basis h.origin).order v
  have n := pad low.live (show 57 + 2^120 ≤ T by decide)
  exact pad (rows i (f (α 13)) z z v (pad r (by decide))
    ((dom.map i).small h.un low) n n fixed
    (pad (inFifth h.origin h.chain n zero) (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph
