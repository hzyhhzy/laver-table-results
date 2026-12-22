import Hub.ForcingMeasureSeed
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegress
section


/-! # Regressing a graph at the seed

The trace J is used on graphs from subsets of D to l, as well as on
subsets and points. Coverage gives an index below l for a value in s.
The transfer test is the instance of Transfer.regressive evaluated at s.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {D J s l a g i t : Fin n}

def descends (g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem 0 1)))

def regressiveAt (a g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (ex (andF (.mem 0 1) (entry g.succ.succ 1 0))))

def covers (J s l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ)
    (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1))))

def traceEntry (J s g t : Fin n) : HF.Formula n :=
  ex (andF (entry J.succ g.succ 0) (entry 0 s.succ t.succ))

def traceIndex (J s g i : Fin n) : HF.Formula n :=
  ex (andF (entry J.succ i.succ 0) (traceEntry J.succ s.succ g.succ 0))

def seedValue (J s g : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0))

def transferRegression (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (mapOn 0 1 l.succ.succ)
    (.imp (regressiveAt 1 0) (.imp (hit J.succ.succ s.succ.succ 1)
      (seedValue J.succ.succ s.succ.succ 0))))))

def regression (D J s l : Fin n) : HF.Formula n :=
  andF (covers J s l) (transferRegression D J s l)

def seedIndex (J s g l : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 l.succ) (traceIndex J.succ s.succ g.succ 0))

theorem regOrderedDepth (x y z : Fin n) : depth (ordered x y z) = 19 := by
  change depth (rename (SetArithmetic.three x y z) (ordered 0 1 2)) = 19
  rw [depth_rename]
  decide +kernel

macro "regress_bound" : tactic =>
  `(tactic| (simp only [price,R,regression,transferRegression,regressiveAt,seedIndex,
     traceIndex,seedValue,covers,traceEntry,descends,mapOn,functional,entry,
     hit,subset,regOrderedDepth,depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem regressionDepth (D J s l : Fin n) : depth (regression D J s l) ≤ 512 := by
  regress_bound

theorem mapOnRename (f : Fin n → Fin m) (g a l : Fin n) :
    rename f (mapOn g a l) = mapOn (f g) (f a) (f l) := rfl

theorem mapTraceIndex (f : Fin n → Fin m) (J s g i : Fin n) :
    rename f (traceIndex J s g i) = traceIndex (f J) (f s) (f g) (f i) := rfl

private theorem mapRegressive (f : Fin n → Fin m) (a g : Fin n) :
    rename f (regressiveAt a g) = regressiveAt (f a) (f g) := rfl

private theorem mapSeedValue (f : Fin n → Fin m) (J s g : Fin n) :
    rename f (seedValue J s g) = seedValue (f J) (f s) (f g) := rfl

theorem mapRegression (f : Fin n → Fin m) (D J s l : Fin n) :
    rename f (regression D J s l) = regression (f D) (f J) (f s) (f l) := by
  simp only [regression,transferRegression,Line.rename_and,rename,mapSub,mapOnRename,
    mapRegressive,mapHit,mapSeedValue]
  rfl

/-- Totality produces a graph value. Pointwise descent puts that same value
inside the argument, as required by the transfer test. -/
theorem regressiveOf (m : Pr Γ (mapOn g a l) 0) (r : Pr Γ (descends g) 0) :
    Pr Γ (regressiveAt a g) 128 := by
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  let u := andF (.mem 0 l.succ.succ) (entry g.succ.succ 1 0)
  let Θ := u :: Δ.map (rename Fin.succ)
  have y := (m.right (by regress_bound)).left (by regress_bound)
  have x : Pr Δ (.mem 0 a.succ) 0 := take List.mem_cons_self
  have z : Pr Δ (.imp (.mem 0 a.succ) (ex u)) 50 :=
    (y.fresh.weaken (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have e : Pr Θ (entry g.succ.succ 1 0) 24 :=
    (take (Γ:=Θ) (p:=u) (d:=0) List.mem_cons_self).right (by regress_bound)
  have f : Pr Θ (.imp (entry g.succ.succ 1 0) (.mem 0 1)) 4 :=
    ((r.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).fresh.weaken
      (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have pair := (ap f e).andI e (by regress_bound)
  have w : Pr Δ (ex (andF (.mem 0 1) (entry g.succ.succ 1 0))) 109 :=
    (ap z x).exE (pair.exFresh (by regress_bound)) (by unfold u; regress_bound) (by regress_bound)
  exact w.impI.allI.enlarge (by regress_bound) (by decide)

private theorem readIndex (v : Pr Γ (seedValue J s g) 132) (c : Pr Γ (covers J s l) 24) :
    Pr Γ (seedIndex J s g l) 320 := by
  let w := andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0)
  let Δ := w :: Γ.map (rename Fin.succ)
  have q : Pr Δ w 0 := take List.mem_cons_self
  have f : Pr Δ (.imp (.mem 0 s.succ)
      (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)))) 26 :=
    (c.fresh.weaken (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have b := ap f (q.left (by regress_bound))
  let u := andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)
  let Θ := u :: Δ.map (rename Fin.succ)
  have p : Pr Θ u 0 := take List.mem_cons_self
  have inc : Force.extend Fin.succ Δ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have h : Pr Θ (traceEntry J.succ.succ s.succ.succ g.succ.succ 1) 24 :=
    move inc (q.right (by regress_bound))
  have pair := (p.right (by regress_bound)).andI h (by regress_bound)
  have y : Pr Θ (traceIndex J.succ.succ s.succ.succ g.succ.succ 0) 60 :=
    Deriv.exI 1 pair (by regress_bound)
  have out := (p.left (by regress_bound)).andI y (by regress_bound)
  have r : Pr Δ (seedIndex J.succ s.succ g.succ l.succ) 144 :=
    b.exE (out.exFresh (by regress_bound)) (by regress_bound) (by regress_bound)
  exact pad (v.exE (q:=seedIndex J s g l) r (by regress_bound) (by regress_bound)) (by decide)

theorem regressionAt (v : Pr Γ (regression D J s l) 0)
    (ad : Pr Γ (subset a D) 51) (m : Pr Γ (mapOn g a l) 0)
    (r : Pr Γ (descends g) 0) (ha : Pr Γ (hit J s a) 51) :
    Pr Γ (seedIndex J s g l) 320 := by
  have i := specialize (v.right (by regress_bound)) a (by regress_bound)
  simp only [rename,mapSub,mapOnRename,mapRegressive,mapHit,mapSeedValue] at i
  have j := specialize i g (by regress_bound)
  simp only [rename,mapSub,mapOnRename,mapRegressive,mapHit,mapSeedValue] at j
  have f := ap (ap (ap (ap j ad) m) (regressiveOf m r)) ha
  exact readIndex (pad f (by decide)) (v.left (by regress_bound))

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictGraph
section



noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open private Seed.Support.openOrdered Seed.Support.partsOf Seed.Support.scope Seed.Support.witnesses
  from Hub.CodeSetOrderPairs
open Superhuge (subset mapOn)
open Seed.Support (orCases doubletonOut recordF)
variable {g t t' : Fin n}

private theorem doubleSubset (eq : Env Γ) (h : Pr Γ (doubleton x y z) 48)
    (l : Pr Γ (.mem x a) d) (r : Pr Γ (.mem y a) d) :
    Pr Γ (subset z a) (d+120) := by
  let H := HF.Formula.mem 0 z.succ
  let Θ := H::Γ.map (rename Fin.succ)
  have dt : Pr Θ (doubleton x.succ y.succ z.succ) 48 := extra H (h.subst Fin.succ)
  have q := doubletonOut dt (w:=0) (take (d:=0) List.mem_cons_self)
  have hl : Pr Θ (.mem x.succ a.succ) d := extra H (l.subst Fin.succ)
  have hr : Pr Θ (.mem y.succ a.succ) d := extra H (r.subst Fin.succ)
  have project (i : Fin (n+1)) (k : Pr Θ (.mem i a.succ) d) :
      Pr (.eq 0 i :: Θ) (.mem 0 a.succ) (d+32) := by
    have e := (eq.next H).push (.eq 0 i)
    have p : Pr (.eq 0 i :: Θ) (.eq 0 i) 0 := take List.mem_cons_self
    exact pad (ap (e.mem (e.symm p) (e.refl _)) (extra _ k)) (by omega)
  have u := orCases q (project _ hl) (project _ hr)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem rowStep (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (s : Pr Γ (doubleton x y z) 48)
    (l : Pr Γ (.mem x c) 100) (r : Pr Γ (.mem y c) 100) :
    Pr Γ (.mem z t) 221 :=
  powerUse p (doubleSubset eq s l r)

private theorem rowMem (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (l : Pr Γ (.mem x c) 100) (r : Pr Γ (.mem y c) 100)
    (o : ordered x y z ∈ Γ) : Pr Γ (.mem z t') 600 := by
  let Θ := Seed.Support.scope Γ x y z
  let M := Seed.Support.witnesses x y z
  let e := (eq.next (ex M)).next M
  have lift {P : HF.Formula n} {d} (h : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    extra M ((extra (ex M) (h.subst Fin.succ)).subst Fin.succ)
  have parts := Seed.Support.partsOf (Γ:=Θ)
    (x:=x.succ.succ) (y:=y.succ.succ) (w:=z.succ.succ) (i:=1) (j:=0) List.mem_cons_self
  have pw : Pr Θ (power c.succ.succ t.succ.succ) 24 := lift p
  have qw : Pr Θ (power t.succ.succ t'.succ.succ) 24 := lift q
  have a := rowStep e pw parts.singleton (lift l) (lift l)
  have b := rowStep e pw parts.both (lift l) (lift r)
  have endrow := doubleSubset e parts.outer a b
  exact pad (Seed.Support.openOrdered (p:=.mem z t') o (powerUse qw endrow)
    (of_decide_eq_true rfl)) (by decide)

private theorem hit (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (h : Pr Γ (subset a c) 48) (k : Pr Γ (subset b c) 48)
    (o : Pr Γ (ex (ex (recordF z a b))) 51) : Pr Γ (.mem z t') 800 := by
  let M := recordF z a b
  let Δ := ex M::Γ.map (rename Fin.succ)
  let Θ := M::Δ.map (rename Fin.succ)
  have e := (eq.next (ex M)).next M
  have lift {P : HF.Formula n} {d} (w : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    extra M ((extra (ex M) (w.subst Fin.succ)).subst Fin.succ)
  have i : Pr Δ (ex M) 0 := take List.mem_cons_self
  have j : Pr Θ M 0 := take List.mem_cons_self
  have v := j.right (of_decide_eq_true rfl)
  have ord := v.right (of_decide_eq_true rfl)
  have la : Pr Θ (subset a.succ.succ c.succ.succ) 48 := lift h
  have lb : Pr Θ (subset b.succ.succ c.succ.succ) 48 := lift k
  have l : Pr Θ (.mem 1 c.succ.succ) 100 :=
    pad (ap (specialize la 1 (of_decide_eq_true rfl)) (j.left (of_decide_eq_true rfl))) (by decide)
  have r : Pr Θ (.mem 0 c.succ.succ) 100 :=
    pad (ap (specialize lb 0 (of_decide_eq_true rfl)) (v.left (of_decide_eq_true rfl))) (by decide)
  let O := ordered 1 0 z.succ.succ
  have u := rowMem (x:=1) (y:=0) (z:=z.succ.succ) (c:=c.succ.succ)
    (t:=t.succ.succ) (t':=t'.succ.succ) (e.push O) (extra O (lift p)) (extra O (lift q))
    (extra O l) (extra O r) List.mem_cons_self
  have b := i.exE (q:=.mem z.succ t'.succ) (u.inlineProof ord)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (o.exE (q:=.mem z t') b (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem graphSubset (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (h : Pr Γ (subset a c) 48) (k : Pr Γ (subset b c) 48)
    (o : Pr Γ (mapOn g a b) 0) : Pr Γ (subset g t') 806 := by
  let H := HF.Formula.mem 0 g.succ
  have lift {P : HF.Formula n} {d} (w : Pr Γ P d) :
      Pr (H::Γ.map (rename Fin.succ)) (rename Fin.succ P) d := extra H (w.subst Fin.succ)
  have m : Pr Γ (.all (.imp (.mem 0 g.succ)
      (ex (ex (recordF 0 a.succ b.succ))))) 48 :=
    (o.right (by intersection_bound)).right (by intersection_bound)
  have z := ap (extra H (m.fresh.enlarge (r:=R) (by unfold recordF; intersection_bound) le_rfl))
    (take (d:=0) List.mem_cons_self)
  have w := hit (z:=0) (a:=a.succ) (b:=b.succ) (c:=c.succ) (t:=t.succ) (t':=t'.succ)
    (eq.next H) (lift p) (lift q) (lift h) (lift k) z
  exact w.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem Assumptions.graph (s : Assumptions Γ U) (l : Pr Γ (.mem a U) 0)
    (r : Pr Γ (.mem b U) 0) (o : Pr Γ (mapOn g a b) 0) : Pr Γ (.mem g U) 1666 := by
  refine s.withCommon (d:=1466) l r (by rw [depth]; decide) ?_
  intro m Δ f i s' c hc la lb
  refine s'.withPower (d:=1286) hc (of_decide_eq_true rfl) ?_
  intro j Θ g' j' s'' t ht p
  refine s''.withPower (d:=1106) ht (of_decide_eq_true rfl) ?_
  intro v Ξ h h' s''' w hb q
  have m0 := move (Force.comp (Force.comp i j') h') o
  rw [Seed.mapOnRename] at m0
  exact s'''.subset (y:=h (g' (f g))) hb (graphSubset s'''.eq (g:=h (g' (f g))) (a:=h (g' (f a))) (b:=h (g' (f b))) (c:=h (g' c)) (t:=h t) (t':=w)
    (move h' p) q (move (Force.comp j' h') la) (move (Force.comp j' h') lb) m0)

theorem Guard.mapOn (a : k ≤ j.val) (b : k ≤ l.val) : Guard (mapOn i j l) i k := by
  intro n Γ U σ s v _ t
  rw [Seed.mapOnRename] at t
  exact pad (s.graph (v j a) (v l b) t) (by unfold guardCost; omega)

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictGraph
