import Hub.CodeSetNumeral
import Two.Theory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSeed
section


/-! # The finite trace tests for a seed measure

Only the first formula mentions M. The remaining premises concern
the trace, its range and the three indicated Separation instances.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF)
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m : Nat}

inductive Slice where
  | meet
  | complement
  | cone

def hitF : HF.Formula 3 := ex (andF (entry 1 3 0) (.mem 2 0))
def pointF : HF.Formula 3 := ex (andF (entry 1 3 0) (.mem 0 2))
def hit (J s a : Fin n) := rename (three J s a) hitF
def point (J s a : Fin n) := rename (three J s a) pointF
def inhabited (a : Fin n) : HF.Formula n := ex (.mem 0 a.succ)

def literal (z : Slice) (x b : Fin n) : HF.Formula n :=
  match z with
  | .meet => .mem x b
  | .complement => notF (.mem x b)
  | .cone => .mem b x

def value (z : Slice) (J s b : Fin n) : HF.Formula n :=
  match z with
  | .meet => hit J s b
  | .complement => notF (hit J s b)
  | .cone => point J s b

def allowed (z : Slice) (D l b : Fin n) : HF.Formula n :=
  match z with
  | .meet | .complement => subset b D
  | .cone => .mem b l

def every (z : Slice) (c b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 c.succ) (literal z 0 b.succ))

def equation (z : Slice) (c a b : Fin n) : HF.Formula n :=
  .all (both (.mem 0 c.succ) (andF (.mem 0 a.succ) (literal z 0 b.succ)))

def receipt (z : Slice) (J s a b c : Fin n) : HF.Formula n :=
  andF (equation z c a b) (.imp (hit J s a) (.imp (value z J s b) (hit J s c)))

def slice (z : Slice) (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (allowed z D.succ.succ l.succ.succ 0)
    (ex (receipt z J.succ.succ.succ s.succ.succ.succ 2 1 0)))))

def defines (M D J s : Fin n) : HF.Formula n :=
  .all (both (.mem 0 M.succ) (andF (subset 0 D.succ) (hit J.succ s.succ 0)))

def reflects (D J s : Fin n) : HF.Formula n :=
  .all (.imp (subset 0 D.succ) (.imp (hit J.succ s.succ 0) (inhabited 0)))

def monotone (D J s : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (subset 0 D.succ.succ)
    (.imp (subset 1 0) (.imp (hit J.succ.succ s.succ.succ 1) (hit J.succ.succ s.succ.succ 0))))))

def enumerates (J s l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 l.succ) (point J.succ s.succ 0))

def laws (M D J s l : Fin n) :=
  [defines M D J s, hit J s D, reflects D J s, monotone D J s, enumerates J s l,
    slice .meet D J s l, slice .complement D J s l, slice .cone D J s l]

theorem mapHit (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (hit J s a) = hit (f J) (f s) (f a) := by
  rw [hit,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem mapPoint (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (point J s a) = point (f J) (f s) (f a) := by
  rw [point,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem mapSub (f : Fin n → Fin m) (a b : Fin n) :
    rename f (subset a b) = subset (f a) (f b) := rfl
theorem mapLiteral (z : Slice) (f : Fin n → Fin m) (a b : Fin n) :
    rename f (literal z a b) = literal z (f a) (f b) := by cases z <;> rfl
theorem mapAllowed (z : Slice) (f : Fin n → Fin m) (D l b : Fin n) :
    rename f (allowed z D l b) = allowed z (f D) (f l) (f b) := by cases z <;> rfl
theorem mapValue (z : Slice) (f : Fin n → Fin m) (J s a : Fin n) :
    rename f (value z J s a) = value z (f J) (f s) (f a) := by
  cases z with
  | meet => exact mapHit ..
  | cone => exact mapPoint ..
  | complement => exact congrArg (fun p => notF p) (mapHit f J s a)

theorem mapReceipt (z : Slice) (f : Fin n → Fin m) (J s a b c : Fin n) :
    rename f (receipt z J s a b c) = receipt z (f J) (f s) (f a) (f b) (f c) := by
  simp only [receipt,equation,both,Line.rename_and,rename,mapLiteral,mapValue,mapHit]
  rfl

theorem mapLaws (f : Fin n → Fin m) (M D J s l : Fin n) :
    (laws M D J s l).map (rename f) = laws (f M) (f D) (f J) (f s) (f l) := by
  simp only [laws,List.map_cons,List.map_nil,defines,both,reflects,monotone,enumerates,
    slice,inhabited,Line.rename_ex,Line.rename_and,mapReceipt,mapAllowed,mapHit,mapPoint,mapSub,rename]
  rfl

theorem hitDepth (J s a : Fin n) : depth (hit J s a) ≤ 40 := by
  rw [hit,depth_rename]
  decide +kernel
theorem pointDepth (J s a : Fin n) : depth (point J s a) ≤ 40 := by
  rw [point,depth_rename]
  decide +kernel

/-- Fixed formulas leave room for two eliminations and the guard costs. -/
macro "measure_bound" : tactic =>
  `(tactic| (simp only [price,R,laws,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
       implies_true,and_true,defines,reflects,monotone,enumerates,slice,receipt,equation,
       value,literal,allowed,hit,point,inhabited,every,subset,notF,both,orF,
       depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem smallLaws (M D J s l : Fin n) : ∀ z ∈ laws M D J s l, depth z ≤ 512 := by
  measure_bound

variable {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {M D J s l a b : Fin n} {d e : Nat}

structure Has (Γ : List (HF.Formula n)) (M D J s l : Fin n) : Prop where
  facts : ∀ p ∈ laws M D J s l, p ∈ Γ

theorem Has.map (h : Has Γ M D J s l) (i : Force.extend f Γ Δ) :
    Has Δ (f M) (f D) (f J) (f s) (f l) := by
  constructor
  intro y hy
  rw [← mapLaws] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact i _ (h.facts _ hx)

theorem Has.test (h : Has Γ M D J s l) (a : Fin n) :
    Pr Γ (both (.mem a M) (andF (subset a D) (hit J s a))) 2 := by
  have t : Pr Γ (defines M D J s) 0 := take (h.facts _ List.mem_cons_self)
  have i := specialize t a (by measure_bound)
  simp only [both,Line.rename_and,mapSub,mapHit,rename] at i
  exact i

theorem Has.read (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) d) :
    Pr Γ (subset a D) (d+51) ∧ Pr Γ (hit J s a) (d+51) := by
  have i := ap ((h.test a).left (by measure_bound)) v
  exact ⟨pad (i.left (by measure_bound)) (by omega),pad (i.right (by measure_bound)) (by omega)⟩

theorem Has.write (h : Has Γ M D J s l) (i : Pr Γ (subset a D) d)
    (j : Pr Γ (hit J s a) e) : Pr Γ (.mem a M) (max d e+51) := by
  have v := (h.test a).right (by measure_bound)
  exact pad (ap v (i.andI j (by measure_bound))) (by omega)

theorem Has.seed (h : Has Γ M D J s l) : Pr Γ (hit J s D) 0 :=
  take (h.facts _ (.tail _ List.mem_cons_self))

theorem Has.nonempty (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) 0) :
    Pr Γ (inhabited a) 54 := by
  have x : Pr Γ (reflects D J s) 0 := take (h.facts _ (.tail _ (.tail _ List.mem_cons_self)))
  have b := specialize x a (by measure_bound)
  simp only [mapSub,rename,mapHit] at b
  exact pad (ap (ap b (h.read v).1) (h.read v).2) (by decide)

theorem Has.increase (h : Has Γ M D J s l) (v : Pr Γ (.mem a M) 0)
    (ab : Pr Γ (subset a b) 0) (bd : Pr Γ (subset b D) 0) : Pr Γ (.mem b M) 128 := by
  have x : Pr Γ (monotone D J s) 0 :=
    take (h.facts _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have z := specialize x a (by measure_bound)
  have y := specialize z b (by
    simp only [rename,mapSub,mapHit]
    measure_bound)
  simp only [mapSub,rename,mapHit] at y
  obtain ⟨ad,ha⟩ := h.read v
  exact pad (h.write bd (ap (ap (ap (ap y ad) bd) ab) ha)) (by decide)

theorem Has.inRange (h : Has Γ M D J s l) (v : Pr Γ (.mem a l) 0) :
    Pr Γ (point J s a) 4 := by
  have x : Pr Γ (enumerates J s l) 0 :=
    take (h.facts _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have i := specialize x a (by measure_bound)
  simp only [rename,mapPoint] at i
  exact pad (ap i v) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice
section


/-! # Common proof of largeness for intersections, complements and cones -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n d e : Nat} {Γ : List (HF.Formula n)} {M D J s l a b c : Fin n}
  {z : Slice} {p : HF.Formula n}

theorem Has.push (h : Has Γ M D J s l) (v : HF.Formula n) : Has (v :: Γ) M D J s l :=
  ⟨fun _ i => .tail _ (h.facts _ i)⟩

theorem Has.fresh (h : Has Γ M D J s l) :
    Has (Γ.map (rename Fin.succ)) M.succ D.succ J.succ s.succ l.succ :=
  h.map (f:=Fin.succ) (fun _ i => List.mem_map_of_mem i)

theorem selfSub (a : Fin n) (Γ : List (HF.Formula n)) : Pr Γ (subset a a) 6 := by
  have t : Pr (HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)) (.mem 0 a.succ) 0 :=
    take List.mem_cons_self
  exact t.impI.allI.enlarge (by measure_bound) le_rfl

theorem subTrans (x : Pr Γ (subset a b) d) (y : Pr Γ (subset b c) e) :
    Pr Γ (subset a c) (max d e+10) := by
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  have z : Pr Δ (.mem 0 a.succ) 0 := take List.mem_cons_self
  have i := x.fresh.weaken (Θ:=Δ) (fun _ t => .tail _ t)
  have j := y.fresh.weaken (Θ:=Δ) (fun _ t => .tail _ t)
  exact (j.mp (i.mp z)).impI.allI.enlarge (by measure_bound) (by omega)

theorem Has.full (h : Has Γ M D J s l) : Pr Γ (.mem D M) 57 :=
  h.write (selfSub D Γ) h.seed

private theorem Has.sliceAt (h : Has Γ M D J s l) (z : Slice) (a b : Fin n)
    (aa : Pr Γ (subset a D) 128) (bb : Pr Γ (allowed z D l b) 128) :
    Pr Γ (ex (receipt z J.succ s.succ a.succ b.succ 0)) 132 := by
  have test : Pr Γ (slice z D J s l) 0 := by
    apply take
    apply h.facts
    refine .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ?_))))
    cases z with
    | meet => exact List.mem_cons_self
    | complement => exact .tail _ List.mem_cons_self
    | cone => exact .tail _ (.tail _ List.mem_cons_self)
  have f := specialize test a (by cases z <;> measure_bound)
  simp only [rename,Line.rename_ex,mapReceipt,mapSub,mapAllowed] at f
  have g := specialize f b (by cases z <;> measure_bound)
  simp only [rename,Line.rename_ex,mapReceipt,mapSub,mapAllowed] at g
  exact pad (ap (ap g aa) bb) (by decide)

private theorem parts (f : Pr Γ (equation z c a b) 24) :
    Pr Γ (subset c a) 96 ∧ Pr Γ (every z c b) 96 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have g : Pr (Γ.map (rename Fin.succ))
      (both (.mem 0 c.succ) (andF (.mem 0 a.succ) (literal z 0 b.succ))) 26 :=
    f.fresh.enlarge (by cases z <;> measure_bound) le_rfl
  have x : Pr Δ (.mem 0 c.succ) 0 := take List.mem_cons_self
  have u := ap ((g.left (by cases z <;> measure_bound)).weaken (fun _ i => .tail _ i)) x
  have i := u.left (by cases z <;> measure_bound)
  have j := u.right (by cases z <;> measure_bound)
  exact ⟨i.impI.allI.enlarge (by measure_bound) (by decide),
    j.impI.allI.enlarge (by cases z <;> measure_bound) (by decide)⟩

private theorem Has.fromReceipt (h : Has Γ M D J s l)
    (f : Pr Γ (receipt z J s a b c) 0)
    (xa : Pr Γ (subset a D) 128) (hitA : Pr Γ (hit J s a) 128)
    (hitB : Pr Γ (value z J s b) 128) :
    Pr Γ (.mem c M) 192 ∧ Pr Γ (subset c a) 96 ∧ Pr Γ (every z c b) 96 := by
  have p := parts (f.left (by cases z <;> measure_bound))
  have y := f.right (by cases z <;> measure_bound)
  have g := h.write (subTrans p.1 xa) (ap (ap y hitA) hitB)
  exact ⟨pad g (by decide),p⟩

/-- This stronger conclusion keeps the subset of the original argument
for all three slices. -/
def large (z : Slice) (M a b : Fin n) :=
  ex (andF (.mem 0 M.succ) (andF (subset 0 a.succ) (every z 0 b.succ)))

private theorem mapEvery (z : Slice) {m : Nat} (f : Fin n → Fin m) (c b : Fin n) :
    rename f (every z c b) = every z (f c) (f b) := by
  cases z <;> rfl

theorem Has.largeSlice (h : Has Γ M D J s l) (z : Slice) (a b : Fin n)
    (xa : Pr Γ (subset a D) 128) (hitA : Pr Γ (hit J s a) 128)
    (xb : Pr Γ (allowed z D l b) 128) (hitB : Pr Γ (value z J s b) 128) :
    Pr Γ (large z M a b) 304 := by
  have f := h.sliceAt z a b xa xb
  let r := receipt z J.succ s.succ a.succ b.succ 0
  let Δ := r :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have q := move i xa
  have u := move i hitA
  have v := move i hitB
  rw [mapSub] at q
  rw [mapHit] at u
  rw [mapValue] at v
  obtain ⟨hc,ca,cb⟩ := (h.map i).fromReceipt (z:=z) (c:=0) (take List.mem_cons_self) q u v
  have ans := hc.andI (ca.andI cb (by cases z <;> measure_bound)) (by cases z <;> measure_bound)
  have out : Pr Δ (rename Fin.succ (large z M a b)) 256 := by
    rw [large,Line.rename_ex]
    refine pad (Deriv.exI 0 (d:=216) ?_ ?_) (by decide)
    · simp only [Line.rename_and,rename,mapSub,mapEvery]
      exact ans
    · simp only [Line.rename_and,rename,mapSub,mapEvery]
      cases z <;> measure_bound
  exact f.exE out (by cases z <;> measure_bound)
    (by unfold large; cases z <;> measure_bound)

def witness (z : Slice) (M b : Fin n) :=
  ex (andF (.mem 0 M.succ) (every z 0 b.succ))

theorem forget (f : Pr Γ (large z M a b) 304) : Pr Γ (witness z M b) 352 := by
  let r := andF (.mem 0 M.succ) (andF (subset 0 a.succ) (every z 0 b.succ))
  let Δ := r :: Γ.map (rename Fin.succ)
  have v : Pr Δ r 0 := take List.mem_cons_self
  unfold r at v
  have h := v.left (by cases z <;> measure_bound)
  have w := (v.right (by cases z <;> measure_bound)).right (by cases z <;> measure_bound)
  have pair := h.andI w (by cases z <;> measure_bound)
  have out : Pr Δ (rename Fin.succ (witness z M b)) 96 := by
    rw [witness,Line.rename_ex]
    refine pad (Deriv.exI 0 (d:=72) ?_ ?_) (by decide)
    · simp only [Line.rename_and,rename,mapEvery]
      exact pair
    · simp only [Line.rename_and,rename,mapEvery]
      cases z <;> measure_bound
  exact f.exE out (by cases z <;> measure_bound)
    (by unfold witness; cases z <;> measure_bound)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureFilter
section


/-! # Deriving the ultrafilter and fineness clauses from the bounded trace -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF ultrafilter fine)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)

variable {n : Nat} {Γ : List (HF.Formula n)} {M D J s l a b : Fin n}

theorem Has.proper (h : Has Γ M D J s l) :
    Pr Γ (.all (.imp (.mem 0 M.succ) (andF (subset 0 D.succ) (inhabited 0)))) 84 := by
  let Δ := HF.Formula.mem 0 M.succ :: Γ.map (rename Fin.succ)
  have q : Pr Δ (.mem 0 M.succ) 0 := take List.mem_cons_self
  have k := h.fresh.push (.mem 0 M.succ)
  have y := (k.read q).1.andI (k.nonempty q) (by measure_bound)
  exact y.impI.allI.enlarge (by measure_bound) le_rfl

theorem Has.upward (h : Has Γ M D J s l) :
    Pr Γ (.all (.all (.imp (.mem 1 M.succ.succ)
      (.imp (subset 1 0) (.imp (subset 0 D.succ.succ) (.mem 0 M.succ.succ)))))) 142 := by
  let Δ := subset 0 D.succ.succ :: subset 1 0 :: HF.Formula.mem 1 M.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have t := ((h.fresh.fresh.push (.mem 1 M.succ.succ)).push (subset 1 0)).push
    (subset 0 D.succ.succ)
  have a : Pr Δ (.mem 1 M.succ.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have b : Pr Δ (subset 1 0) 0 := take (.tail _ List.mem_cons_self)
  have c : Pr Δ (subset 0 D.succ.succ) 0 := take List.mem_cons_self
  exact (t.increase a b c).impI.impI.impI.allI.allI.enlarge (by measure_bound) le_rfl

theorem Has.meet (h : Has Γ M D J s l) :
    Pr Γ (.all (.all (.imp (.mem 1 M.succ.succ)
      (.imp (.mem 0 M.succ.succ) (large .meet M.succ.succ 1 0))))) 316 := by
  let Δ := HF.Formula.mem 0 M.succ.succ :: HF.Formula.mem 1 M.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have t := (h.fresh.fresh.push (.mem 1 M.succ.succ)).push (.mem 0 M.succ.succ)
  have a : Pr Δ (.mem 1 M.succ.succ) 0 := take (.tail _ List.mem_cons_self)
  have b : Pr Δ (.mem 0 M.succ.succ) 0 := take List.mem_cons_self
  obtain ⟨xa,ha⟩ := t.read a
  obtain ⟨xb,hb⟩ := t.read b
  have v := t.largeSlice .meet 1 0 (pad xa (by decide)) (pad ha (by decide))
    (pad xb (by decide)) (pad hb (by decide))
  exact v.impI.impI.allI.allI.enlarge (by unfold large; measure_bound) le_rfl

theorem Has.alternative (h : Has Γ M D J s l) :
    Pr Γ (.all (.imp (subset 0 D.succ)
      (.imp (.imp (.mem 0 M.succ) .bot) (witness .complement M.succ 0)))) 360 := by
  let neg := HF.Formula.imp (.mem 0 M.succ) .bot
  let Δ := neg :: subset 0 D.succ :: Γ.map (rename Fin.succ)
  have t := (h.fresh.push (subset 0 D.succ)).push neg
  have x : Pr Δ (subset 0 D.succ) 0 := take (.tail _ List.mem_cons_self)
  have y : Pr Δ neg 0 := take List.mem_cons_self
  have no : Pr Δ (notF (hit J.succ s.succ 0)) 54 := by
    let v := hit J.succ s.succ 0
    have w : Pr (v :: Δ) v 0 := take List.mem_cons_self
    have a := (t.push v).write (x.weaken (fun _ i => .tail _ i)) w
    have c := ap (y.weaken (fun _ i => .tail _ i)) a
    exact c.impI.enlarge (by unfold v; measure_bound) le_rfl
  have v := t.largeSlice .complement D.succ 0 (pad (selfSub _ _) (by decide))
    (pad t.seed (by decide)) (pad x (by decide)) (pad no (by decide))
  exact (forget v).impI.impI.allI.enlarge (by unfold witness neg; measure_bound) le_rfl

theorem Has.cones (h : Has Γ M D J s l) : Pr Γ (fine M l) 358 := by
  let Δ := HF.Formula.mem 0 l.succ :: Γ.map (rename Fin.succ)
  have t := h.fresh.push (.mem 0 l.succ)
  have x : Pr Δ (.mem 0 l.succ) 0 := take List.mem_cons_self
  have v := t.largeSlice .cone D.succ 0 (pad (selfSub _ _) (by decide))
    (pad t.seed (by decide)) (pad x (by decide)) (pad (t.inRange x) (by decide))
  exact (forget v).impI.allI.enlarge (by unfold witness; measure_bound) le_rfl

theorem Has.filter (h : Has Γ M D J s l) : Pr Γ (ultrafilter M D) 456 := by
  have a := h.meet.andI h.alternative (by unfold large witness; measure_bound)
  have b := h.upward.andI a (by unfold large witness; measure_bound)
  have c := h.proper.andI b (by unfold large witness; measure_bound)
  exact h.full.andI c (by unfold large witness; measure_bound)

abbrev premises := laws (0 : Fin 5) 1 2 3 4
def result : HF.Formula 5 := andF (ultrafilter 0 1) (fine 0 4)

theorem ordinary : Pr premises result 480 := by
  have t : Has premises 0 1 2 3 4 := ⟨fun _ e => e⟩
  exact t.filter.andI t.cones (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureAssemble
section




/-! # From bounded trace, cardinal and reflection inputs to the rank sentence

The arguments are U, the two checked ordinals, the measure, its domain,
the trace and the seed. The trace and domain are shared by all hypotheses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (uncountableCardinal ultrafilter fine complete normal)
open Two (domain)
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction
open private Line.rename_ex from Hub.ClassCost

def pairInputs : List (HF.Formula 7) :=
  [.mem 1 2, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2,
    complete 3 1, normal 3 2]

def cutInputs : List (HF.Formula 7) := [cut 0 1, low 0 1, down 0, first 1 2, next 1 2]

def traceInputs : List (HF.Formula 7) := (pairInputs ++ cutInputs) ++ laws 3 4 5 6 2

theorem traceDepth : ∀ v ∈ traceInputs, depth v ≤ 512 := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · have t : ∀ u ∈ pairInputs ++ cutInputs, depth u ≤ 512 := by
      simp only [pairInputs,cutInputs,List.cons_append,List.nil_append,List.forall_mem_cons,
        List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      decide +kernel
    exact t _ h
  exact smallLaws 3 4 5 6 2 v h

private theorem fromPair {v : HF.Formula 7} (i : v ∈ pairInputs) : Pr traceInputs v 0 :=
  take (List.mem_append_left _ (List.mem_append_left _ i))

private def block : HF.Formula 9 :=
  andF (domain 1 3 4) (andF (ultrafilter 0 1)
    (andF (fine 0 4) (andF (complete 0 3) (normal 0 4))))

private theorem measureBlock : Pr traceInputs (ex (ex block)) 528 := by
  have a : Has traceInputs 3 4 5 6 2 := ⟨fun _ i => List.mem_append_right _ i⟩
  have d : Pr traceInputs (domain 4 1 2) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have c : Pr traceInputs (complete 3 1) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have n : Pr traceInputs (normal 3 2) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have both := c.andI n (by decide +kernel)
  have rest := a.cones.andI both (by decide +kernel)
  have body := d.andI (a.filter.andI rest (by decide +kernel)) (by decide +kernel)
  refine Deriv.exI 4 ?_ (by decide +kernel)
  rw [Line.rename_ex]
  refine Deriv.exI 3 ?_ (by decide +kernel)
  exact body

theorem huge : Pr traceInputs (big 1 2) 600 := by
  have lt : Pr traceInputs (.mem 1 2) 0 := fromPair List.mem_cons_self
  have k : Pr traceInputs (uncountableCardinal 1) 0 :=
    fromPair (.tail _ List.mem_cons_self)
  have l : Pr traceInputs (uncountableCardinal 2) 0 :=
    fromPair (.tail _ (.tail _ List.mem_cons_self))
  have h := l.andI measureBlock (by decide +kernel)
  exact lt.andI (k.andI h (by decide +kernel)) (by decide +kernel)

/-- Only the seven named parameters are needed, even for internal (nonstandard)
ordinals. The large pair is proved before introducing the two reflected ordinals. -/
theorem assemble : Pr traceInputs (conclusion 0) 601 := by
  let Γ := big (1 : Fin 7) 2 :: traceInputs
  have a : Ready Γ 0 1 2 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact .tail _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    rcases List.mem_cons.mp h with rfl | i
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append_left _ (List.mem_append_right _ (show z ∈ cutInputs from i)))
  exact (huge.cut (reflect a)).enlarge (by decide +kernel) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureAssemble
