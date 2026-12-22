import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet
import Hub.ForcingBearingPin
import Hub.CodeUnionQuotient

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapOne
section




/-! # Reading the stage and witness clauses at their actual arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open private Clause.keep Clause.slot Clause.moveLaw
  from Hub.LogicCost
open private Measure.Pinned.reflectExact
  from Hub.ForcingBearingPin

theorem fitsGap (h : depth p ≤ 1000) : price p + 64 ≤ K := by unfold K price; omega
theorem capGap (h : depth p ≤ 1000) : price p ≤ K := by unfold K price; omega

private theorem oneShape (P : HF.Formula 1) :
    Clause.law (.move P) =
      .all (.all (.imp (andF (entry 2 1 0) emptyTail)
        (andF ((Premise.atIndex P 1).imp (Premise.atIndex P 0))
          ((Premise.atIndex P 0).imp (Premise.atIndex P 1))))) := by
  have a : Clause.keep (k:=2) 1 ∘ Clause.slot (k:=1) 1 = fun _ => (1 : Fin 3) :=
    funext (Fin.cases rfl fun i => i.elim0)
  have b : Clause.slot (k:=2) 1 = fun _ => (0 : Fin 3) :=
    funext (Fin.cases rfl fun i => i.elim0)
  simp only [Clause.law,Clause.moveLaw,a,b]
  rfl

theorem renIndex (f : Fin n → Fin m) (P : HF.Formula 1) (x : Fin n) :
    rename f (Premise.atIndex P x) = Premise.atIndex P (f x) := by
  rw [Premise.atIndex,Line.rename_comp]
  rfl

theorem applyOne (s : depth P ≤ 600) (law : Pf Γ (registered E (.move P)) h)
    (xy : Pf Γ (entry E x y) d) (px : Pf Γ (Premise.atIndex P x) k) :
    Pf Γ (Premise.atIndex P y) (max (max h d) k + 64) := by
  have r : depth (Clause.law (.move P)) ≤ 645 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*1)) 40)
  rw [registered,oneShape] at law
  rw [oneShape] at r
  have a := law.specialise x (capGap (r.trans (by decide)))
  have b := a.specialise y (capGap (by simp only [depth] at r ⊢; omega))
  simp only [Line.rename_and,rename,renIndex] at b
  have c : Pf Γ ((andF (entry E x y) emptyTail).imp
      (andF ((Premise.atIndex P x).imp (Premise.atIndex P y))
        ((Premise.atIndex P y).imp (Premise.atIndex P x)))) (h+4) := b
  have i := xy.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have j := (ap c i).left (capGap (by
    simp only [depth_and,depth,Premise.atIndex,depth_rename]; omega))
  exact pad (ap j px) (by omega)

theorem pullOne {Q : HF.Formula 2} (sm : depth Q ≤ 600)
    (law : Pf Γ (registered E (.reflect Q)) h)
    (dom : Pf Γ (image E u) d) (hx : Pf Γ (binary Q x u) k) :
    Pf Γ (ex (ready Q E.succ 0 u.succ)) (max (max h d) k+48) := by
  have s : depth (Clause.law (.reflect Q)) ≤ 645 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*1)) 40)
  rw [registered,Measure.Pinned.reflectExact] at law
  rw [Measure.Pinned.reflectExact] at s
  have b := law.specialise u (capGap (s.trans (by decide)))
  simp only [Line.rename_ex,Line.rename_and,Measure.Pinned.ready,rename,renBinary] at b
  have a : Pf Γ ((andF (image E u) emptyTail).imp
      ((ex (binary Q 0 u.succ)).imp (ex (ready Q E.succ 0 u.succ)))) (h+2) := b
  have old : Pf Γ (ex (binary Q 0 u.succ)) (k+12) := by
    refine Deriv.exI x ?_ (capGap (by simp only [depth_ex,binary,depth_rename]; omega))
    rw [renBinary]
    exact hx
  have pre := dom.andI (emptyProof Γ) (of_decide_eq_true rfl)
  exact pad (ap (ap a pre) old) (by omega)

theorem ordinalStep (st : Pf Γ (Premise.atIndex dcStage z) d)
    (yz : Pf Γ (.mem y z) h) (xy : Pf Γ (.mem x y) k) :
    Pf Γ (.mem x z) (max (max d h) k + 128) := by
  have sz : depth (Premise.atIndex dcStage z) ≤ 580 :=
    (depth_rename ..).le.trans stageDepth
  simp only [Premise.atIndex,dcStage,Orders.both,stage,Line.rename_and] at st sz
  have a := st.left (capGap (sz.trans (by decide)))
  rw [depth_and] at sz
  have b := a.left (capGap (by omega))
  rw [depth_and] at sz
  have c := b.left (capGap (by omega))
  have v : Pf Γ (Q5Bounds.Theory.ordinalFormula z) (d+72) := c
  exact pad (Order.Compose.trans v yz xy) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapOne

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapApply
section


/-! # Specialising a movement test at two edges of a fixed graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary bothWays registered emptyTail emptyProof renBinary)
open Force (Pf K pad ap get carry)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n h d : Nat} {Γ : List (HF.Formula n)} {E x y u v k l b : Fin n}

open private Measure.Pinned.moveExact Measure.Pinned.capacity
  from Hub.ForcingBearingPin

theorem applyTwo {P : HF.Formula 2} (s : depth P ≤ 600)
    (law : Pf Γ (registered E (.move P)) h)
    (xy : Pf Γ (entry E x y) d) (uv : Pf Γ (entry E u v) d) :
    Pf Γ (bothWays P x u y v) (max h d + 100) := by
  have bound : depth (Clause.law (.move P)) ≤ 650 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*2)) 40)
  rw [registered,Measure.Pinned.moveExact] at law
  rw [Measure.Pinned.moveExact] at bound
  have b := law.specialise u (Measure.Pinned.capacity (bound.trans (by decide)))
  have c := b.specialise x (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  have r := c.specialise v (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  have t := r.specialise y (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  simp only [bothWays,Line.rename_and,rename,renBinary] at t
  have pass : Pf Γ ((andF (entry E x y) (andF (entry E u v) emptyTail)).imp
      (bothWays P x u y v)) (h+8) := t
  have tail := uv.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have inp := xy.andI tail (of_decide_eq_true rfl)
  exact pad (ap pass inp) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
section



/-! # The two regions used for both stage reflections
The graph has domain R. Its image of W contains R, and every stage in W
is below the critical image l. Both reflections use this same bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)

/-- The graph's domain is exactly R. -/
def total (E R : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 R.succ) (image E.succ 0))
def covered (E R : Fin n) : HF.Formula n :=
  .all (.imp (image E.succ 0) (.mem 0 R.succ))
def bound (W l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 W.succ) (.imp (atIndex dcStage 0) (.mem 0 l.succ)))


/-- The image of W contains the public domain R. -/
def incCut (r t : Fin n) : HF.Formula n := .all (.imp (.mem 0 r.succ) (.mem 0 t.succ))
def canopy (E W R : Fin n) : HF.Formula n :=
  ex (andF (entry E.succ W.succ 0) (incCut R.succ 0))

def ordLink (x y r : Fin n) : HF.Formula n :=
  (Q5Bounds.Theory.ordinalFormula x).imp ((Q5Bounds.Theory.ordinalFormula y).imp
    ((HF.Formula.mem x r).imp (((HF.Formula.mem x y).imp .bot).imp
      (((HF.Formula.mem y x).imp .bot).imp (.mem y r)))))

/-- Pure set theory discharge, supplied in the rank context. -/
def axis (n : Nat) : HF.Formula n := .all (.all (.all (ordLink 2 1 0)))

theorem openCanopy (a : Pf Γ (canopy E W R) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (entry (f E) (f W) y) 0 → Pf Δ (incCut (f R) y) 0 →
        Pf Δ (rename f p) h) :
    Pf Γ p (max d (24+h)+48) := by
  let b := entry E.succ W.succ 0
  let c := incCut R.succ 0
  let Ω := andF b c :: Γ.map (rename Fin.succ)
  have q : Pf Ω (andF b c) 0 := get (.head _)
  have i : Force.extend Fin.succ Γ (b :: c :: Ω) :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have r := body i 0 (get (.head _)) (get (.tail _ (.head _)))
  have w : Pf Ω (rename Fin.succ p) (24+h) := by
    apply r.supplyAll le_rfl
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact q.left (of_decide_eq_true rfl)
    rcases List.mem_cons.mp hv with rfl|hv
    · exact q.right (of_decide_eq_true rfl)
    exact get hv
  exact a.exE w (of_decide_eq_true rfl) (fitsGap (sz.trans (by decide)))

structure Area (Γ : List (HF.Formula n)) (E W R l : Fin n) : Prop where
  domain : Pf Γ (total E R) 0
  inside : Pf Γ (covered E R) 0
  cut : Pf Γ (bound W l) 0
  left : Pf Γ (canopy E W R) 0
  compare : Pf Γ (axis n) 0
  lower : Pf Γ (atIndex Premise.downward E) 0
  send : Pf Γ (registered E (.move dcStage)) 0
  pass : Pf Γ (registered E (.move (boundedStage dcStage))) 0
  reflect : Pf Γ (registered E (.reflect (stageAbove dcStage))) 0
  relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0

theorem renLaw (c : Clause) (i : Force.extend f Γ Δ) (h : Pf Γ (registered E c) d) :
    Pf Δ (registered (f E) c) d := by
  have u := carry i h
  rw [registered,Line.rename_comp] at u
  exact u

theorem canopyPull (law : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (xy : Pf Γ (entry E x y) d) (a : Pf Γ (canopy E W R) 0) :
    Pf Γ ((HF.Formula.mem y R).imp (.mem x W)) (d+204) := by
  apply pad (openCanopy (p:=(HF.Formula.mem y R).imp (.mem x W)) (h:=d+130)
    a (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i z wz inc
  have t := applyTwo (P:=.mem 0 1) (by decide) (renLaw _ i law)
    (show Pf Δ (entry (f E) (f x) (f y)) d from carry i xy) (pad wz (by omega))
  have q : Pf Δ ((HF.Formula.mem (f y) z).imp (.mem (f x) (f W))) (max 0 d+100+24) :=
    t.right (of_decide_eq_true rfl)
  have h : Pf Δ ((HF.Formula.mem (f y) (f R)).imp (.mem (f y) z)) 2 :=
    (inc.allE (f y)).enlarge (of_decide_eq_true rfl) le_rfl
  have w := ap (Order.extra (.mem (f y) (f R)) q)
    (ap (Order.extra (.mem (f y) (f R)) h) (show Pf ((HF.Formula.mem (f y) (f R)) :: Δ)
      (.mem (f y) (f R)) 0 from get List.mem_cons_self))
  exact w.impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem Area.map (s : Area Γ E W R l) (i : Force.extend f Γ Δ) :
    Area Δ (f E) (f W) (f R) (f l) := by
  have t := carry i s.cut
  simp only [bound,rename,renIndex] at t
  have y := carry i s.lower
  rw [renIndex] at y
  exact ⟨carry i s.domain,carry i s.inside,t,carry i s.left,carry i s.compare,y,
    renLaw _ i s.send,renLaw _ i s.pass,renLaw _ i s.reflect,renLaw _ i s.relate⟩

theorem Area.below (s : Area Γ E W R l) (hx : Pf Γ (.mem x W) d)
    (px : Pf Γ (atIndex dcStage x) h) : Pf Γ (.mem x l) (max d h+4) := by
  have z : depth (bound W l) ≤ 600 := by
    have sz := stageDepth
    simp only [bound,depth,atIndex,depth_rename]
    omega
  have j := s.cut.allE x
  unfold bound at z
  have w := j.enlarge (max_le le_rfl (capGap (z.trans (by decide)))) le_rfl
  simp only [rename,renIndex] at w
  have a : Pf Γ ((HF.Formula.mem x W).imp ((atIndex dcStage x).imp (.mem x l))) 2 := w
  exact pad (ap (ap a hx) px) (by omega)

theorem Area.call (s : Area Γ E W R l) (hx : Pf Γ (.mem x R) d) :
    Pf Γ (image E x) (d+3) :=
  pad (ap (u:=.mem x R) (v:=image E x)
    ((s.domain.allE x).enlarge (of_decide_eq_true rfl) le_rfl) hx) (by omega)

theorem Area.back (s : Area Γ E W R l) (q : Pf Γ (image E x) d) :
    Pf Γ (.mem x R) (d+3) :=
  pad (ap (u:=image E x) (v:=.mem x R)
    ((s.inside.allE x).enlarge (of_decide_eq_true rfl) le_rfl) q) (by omega)

theorem Area.domainLeft (s : Area Γ E W R l) (hx : Pf Γ (.mem x W) d) :
    Pf Γ (image E x) (d+80) := by
  apply pad (openCanopy (p:=image E x) (h:=d+8) s.left (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i v edge _
  have a := (s.map i).lower
  rw [atIndex,Premise.downward] at a
  have b := a.specialise (f W) (of_decide_eq_true rfl)
  have c := b.specialise v (of_decide_eq_true rfl)
  have t : Pf Δ ((entry (f E) (f W) v).imp
      (.all (.imp (.mem 0 (f W).succ) (image (f E).succ 0)))) 4 := c
  have k : Pf Δ ((HF.Formula.mem (f x) (f W)).imp (image (f E) (f x))) 7 :=
    ((ap t edge).allE (f x)).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k (carry i hx)) (by omega)

theorem Area.moveMem (s : Area Γ E W R l) (xy : Pf Γ (entry E x y) d)
    (uv : Pf Γ (entry E u v) h) (xu : Pf Γ (.mem x u) k) :
    Pf Γ (.mem y v) (max (max d h) k + 128) := by
  have t := applyTwo (P:=.mem 0 1) (by decide) s.relate
    (pad xy (le_max_left d h)) (pad uv (le_max_right d h))
  have i : Pf Γ ((HF.Formula.mem x u).imp (.mem y v)) (max 0 (max d h) + 100 + 24) :=
    t.left (of_decide_eq_true rfl)
  exact pad (ap i xu) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
