import Hub.CodeOwnerBinary
import Hub.ForcingJointCut
import Hub.CodeInitialFour
import Hub.ForcingGraphGapReflect
import Hub.CodeUnionQuotient
import Hub.ForcingGraphBatch
import Hub.GraphHierarchyZF
import Hub.GraphCertificate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularMove
section



/-! # Moving a statement at three graph entries in either direction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

open Measure.Pinned.Signed
open private Measure.Pinned.Signed.tri Measure.Pinned.Signed.links3
  Measure.Pinned.Signed.renTri Measure.Pinned.Signed.threeExact
  Measure.Pinned.Signed.join3 from Hub.ForcingJointCut

theorem applyThree (s : depth P ≤ 470)
    (law : Pf Γ (registered E (.move P)) 0)
    (xu : Pf Γ (entry E x u) d) (yv : Pf Γ (entry E y v) d)
    (zw : Pf Γ (entry E z w) d) (pay : 12 ≤ d) :
    Pf Γ (Superhuge.both (rename (three x y z) P) (rename (three u v w) P)) (d+73) := by
  have r : depth (Clause.law (.move P)) ≤ 525 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*3)) 40)
  rw [registered,Measure.Pinned.Signed.threeExact] at law
  rw [Measure.Pinned.Signed.threeExact] at r
  have c := law.specialise z (capGap (r.trans (by decide)))
  have c := c.specialise y (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise x (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise w (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise v (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise u (capGap (by simp only [depth] at r ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,Measure.Pinned.Signed.renTri] at c
  have p : Pf Γ ((Measure.Pinned.Signed.links3 E x y z u v w).imp
      (Superhuge.both (Measure.Pinned.Signed.tri P x y z) (Measure.Pinned.Signed.tri P u v w))) 12 := c
  exact pad (ap p (Measure.Pinned.Signed.join3 xu yv zw (by omega))) (by omega)

private theorem applyLaw (s : depth P ≤ 150)
    (law : Pf Γ (registered E (.move P)) 0)
    (xu : Pf Γ (entry E x u) (2^238)) (yv : Pf Γ (entry E y v) (2^238))
    (zw : Pf Γ (entry E z w) (2^238)) :
    Hit Γ (Superhuge.both (rename (three x y z) P) (rename (three u v w) P)) (2^238+73) := by
  refine ⟨applyThree (s.trans (by decide)) law xu yv zw (by decide),?_⟩
  simp only [Superhuge.both,depth_and,depth,depth_rename]
  omega

/-- Reversing the existential does not require a preimage of its witness. -/
theorem Regular.pullValue (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (hi : Pf Γ (.mem i l) 0) (val : Pf Γ (entry b x i) 0) :
    Hit Γ (ex (andF (.mem 0 κ.succ) (entry a.succ x.succ 0))) (2^238+98) := by
  have c := applyLaw (by decide +kernel) s.value (pad ar (by decide)) pt s.edge
  have q : Pf Γ (ex (andF (.mem 0 l.succ) (entry b.succ x.succ 0))) 36 :=
    Deriv.exI i (hi.andI val (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact c.right.ap q

theorem Regular.moveBad (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E U U) 24)
    (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Hit Γ (andF (functional b) ((rename (three b U l) Orders.boundF).imp .bot)) (2^238+98) := by
  have c := applyLaw (by decide +kernel) s.bad (pad ar (by decide)) (pad pt (by decide)) s.edge
  exact c.left.ap fail

/-- The two candidate values are compared by functionality of the image graph. -/
theorem Regular.sameValue (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (func : Pf Γ (functional b) (2^238+122)) (val : Pf Γ (entry b x i) 0)
    (low : Pf Γ (.mem z κ) 0) (src : Pf Γ (entry a x z) 24) :
    Pf Γ (.mem i κ) (2^238+170) := by
  have zz := s.fixed (Force.sameContext Γ) z low
  have c := applyLaw (by decide +kernel) s.row (pad ar (by decide)) pt zz
  have u : Pf Γ (entry b x z) (2^238+98) := (c.left.ap src).pf
  have f : Hit Γ (functional b) (2^238+122) := ⟨func,of_decide_eq_true rfl⟩
  have h : Hit Γ ((entry b x z).imp ((entry b x i).imp (.eq z i))) (2^238+128) :=
    ((f.atSlot x).atSlot z).atSlot i
  have eq := ((h.ap u).ap val).pf
  exact pad (ap (s.equality.mem eq (s.equality.refl κ)) low) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularBound
section


/-! # The critical point bounds values of a transported partial function

A value below the image ordinal gives a possibly different value below
the source ordinal. Transporting its graph entry forwards identifies the
two values by functionality on the image side.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

namespace Regular

private theorem point (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (func : Pf Γ (functional b) (2^238+122))
    (hi : Pf Γ (.mem i l) 0) (val : Pf Γ (entry b x i) 0) :
    Pf Γ (.mem i κ) (2^238+300) := by
  have r := s.pullValue ar pt hi val
  let P := andF (.mem 0 κ.succ) (entry a.succ x.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  let e := Order.added P Γ
  let q := HF.Formula.mem 0 κ.succ
  have j : Force.extend Fin.succ Γ (q :: Δ) := fun _ h => .tail _ (e _ h)
  have child := (s.map j).sameValue (a:=a.succ) (b:=b.succ) (x:=x.succ) (z:=0) (i:=i.succ)
    (carry j ar) (carry j pt) (carry j func) (carry j val)
    (get List.mem_cons_self) (Order.extra q r.opened.right.pf)
  have out : Pf Δ (.mem i.succ κ.succ) (2^238+173) :=
    (r.opened.left.pf.cut child).enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (r.elim (p:=.mem i κ) (done out) (of_decide_eq_true rfl)) (by decide)

private def confined (E U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (entry E.succ 0 0))

private theorem bound (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (ds : Pf Γ (confined E U) 48)
    (func : Pf Γ (functional b) (2^238+122)) :
    Pf Γ (rename (three b U l) Orders.boundF) (2^238+400) := by
  let g : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  let Δ := entry (g b) 1 0 :: HF.Formula.mem 0 (g l) :: HF.Formula.mem 1 (g U) ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Force.extend g Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ ((Force.comp (Order.Compose.up Γ) (Order.Compose.up _)) _ h)))
  have intro : Pf Δ (.mem 1 (g U)) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have fi : Pf Δ ((HF.Formula.mem 1 (g U)).imp (entry (g E) 1 1)) 50 :=
    ((carry j ds).allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have p := (s.map j).point (a:=g a) (b:=g b) (x:=1) (i:=0) (carry j ar)
    (pad (ap fi intro) (by decide)) (carry j func)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have goal := (done s.critical).leftRight (done p).imp.imp.imp.all.all
  refine pad ?_ (show 2^238+350 ≤ 2^238+400 by decide)
  refine Goal.witness (d:=2^238+338) κ ?_ (of_decide_eq_true rfl)
  exact goal

/-- Once a bad function lies in the graph domain its image contradicts
    its own failure-of-boundedness clause. -/
theorem refuteImage (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Pf Γ .bot (2^238+401) := by
  have moved := s.moveBad ar pt fail
  exact ap moved.right.pf (s.bound ar ds moved.left.pf)

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularReflect
section


/-! # Reflecting a bad relation into the domain

Use coverage for the level and the critical point. Only the reflected
witness needs an image, which is supplied by totality on the domain.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

namespace Regular

private theorem member (s : Regular Γ E R κ l) (ar : Pf Γ (entry E a b) d) :
    Pf Γ (.mem a R) (d+15) := by
  have h : Pf Γ (image E a) (d+12) :=
    Deriv.exI (p:=entry E.succ a.succ 0) b ar (of_decide_eq_true rfl)
  have c : Pf Γ ((image E a).imp (.mem a R)) 2 :=
    (s.inside.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap c h) (by omega)

private theorem applyReflect (sz : depth P ≤ 150)
    (law : Pf Γ (atIndex (Binary.law P) R) 0)
    (domain : Pf Γ (.mem U R) 39) (critical : Pf Γ (.mem κ R) (2^238+15))
    (bad : Pf Γ (rename (three b U κ) P) 24) :
    Hit Γ (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) P)))
      (2^238+50) := by
  have request : Pf Γ (ex (rename (three 0 U.succ κ.succ) P)) 36 := by
    refine Deriv.exI b ?_ (capGap (by rw [depth_ex,depth_rename]; omega))
    rw [Line.rename_comp,SetArithmetic.three_map]
    exact bad
  have t : Hit Γ (atIndex (Binary.law P) R) 0 := by
    refine ⟨law,?_⟩
    simp only [atIndex,depth_rename,Binary.law,Binary.ticket,depth,depth_ex,depth_and]
    omega
  have use := (t.atSlot κ).atSlot U
  simp only [rename,Binary.ticket,Line.rename_ex,Line.rename_and,Line.rename_comp,
    SetArithmetic.three_map] at use
  have c : Hit Γ ((HF.Formula.mem U R).imp ((HF.Formula.mem κ R).imp
      ((ex (rename (three 0 U.succ κ.succ) P)).imp
        (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) P)))))) 4 := use
  exact (((c.ap domain).ap critical).ap request).pad (by decide)

private theorem reflected (s : Regular Γ E R κ l) (pt : Pf Γ (entry E U U) 24)
    (fn : Pf Γ (functional b) 0) (no : Pf Γ ((rename (three b U κ) Orders.boundF).imp .bot) 0) :
    Hit Γ (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) Orders.badF)))
      (2^238+50) := by
  have src : Pf Γ (rename (three b U κ) Orders.badF) 24 := by
    have size : price (rename (three b U κ) Orders.badF) ≤ K := by
      rw [price,depth_rename]
      decide +kernel
    exact fn.andI no size
  exact applyReflect (P:=Orders.badF) (U:=U) (R:=R) (κ:=κ) (b:=b)
    (by decide +kernel) s.reflect (s.member pt) (s.member s.edge) src

private theorem refuteInDomain (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (src : Pf Γ (.mem a R) 24) (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Pf Γ .bot (2^238+449) := by
  have call : Pf Γ ((HF.Formula.mem a R).imp (image E a)) 2 :=
    (s.domain.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have img : Hit Γ (ex (entry E.succ a.succ 0)) 25 := ⟨ap call src,of_decide_eq_true rfl⟩
  let j := Order.added (entry E.succ a.succ 0) Γ
  have proof := carry j fail
  rw [Line.rename_comp,SetArithmetic.three_map] at proof
  have out := (s.map j).refuteImage (U:=U.succ) (a:=a.succ) (b:=0)
    img.opened.pf (carry j pt) (carry j ds) proof
  exact img.elim (p:=.bot) (done out) (of_decide_eq_true rfl)

theorem bounds (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (fn : Pf Γ (functional b) 0) :
    Pf Γ (rename (three b U κ) Orders.boundF) (2^238+600) := by
  let p := HF.Formula.imp (rename (three b U κ) Orders.boundF) .bot
  let Δ := p :: Γ
  have j : Force.extend id Γ Δ := fun _ h => .tail _ (Force.sameContext Γ _ h)
  have bad := (s.map j).reflected (U:=U) (b:=b) (Order.extra p pt) (Order.extra p fn)
    (get List.mem_cons_self)
  let P := andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) Orders.badF)
  let e := Order.added P Δ
  have out := (s.map (Force.comp j e)).refuteInDomain (U:=U.succ) (a:=0)
    (carry e (Order.extra p pt)) (carry e (Order.extra p ds)) bad.opened.left.pf bad.opened.right.pf
  have no := bad.elim (p:=.bot) (done out) (of_decide_eq_true rfl)
  apply no.impI.classical.enlarge _ (by decide)
  simp only [p,price,K,depth,depth_rename]
  decide +kernel

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialRegular
section


/-! # Regularity cofinal below the first moved point

For each α below κ take a level fixed pointwise. Reflection into the
graph domain proves the fixed level satisfies the bound on functions.
Moving the entire existential backwards supplies regular stages below κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

namespace Regular

private def test (U κ : Fin n) : HF.Formula n :=
  .all (.imp (functional 0) (rename (three 0 U.succ κ.succ) Orders.boundF))

private def stageAt (α κ : Fin n) : HF.Formula n :=
  ex (andF (Order.Compose.level α.succ 0) (test 0 κ.succ))

private theorem szTest (U κ : Fin n) : depth (test U κ) ≤ 150 := by
  have h : depth Orders.boundF ≤ 110 := by decide +kernel
  have k : depth (functional (0 : Fin (n+1))) ≤ 70 := of_decide_eq_true rfl
  rw [test,depth,depth,depth_rename]
  omega

private theorem szStage (α κ : Fin n) : depth (stageAt α κ) ≤ 200 := by
  have h := szTest 0 κ.succ
  have k := Order.Compose.levelDepth α.succ 0
  rw [stageAt,depth_ex,depth_and]
  omega

private theorem atLevel (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48) :
    Pf Γ (test U κ) (2^238+606) := by
  let j := Order.added (functional (0 : Fin (n+1))) Γ
  have h := (s.map j).bounds (b:=0) (U:=U.succ) (carry j pt) (carry j ds)
    (get List.mem_cons_self)
  exact (done h).imp.all (small (szTest U κ))

private theorem witness (s : Regular Γ E R κ l) (α : Fin n)
    (lo : Pf Γ (.mem α κ) 0) :
    Pf Γ (stageAt α κ) (2^238+800) := by
  let F := andF (entry E.succ 0 0) (.all (.imp (.mem 0 1) (entry E.succ.succ 0 0)))
  let P := andF (Order.Compose.level α.succ 0) F
  have f : depth F ≤ 100 := of_decide_eq_true rfl
  have row : Hit Γ (ex P) (2^238) := by
    refine ⟨s.level (Force.sameContext Γ) α lo,?_⟩
    have k := Order.Compose.levelDepth α.succ 0
    unfold P
    rw [depth_ex,depth_and]
    omega
  let Δ := P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (F :: Δ) := fun _ h =>
    .tail _ (.tail _ (List.mem_map_of_mem h))
  have desc : Hit (F :: Δ) F 0 := ⟨get List.mem_cons_self,row.opened.right.size⟩
  have all := (s.map j).atLevel (U:=0) desc.left.pf (pad desc.right.pf (by decide))
  have tt : Pf Δ (test 0 κ.succ) (2^238+610) :=
    (row.opened.right.pf.cut all).enlarge (by
      have t := szTest 0 κ.succ
      simp only [price,K,depth]
      omega) (by decide)
  have claim : Order.Compose.Goal Δ (rename Fin.succ (stageAt α κ)) (2^238+646) := by
    rw [stageAt,Line.rename_ex]
    refine Goal.witness (d:=2^238+634) 0 ?_
    simp only [Line.rename_comp,Line.rename_and,Order.Compose.renLevel,test,rename,
      SetArithmetic.three_map]
    exact (done row.opened.left.pf).leftRight (done tt)
  exact pad (row.elim (p:=stageAt α κ) claim (small (szStage ..))) (by decide)

theorem regular (s : Regular Γ E R κ l)
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (ne : Pf Γ (ex (.mem 0 κ.succ)) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238)) :
    Pf Γ (Orders.regularF κ) (2^239) := by
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have stage := (s.map j).witness 0 (get List.mem_cons_self)
  have combined := (done ord).leftRight ((done ne).leftRight ((done lim).leftRight
    (done stage).imp.all))
  exact pad (combined (small (Order.Compose.regDepth κ))) (by decide)

private theorem cofinal (s : Regular Γ E R κ l)
    (reg : Pf Γ (Orders.regularF κ) (2^239))
    (lo : Pf Γ (.mem x κ) 0) :
    Pf Γ (binary Orders.above x κ) (2^239+128) := by
  have size : depth Orders.above ≤ 220 := by
    have h := Order.regularDepth
    simp only [Orders.above,depth_ex,depth_and,depth,depth_rename]
    omega
  have mv := applyTwo (size.trans (by decide)) s.above (s.fixed (Force.sameContext Γ) x lo) s.edge
  have back := mv.right (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  have above : Pf Γ (binary Orders.above x l) (2^239+60) := by
    have sm : depth (binary Orders.above x l) ≤ 430 := by rw [binary,depth_rename]; omega
    rw [binary,Orders.above,Line.rename_ex] at sm ⊢
    refine Goal.witness (d:=2^239+48) κ ?_ sm
    simp only [Line.rename_and,rename,Line.rename_comp]
    exact (done lo).leftRight ((done s.critical).leftRight (done reg))
  exact pad (ap back above) (by decide)

theorem limitStage (s : Regular Γ E R κ l)
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (ne : Pf Γ (ex (.mem 0 κ.succ)) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238)) :
    Pf Γ (atIndex Orders.limitStage κ) (2^240) := by
  have reg := s.regular ord ne lim
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have high := carry j reg
  rw [Orders.regularF,Line.rename_comp] at high
  have co := (s.map j).cofinal (x:=0) high (get List.mem_cons_self)
  have c := (done reg).leftRight (done co).imp.all
  have sz : depth (atIndex Orders.limitStage κ) ≤ 430 := by
    have h := Order.regularDepth
    simp only [atIndex,Orders.limitStage,Orders.above,depth_ex,depth_and,depth,depth_rename]
    omega
  exact pad (c sz) (by decide)

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialLimit
section




/-! # Two consequences of a strict critical edge

The empty set represents the result of the constantly false operation
on itself. Moving that result along four copies of the same edge rules
out emptiness of the critical point. For the limit property, the critical
point itself witnesses the existential at the image. Reflect the whole
existential using the fixed lower endpoint and the critical edge.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open Force (Pf get ap pad carry)
open Measure.Pinned (registered binary)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF)
open Order.Compose (Hit done)
variable {n : Nat} {Γ : List (HF.Formula n)} {E κ l : Fin n}

private theorem falseResult (deny : Pf Γ ((ex (.mem 0 κ.succ)).imp .bot) 0) :
    Pf Γ (resultF .bot κ κ κ κ) 1200 := by
  let M := HF.Formula.mem 0 κ.succ
  let B := andF M .bot
  let Δ := Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (M :: Δ) := fun _ h => .tail _ (List.mem_map_of_mem h)
  have no : Pf (M :: Δ) ((ex (.mem 0 κ.succ.succ)).imp .bot) 0 := carry j deny
  have low : Pf (M :: Δ) M 0 := get List.mem_cons_self
  have h : Pf (M :: Δ) (ex (.mem 0 κ.succ.succ)) 12 :=
    Deriv.exI 0 low (of_decide_eq_true rfl)
  have f := ((done low).leftRight (done (ap no h))).imp
  have rev : Pf (B :: Δ) B 0 := get List.mem_cons_self
  have r := (done (rev.left (of_decide_eq_true rfl))).imp
  exact pad ((f.leftRight r).all (of_decide_eq_true rfl)) (by decide)

theorem nonempty (kl : Pf Γ (entry E κ l) 1200) (crit : Pf Γ (.mem κ l) 3100)
    (law : Pf Γ (registered E (.move (resultF .bot 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (ex (.mem 0 κ.succ)) (2^238) := by
  let P := HF.Formula.imp (ex (.mem 0 κ.succ)) .bot
  have h : Pf (P :: Γ) (resultF .bot κ κ κ κ) 1200 :=
    falseResult (κ:=κ) (get List.mem_cons_self)
  have e := Order.extra P kl
  have r := moveResult .bot (Order.extra P law) e e e e (by decide) h
  have u : Hit (P :: Γ) (resultF .bot l l l l) 1322 := ⟨r,of_decide_eq_true rfl⟩
  have bad := ((u.atSlot κ).left.ap (Order.extra P crit)).right.pf
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem limit (kl : Pf Γ (entry E κ l) 1200) (crit : Pf Γ (.mem κ l) 3100)
    (law : Pf Γ (registered E (.move GraphKit.between)) 0)
    (fixed : Pf Γ (fixedOn E κ) 1000) :
    Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238) := by
  let M := HF.Formula.mem 0 κ.succ
  let Δ := M :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have low : Pf Δ M 0 := get List.mem_cons_self
  have fix : Hit Δ (fixedOn E.succ κ.succ) 1000 := ⟨carry j fixed,of_decide_eq_true rfl⟩
  have arrow : Pf Δ (entry E.succ 0 0) 1200 := pad ((fix.atSlot 0).ap low).pf (by decide)
  have z : Pf Δ (entry E.succ κ.succ l.succ) 1200 := carry j kl
  have mv := applyTwo (by decide) (renLaw _ j law) arrow z
  have rev := mv.right (of_decide_eq_true rfl)
  have high : Pf Δ (.mem κ.succ l.succ) 3100 := carry j crit
  have w : Pf Δ (binary GraphKit.between 0 l.succ) 3136 :=
    Deriv.exI κ.succ (low.andI high (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad ((done (ap rev w)).imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialOps
section




/-! # Registering the initial stage tests on the collected graph

The stage reflection, regularity and operation laws use existing entries
of the single critical test bundle. The finite list keeps their order
explicit for the subsequent pure set proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit
open Q5Bounds.DoughertyJech.Embeddings
open Source.Forcing Source.Forcing.Realize
open private GraphKit.resultDepth from Hub.GraphCertificate

def ops : List Clause :=
  [Clause.move GraphKit.between, .move (ex (.imp stageCase .bot)),
    .reflect (.imp stageCase .bot), .move (boundedBy (.imp stageCase .bot)),
    .move Orders.badF, .move Orders.valueF, .move (entry 0 1 2 : HF.Formula 3),
    .move Orders.above, .move (Relations.subF 0 1 : HF.Formula 2)] ++
  ([.bot,.imp,.eq,.mem,.all,.first,.lift,.const] : List Relations.Basic).map
    (fun op => Clause.move (Relations.resultF op 0 1 2 3 : HF.Formula 4))

private theorem inGap {t : Test} (h : t ∈ Orders.regularTests ++ stageTests) :
    t ∈ standard Critical.requests :=
  Critical.inLift (.tail _ (List.mem_append_right _
    (List.mem_append_right _ (.tail _ h))))

private theorem inInitial {t : Test} (h : t ∈ initialTests) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

private theorem inRegular {t : Test} (h : t ∈ Orders.regularTests) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_left _ h)

private theorem inCertificate {t : Test} (h : t ∈ certificateMoves) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem failureDepth : depth (.imp stageCase .bot) ≤ 501 := by
  have := Critical.caseDepth
  rw [depth,depth]
  omega

theorem initialLaw (q : Clause) (h : q ∈ ops) :
    Stored.D opened (atGraph .here q.law) (2^253+100) := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact moveAt _ (by decide) (by decide) (inInitial (.head _))
    · exact moveAt _ (by decide) (by rw [depth_ex]; have := failureDepth;omega)
        (inInitial (.tail _ (.head _)))
    · exact (reflectVia (P:=.imp stageCase .bot) (failureDepth.trans (by decide))
        (inInitial (.tail _ (.tail _ (.head _))))).enlarge le_rfl (by decide)
    · exact moveAt _ (by decide) (by
        rw [boundedBy,depth_ex,depth_and,depth,depth_rename]
        have := failureDepth
        omega) (inInitial (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact moveAt _ (by decide) (by decide +kernel) (inRegular (.tail _ (.head _)))
    · exact moveAt _ (by decide) (by decide +kernel) (inRegular (.tail _ (.tail _ (.head _))))
    · exact moveAt _ (by decide) (by decide +kernel)
        (inRegular (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact moveAt _ (by decide) (by decide +kernel)
        (inRegular (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact moveAt _ (by decide) (by decide) (inCertificate (.head _))
  · obtain ⟨op,hop,rfl⟩ := List.mem_map.mp h
    exact moveAt _ (by decide) ((GraphKit.resultDepth op).trans (by decide))
      (inCertificate (.tail _ (List.mem_map_of_mem (f:=opTest) hop)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialOps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialFinish
section






/-! # Both order laws at the critical rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry comp)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF subF certificateFormula)
open Order.Compose (Hit done small sub level renLevel)
open Order.Compose
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U L Y i a b r t : Fin n}
  {p q : HF.Formula n}

def Tests (Γ : List (HF.Formula n)) (E : Fin n) : Prop :=
  ∀ q ∈ ops, Pf Γ (registered E q) 0

private theorem Tests.receipt (t : Tests Γ E) (i : Fin 17) :
    Pf Γ (registered E (ops.get i)) 0 :=
  t _ (List.get_mem ..)

theorem Tests.subset (t : Tests Γ E) :
    Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0 := t.receipt 8

theorem Tests.laws (t : Tests Γ E) (op : Basic) :
    Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0 := by
  apply t
  apply List.mem_append_right
  apply List.mem_map_of_mem
  cases op <;> simp

private theorem stageTogether
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238))
    (cases : Pf Γ (.all (binary stageCase 0 κ.succ)) (2^238)) :
    Pf Γ (atIndex stage κ) (2^239) := by
  have sz := sizeCase (0 : Fin (n+1)) κ.succ
  have os : depth (ordinalFormula κ) ≤ 40 := of_decide_eq_true rfl
  have ls : depth (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) ≤ 40 :=
    of_decide_eq_true rfl
  simp only [depth] at ls
  have second := lim.andI cases (capGap (by rw [depth_and]; simp only [depth]; omega))
  have both := ord.andI second (capGap (by simp only [depth_and,depth]; omega))
  exact pad both (by decide)

theorem ordersFit : depth Orders.both ≤ 750 := by
  have b := Source.Forcing.Realize.Critical.stageTight
  rw [Source.Forcing.Realize.dcStage,depth_and] at b
  omega

theorem Context.both (c : Context Γ E W R L Y κ l) (t : Tests Γ E)
    (r : Pf Γ (atIndex (Binary.law Orders.badF) R) 0) :
    Pf Γ (atIndex Orders.both κ) (2^241) := by
  have kl := c.toCore.ranks.1
  have st := c.toCore.critical
  have ord := pad (c.toCore.ord c.first) (show max 4 0 + 1 ≤ 2^238 by decide)
  have ne := Initial.nonempty kl st (c.operations .bot)
  have lim := Initial.limit kl st (t.receipt 0) c.fixedHead
  have reg : Regular Γ E R κ l :=
    ⟨c.upper.eq,c.domain,c.part.back,r,t.receipt 4,t.receipt 5,t.receipt 6,t.receipt 7,
      pad st (by decide),pad kl (by decide),
      fun j _ hx => pad ((c.toCore.map j).fixed hx) (by decide),
      fun j _ hx => pad ((c.toCore.map j).levelFixed hx) (by decide)⟩
  have a := reg.limitStage ord ne lim
  have b := allCases c.firstMove c.part.stairs c.domain c.part.back (t.receipt 1) (t.receipt 2)
    (t.receipt 3) (fun j _ h => (c.map j).casesIn h)
  have head := stageTogether ord lim b
  have sz : depth Orders.both ≤ 1000 := ordersFit.trans (by decide)
  rw [atIndex,Orders.both,Line.rename_and]
  exact pad (head.andI a (capGap (by
    unfold atIndex
    rw [← Line.rename_and,depth_rename]
    exact sz))) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialFinish
