import Hub.ForcingGraphGapOne
import Hub.ForcingJointCut
import Q5Bounds.Embeddings.Certificate
import Hub.ForcingGraphIndexNewLevel
import Hub.ForcingMeasureRegistryUnique
import Hub.ForcingGraphGapReflect
import Hub.GraphHierarchyZF
import Q5Bounds.Q5.Lower.Frontend.CodeInitialImage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialFour
section



/-! # Four entries of a single graph suffice for a result law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered emptyTail)
open Measure.Pinned.Signed
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF)
open private Line.rename_and from Hub.ClassCost
open private Measure.Pinned.Signed.fourExact Measure.Pinned.Signed.links3
  Measure.Pinned.Signed.links4 Measure.Pinned.Signed.join3 Measure.Pinned.Signed.entryDepth
  from Hub.ForcingJointCut
open private GraphKit.resultDepth from Hub.GraphCertificate
variable {n m h : Nat} {Γ : List (HF.Formula n)}
  {E x y z w x' y' z' w' : Fin n} {P : HF.Formula 4}

/-- Specialize the two four-variable blocks in reverse slot order. -/
theorem applyFour (s : depth P ≤ 470)
    (law : Pf Γ (registered E (.move P)) 0)
    (l : Pf Γ (entry E x x') h) (j : Pf Γ (entry E y y') h)
    (k : Pf Γ (entry E z z') h) (a : Pf Γ (entry E w w') h) (pay : 16 ≤ h) :
    Pf Γ (Superhuge.both (rename (NameTests.four x y z w) P)
      (rename (NameTests.four x' y' z' w') P)) (h+97) := by
  have b : depth (Clause.law (.move P)) ≤ 530 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*4)) 40)
  rw [registered,Measure.Pinned.Signed.fourExact] at law
  rw [Measure.Pinned.Signed.fourExact] at b
  have t := law.specialise w (capGap (b.trans (by decide)))
  have t := t.specialise z (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise w' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capGap (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renPayload] at t
  have f : Pf Γ ((Measure.Pinned.Signed.links4 E x y z w x' y' z' w').imp
      (Superhuge.both (payload P x y z w) (payload P x' y' z' w'))) 16 := t
  have u := l.andI (Measure.Pinned.Signed.join3 j k a (by omega))
    (by simp only [price,K,Measure.Pinned.Signed.links3,depth_and,Measure.Pinned.Signed.entryDepth,emptyTail,depth]; decide)
  exact pad (ap f u) (by omega)

theorem resultMap (op : Basic) (f : Fin n → Fin m) (x y z w : Fin n) :
    rename f (resultF op x y z w) = resultF op (f x) (f y) (f z) (f w) := by
  cases op <;> rfl

theorem moveResult (op : Basic)
    (law : Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0)
    (l : Pf Γ (entry E x x') h) (j : Pf Γ (entry E y y') h)
    (k : Pf Γ (entry E z z') h) (a : Pf Γ (entry E w w') h) (pay : 16 ≤ h)
    (p : Pf Γ (resultF op x y z w) h) : Pf Γ (resultF op x' y' z' w') (h+122) := by
  have s := GraphKit.resultDepth op
  have q := applyFour (s.trans (by decide)) law l j k a pay
  have r := q.left (capGap (by simp only [depth_and,depth,depth_rename]; omega))
  rw [resultMap,resultMap] at r
  exact pad (ap r p) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialFour

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialFourLaws
section


/-! # The eight operation clauses of a stage certificate

The candidate result and its image come from the premises of the law.
The only entry needed beyond these premises is the edge between the
two universes. In particular no result set needs to be constructed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf get pad carry)
open Measure.Pinned (registered)
open Order.Compose (Goal done)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF)
open private Relations.allOps Relations.lawF from Q5Bounds.Embeddings.Certificate
open private Line.rename_and from Hub.ClassCost
open private GraphKit.resultDepth from Hub.GraphCertificate
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W : Fin n}

private theorem resultBound (op : Basic) (U A B R : Fin n) : depth (resultF op U A B R) ≤ 50 := by
  have s := (depth_rename (NameTests.four U A B R)
    (resultF op 0 1 2 3 : HF.Formula 4)).le.trans (GraphKit.resultDepth op)
  rw [resultMap] at s
  exact s

theorem lawSize (op : Basic) : depth (Relations.lawF op) ≤ 100 := by
  have a := resultBound op (6 : Fin 9) 5 4 3
  have b := resultBound op (7 : Fin 9) 2 1 0
  have r (x y : Fin 9) : depth (subF x y) ≤ 4 := of_decide_eq_true rfl
  have t (x y z : Fin 9) : depth (entry x y z) = 24 := rfl
  simp only [Relations.lawF,depth,t]
  have := r 6 5
  have := r 6 4
  omega

theorem operation (op : Basic) (edge : Pf Γ (entry E U W) 1200)
    (law : Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (rename (three U W E) (Relations.lawF op)) 1400 := by
  let Θ := (((((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let up (x : Fin n) := x.succ.succ.succ.succ.succ.succ
  let Ξ := entry (up E) 3 0 :: entry (up E) 4 1 :: entry (up E) 5 2 ::
    resultF op (up U) 5 4 3 :: subF (up U) 4 :: subF (up U) 5 :: Θ
  have lift {m} (Δ : List (HF.Formula m)) :
      Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend up Γ Ξ := by
    have t : Force.extend up Γ Θ :=
      Force.comp (Force.comp (Force.comp (lift Γ) (lift _)) (lift _))
        (Force.comp (Force.comp (lift _) (lift _)) (lift _))
    exact fun p h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (t p h))))))
  have l : Pf Ξ (entry (up E) (up U) (up W)) 1200 := carry j edge
  have a : Pf Ξ (entry (up E) 5 2) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have b : Pf Ξ (entry (up E) 4 1) 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ (entry (up E) 3 0) 0 := get List.mem_cons_self
  have s : Pf Ξ (resultF op (up U) 5 4 3) 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have v := moveResult op (renLaw _ j law) l (pad a (by decide)) (pad b (by decide))
    (pad r (by decide)) (by decide) (pad s (by decide))
  have g := (done v).imp.imp.imp.imp.imp.imp.all.all.all.all.all.all
  have t : depth (rename (three U W E) (Relations.lawF op)) ≤ 430 :=
    (depth_rename ..).le.trans ((lawSize op).trans (by decide))
  simp only [Relations.lawF,rename,resultMap] at t ⊢
  exact pad (g t) (by decide)

theorem operationsSize : depth (Relations.allOps Relations.lawF) ≤ 130 := by
  simp only [Relations.allOps,depth_and]
  have a := lawSize .bot
  have b := lawSize .imp
  have c := lawSize .eq
  have d := lawSize .mem
  have e := lawSize .all
  have f := lawSize .first
  have g := lawSize .lift
  have h := lawSize .const
  omega

theorem operations (edge : Pf Γ (entry E U W) 1200)
    (laws : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (rename (three U W E) (Relations.allOps Relations.lawF)) 2000 := by
  have l (op : Basic) := done (operation op edge (laws op))
  have g := (l .bot).leftRight ((l .imp).leftRight ((l .eq).leftRight
    ((l .mem).leftRight ((l .all).leftRight ((l .first).leftRight
      ((l .lift).leftRight (l .const)))))))
  have t : depth (rename (three U W E) (Relations.allOps Relations.lawF)) ≤ 430 :=
    (depth_rename ..).le.trans (operationsSize.trans (by decide))
  simp only [Relations.allOps,Line.rename_and] at t ⊢
  exact pad (g t) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialFourLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialDomain
section



/-! # Membership and domain of the stage graph

For membership use the two given entries directly, in either direction.
For the domain clause, open an image only for the queried subset. Its
subset and membership assertions follow by moving the two binary
predicates along the same edges, and graph functionality handles every
other candidate for that image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf get ap pad carry)
open Measure.Pinned (registered image)
open Order.Compose (Hit Goal done)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (subF)
open private Relations.membershipF Relations.domainF from Q5Bounds.Embeddings.Certificate
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W A Y : Fin n}

private theorem uniqueAt (fn : Pf Γ (functional E) 0) (row : Pf Γ (entry E A Y) 0) :
    Pf Γ (.all (.imp (entry E.succ A.succ 0) (.eq Y.succ 0))) 12 := by
  have f : Hit Γ (functional E) 0 := ⟨fn,of_decide_eq_true rfl⟩
  have k : Hit (Γ.map (rename Fin.succ))
      ((entry E.succ A.succ Y.succ).imp ((entry E.succ A.succ 0).imp (.eq Y.succ 0))) 6 :=
    ((f.atSlot A).atSlot Y).fresh
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  exact pad ((done (k.ap (carry i row)).pf).all (of_decide_eq_true rfl)) (by decide)

private def output (E U W A Y : Fin n) :=
  andF (entry E A Y) (andF (subF W Y) (andF ((HF.Formula.mem A U).imp (.mem Y W))
    (.all (.imp (entry E.succ A.succ 0) (.eq Y.succ 0)))))

private theorem atImage (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (sub : Pf Γ (subF U A) 0) (row : Pf Γ (entry E A Y) 0) :
    Pf Γ (output E U W A Y) 1500 := by
  have incl : Pf Γ ((subF U A).imp (subF W Y)) 1324 :=
    (applyTwo (by decide) subsets edge (pad row (by decide))).left (of_decide_eq_true rfl)
  have mem : Pf Γ ((HF.Formula.mem A U).imp (.mem Y W)) 1324 :=
    (applyTwo (by decide) relate (pad row (by decide)) edge).left (of_decide_eq_true rfl)
  have p := (done row).leftRight ((done (ap incl sub)).leftRight
    ((done mem).leftRight (done (uniqueAt fn row))))
  exact pad (p (of_decide_eq_true rfl)) (by decide)

theorem domain (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ A, Pf Δ (subF (f U) A) 0 → Pf Δ (image (f E) A) (2^230)) :
    Pf Γ (rename (three U W E) Relations.domainF) (2^230+3000) := by
  let P := subF U.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  let D := entry E.succ.succ 1 0
  let Ξ := D :: Θ.map (rename Fin.succ)
  let Q := ex (output E.succ.succ U.succ.succ W.succ.succ 1 0)
  have a := Order.added P Γ
  have b := Order.added D Θ
  have i := Force.comp a b
  have sub : Pf Θ P 0 := get List.mem_cons_self
  have hit : Hit Θ (image E.succ 0) (2^230) :=
    ⟨total a 0 sub,of_decide_eq_true rfl⟩
  have grant := atImage (E:=E.succ.succ) (U:=U.succ.succ) (W:=W.succ.succ) (A:=1) (Y:=0)
    (carry i fn) (carry i edge) (renLaw (f:=Fin.succ ∘ Fin.succ) _ i relate)
    (renLaw (f:=Fin.succ ∘ Fin.succ) _ i subsets)
    (carry b sub) (get List.mem_cons_self)
  have proof : Order.Compose.Goal Ξ (rename Fin.succ Q) 1512 := by
    refine Order.Compose.Goal.witness (d:=1500) 0 ?_
    exact done grant
  have ready := hit.elim (p:=Q) proof
  exact pad (ready.imp.all (of_decide_eq_true rfl)) (by decide)

theorem membership (W : Fin n)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0) (U : Fin n) :
    Pf Γ (rename (three U W E) Relations.membershipF) 1000 := by
  let Θ := (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)
  let u := U.succ.succ.succ.succ
  let e := E.succ.succ.succ.succ
  let Ξ := entry e 1 0 :: entry e 3 2 :: subF u 1 :: HF.Formula.mem 3 u :: Θ
  have lift {m} (Δ : List (HF.Formula m)) :
      Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (fun x : Fin n => x.succ.succ.succ.succ) Γ Ξ := by
    have t : Force.extend (fun x : Fin n => x.succ.succ.succ.succ) Γ Θ :=
      Force.comp (Force.comp (lift Γ) (lift _)) (Force.comp (lift _) (lift _))
    exact fun p h => .tail _ (.tail _ (.tail _ (.tail _ (t p h))))
  have x : Pf Ξ (entry e 3 2) 0 := get (.tail _ List.mem_cons_self)
  have y : Pf Ξ (entry e 1 0) 0 := get List.mem_cons_self
  have v := applyTwo (by decide) (renLaw _ j relate) x y
  exact pad ((done v).imp.imp.imp.imp.all.all.all.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialCertificate
section



/-! # One graph supplies the full stage certificate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf pad)
open Measure.Pinned (registered image)
open Order.Compose (done)
open Q5Bounds.Theory (transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF certificateFormula)
open private Relations.domainF Relations.membershipF from Q5Bounds.Embeddings.Certificate
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W : Fin n}

theorem certificateSize : depth certificateFormula ≤ 150 := by
  have p : depth (transitiveFormula (0 : Fin 3)) ≤ 20 := by decide
  have q : depth Relations.domainF ≤ 100 := by decide +kernel
  have r : depth Relations.membershipF ≤ 100 := by decide +kernel
  have t := operationsSize
  simp only [certificateFormula,depth_and]
  omega

theorem certificate (tr : Pf Γ (transitiveFormula U) (2^230))
    (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (laws : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0)
    (total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ A, Pf Δ (subF (f U) A) 0 → Pf Δ (image (f E) A) (2^230)) :
    Pf Γ (rename (three U W E) certificateFormula) (2^231) := by
  have a := done (domain fn edge relate subsets total)
  have b := done (membership W relate U)
  have c := done (operations edge laws)
  have g := (done tr).leftRight (a.leftRight (b.leftRight c))
  have t : depth (rename (three U W E) certificateFormula) ≤ 430 :=
    (depth_rename ..).le.trans (certificateSize.trans (by decide))
  simp only [certificateFormula,Line.rename_and] at t ⊢
  exact pad (g t) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialCertificate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialSubset
section




/-! # Domain access for subsets of an indexed level

Starting with an image for the index γ, first use the registered singleton
function and then the registered level function. This puts the level at
{γ} in the domain. The level equation and γ ∈ {γ} put every subset of the
original level in that larger level, so downward closure gives its image.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open GraphKit.Premise (atIndex)
open Force (Pf ap pad carry comp)
open Measure.Pinned (image)
open Order.Compose (Hit done level renLevel)
open Order.Compose.Enclose (Upper)
open Q5Bounds.DoughertyJech.Embeddings
open private Order.make from Hub.CodeSetOrderPairs
variable {n : Nat} {Γ : List (HF.Formula n)} {E U L A γ V : Fin n}

private theorem belowImage (down : Pf Γ (atIndex Premise.downward E) 0)
    (dom : Pf Γ (image E V) 1200) (mem : Pf Γ (.mem A V) 488) :
    Pf Γ (image E A) 1248 := by
  refine openImage dom (h:=500) (of_decide_eq_true rfl) ?_
  intro m Δ f i Y row
  have law := carry i down
  rw [renIndex,atIndex,Premise.downward] at law
  have b := law.specialise (f V) (of_decide_eq_true rfl)
  have c := b.specialise Y (of_decide_eq_true rfl)
  have t : Pf Δ ((entry (f E) (f V) Y).imp
      (.all (.imp (.mem 0 (f V).succ) (image (f E).succ 0)))) 4 := c
  have k : Pf Δ ((HF.Formula.mem (f A) (f V)).imp (image (f E) (f A))) 7 :=
    ((ap t row).allE (f A)).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k (carry i mem)) (by decide)

theorem subsetImage (a : Upper Γ L)
    (levels : FunctionAt Γ E levelFormula) (singles : FunctionAt Γ E singleFormula)
    (down : Pf Γ (atIndex Premise.downward E) 0) (dom : Pf Γ (image E γ) 0)
    (lev : Pf Γ (level γ U) 0) (sub : Pf Γ (Relations.subF U A) 0) :
    Pf Γ (image E A) 2000 := by
  have sing := Hit.mk (Order.make a.pairs γ γ) (of_decide_eq_true rfl)
  let P := doubleton γ.succ γ.succ 0
  let Q := level (Fin.succ (0 : Fin (n+1))) 0
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have b := a.map i
  have l := b.total 0
  have d := (singles.map i).close (x:=γ.succ) (u:=0) (carry i dom) sing.opened.pf
  have tx := b.eq.leftMem (x:=γ.succ) (y:=γ.succ) (z:=0) (pad sing.opened.pf (by decide))
  have v := (levels.map (comp i j)).close (x:=1) (u:=0) (carry j d) l.opened.pf
  have h := carry (comp i j) lev
  rw [renLevel] at h
  have m := (b.map j).send (x:=A.succ.succ) (s:=1) (t:=γ.succ.succ) (v:=0)
    (carry j tx) (pad h (by decide)) (pad (carry (comp i j) sub) (by decide)) l.opened.pf
  have lower := carry (comp i j) down
  rw [renIndex] at lower
  have k := belowImage (A:=A.succ.succ) (V:=0) lower (pad v (by decide)) m
  refine pad (sing.elim (p:=image E A) (e:=1296) ?_ (of_decide_eq_true rfl)) (by decide)
  exact l.elim (e:=1248) (done k)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialSubset

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialTransitive
section


/-! # Transitivity of a hierarchy level at an ordinal

Opening the level equation at x gives a single earlier level
containing all members of x. Open that earlier level at y ∈ x.
Its own supporting index lies below the original ordinal, so the
forward level equation puts y back in the original level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Order.Compose
open Force (Pf pad get carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
variable {n d : Nat} {Γ : List (HF.Formula n)} {L U V γ x y : Fin n}

private theorem earlier (l : Pf Γ (level γ U) 60) (mem : Pf Γ (.mem x U) 32)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t W, Pf Δ (.mem t (f γ)) 24 → Pf Δ (level t W) 60 → Pf Δ (sub (f x) W) 24 →
        Pf Δ (.mem (f y) (f V)) d) : Pf Γ (.mem y V) (d+256) := by
  have A := (Hit.mk l (small (levelDepth ..))).graph
  let P := record 0 γ.succ U.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (carry (Order.added P Γ) mem)
  let D := andF (.mem 0 γ.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let Q := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push Q
  rw [renGood] at J
  have i := comp (comp (Order.added P Γ) (Order.added D _)) (Order.added Q _)
  have u := C.opened.right.opened
  have result := use i 1 0 (C.opened.left.push Q).pf (levelOf J u.left.pf) u.right.pf
  exact pad (A.elim (C.elim (C.opened.right.elim (done result))) (of_decide_eq_true rfl))
    (by omega)

private theorem memberBelow (a : Enclose.Upper Γ L) (o : Pf Γ (ordinalFormula γ) 0)
    (l : Pf Γ (level γ U) 0) (mx : Pf Γ (.mem x U) 0) (my : Pf Γ (.mem y x) 0) :
    Pf Γ (.mem y U) (488 + 256 + 256) := by
  refine earlier (d:=488+256) (pad l (by decide)) (pad mx (by decide)) ?_
  intro m Δ f i t W low atT inc
  have q : Hit Δ (sub (f x) W) 24 := ⟨inc,of_decide_eq_true rfl⟩
  have h : Pf Δ (.mem (f y) W) 32 :=
    pad ((q.atSlot (f y)).ap (e:=0) (carry i my)).pf (by decide)
  refine earlier (d:=488) atT h ?_
  intro k Θ g j s S ts atS subY
  have both := comp i j
  have moved := carry both l
  rw [renLevel] at moved
  have ord := carry both o
  rw [renOrd] at ord
  have sg := Order.Compose.trans (t:=g t) (x:=s) ord (carry j low) ts
  exact (a.map both).send (t:=s) (w:=S) (x:=g (f y)) (pad sg (by decide)) atS subY moved

theorem levelTransitive (a : Enclose.Upper Γ L) (o : Pf Γ (ordinalFormula γ) 0)
    (l : Pf Γ (level γ U) 0) : Pf Γ (transitiveFormula U) (2^230) := by
  let X := HF.Formula.mem 0 U.succ
  let Y := HF.Formula.mem 0 (Fin.succ (0 : Fin (n+1)))
  let Δ := X :: Γ.map (rename Fin.succ)
  have i := Order.added X Γ
  have j := Order.added Y Δ
  have k := comp i j
  have m : Pf Δ X 0 := get List.mem_cons_self
  have v := carry k l
  rw [renLevel] at v
  have o' := carry k o
  rw [renOrd] at o'
  have b := memberBelow (x:=1) (y:=0) (a.map k) o' v (carry j m) (get List.mem_cons_self)
  have proof : Order.Compose.Goal Γ (transitiveFormula U) (488+256+256+12) :=
    (done b).imp.all.imp.all
  exact pad (proof (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialTransitive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialWitness
section



/-! # Introducing the five witnesses of a stage case

The last two slots are exactly the queried ordinal and critical point.
The other slots name the two actual levels, the image of the critical
point, the restricting graph and the target ordinal, newest first.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (certificateFormula)
open GraphKit
open Force (Pf K pad)
open Source.Forcing.Realize.Critical (caseDepth)
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost
open private Prepared.Part Prepared.both Prepared.one
  from Hub.CodeRowTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {γ κ β E l U V : Fin n}

private def witness : HF.Formula 7 :=
  andF (ordinalFormula 4) <| andF (Order.Compose.level 5 1) <|
  andF (Order.Compose.level 4 0) <| andF (rename (three 1 0 3) certificateFormula) <|
  andF (entry 3 6 2) <| andF (.mem 5 2) (fixedOn 3 6)

private theorem bound : depth (Prepared.telescope 2 5 witness) ≤ 500 := by
  have g := caseDepth
  change depth ((ordinalFormula (0 : Fin 2)).imp
    ((HF.Formula.mem 1 0).imp (Prepared.telescope 2 5 witness))) ≤ 500 at g
  simp only [depth] at g
  omega

theorem stageWitness (ord : Pf Γ (ordinalFormula β) (2^231))
    (src : Pf Γ (Order.Compose.level γ U) 0)
    (dst : Pf Γ (Order.Compose.level β V) 0)
    (cert : Pf Γ (rename (three U V E) certificateFormula) (2^231))
    (kl : Pf Γ (entry E κ l) 1200) (gh : Pf Γ (.mem γ l) 1600)
    (fixed : Pf Γ (fixedOn E κ) 1000) :
    Pf Γ (Measure.Pinned.binary stageCase γ κ) (2^232) := by
  let f : Fin 7 → Fin n :=
    Fin.cases V (Fin.cases U (Fin.cases l (Fin.cases E (Fin.cases β (two γ κ)))))
  have rows : Prepared.Part Γ (rename f witness) (2^231) 144 := by
    simp only [witness,Order.Compose.level,Line.rename_and,Line.rename_comp,
      SetArithmetic.two_map,SetArithmetic.three_map]
    have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 2^231) :=
      Prepared.one (pad h b)
    exact Prepared.both (Prepared.one ord) <| Prepared.both (piece src (by decide)) <|
      Prepared.both (piece dst (by decide)) <| Prepared.both (Prepared.one cert) <|
      Prepared.both (piece kl (by decide)) <| Prepared.both (piece gh (by decide))
        (piece fixed (by decide))
  have size := bound
  have packet := Prepared.closeBlock (r:=2) (m:=5) (u:=witness) (f:=f)
    (rows (capGap (by rw [depth_rename];rw [Prepared.telescopeDepth] at size;omega)))
    (capGap (size.trans (by decide)))
  have tail : f ∘ Prepared.shiftSlots 2 5 = two γ κ :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => j.elim0) i)
  rw [tail] at packet
  let Δ := HF.Formula.mem κ γ :: ordinalFormula γ :: Γ
  have i : ∀ p ∈ Γ, p ∈ Δ := fun _ h => .tail _ (.tail _ h)
  change Pf Γ ((ordinalFormula γ).imp ((HF.Formula.mem κ γ).imp
    (rename (two γ κ) (Prepared.telescope 2 5 witness)))) (2^232)
  apply (packet.weaken i).impI.impI.enlarge _ (by decide)
  have h : depth (ordinalFormula γ) ≤ 20 := by
    simp only [ordinalFormula,Q5Bounds.Theory.transitiveFormula,depth_and,depth]
    decide
  simp only [K,price,depth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialCases
section






/-! # Using a single graph to certify both level witnesses -/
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

structure Context (Γ : List (HF.Formula n)) (E W R L Y κ l : Fin n) : Prop
    extends Core Γ E W R L Y κ l where
  levels : FunctionAt Γ E levelFormula
  singles : FunctionAt Γ E singleFormula
  down : Pf Γ (atIndex Premise.downward E) 0
  fn : Pf Γ (functional E) 0
  subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0
  operations : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0

theorem Context.map (c : Context Γ E W R L Y κ l) (j : Force.extend f Γ Δ) :
    Context Δ (f E) (f W) (f R) (f L) (f Y) (f κ) (f l) := by
  have h := carry j c.down
  rw [renIndex] at h
  exact ⟨c.toCore.map j,c.levels.map j,c.singles.map j,h,carry j c.fn,renLaw _ j c.subsets,
    fun op => renLaw _ j (c.operations op)⟩

variable (c : Context Γ E W R L Y κ l)
include c

theorem Context.fixedHead : Pf Γ (fixedOn E κ) 1000 := by
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have q := (c.toCore.map j).fixed (x:=0) (get List.mem_cons_self)
  exact pad ((done q).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Context.levelPair (ox : Pf Γ (ordinalFormula x) 0)
    (xy : Pf Γ (entry E x y) 0) (xu : Pf Γ (level x u) 0) (yv : Pf Γ (level y v) 0) :
    Pf Γ (rename (three u v E) certificateFormula) (2^231) := by
  have edge := c.levels.arrow (u:=u) (v:=v) xy xu yv
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine certificate (levelTransitive c.upper ox xu) c.fn edge c.part.test c.subsets
    c.operations ?_
  intro m Δ f j A sub
  let h := Force.addContext Δ (image (f E) (f x))
  have r := carry (comp j h) xu
  rw [renLevel] at r
  have t := c.map (comp j h)
  have b := subsetImage (γ:=f x) (U:=f u) (A:=A) t.upper t.levels t.singles t.down
    (get List.mem_cons_self) r (Order.extra _ sub)
  exact pad (b.inlineProof (carry j dom)) (by decide)

omit c in
theorem sizeCase (x κ : Fin n) : depth (binary stageCase x κ) ≤ 500 := by
  rw [binary,depth_rename]
  exact Source.Forcing.Realize.Critical.caseDepth

private theorem Context.casesAtImage (mx : Pf Γ (.mem x W) 0)
    (ox : Pf Γ (ordinalFormula x) 0) (xy : Pf Γ (entry E x y) 0) :
    Pf Γ (binary stageCase x κ) (2^233) := by
  have l₀ := c.upper.total x
  let j := Order.added (level x.succ 0) Γ
  have l₁ := (c.upper.map j).total y.succ
  let i := Order.added (level y.succ.succ 0)
    (level x.succ 0 :: Γ.map (rename Fin.succ))
  let f := comp j i
  have b := c.map f
  have r := carry i l₀.opened.pf
  rw [renLevel] at r
  have t := carry f ox
  rw [renOrd] at t
  have u := carry f mx
  have v := carry f xy
  have cert := b.levelPair (x:=x.succ.succ) (y:=y.succ.succ)
    (u:=1) (v:=0) t v r l₁.opened.pf
  have k := stageWitness (γ:=x.succ.succ) (U:=1) (V:=0) (β:=y.succ.succ)
    (b.imageOrd u t v) r l₁.opened.pf cert b.ranks.1
    (b.insideImage u (pad t (by decide))) b.fixedHead

  refine pad (l₀.pf.exE (q:=binary stageCase x κ) (e:=2^232+48) ?_
    (fitsGap (l₀.size.trans (by decide))) (fitsGap ((sizeCase ..).trans (by decide)))) (by decide)
  rw [renBinary]
  refine l₁.pf.exE (q:=binary stageCase x.succ κ.succ) (e:=2^232) ?_
    (fitsGap (l₁.size.trans (by decide))) (fitsGap ((sizeCase ..).trans (by decide)))
  rw [renBinary]
  exact k

theorem Context.casesIn (mx : Pf Γ (.mem x W) 0) :
    Pf Γ (binary stageCase x κ) (2^237) := by
  obtain ⟨T,_,_,_,_,wt,_⟩ := c.part.stairs
  have a := c.down
  rw [atIndex,Premise.downward] at a
  have b := a.specialise W (of_decide_eq_true rfl)
  have g := b.specialise T (of_decide_eq_true rfl)
  have t : Pf Γ ((entry E W T).imp (.all (.imp (.mem 0 W.succ) (image E.succ 0)))) 4 := g
  have h : Pf Γ ((HF.Formula.mem x W).imp (image E x)) 7 :=
    ((ap t wt).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  refine pad (openImage (h:=2^234) (ap h mx) ((sizeCase ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i y xy
  rw [renBinary]
  let o := ordinalFormula (f x)
  let j := Force.addContext Δ o
  have one : Pf (o::Δ) o 0 := get List.mem_cons_self
  have hit := (c.map (comp i j)).casesAtImage (x:=f x) (y:=y)
    (carry (comp i j) mx) one (Order.extra o xy)
  have sm := sizeCase (f x) (f κ)
  rw [binary,stageCase,rename,renOrd] at hit ⊢
  exact (ap hit one).impI.enlarge (max_le le_rfl (capGap (sm.trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialCases
