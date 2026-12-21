import Hub.CodePermutationCarrierOutside
import Hub.CodePermutationCarrierRow
import Hub.CodeJointLocalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEarlier
section


/-! # Successors of the previous outputs

A witness for earlier(x) consists of a key a below i and an output v
with x ∈ v or x = v. Since v is in the ordinal r, x is in r, and
the same a,v witness earlier(y) for every y ∈ x. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

namespace Value

theorem earlyDepth (G i x : Fin n) : depth (Table.earlier G i x) = 35 := by
  simp only [Table.earlier,depth_ex,depth_and,Switch.orDepth,depth,Table.depEntry]; rfl

theorem pointDepth (G i β x : Fin n) :
    depth (orF (.mem x β) (Table.earlier G i x)) ≤ 48 := by
  rw [Switch.orDepth,earlyDepth,depth]; decide

theorem valDepth (G β i j : Fin n) : depth (Table.value G β i j) ≤ 80 := by
  simp only [Table.value,iffF,depth_and,Switch.orDepth,depth,earlyDepth]; decide

private theorem inBound (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (ai : Pf Γ (.mem a i) 24)
    (e : Pf Γ (entry G a v) 48) (xv : Hit Γ (orF (.mem x v) (.eq x v)) 48) :
    Pf Γ (.mem x r) 202 := by
  have z := ((((b.atSlot a).atSlot v).ap ai).ap e).pf
  let A := HF.Formula.mem x v
  let B := HF.Formula.eq x v
  have h := Order.Compose.trans (extra A o) (extra A z) (get (u:=A) (d:=0) List.mem_cons_self)
  have j := E.push B
  have w := ap (j.mem (j.symm (get (u:=B) (d:=0) List.mem_cons_self)) (j.refl r)) (extra B z)
  exact Decide.Graph.casesOr xv (of_decide_eq_true rfl) h w

theorem earlyIn (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (a : Pf Γ (Table.earlier G i x) 0) :
    Pf Γ (.mem x r) 298 := by
  have sz := earlyDepth G i x
  rw [Table.earlier,depth_ex,depth_ex] at sz
  refine openPair (Q:=.mem x r) a (by omega) (of_decide_eq_true rfl) ?_
  intro Δ f z
  have h := Hit.mk z (by omega)
  have u : Hit Δ (outputsBelow G.succ.succ i.succ.succ r.succ.succ) 24 := b.map f
  exact inBound (a:=1) (v:=0) (x:=x.succ.succ) (r:=r.succ.succ) (E.map f)
    (carry f o) u h.left.pf h.right.left.pf h.right.right

private theorem lower (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (ai : Pf Γ (.mem a i) 24)
    (e : Pf Γ (entry G a v) 48) (xv : Hit Γ (orF (.mem x v) (.eq x v)) 48)
    (yx : Pf Γ (.mem y x) 0) : Pf Γ (Table.earlier G i y) 394 := by
  have z := ((((b.atSlot a).atSlot v).ap ai).ap e).pf
  have u := ordinalDown o z
  let A := HF.Formula.mem x v
  let B := HF.Formula.eq x v
  have l := Order.Compose.trans (extra A u) (get (u:=A) (d:=0) List.mem_cons_self) (extra A yx)
  have j := E.push B
  have w := ap (j.mem (j.refl y) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B yx)
  have p := Decide.Graph.casesOr xv (of_decide_eq_true rfl) l w
  have q := Switch.left (B:=.eq y v) p (of_decide_eq_true rfl)
  have t := (done ai).leftRight ((done e).leftRight (done q))
  have k : Goal Γ (ex (andF (.mem a.succ i.succ)
      (andF (entry G.succ a.succ 0) (orF (.mem y.succ 0) (.eq y.succ 0))))) 382 :=
    Goal.witness v t
  have h : Goal Γ (Table.earlier G i y) 394 := Goal.witness a k
  exact h ((earlyDepth ..).le.trans (by decide))

theorem earlyDown (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (a : Pf Γ (Table.earlier G i x) 0)
    (yx : Pf Γ (.mem y x) 0) : Pf Γ (Table.earlier G i y) 490 := by
  have sz := earlyDepth G i x
  rw [Table.earlier,depth_ex,depth_ex] at sz
  refine openPair (Q:=Table.earlier G i y) a (by omega) ((earlyDepth ..).le.trans (by decide)) ?_
  intro Δ f z
  have h := Hit.mk z (by omega)
  have u : Hit Δ (outputsBelow G.succ.succ i.succ.succ r.succ.succ) 24 := b.map f
  exact lower (a:=1) (v:=0) (x:=x.succ.succ) (r:=r.succ.succ) (y:=y.succ.succ)
    (E.map f) (carry f o) u h.left.pf h.right.left.pf h.right.right (carry f yx)
end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueBound
section



/-! # A single bound for the base disjunct and the preceding outputs

Every x in j belongs to β or r. If β ∈ j then β ∈ r, and r ∈ j
would imply r ∈ β. Thus at least one bound is missing from j.
Once j is an ordinal, comparison with that bound gives j ∈ τ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

namespace Value
open Order.Compose.Joint.Ordinals (Inputs)

theorem pointBand (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (h : Pf Γ (nextPoint x G i β) 60) :
    Pf Γ (orF (.mem x β) (.mem x r)) 320 := by
  let A := HF.Formula.mem x β
  let B := Table.earlier G i x
  have l := Switch.left (A:=A) (B:=.mem x r) (get (d:=0) (Γ:=A :: Γ) List.mem_cons_self)
    (of_decide_eq_true rfl)
  have w := earlyIn (E.push B) (extra B o) (b.under B) (x:=x) (get List.mem_cons_self)
  have a := Switch.right (A:=.mem x β) w (of_decide_eq_true rfl)
  exact Decide.Graph.casesOr (A:=A) (B:=B) (d:=60) ⟨h,(pointDepth ..).trans (by decide)⟩
    (of_decide_eq_true rfl) l a

theorem pointInside (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (h : Pf Γ (orF (.mem x β) (.mem x r)) 320) : Pf Γ (.mem x τ) 340 := by
  let A := HF.Formula.mem x β
  let B := HF.Formula.mem x r
  exact Decide.Graph.casesOr (A:=A) (B:=B) (d:=320) ⟨h,of_decide_eq_true rfl⟩
    (of_decide_eq_true rfl)
    (Order.Compose.trans (extra A o) (extra A bt) (get (d:=0) List.mem_cons_self))
    (Order.Compose.trans (extra B o) (extra B rt) (get (d:=0) List.mem_cons_self))

private theorem belowMissing (k : Inputs Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (rt : Pf Γ (.mem r τ) 24) (ord : Pf Γ (ordinalFormula j) 0)
    (no : Pf Γ (Force.N (.mem r j)) 512) :
    Pf Γ (.mem j τ) (2^110+120) := by
  have cmp := k.compare (pad ord (by decide)) (pad (ordinalDown o rt) (by decide))
  let A := HF.Formula.mem j r
  let B := Force.N A
  let E := k.ground.equality.push B
  have eq := ap (ap (extra B cmp) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B no)
  have l := Order.Compose.trans (extra A o) (extra A rt)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have h := ap (E.mem (E.symm eq) (E.refl τ)) (extra B rt)
  exact pad (Order.Compose.Joint.byStage (t:=j) (a:=r) (P:=.mem j τ)
    (of_decide_eq_true rfl) l h) (by decide)

private theorem excludes (o : Pf Γ (ordinalFormula r) 152) (irr : Order.closed n Table.noSelf ∈ Γ)
    (br : Pf Γ (.mem β r) 321)
    (h : Pf (HF.Formula.mem r j :: Γ) (orF (.mem r β) (.mem r r)) 320) :
    Pf Γ (Force.N (.mem r j)) 512 := by
  let A := HF.Formula.mem r β
  let B := HF.Formula.mem r j
  have no : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  have n := (no.atSlot r).pf
  have bad := Order.Compose.trans (extra A o) (extra A br)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have k : Pf Γ (Force.N (.mem r β)) 354 :=
    (ap (extra A n) bad).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have p := ap (extra B n) (ap h (extra B k))
  exact p.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem below (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (ord : Pf Γ (ordinalFormula j) 0)
    (band : ∀ x, Pf (HF.Formula.mem x j :: Γ) (orF (.mem x β) (.mem x r)) 320) :
    Pf Γ (.mem j τ) (2^110+140) := by
  let A := HF.Formula.mem β j
  let B := Force.N A
  let C := HF.Formula.mem r j
  have no : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  have br := ap (band β) (extra A (no.atSlot β).pf)
  have h : Pf (C :: A :: Γ) (orF (.mem r β) (.mem r r)) 320 :=
    (band r).weaken (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | i
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ i))
  have l := excludes (extra A (ordinalDown o rt)) (.tail _ irr) br h
  exact Order.Compose.Joint.byStage (t:=β) (a:=j) (P:=.mem j τ)
    (of_decide_eq_true rfl)
    (belowMissing (k.map (plusHyp Γ A)) (extra A o) (extra A rt) (extra A ord) l)
    (belowMissing (k.map (plusHyp Γ B)) (extra B o) (extra B bt) (extra B ord) (get List.mem_cons_self))

end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEquation
section


/-! # Dropping the separation guard and checking transitivity

An element chosen by the next-output predicate already belongs to τ.
The unrestricted value equation follows. The guarded equation also
proves immediately that each member of the output is transitive. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

namespace Value

theorem guardDepth (j τ G i β : Fin n) : depth (nextSet j τ G i β) ≤ 80 := by
  simp only [nextSet,nextPoint,iffF,depth_and,Switch.orDepth,depth,earlyDepth]; decide

theorem guardAt (d : Pf Γ (nextSet j τ G i β) 0) (x : Fin n) :
    Hit Γ (iffF (.mem x j) (andF (.mem x τ) (nextPoint x G i β))) 2 :=
  (Hit.mk d ((guardDepth ..).trans (by decide))).atSlot x

private theorem equationAt (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) (x : Fin n) :
    Goal Γ (iffF (.mem x j) (nextPoint x G i β)) 391 := by
  let P := nextPoint x G i β
  have q := guardAt d x
  have l := q.left.start.right
  have m : Pf (P :: Γ) P 60 := get List.mem_cons_self
  have u := pointBand (E.push P) (extra P (ordinalDown o rt)) (b.under P) m
  have w := pointInside (extra P o) (extra P bt) (extra P rt) u
  have z := (q.right.under P).ap (((done w).leftRight (done m)) q.right.assume.size)
  exact (done l.pf).imp.leftRight (done z.pf).imp

theorem equation (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) :
    Pf Γ (Table.value G β i j) 395 := by
  have u := Order.Compose.up Γ
  have l := equationAt (G:=G.succ) (i:=i.succ) (j:=j.succ) (β:=β.succ) (r:=r.succ) (τ:=τ.succ)
    (E.map u) (carry u o) (carry u bt) (carry u rt) (b.map u) (carry u d) 0
  exact l.all ((valDepth ..).trans (by decide))

private theorem lowerPoint (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0)
    (xj : Pf Γ (.mem x j) 0) (yx : Pf Γ (.mem y x) 0) :
    Pf Γ (.mem y j) 513 := by
  have q := ((guardAt d x).left.ap xj).right
  let A := HF.Formula.mem x β
  let B := Table.earlier G i x
  have p := Order.Compose.trans (extra A (ordinalDown o bt))
    (get (u:=A) (d:=0) List.mem_cons_self) (extra A yx)
  have h := earlyDown (E.push B) (extra B (ordinalDown o rt)) (b.under B)
    (x:=x) (get List.mem_cons_self) (extra B yx)
  have v' : Hit Γ (iffF (.mem y j) (nextPoint y G i β)) 2 :=
    (Hit.mk v ((valDepth ..).trans (by decide))).atSlot y
  have r := v'.right.assume.size
  have k := Decide.Graph.casesOr (A:=A) (B:=B) (R:=nextPoint y G i β) q r
    (Switch.left p r) (Switch.right h r)
  exact (v'.right.ap k).pf

theorem ordinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0) : Pf Γ (ordinalFormula j) 549 := by
  let A := HF.Formula.mem 0 j.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have h := added A Γ
  have u := added B (A :: Γ.map (rename Fin.succ))
  have k := comp h u
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have z := lowerPoint (G:=G.succ.succ) (i:=i.succ.succ) (j:=j.succ.succ) (x:=1) (y:=0)
    (τ:=τ.succ.succ) (β:=β.succ.succ) (r:=r.succ.succ) (E.map k)
    (carry k o) (carry k bt) (carry k rt) (b.map k) (carry k d) (carry k v)
    (carry u a) (get List.mem_cons_self)
  have w : Pf _ (nextSet j.succ τ.succ G.succ i.succ β.succ) 0 := carry h d
  have y := ((guardAt w 0).left.ap a).left
  have q : Hit (A :: Γ.map (rename Fin.succ)) (ordinalFormula τ.succ) 48 :=
    ⟨carry h o,(ordDepth ..).trans (by decide)⟩
  have tr := (q.right.atSlot 0).ap y.pf
  have r' : Goal Γ (transitiveFormula j) 525 := (done z).imp.all.imp.all
  exact r'.leftRight (done tr.pf).imp.all ((ordDepth j).trans (by decide))

end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEquation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValue
section


/-! # The next output for a new key of the offset graph

Regularity gives a bound r below τ for all earlier outputs. Under this
same bound, the next Separation yields an ordinal j below τ with the
unrestricted value equation. Existence needs no entry at the new key.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

open GraphKit.Orders (coordinateF)
open Order.Compose.Joint.Ordinals (Inputs)

namespace Value

private theorem member (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0) : Pf Γ (.mem j τ) (2^111) := by
  let A := ordinalFormula j
  have w := ordinal k.ground.equality o bt rt b d v
  let u := plusHyp Γ A
  have h : Pf (A :: Γ) (.mem j τ) (2^110+140) := by
    refine below (j:=j) (k.map u) (.tail _ irr) (extra A o) (extra A bt)
      (extra A rt) (get List.mem_cons_self) ?_
    intro x
    let B := HF.Formula.mem x j
    have m := (guardAt (extra A d) x).left.start.right
    exact pointBand ((k.ground.equality.push A).push B) (extra B (extra A (ordinalDown o rt)))
      ((b.under A).under B) (pad m.pf (by decide))
  exact pad (cite (Q:=.mem j τ) w ((ordDepth ..).trans (by decide)) (of_decide_eq_true rfl) h)
    (by decide)

private theorem point (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) :
    Pf Γ (andF (.mem j τ) (Table.value G β i j)) (2^112) := by
  let A := Table.value G β i j
  have q := equation k.ground.equality o bt rt b d
  have m := member (k.map (plusHyp Γ A)) (.tail _ irr) (extra A o)
    (extra A bt) (extra A rt) (b.under A) (extra A d) (get List.mem_cons_self)
  have w := cite (Q:=.mem j τ) q ((valDepth ..).trans (by decide)) (of_decide_eq_true rfl) m
  have z := valDepth G β i j
  exact pad ((done w).leftRight (done q) (by rw [depth_and,depth]; omega)) (by decide)

theorem size (τ G β i : Fin n) :
    depth (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) ≤ 430 := by
  have z := valDepth G.succ β.succ i.succ 0
  rw [depth_ex,depth_and,depth]; omega

theorem fromBound (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n nextLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) :
    Pf Γ (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) (2^113) := by
  let P := nextSet 0 τ.succ G.succ i.succ β.succ
  have f := added P Γ
  have a : Hit Γ (ex P) 8 := ⟨nextAt law τ G i β, by
    have t := guardDepth 0 τ.succ G.succ i.succ β.succ
    rw [depth_ex]
    unfold P
    omega⟩
  have w := point (j:=0) (τ:=τ.succ) (G:=G.succ) (i:=i.succ) (β:=β.succ) (r:=r.succ)
    (k.map f) (f _ irr) (carry f o) (carry f bt) (carry f rt) (b.map f) a.opened.pf
  refine pad (a.elim (p:=ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0)))
    (e:=2^112+12) ?_ (size ..)) (by decide)
  refine Goal.witness (P:=andF (.mem 0 τ.succ.succ)
    (Table.value G.succ.succ β.succ.succ i.succ.succ 0)) 0 ?_
  exact done w

end Value

theorem nextValue (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (ext : Ext Γ) (agree : Order.closed n Table.equalAx ∈ Γ)
    (law : Order.closed n nextLaw ∈ Γ) (co : Pf Γ (coordinateF τ) 0)
    (bt : Pf Γ (.mem β τ) 24) (it : Pf Γ (.mem i τ) 24)
    (g : Pf Γ (Table.admissible G τ β) 0) :
    Pf Γ (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) (2^115) := by
  have u := regularOutputs k.ground ext agree co it g
  have h := Hit.mk u ((outputsSize ..).trans (by decide))
  let P := andF (.mem 0 τ.succ) (outputsBelow G.succ i.succ 0)
  have f := added P Γ
  have o := Order.Compose.ordOfReg (Order.Compose.regularAt co)
  have w := Value.fromBound (τ:=τ.succ) (i:=i.succ) (β:=β.succ) (r:=0) (G:=G.succ)
    (k.map f) (f _ irr) (f _ law) (carry f o) (carry f bt) h.opened.left.pf h.opened.right
  exact pad (h.elim (p:=ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0)))
    (e:=2^113) (done w) (Value.size ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveTotal
section


/-! # Assembling the total offset graph

Separation produces a candidate relation on codes in the upper level.
Establish its admissibility once, then cite it at height zero while
applying induction at the coordinate. The existential conclusion uses
the same relation for admissibility and for all the output witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

theorem totalAtOfAdvance (l : Order.closed n inductionRule.sentence ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (g : Pf Γ (Table.admissible G τ β) 0)
    (step : Advance Γ G τ) : Pf Γ (totalAt τ β) (2^211+36) := by
  have a := initialByInduction l co step
  have w : Goal Γ (totalAt τ β) (2^211+36) := by
    refine Goal.witness G (d:=2^211+24) ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done g).leftRight (done a)
  exact w ((totalSize ..).trans (by decide))

theorem totals (high : CheckRank.Frame Γ b M)
    (c : Order.closed n candidateRule.sentence ∈ Γ)
    (l : Order.closed n inductionRule.sentence ∈ Γ)
    (adm : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ β E, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 → Pf Δ (.mem β τ) 24 →
        Candidate Δ E τ β → Pf Δ (Table.admissible E τ β) (2^201))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ β E, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 → Pf Δ (.mem β τ) 24 →
        Candidate Δ E τ β → Pf Δ (Table.admissible E τ β) 0 → Advance Δ E τ) :
    Totals Γ b := by
  intro m Δ f i τ β hi co lt
  refine pad (withCandidate (Q:=totalAt τ β) (d:=2^212) (high.map i) hi
    (i _ c) β ((totalSize ..).trans (by decide)) ?_) (by decide)
  intro k Θ j v E w
  let u := comp i v
  have co' := carry v co
  rw [renCoord] at co'
  have g := adm u (j τ) (j β) E (carry v hi) co' (carry v lt) w
  let P := Table.admissible E (j τ) (j β)
  let a := plusHyp Θ P
  have h : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have step : Advance (P :: Θ) E (j τ) := body (comp u a) (j τ) (j β) E (extra P (carry v hi)) (extra P co')
    (extra P (carry v lt)) (w.map a) h
  have r := totalAtOfAdvance ((comp u a) _ l) (extra P co') h step
  rw [renTotal]
  exact pad (cite g ((Table.depGraph ..).le.trans (by decide))
    ((totalSize ..).trans (by decide)) r) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdvance
section





/-! # A missing value would give a larger admissible graph

After constructing the next ordinal by Separation, adjoin that pair.
The new graph is admissible, so its new pair was already in the union.
The contradiction establishes progress in membership induction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

variable {E D a x u y : Fin n}
open Table (admissible value renAdm equalAx noSelf depGraph depEntry)
open Order.Compose (up)
open SetArithmetic (two)

open Order.Compose.Joint.Ordinals (Inputs)
open Atoms.Equation (Unions)

private theorem forcedEntry (e : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (c : Candidate Γ G τ β)
    (g : Pf Γ (admissible G τ β) 0) (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) : Pf Γ (entry G i j) (2^204) := by
  refine pad (insert (P:=entry G i j) (d:=2^203) e pair un G i j
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f u D z
  have h := carry u g
  have v := carry u q
  rw [renAdm] at h
  rw [renPiece] at v
  have a := adjoin (i:=f i) (e.map u) (u _ irr) h (carry u absent) v z
  let P := admissible D (f τ) (f β)
  let R := entry D (f i) (f j)
  let l := comp (plusHyp Δ P) (plusHyp _ R)
  have ret := ((c.map u).map l).fromEntry (G:=D) (u:=f i) (v:=f j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((ret.inlineProof (extra P z.fresh)).inlineProof a) (by decide)

private theorem fill (e : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (c : Candidate Γ G τ β)
    (g : Pf Γ (admissible G τ β) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) :
    Pf Γ (ex (entry G.succ i.succ 0)) (2^205) := by
  let P := N (ex (entry G.succ i.succ 0))
  let u := plusHyp Γ P
  have absent : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have t := forcedEntry (i:=i) (j:=j) (e.push P) (.tail _ pair) (un.map u)
    (.tail _ irr) (c.map u) (extra _ g) absent (extra _ q)
  have v : Pf (P :: Γ) (ex (entry G.succ i.succ 0)) (2^204+12) :=
    (Goal.witness j (done t)) (of_decide_eq_true rfl)
  exact (ap absent v).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Candidate.advance (c : Candidate Γ G τ β) (k : Inputs Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (irr : Order.closed n noSelf ∈ Γ) (ext : Ext Γ)
    (agree : Order.closed n equalAx ∈ Γ) (law : Order.closed n nextLaw ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (bt : Pf Γ (.mem β τ) 24)
    (g : Pf Γ (admissible G τ β) 0) : Advance Γ G τ := by
  intro m Δ f u i lt ih
  have h := carry u g
  have t := carry u co
  rw [renAdm] at h
  rw [renCoord] at t
  have v := nextValue (k.map u) (u _ irr) (ext.map u) (u _ agree) (u _ law) t
    (carry u bt) (pad lt (by decide)) h
  have hit := Hit.mk v (Value.size ..)
  let P := andF (.mem 0 (f τ).succ) (value (f G).succ (f β).succ i.succ 0)
  let l := Order.added P Δ
  let w := comp u l
  have q : Goal (P :: Δ.map (rename Fin.succ))
      (piece (f G).succ (f τ).succ (f β).succ i.succ 0) (2^140) :=
    ((done (carry l lt)).leftRight ((done hit.opened.left.pf).leftRight
      ((done (carry l ih)).leftRight (done hit.opened.right.pf)))).raise (by decide)
  have a := carry w g
  rw [renAdm] at a
  have r := fill (i:=i.succ) (j:=0) (k.ground.equality.map w) (Graph.carryPair w pair)
    (un.map w) (w _ irr) (c.map w) a (q ((sizePiece ..).trans (by decide)))
  exact pad (hit.elim (p:=ex (entry (f G).succ i.succ 0)) (e:=2^205)
    (done r) (of_decide_eq_true rfl)) (by decide)

/-- These are the only additional registrations for the offset recursion. -/
def offsetRules : List GroundRules.Rule := [candidateRule,nextRule,inductionRule]

theorem allOffsets (high : CheckRank.Frame Γ b M)
    (k : Inputs Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (irr : Order.closed n noSelf ∈ Γ) (ext : Ext Γ) (eq : Order.closed n equalAx ∈ Γ)
    (paid : GroundRules.Ready Γ offsetRules) : Totals Γ b := by
  have law := paid nextRule (.tail _ (.head _))
  intro m₀ Δ₀ f₀ u
  refine totals high (paid candidateRule (.head _))
    (paid inductionRule (.tail _ (.tail _ (.head _)))) ?_ ?_ u
  · intro m Δ f i τ β E _ _ _ c
    exact c.admits (k.ground.equality.map i) (ext.map i) (i _ eq)
  · intro m Δ f i τ β E _ co bt c g
    exact c.advance (k.map i) (Graph.carryPair i pair) (un.map i)
      (i _ irr) (ext.map i) (i _ eq) (i _ law) co bt g

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphTable
section






/-! # Choosing the table and both graphs at the actual refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Greatest.Permutation (graph)
open Greatest.Permutation.Table (predicate small defines construct renDefines depDefines)

open private setupLaws from Hub.CodeSearchProject

def tableRule : GroundRules.Rule :=
  GroundRules.Rule.separate Greatest.Permutation.Table.predicate (by decide)
    Greatest.Permutation.Table.small

def diagonalRule : GroundRules.Rule :=
  GroundRules.Rule.separate Greatest.Permutation.Diagonal.predicate (by decide)
    (Greatest.Permutation.Diagonal.size.trans (by decide))

open Greatest.Permutation.Carrier (comparisonRule)
open Greatest.Permutation.Mixed (Copies Totals copiesOfTotals segmentRule offsetRules allOffsets)

def graphRules : List GroundRules.Rule :=
  tableRule :: GroundRules.left :: GroundRules.right :: diagonalRule ::
    (Greatest.Permutation.Total.rules ++ (comparisonRule :: segmentRule :: (offsetRules ++ GroundRules.actions)))

variable {Ω : List (HF.Formula 1)}

open Greatest.Permutation.Mapped (cleanAx registerClean)

def extraLaws (Ω : List (HF.Formula 1)) := closedAtInput cleanAx :: Ω

theorem fundAll (h : Background Ω) : Background (withInduction (extraLaws Ω)) :=
  funded (registerClean h)

def selected (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) := Lookup.register (graphRules ++ rs) ps (withInduction (extraLaws Ω))

private theorem cleanAtSite (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    Order.closed 12 cleanAx ∈ atSite (Lookup.target (selected rs ps Ω)) := by
  apply registeredAt (Ω:=selected rs ps Ω)
  exact List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

private theorem changeAtSite (Ω : List (HF.Formula 1)) :
    Order.closed 12 Order.Change.law ∈ atSite (setupTheory Ω) :=
  .tail _ (Order.Compose.source (k:=11) (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

/-- Eleven Separations give the table, two greatest graphs, member images,
the low diagonal, the segment of used indices and the offset recursion.
The offset graph
used for moving rows also proves bounded support of the permutation. -/
theorem direct (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    Direct (Lookup.inserted (selected rs ps Ω)) := by
  intro m Δ f i W κ U b M data ord _ c L p r l cut vp _ _ _ n Γ g j t vt tr
  have y := comp i j
  have ready := (Lookup.available (graphRules ++ rs) ps (withInduction (extraLaws Ω))).map y
  have fund := lawsAt (graphRules ++ rs) ps (extraLaws Ω)
  have s := construct (Γ:=Γ) (ready tableRule (.tail _ (List.mem_append_left _ (.head _))))
    (g M) (g b) (g c) (g p) t
  let D := defines 0 (g M).succ (g b).succ (g c).succ (g p).succ t.succ
  have k := Order.added D Γ
  have paid := ready.map k
  have acts : GroundRules.actions ⊆ GroundRules.image :: (graphRules ++ rs) :=
    fun _ h => .tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (.tail _ (List.mem_append_right _ h)))))))))
  have needed : Greatest.Permutation.Total.rules ⊆ GroundRules.image :: (graphRules ++ rs) :=
    fun _ h => .tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))))
  refine pad (s.exE (q:=witnesses (progressSite.map (g ∘ f)) (g M) (g L) (g p) t)
    (e:=35*T+421) ?_ ?_ (witnessesPrice ..)) (by decide)
  · refine paid.withGraphs (Q:=witnesses (progressSite.map (Fin.succ ∘ g ∘ f))
      (g M).succ (g L).succ (g p).succ t.succ) (d:=35*T+325)
      acts (witnessesPrice ..) (g M).succ 0 ?_
    intro l' Θ h z F H f₀ h₀
    have e := comp k z
    have v := comp j e
    have x := comp i v
    have table := carry z (get (d:=0) (u:=D) List.mem_cons_self)
    unfold D at table
    rw [renDefines] at table
    have tv := carryValid e vt
    have te := carryEdge e tr
    have lws := (setupLaws (withCollection (base (full
      (inputs (Lookup.inserted (selected rs ps Ω))))))).map x
    have reg := paid.map z
    have info : Order.Compose.Joint.Ordinals.Inputs Θ :=
      ⟨(data.map v).high.ground, fund.1.map x,
        reg GroundRules.left (.tail _ (List.mem_append_left _ (.tail _ (.head _)))),
        reg GroundRules.right (.tail _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))))⟩
    have irr := x _ fund.2.2.2.1
    have equal := x _ fund.2.2.2.2
    have agree : Greatest.Permutation.Table.Agreement Θ (h (g p).succ) (h t.succ) :=
      Greatest.Permutation.Table.agreement info irr equal _ _
    have sep := reg diagonalRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.head _))))))
    have fixed := Greatest.Permutation.Diagonal.fromTables (data.map v).high (l.map v)
      info lws.pair (NumberCases.obtainZero lws.nums.seed) sep table f₀ h₀
    have keep := Hit.mk fixed ((Greatest.Permutation.Diagonal.fixedSize ..).trans (by decide))
    have segment := reg segmentRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (.head _)))))))))
    have off : offsetRules ⊆ GroundRules.image :: (graphRules ++ rs) :=
      fun _ a => .tail _ (List.mem_append_left _
        (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
          (.tail _ (.tail _ (List.mem_append_left _ a)))))))))
    have total : Totals Θ (h (g b).succ) := allOffsets (data.map v).high info lws.pair
      lws.unions irr (fund.1.map x) equal (reg.restrict off)
    have more : Copies Θ (h (g b).succ) (h (g c).succ) (h (g p).succ) (h t.succ) :=
      copiesOfTotals info irr segment (rawAtRefinement (ord.map v) (carryValid v vp))
        (rawAtRefinement (ord.map v) tv) total
    have cl := reg comparisonRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))))))
    have clean : Order.closed l' cleanAx ∈ Θ := DecoderArithmetic.Values.closedMap x (cleanAtSite rs ps Ω)
    have changeLaw : Order.closed l' Order.Change.law ∈ Θ :=
      DecoderArithmetic.Values.closedMap x (changeAtSite (withCollection (base (full (inputs (Lookup.inserted (selected rs ps Ω)))))))
    have verified := useLocal (w:=progressSite.map (h ∘ Fin.succ ∘ g ∘ f))
      (data.map v) (ord.map v) lws.pair lws.unions clean changeLaw info (fund.1.map x)
      (NumberCases.obtainZero lws.nums.seed) (cut.map v) te
      (pad keep.left.pf (by decide)) irr table f₀ h₀ (localOfCopies table equal cl more)
    exact finishLevels verified (reg.restrict needed) (data.map v) (ord.map v) (fund.1.map x) (x _ fund.2.2.1)
      irr agree (x _ fund.2.1) lws.pair (NumberCases.obtainZero lws.nums.seed)
      table f₀ h₀ (pad keep.right.pf (by decide)) (carryValid v vp)
  · have dep := depDefines (0 : Fin (n+1)) (g M).succ (g b).succ (g c).succ (g p).succ t.succ
    rw [price,depth_ex]
    unfold K
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphTable
