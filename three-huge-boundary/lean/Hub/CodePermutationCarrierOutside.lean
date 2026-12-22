import Hub.CodePermutationCarrierTypes
import Hub.CodeJointSymmetryLiftGraph
import Hub.CodePermutationCarrierRow
import Hub.CodeUnionQuotient
import Hub.CodeGroundUniversal
import Hub.ForcingCrossStep
import Hub.CodeFamilyCheckFirst
import Hub.CodeSetOrderPairs
import Hub.ForcingHierarchyGuard
import Hub.CodeSearchAdjoinPatch
import Hub.CodeFamilyCleanValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierOutside
section



/-! # Only the high coordinates need the bound on moved indices

An arrow is impossible outside the prescribed interval by its projections.
The original bound itself then witnesses bounded support.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Force (N)
variable {t c p q u i j : Fin n}

private inductive Outside (Γ : List (HF.Formula n)) (b c t : Fin n) : Prop
  | low (h : Pf Γ (.mem t c) 0)
  | above (h : Pf Γ (N (.mem t b)) 0)

private theorem Outside.map (a : Outside Γ b c t) (i : Force.extend f Γ Δ) :
    Outside Δ (f b) (f c) (f t) := by
  cases a with
  | low h => exact .low (carry i h)
  | above h => exact .above (carry i h)

private theorem excluded (E : EqEnv Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (o : Outside Γ b c t) (e : Pf Γ (tripleF S t i j) 0) : Pf Γ .bot 9201 := by
  have h := Table.projections E d e
  cases o with
  | low u => exact ap h.2.1 u
  | above u => exact ap u h.1

private theorem off (E : EqEnv Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (o : Outside Γ b c t) (m : Pf Γ (.mem u t) 24) :
    Pf Γ (boundedSupport S t) 10000 := by
  let P := incident S.succ.succ t.succ.succ 1 0
  let A := tripleF S.succ.succ t.succ.succ 1 0
  let B := tripleF S.succ.succ t.succ.succ 0 1
  let Ξ := P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i := comp (Order.Compose.up Γ) (Order.added P _)
  have l := comp i (plusHyp Ξ A)
  have r := comp i (plusHyp Ξ B)
  have dl := carry l d
  have dr := carry r d
  rw [Table.renDefines] at dl dr
  have a := excluded (E.map l) dl (o.map l) (i:=1) (j:=0) (get List.mem_cons_self)
  have b := excluded (E.map r) dr (o.map r) (i:=0) (j:=1) (get List.mem_cons_self)
  have k := Switch.casesIncident (S:=S.succ.succ) (τ:=t.succ.succ) (i:=1) (j:=0)
    (get (d:=0) (Γ:=Ξ) List.mem_cons_self) (of_decide_eq_true rfl) a b
  have z : Pf Ξ (.mem 1 u.succ.succ) 9231 := Switch.fromFalse k (of_decide_eq_true rfl)
  have w : Goal Γ (movedBelow S t u) 9241 := (done z).imp.all.all
  have h : Goal Γ (boundedSupport S t) 9277 := by
    apply Goal.witness (P:=andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0)) u
    exact (done m).leftRight w
  exact pad (h ((boundedDepth ..).trans (by decide))) (by decide)

theorem limitedOfHigh (o : Inputs Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (.mem t (f b)) 0 → Pf Δ (N (.mem t (f c))) 0 → Pf Δ (coordinateF t) 0 →
        Pf Δ (boundedSupport (f S) t) (2^230)) : Limited Γ S := by
  intro m Δ f i t u co ut
  refine limitOfBound (o.map i) co ut ?_
  let A := HF.Formula.mem t (f b)
  let B := HF.Formula.mem t (f c)
  have sm := (boundedDepth (f S) t).trans (show 70 ≤ 430 by decide)
  have k := carry i d
  rw [Table.renDefines] at k
  have E := (o.map i).ground.equality
  refine pad (Total.byShape (Q:=boundedSupport (f S) t) A (of_decide_eq_true rfl) sm
    (d:=2^230+20) (e:=10000) ?_ ?_) (by decide)
  · refine Total.byShape (Q:=boundedSupport (f S) t) B (of_decide_eq_true rfl) sm
      (d:=10000) (e:=2^230) ?_ ?_
    · exact off ((E.push A).push B) (extra B (extra A k)) (.low (get List.mem_cons_self))
        (extra B (extra A ut))
    · have x := comp (comp i (plusHyp Δ A)) (plusHyp (A :: Δ) (N B))
      exact h x t (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
        (extra (N B) (extra A co))
  · exact off (E.push (N A)) (extra (N A) k) (.above (get List.mem_cons_self)) (extra (N A) ut)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierOutside

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCeiling
section



/-! # A common bound on the two endpoints of every incident arrow

Fix the value h at the segment bound β. Its equation contains β and
the successors of outputs at earlier keys. Agreement of admissible
graphs allows an arbitrary arrow to use this equation, even when
the two chosen segments or graphs differ as variables.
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

open private Table.earlierIntro from Hub.CodePermutationCarrierRow
variable {h γ H : Fin n}

structure Ceiling (Γ : List (HF.Formula n)) (p t τ β G h : Fin n) : Prop where
  eq : EqEnv Γ
  ext : Ext Γ
  law : Order.closed n Table.equalAx ∈ Γ
  witness : Hit Γ (copy p t τ β G) 0
  entryAt : Pf Γ (entry G β h) 0

theorem Ceiling.map (a : Ceiling Γ p t τ β G h) (u : Force.extend f Γ Δ) :
    Ceiling Δ (f p) (f t) (f τ) (f β) (f G) (f h) := by
  have q := a.witness.map u
  rw [renCopy] at q
  exact ⟨a.eq.map u,a.ext.map u,u _ a.law,q,carry u a.entryAt⟩

theorem Ceiling.row (a : Ceiling Γ p t τ β G h) :
    Hit Γ (andF (.mem β τ) (andF (.mem h τ)
      (andF (Table.initial G β) (Table.value G β β h)))) 77 :=
  ((a.witness.right.right.left.atSlot β).atSlot h).ap a.entryAt

private theorem Ceiling.valueAt (a : Ceiling Γ p t τ β G h) (x : Fin n) :
    Hit Γ (iffF (.mem x h) (orF (.mem x β) (Table.earlier G β x))) 151 :=
  a.row.right.right.right.atSlot x

private theorem Ceiling.earlier (a : Ceiling Γ p t τ β G h)
    (z : Hit Γ (Table.data p t τ i j γ H) 0) (l : Pf Γ (.mem i β) 112) :
    Pf Γ (.mem j h) 14000 := by
  have k : Hit Γ (ex (entry G.succ i.succ 0)) 152 :=
    (a.row.right.right.left.atSlot i).ap l
  refine pad (openAt (Q:=.mem j h) k.pf (e:=13700)
    ((Table.depEntry ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ f r
  have v := a.map f
  have u := z.map f
  rw [Table.renData] at u
  have agree := Table.compareEntries v.eq v.ext v.law
    u.left v.witness.left u.right.right.left.pf v.witness.right.right.left.pf
    u.right.right.right.pf (k:=0) (pad r (by decide))
  let P := HF.Formula.mem i.succ β.succ
  have e := Table.earlierIntro (k:=β.succ) (get (u:=P) List.mem_cons_self)
    (extra P r) (extra P agree)
  have w := (v.valueAt j.succ).right
  have q := Switch.right (A:=.mem j.succ β.succ) e w.assume.size
  exact pad (cite (carry f l) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((w.under P).ap q).pf) (by decide)

theorem Ceiling.endpoints (a : Ceiling Γ p t τ β G h)
    (z : Hit Γ (Table.data p t τ i j γ H) 0) :
    Pf Γ (andF (.mem i h) (.mem j h)) 14024 := by
  have e := Table.segmentEq a.ext z.left a.witness.left
  have l := ap (a.eq.mem (a.eq.refl i) e) z.right.left.pf
  have q := (a.valueAt i).right
  have left := q.ap (Switch.left (B:=Table.earlier G β i) l q.assume.size)
  exact left.pf.andI (a.earlier z (pad l (by decide))) (of_decide_eq_true rfl)

theorem Ceiling.arrow (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) (tij : Pf Γ (tripleF S τ i j) 0) :
    Pf Γ (andF (.mem i h) (.mem j h)) 14120 := by
  let A := Table.data p.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  have z := (Table.projections a.eq d tij).2.2.2
  refine openPair (A:=A) (e:=14024) (Q:=andF (.mem i h) (.mem j h)) z
    ((Table.depData ..).trans (by decide)) (of_decide_eq_true rfl) ?_
  intro Δ f u
  exact (a.map f).endpoints (i:=i.succ.succ) (j:=j.succ.succ) (γ:=1) (H:=0)
    ⟨u,(Table.depData ..).trans (by decide)⟩

theorem Ceiling.incidentBound (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) (ij : Pf Γ (incident S τ i j) 0) :
    Pf Γ (.mem i h) 14164 := by
  let X := tripleF S τ i j
  let Y := tripleF S τ j i
  have l := (a.map (plusHyp Γ X)).arrow (i:=i) (j:=j) (extra X d) (get List.mem_cons_self)
  have r := (a.map (plusHyp Γ Y)).arrow (i:=j) (j:=i) (extra Y d) (get List.mem_cons_self)
  exact Switch.casesIncident ij (of_decide_eq_true rfl)
    (l.left (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCeiling

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveLimit
section



/-! # Bounded support at high coordinates

A local copy covers β itself. Pick its image h and discharge the
two membership binders before introducing h, keeping a single bound
for every pair of incident indices.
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

open Carrier (boundedSupport boundedDepth movedBelow)
variable {h : Fin n}

theorem Ceiling.support (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) :
    Pf Γ (boundedSupport S τ) 14210 := by
  let P := incident S.succ.succ τ.succ.succ 1 0
  let i := comp (Order.Compose.up Γ) (Order.added P _)
  have w := carry i d
  rw [Table.renDefines] at w
  have q := (a.map i).incidentBound (i:=1) (j:=0) w (get List.mem_cons_self)
  have b : Goal Γ (movedBelow S τ h) 14174 := (done q).imp.all.all
  have g : Goal Γ (boundedSupport S τ) 14210 := by
    refine Goal.witness h ?_
    exact (done a.row.right.left.pf).leftRight b
  exact g ((boundedDepth ..).trans (by decide))

theorem supportAtCopy (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n Table.equalAx ∈ Γ)
    (d : Pf Γ (Table.defines S M b c p t) 0) (a : Hit Γ (copy p t τ β G) 0) :
    Pf Γ (boundedSupport S τ) 14258 := by
  have v : Hit Γ (ex (entry G.succ β.succ 0)) 75 :=
    (a.right.right.right.atSlot β).ap a.right.left.pf
  refine openAt (e:=14210) (Q:=boundedSupport S τ) v.pf ((Table.depEntry ..).le.trans (by decide))
    ((boundedDepth ..).trans (by decide)) ?_
  intro Δ f r
  have u := a.map f
  have w := carry f d
  rw [renCopy] at u
  rw [Table.renDefines] at w
  have c' : Ceiling Δ p.succ t.succ τ.succ β.succ G.succ 0 :=
    ⟨E.map f,ext.map f,f _ law,u,r⟩
  exact c'.support w

theorem supportAtHigh (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n Table.equalAx ∈ Γ)
    (d : Pf Γ (Table.defines S M b c p t) 0) (w : Copies Γ b c p t)
    (hi : Pf Γ (.mem τ b) 0) (lo : Pf Γ (N (.mem τ c)) 0) (co : Pf Γ (coordinateF τ) 0) :
    Pf Γ (boundedSupport S τ) (2^230) := by
  have c' := w (selfExtension Γ) τ hi lo co
  refine pad (openPair (Q:=boundedSupport S τ) c' (e:=14258)
    ((copyDepth ..).trans (by decide)) ((boundedDepth ..).trans (by decide)) ?_)
    (by decide)
  intro Δ f q
  have x := carry f d
  rw [Table.renDefines] at x
  exact supportAtCopy (β:=1) (G:=0) (τ:=τ.succ.succ) (E.map f) (ext.map f) (f _ law) x
    ⟨q,(copyDepth ..).trans (by decide)⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphOffsets
section





/-! # From bounded ordinal copies to all five graph checks

At a high coordinate the same offset both displaces the mixed rows and
bounds the support of the permutation. The latter fact pays for the
recursive comparison of conditions inside a single history.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation.Mapped (cleanAx)
open Greatest.Permutation.Mixed (Copies moves meetOfMoves)
open Greatest.Permutation.Carrier (Data)

open Greatest.Permutation.Carrier (comparisonRule limitedOfHigh Limited rawOfValid)
open Greatest.Permutation.Table (equalAx renDefines)
open Greatest.Permutation.Mixed (supportAtHigh)
open Order.Compose (raw depthRaw)

theorem localOfCopies (table : Pf Γ (defines S M b c p t) 0)
    (law : Order.closed n equalAx ∈ Γ)
    (compare : Order.closed n comparisonRule.sentence ∈ Γ)
    (cp : Copies Γ b c p t) : LocalTests Γ b c M p t S F H := by
  let Θ := scope Γ b F H
  let j := enterScope Γ b F H
  intro frame
  have copies : Copies Θ b c p t := cp.map j
  have tb : Pf Θ (defines S M b c p t) 0 := Order.extra _ (Order.extra _
    (Order.extra _ (Order.extra _ (Order.extra _ table))))
  have limited : Limited Θ S := by
    apply limitedOfHigh frame.ord tb
    intro m Δ f i τ hi lo co
    have moved := carry i tb
    rw [renDefines] at moved
    exact supportAtHigh (frame.high.ground.equality.map i) (frame.ext.map i)
      (DecoderArithmetic.Values.closedMap (comp j i) law) moved (copies.map i) hi lo co
  exact ⟨copies,fun size body => frame.useAction
    (DecoderArithmetic.Values.closedMap j compare) (frame.boundsOfLimited limited) size body⟩

theorem rawAtRefinement (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (Force.valid w p) 512) : Pf Γ (Order.Compose.raw p) 1024 := by
  let P := Force.valid w p
  let j := Force.addContext Γ P
  have ok : Pf (P :: Γ) (.mem p (id w.carrier)) 0 := get List.mem_cons_self
  exact pad (cite (Q:=Order.Compose.raw p) (e:=256) h (of_decide_eq_true rfl) ((depthRaw p).trans (by decide))
    (rawOfValid (o.map j) ok)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphOffsets

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBefore
section


/-! # A missing key cannot precede an existing key or itself

These contradictions exclude the new row when reading the earlier
outputs after adjoining a pair to the candidate graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf N ap get pad)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)
open Order.Compose (Hit)
variable {n : Nat} {Γ : List (HF.Formula n)} {G τ β i x u a : Fin n}

theorem notEarlier (E : EqEnv Γ) (g : Pf Γ (Table.admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (h : Pf Γ (entry G x u) 0) (p : Pf Γ (.mem a x) 0) (q : Pf Γ (.eq a i) 24) :
    Pf Γ .bot 20000 := by
  have ix := ap (E.mem q (E.refl x)) p
  have graph := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have row : Hit Γ (andF (.mem x τ) (andF (.mem u τ)
      (andF (Table.initial G x) (Table.value G β x u)))) 5 :=
    ((graph.atSlot x).atSlot u).ap h
  have found : Hit Γ (ex (entry G.succ i.succ 0)) 80 :=
    (row.right.right.left.atSlot i).ap ix
  exact pad (ap absent found.pf) (by decide)

theorem notSelf (E : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (p : Pf Γ (.mem a i) 0) (q : Pf Γ (.eq a i) 24) : Pf Γ .bot 20000 := by
  have ii := ap (E.mem q (E.refl i)) p
  have law : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (law.atSlot i).pf ii) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBefore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveEarlier
section




/-! # Transport of a value equation across agreement on earlier entries

In each earlier witness the key belongs to i. Retain that guard, the
key, the output, and its membership test, and change only the graph
label of the entry. Both inclusions therefore transport the full
equation. Initiality requires only one inclusion. Neither graph needs
to be admissible in advance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open GuardRewrite (Bi)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G E i j β : Fin n}

def BelowEntries (Γ : List (HF.Formula n)) (G E i : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a w, Pf Δ (.mem a (f i)) 0 → Pf Δ (entry (f G) a w) 0 →
    Pf Δ (entry (f E) a w) (2^190)

theorem BelowEntries.map (l : BelowEntries Γ G E i) (u : Force.extend f Γ Δ) :
    BelowEntries Δ (f G) (f E) (f i) := fun j => l (comp u j)

private theorem underGuard (l : BelowEntries Γ G E i) (a w : Fin n)
    (g : Pf Γ (.mem a i) 0) : Pf Γ ((entry G a w).imp (entry E a w)) (2^190+2) := by
  have u := Force.addContext Γ (entry G a w)
  exact (l u a w (Order.extra _ g) (get List.mem_cons_self)).impI.enlarge
    (of_decide_eq_true rfl) le_rfl

theorem earlierOfEntries (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (x : Fin n) : Bi Γ (Table.earlier G i x) (Table.earlier E i x) K (2^190+81) := by
  let A := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let Ξ := A :: GuardRewrite.lift (GuardRewrite.lift Γ)
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ z => List.mem_map_of_mem z
  have j : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ :=
    comp u (Order.added A (GuardRewrite.lift Γ))
  have m : Pf Ξ A 0 := get List.mem_cons_self
  have a := Bi.ofProofs (underGuard (l.map j) 1 0 m) (underGuard (r.map j) 1 0 m)
  have b := a.and (Bi.refl (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))
  exact Bi.ex (Bi.ex (Bi.guardAnd b))

private theorem valueSize (G β i j : Fin n) : depth (Table.value G β i j) ≤ 80 := by
  simp only [Table.value,Order.Compose.iffF,GraphKit.depth_and,Switch.orDepth,depth,
    Table.earlier,GraphKit.depth_ex,Table.depEntry]; decide

theorem valueOfEntries (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (v : Pf Γ (Table.value G β i j) (2^190)) :
    Pf Γ (Table.value E β i j) (2^191) := by
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ z => List.mem_map_of_mem z
  have a := earlierOfEntries (l.map u) (r.map u) 0
  have b := (Bi.refl (.mem 0 β.succ)).or a
  have c : Bi Γ (Table.value G β i j) (Table.value E β i j) K (2^190+129) :=
    Bi.all ((Bi.refl (.mem 0 j.succ)).iff b)
  have a := valueSize G β i j
  have b := valueSize E β i j
  exact pad (c.use v (by simp only [price,K,depth]; omega)) (by decide)

theorem initialOfEntries (l : BelowEntries Γ G E i)
    (v : Pf Γ (Table.initial G i) (2^190)) :
    Pf Γ (Table.initial E i) (2^191) := by
  let A := HF.Formula.mem 0 i.succ
  let B := entry G.succ.succ 1 0
  have f := Order.added A Γ
  have g := Order.added B (A :: GuardRewrite.lift Γ)
  have j := comp f g
  have q := (Hit.mk v (of_decide_eq_true rfl)).fresh.start
  have m : Pf (A :: GuardRewrite.lift Γ) A 0 := get List.mem_cons_self
  have e := l j 1 0 (carry g m) (get List.mem_cons_self)
  have step : Goal (A :: GuardRewrite.lift Γ) (ex (entry E.succ.succ 1 0)) (2^190+60) := by
    refine q.elim (e:=2^190+12) ?_
    have h : Goal (B :: GuardRewrite.lift (A :: GuardRewrite.lift Γ))
        (ex (entry E.succ.succ.succ 2 0)) (2^190+12) := by
      apply Goal.witness 0
      exact done e
    exact h
  exact pad (step.imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInsert
section




/-! # Inserting the next row of a partial offset table

Choose an ordered pair code p for (i,j), then form D = ⋃{G,{p}}.
Every old graph entry uses its original pair code in D. Conversely,
an entry of D has a code t which either belongs to G or equals p.
In the latter case equality of the two codes determines both coordinates.
No assertion of functionality or totality is needed for this construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done)
open Atoms.Equation (Unions comparePairs)
open Decide
open private Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {G D i j x y t : Fin n}

/-- Both the ordered pair and its insertion are asserted at the two
new slots, so the access rules persist under every context extension. -/
structure Inserted (Γ : List (HF.Formula n)) (G i j D : Fin n) : Prop where
  eq : EqEnv Γ
  code : ∃ p, Pf Γ (ordered i j p) 0 ∧ Pf Γ (Graph.adjoin G p D) 0

theorem Inserted.map (a : Inserted Γ G i j D) (h : Force.extend f Γ Δ) :
    Inserted Δ (f G) (f i) (f j) (f D) := by
  obtain ⟨p,k,g⟩ := a.code
  exact ⟨a.eq.map h,f p,carry h k,Graph.mapAdjoin h g⟩

theorem Inserted.old (a : Inserted Γ G i j D) (h : Pf Γ (entry G x y) d) :
    Pf Γ (entry D x y) (d+160) := by
  obtain ⟨_,_,g⟩ := a.code
  exact pad (Graph.entryMono (Graph.subsetOfAdjoin g) h) (by omega)

theorem Inserted.fresh (a : Inserted Γ G i j D) :
    Pf Γ (entry D i j) 63 := by
  obtain ⟨_,k,g⟩ := a.code
  exact Graph.adjoinEntry a.eq g k

private theorem altSize (G i j x y : Fin n) :
    depth (orF (entry G x y) (andF (.eq x i) (.eq y j))) ≤ 430 := by
  rw [Switch.orDepth,depth_and]
  have := Graph.entDepth G x y
  simp only [depth]
  omega

private theorem Inserted.atCode (a : Inserted Γ G i j D)
    (s : Pf Γ (ordered x y t) 24) (m : Pf Γ (.mem t D) 24) :
    Pf Γ (orF (entry G x y) (andF (.eq x i) (.eq y j))) 1600 := by
  obtain ⟨p,k,g⟩ := a.code
  have split := (Graph.atAdjoin g t).left.ap m
  let P := HF.Formula.mem t G
  let Q := HF.Formula.eq t p
  have v : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have w : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have l := Switch.left (Graph.entryIntro (extra P s) v) (altSize G i j x y)
  have E := a.eq.push Q
  obtain ⟨a₁,a₂⟩ := comparePairs E (pad (extra Q s) (by decide))
    (pad (extra Q k) (by decide)) (E.symm w)
  have r := Switch.right (a₁.andI a₂ (of_decide_eq_true rfl)) (altSize G i j x y)
  exact pad (Graph.casesOr split (altSize G i j x y) l r) (by decide)

theorem Inserted.invert (a : Inserted Γ G i j D) (h : Pf Γ (entry D x y) 0) :
    Pf Γ (orF (entry G x y) (andF (.eq x i) (.eq y j))) 1800 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 D.succ)
  have f := Order.added P Γ
  have e := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have b := (a.map f).atCode (x:=x.succ) (y:=y.succ) (t:=0)
    e.opened.left.pf e.opened.right.pf
  exact pad (e.elim (p:=orF (entry G x y) (andF (.eq x i) (.eq y j)))
    (e:=1600) (done b) (altSize ..)) (by decide)

/-- Use a fresh graph without introducing an extra Separation instance. -/
theorem insert (E : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (union : Unions Γ)
    (G i j : Fin n) {P : HF.Formula n} (small : depth P ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Inserted Δ (f G) (f i) (f j) D → Pf Δ (rename f P) d) :
    Pf Γ P (d+1000) := by
  let p := ordered i.succ j.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let q := Graph.adjoin G.succ.succ 1 0
  have f := Order.added p Γ
  have h := Order.added q Δ
  have s : Pf Δ p 0 := get List.mem_cons_self
  have a := Graph.adjoinExists (E.map f) (f _ pair) (union.map f) G.succ 0
  have ins : Inserted (q :: Δ.map (rename Fin.succ)) G.succ.succ i.succ.succ j.succ.succ 0 :=
    ⟨E.map (comp f h),1,carry h s,get List.mem_cons_self⟩
  have step := use (comp f h) 0 ins
  have next := a.exE (q:=rename Fin.succ P) (p:=q) (e:=d)
    (by rw [Line.rename_comp]; exact step) (of_decide_eq_true rfl)
    (Order.room ((depth_rename _ _).le.trans small))
  have sm : depth (Order.pairs i j) ≤ 430 := by
    rw [Order.pairs,depth_ex]
    have := Graph.ordDepth i.succ j.succ 0
    omega
  exact pad ((Order.makePairs pair i j).exE (q:=P) (p:=p) next
    (Order.room sm) (Order.room small)) (by omega)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBelow
section



/-! # Appending one pair preserves the earlier entries

All old entries carry forward by inclusion. In the reverse direction,
any entry not already present has the newly adjoined key. The supplied
exclusion rules out precisely this case below x.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open GuardRewrite (Bi)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G E i j β : Fin n}

variable {D x : Fin n}

theorem Inserted.includes (z : Inserted Γ G i j D) (x : Fin n) : BelowEntries Γ G D x := by
  intro m Δ f h a w _ e
  exact pad ((z.map h).old e) (by decide)

theorem Inserted.before (z : Inserted Γ G i j D)
    (free : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (.mem a (f x)) 0 → Pf Δ (.eq a (f i)) 24 → Pf Δ .bot 20000) :
    BelowEntries Γ D G x := by
  intro m Δ f h a w ax e
  let A := entry (f G) a w
  let B := andF (.eq a (f i)) (.eq w (f j))
  have k := (z.map h).invert e
  have v : Hit Δ (orF A B) 1800 := ⟨k,of_decide_eq_true rfl⟩
  have l : Pf (A :: Δ) A 0 := get List.mem_cons_self
  have r : Pf (B :: Δ) B 0 := get List.mem_cons_self
  have t := comp h (Force.addContext Δ B)
  have bad := free t a (Order.extra B ax) (r.left (of_decide_eq_true rfl))
  have u : Pf (B :: Δ) A 20010 := Switch.fromFalse bad (of_decide_eq_true rfl)
  exact pad (Decide.Graph.casesOr v (of_decide_eq_true rfl) l u) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBelow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedSegment
section


/-! # The segment bounded by the used indices is an ordinal.

From a ∈ β retain the witness j ∈ τ for a ≤ j. For x ∈ a we have
x ∈ j by transitivity of j in the strict case and by substitution
in the equality case. The same j certifies x ∈ β. Every member of β
is transitive because it already belongs to τ. -/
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
variable {n : Nat} {Γ : List (HF.Formula n)} {p t τ β a x j : Fin n}

private theorem smallSeg (seg : Pf Γ (Table.segment p t τ β) 0) (a : Fin n) :
    Hit Γ (iffF (.mem a β) (Table.side p t τ a)) 2 :=
  (Hit.mk seg ((Table.depSegment p t τ β).le.trans (by decide))).atSlot a

private theorem reuseIndex (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (u : Pf Γ (.mem j τ) 24) (used : Pf Γ (Table.used p t τ j) 48)
    (aj : Hit Γ (orF (.mem a j) (.eq a j)) 48)
    (xa : Pf Γ (.mem x a) 0) : Pf Γ (Table.under p t τ x) 340 := by
  let A := HF.Formula.mem a j
  let B := HF.Formula.eq a j
  have h := ordinalDown o u
  have l := Order.Compose.trans (extra A h) (t:=a) (get (u:=A) (d:=0) List.mem_cons_self) (extra A xa)
  have z := E.push B
  have r := ap (z.mem (z.refl x) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B xa)
  have m := Decide.Graph.casesOr aj (of_decide_eq_true rfl) l r
  have q := Switch.left (B:=.eq x j) m (of_decide_eq_true rfl)
  have w := (done u).leftRight ((done used).leftRight (done q))
  have out : Goal Γ (Table.under p t τ x) 278 := by
    refine Goal.witness j ?_
    rw [Line.rename_and,Line.rename_and,Table.renUsed]
    exact w
  apply pad (out ?_) (by decide)
  simp only [Table.under,depth_ex,depth_and,Switch.orDepth,usedDepth,depth]; decide

private theorem segmentDown (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (seg : Pf Γ (Table.segment p t τ β) 0)
    (aβ : Pf Γ (.mem a β) 0) (xa : Pf Γ (.mem x a) 0) :
    Pf Γ (.mem x β) 520 := by
  have w := (smallSeg seg a).left.ap aβ
  have f := (smallSeg seg x).right
  have h := Order.Compose.trans o w.left.pf xa
  have z : Pf Γ (Table.under p t τ x) 388 := by
    let P := andF (.mem 0 τ.succ) (andF (Table.used p.succ t.succ τ.succ 0)
      (orF (.mem a.succ 0) (.eq a.succ 0)))
    have k := added P Γ
    have b : Hit (P :: Γ.map (rename Fin.succ)) P 0 := w.right.opened
    have up := carry k o
    rw [renOrd] at up
    refine w.right.elim (e:=340) ?_ ?_
    · have ans : Pf (P :: Γ.map (rename Fin.succ)) (Table.under p.succ t.succ τ.succ x.succ) 340 :=
        reuseIndex (p:=p.succ) (t:=t.succ) (τ:=τ.succ) (j:=0) (a:=a.succ) (x:=x.succ)
          (E.map k) up b.left.pf b.right.left.pf b.right.right (carry k xa)
      simp only [Table.under,Line.rename_ex,Line.rename_and,Table.renUsed]
      exact done ans
    · simp only [Table.under,depth_ex,depth_and,Switch.orDepth,usedDepth,depth]; decide
  exact pad (f.ap (((done h).leftRight (done z)) f.assume.size)).pf (by decide)

theorem segmentOrdinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (seg : Pf Γ (Table.segment p t τ β) 0) : Pf Γ (ordinalFormula β) 1024 := by
  let A := HF.Formula.mem 0 β.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have i := added A Γ
  have j := added B (A :: Γ.map (rename Fin.succ))
  have k := comp i j
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have v := carry k seg
  have w := carry i seg
  rw [Table.renSeg] at v w
  have z := segmentDown (τ:=τ.succ.succ) (a:=1) (x:=0) (E.map k) (carry k o) v (carry j a) (get List.mem_cons_self)
  have y := ((smallSeg w 0).left.ap a).left
  have q : Hit (A :: Γ.map (rename Fin.succ)) (ordinalFormula τ.succ) 48 :=
    ⟨carry i o,(ordDepth ..).trans (by decide)⟩
  have tr := (q.right.atSlot 0).ap y.pf
  have u : Goal Γ (transitiveFormula β) 532 := (done z).imp.all.imp.all
  exact pad (u.leftRight (done tr.pf).imp.all ((ordDepth β).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedSegment

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBound
section


/-! # The raw index clauses jointly bound every used index

Choose the larger ordinal bound. An occurrence in either source yields
membership in that bound regardless of whether the row ever fires.
The segment is a single separation inside the coordinate.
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

open Order.Compose (idx indices raw renIdx renHas renOrd ordOfReg regularAt trans ordinalDown)
open Order.Compose.Joint.Ordinals (Inputs Rise chooseBound)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (hasF)
variable {u v r x y k : Fin n}

open private Order.Compose.Joint.Ordinals.Rise.index
  from Hub.ForcingJointSetup

def allUsed (p t τ r : Fin n) :=
  HF.Formula.all ((Table.used p.succ t.succ τ.succ 0).imp (.mem 0 r.succ))

def jointBound (p t τ : Fin n) :=
  ex (andF (.mem 0 τ.succ) (allUsed p.succ t.succ τ.succ 0))

theorem jointSize (p t τ : Fin n) : depth (jointBound p t τ) ≤ 100 := by
  simp only [jointBound,allUsed,depth_ex,depth_and,usedDepth,depth]
  decide

theorem renAllUsed (f : Fin n → Fin m) :
    rename f (allUsed p t τ r) = allUsed (f p) (f t) (f τ) (f r) := by
  simp only [allUsed,rename,Table.renUsed]
  rfl

theorem renJoint (f : Fin n → Fin m) :
    rename f (jointBound p t τ) = jointBound (f p) (f t) (f τ) := by
  simp only [jointBound,Line.rename_ex,Line.rename_and,renAllUsed]
  rfl

private theorem increase (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (idx p τ u) 24) (l : Rise Γ u r) (i x y : Fin n) :
    Pf (hasF p τ i x y :: Γ) (.mem i r) 182 := by
  let P := hasF p τ i x y
  have h : Hit Γ ((hasF p τ i x y).imp (.mem i u)) 30 :=
    ((b.atSlot i).atSlot x).atSlot y
  have j := plusHyp Γ P
  exact Order.Compose.Joint.Ordinals.Rise.index (l.map j) (e.map j) (extra P o)
    (pad ((h.under P).ap (get (d:=0) List.mem_cons_self)).pf (by decide))

private theorem atUsed (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (h : Hit Γ (idx p τ u) 24) (k : Hit Γ (idx t τ v) 24)
    (l : Rise Γ u r) (w : Rise Γ v r) (ui : Pf Γ (Table.used p t τ i) 0) :
    Pf Γ (.mem i r) 298 := by
  have sm := usedDepth p t τ i
  rw [Table.used,depth_ex,depth_ex] at sm
  refine openPair ui (by omega) (of_decide_eq_true rfl) ?_
  intro Θ f z
  have a := h.map f
  have b := k.map f
  rw [renIdx] at a b
  have t' := carry f o
  rw [renOrd] at t'
  exact Graph.casesOr ⟨z,by omega⟩ (of_decide_eq_true rfl)
    (increase (e.map f) t' a (l.map f) i.succ.succ 1 0)
    (increase (e.map f) t' b (w.map f) i.succ.succ 1 0)

private theorem atBound (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (h : Hit Γ (idx p τ u) 24) (k : Hit Γ (idx t τ v) 24)
    (l : Rise Γ u r) (w : Rise Γ v r) (rt : Pf Γ (.mem r τ) 24) :
    Pf Γ (jointBound p t τ) (2^101) := by
  have j := Order.added (Table.used p.succ t.succ τ.succ 0) Γ
  have a := h.map j
  have b := k.map j
  rw [renIdx] at a b
  have g := atUsed (i:=0) (r:=r.succ) (e.map j) (carry j o) a b (l.map j) (w.map j)
    (get List.mem_cons_self)
  have out : Goal Γ (jointBound p t τ) 340 := by
    refine Goal.witness r ?_
    rw [Line.rename_and,renAllUsed]
    exact (done rt).leftRight (done g).imp.all
  exact pad (out ((jointSize ..).trans (by decide))) (by decide)

theorem boundByIndices (k : Inputs Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (h : Hit Γ (indices p τ) 123) (j : Hit Γ (indices t τ) 123) :
    Pf Γ (jointBound p t τ) (2^110+170) := by
  let P := andF (.mem 0 τ.succ) (idx p.succ τ.succ 0)
  let Q := andF (.mem 0 τ.succ.succ) (idx t.succ.succ τ.succ.succ 0)
  let i := Order.added P Γ
  have q := j.map i
  rw [indices,Line.rename_ex,Line.rename_and,renIdx] at q
  let a := Order.added Q (P :: Γ.map (rename Fin.succ))
  let b := comp i a
  have l := h.opened.right.map a
  rw [renIdx] at l
  have ox := carry b o
  rw [renOrd] at ox
  refine h.elim (p:=jointBound p t τ) (e:=2^110+122) ?_ ((jointSize ..).trans (by decide))
  rw [renJoint]
  refine q.elim (e:=2^110+74) ?_
  rw [renJoint]
  intro size
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  exact atBound ((k.map b).ground.equality.weaken w) ord
    ⟨l.pf.weaken w,l.size⟩ ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m

theorem boundsFromRaw (k : Inputs Γ) (co : Pf Γ (coordinateF τ) 0)
    (h : Hit Γ (raw p) 72) (j : Hit Γ (raw t) 72) :
    Pf Γ (jointBound p t τ) (2^110+170) := by
  have a := h.fields.right.right.atSlot τ
  have b := j.fields.right.right.atSlot τ
  simp only [rename,renCoord,indices,Line.rename_ex,Line.rename_and,renIdx] at a b
  exact boundByIndices k (ordOfReg (regularAt co)) (a.ap co) (b.ap co)

def segmentTest : HF.Formula 4 := Table.under 1 2 3 0
def segmentLaw := PathSeparate.sepF segmentTest

theorem segmentOfSeparation (h : Order.closed n segmentLaw ∈ Γ) (p t τ : Fin n) :
    Pf Γ (ex (Table.segment p.succ t.succ τ.succ 0)) 8 := by
  have sm : depth segmentTest ≤ 1000 := by
    simp only [segmentTest,Table.under,depth_ex,depth_and,usedDepth,Switch.orDepth,depth]
    decide
  have q := PathSeparate.reopen (n:=3) segmentTest (by decide) sm τ
    (SetArithmetic.three p t τ) h
  exact q

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMixedSegmentBound
section



/-! # The ordinal segment is bounded by a member of the coordinate.

Open r ∈ τ containing every used index. If r ∈ β then the segment test
gives r ≤ j for a used j. Since j ∈ r this violates irreflexivity.
Comparability leaves β ∈ r or β = r, either of which puts β in τ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Theory (ordinalFormula)

variable {n : Nat} {Γ : List (HF.Formula n)} {p t τ β r i : Fin n}

private theorem circular (E : EqEnv Γ)
    (o : Pf Γ (ordinalFormula r) 152) (bound : Hit Γ (allUsed p t τ r) 24)
    (u : Pf Γ (Table.used p t τ i) 48) (le : Hit Γ (orF (.mem r i) (.eq r i)) 48) :
    Pf Γ (.mem r r) 202 := by
  let A := HF.Formula.mem r i
  let B := HF.Formula.eq r i
  have h := bound.atSlot i
  rw [rename,Table.renUsed] at h
  have lo : Pf Γ (.mem i r) 49 := (h.ap u).pf
  have l := Order.Compose.trans (extra A o) (extra A lo)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have j := E.push B
  have b := ap (j.mem (j.symm (get (u:=B) (d:=0) List.mem_cons_self)) (j.refl r)) (extra B lo)
  exact Decide.Graph.casesOr le (of_decide_eq_true rfl) l b

private theorem boundExcluded (E : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula r) 152) (bound : Hit Γ (allUsed p t τ r) 24)
    (seg : Pf Γ (Table.segment p t τ β) 0) : Pf Γ (Force.N (.mem r β)) 253 := by
  let A := HF.Formula.mem r β
  have l := ((smallSeg seg r).left.under A).ap (get (d:=0) List.mem_cons_self)
  let B := andF (.mem 0 τ.succ) (andF (Table.used p.succ t.succ τ.succ 0)
    (orF (.mem r.succ 0) (.eq r.succ 0)))
  have j := added B (A :: Γ)
  have o' : Hit (B :: (A :: Γ).map (rename Fin.succ)) B 0 := l.right.opened
  have b := o'.right
  have v := (bound.under A).map j
  rw [renAllUsed] at v
  have self := circular (r:=r.succ) (p:=p.succ) (t:=t.succ) (τ:=τ.succ) (i:=0) (E.map (comp (plusHyp Γ A) j))
    (carry j (extra A o)) v b.left.pf b.right
  have bad : Pf (A :: Γ) (.mem r r) 250 :=
    l.right.elim (p:=.mem r r) (e:=202) (done self) (of_decide_eq_true rfl)
  have irr' : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact (ap (extra A (irr'.atSlot r).pf) bad).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem atUpper (k : Order.Compose.Joint.Ordinals.Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (seg : Pf Γ (Table.segment p t τ β) 0)
    (lt : Pf Γ (.mem r τ) 24) (bound : Hit Γ (allUsed p t τ r) 24)
    (ord : Pf Γ (ordinalFormula β) 0) : Pf Γ (.mem β τ) (2^110+120) := by
  have ro := ordinalDown o lt
  have no := boundExcluded k.ground.equality irr ro bound seg
  have cmp := k.compare (pad ord (by decide)) (pad ro (by decide))
  let A := HF.Formula.mem β r
  let B := Force.N A
  let E := k.ground.equality.push B
  have eq := ap (ap (extra B cmp) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B no)
  have l := Order.Compose.trans (extra A o) (extra A lt)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have h := ap (E.mem (E.symm eq) (E.refl τ)) (extra B lt)
  exact pad (Order.Compose.Joint.byStage (t:=β) (a:=r) (P:=.mem β τ)
    (of_decide_eq_true rfl) l h) (by decide)

theorem segmentSmall (k : Order.Compose.Joint.Ordinals.Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (seg : Pf Γ (Table.segment p t τ β) 0)
    (h : Pf Γ (jointBound p t τ) (2^110+170)) : Pf Γ (.mem β τ) (2^111) := by
  let B := andF (.mem 0 τ.succ) (allUsed p.succ t.succ τ.succ 0)
  let A := ordinalFormula β.succ
  have i := added B Γ
  have x := Hit.mk h ((jointSize ..).trans (by decide))
  have u := carry i seg
  rw [Table.renSeg] at u
  have v : Pf _ (ordinalFormula τ.succ) 48 := carry i o
  have ord := segmentOrdinal (k.ground.equality.map i) v u
  have z := atUpper (r:=0) (k.map (comp i (plusHyp _ A))) (.tail _ (i _ irr))
    (extra A v) (extra A u) (extra A x.opened.left.pf) (x.opened.right.under A)
    (get List.mem_cons_self)
  have y := cite (Q:=.mem β.succ τ.succ) ord ((ordDepth ..).trans (by decide)) (of_decide_eq_true rfl) z
  exact pad (x.elim (p:=.mem β τ) (e:=max 1024 (2^110+120)+3) (done y) (of_decide_eq_true rfl)) (by decide)

open GraphKit.Orders (coordinateF)
open Order.Compose (raw regularAt ordOfReg)
open private Line.rename_and Line.rename_ex from Hub.ClassCost

theorem outerSegment (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (irr : Order.closed n Table.noSelf ∈ Γ) (law : Order.closed n segmentLaw ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (h : Hit Γ (raw p) 72) (l : Hit Γ (raw t) 72) :
    Pf Γ (ex (andF (Table.segment p.succ t.succ τ.succ 0) (.mem 0 τ.succ))) (2^112) := by
  have o := ordOfReg (regularAt co)
  have u := boundsFromRaw k co h l
  let B := Table.segment p.succ t.succ τ.succ 0
  have i := added B Γ
  have v := carry i u
  rw [renJoint] at v
  have z : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := segmentSmall (τ:=τ.succ) (β:=0) (k.map i) (i _ irr) (carry i o) z v
  have s : Hit Γ (ex B) 8 := ⟨segmentOfSeparation law p t τ,
    by simp only [B,depth_ex,Table.depSegment]; decide⟩
  apply pad (d:=max 8 (2^111+36)+48) _ (by decide)
  refine s.elim (p:=ex (andF B (.mem 0 τ.succ))) (e:=2^111+36) ?_ ?_
  · unfold B
    rw [Line.rename_ex,Line.rename_and,Table.renSeg]
    refine Goal.witness (P:=andF (Table.segment p.succ.succ t.succ.succ τ.succ.succ 0)
      (.mem 0 τ.succ.succ)) 0 ?_
    rw [Line.rename_and,Table.renSeg]
    exact (done z).leftRight (done b)
  · simp only [B,depth_ex,depth_and,Table.depSegment,depth]; decide

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMixedSegmentBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCopy
section




/-! # Reducing local copies to the existence of a total offset graph

Separate the segment using the two raw index bounds. Once its ordinal
β is below τ, the remaining existence statement mentions neither
condition. A total admissible graph for τ starting at β supplies a
single local copy for both displacement and support.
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

open Order.Compose (raw renRaw depthRaw)
open Order.Compose.Joint.Ordinals (Inputs)

def segmentRule : GroundRules.Rule :=
  GroundRules.Rule.separate segmentTest (by decide) (by
    simp only [segmentTest,Table.under,depth_ex,depth_and,usedDepth,Switch.orDepth,depth]
    decide)

theorem segmentRule_eq : segmentRule.sentence = segmentLaw := rfl

def totalAt (τ β : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (Table.initial 0 τ.succ))

theorem totalSize (τ β : Fin n) : depth (totalAt τ β) ≤ 100 := by
  simp only [totalAt,depth_and,Table.depGraph,Table.initial,depth_ex,Table.depEntry,depth]
  decide

theorem renTotal (f : Fin n → Fin m) :
    rename f (totalAt τ β) = totalAt (f τ) (f β) := by
  simp only [totalAt,Line.rename_ex,Line.rename_and,Table.renAdm]
  rfl

def Totals (Γ : List (HF.Formula n)) (b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ β, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (.mem β τ) 24 → Pf Δ (totalAt τ β) (2^219)

theorem Totals.map (a : Totals Γ b) (i : Force.extend f Γ Δ) :
    Totals Δ (f b) := fun j => a (comp i j)

private theorem mark (seg : Pf Γ (Table.segment p t τ β) 24) (lt : Pf Γ (.mem β τ) 24)
    (r : Pf Γ (andF (Table.admissible G τ β) (Table.initial G τ)) 0) :
    Pf Γ (copied p t τ) 96 := by
  have w : Goal Γ (copy p t τ β G) 72 := (done seg).leftRight ((done lt).leftRight (done r))
  have g : Goal Γ (copied p t τ) 96 := by
    refine Goal.witness β ?_
    rw [Line.rename_ex]
    apply Goal.witness G
    rw [renCopy,renCopy]
    exact w
  exact g ((copiedDepth ..).trans (by decide))

theorem copyOfTotal (seg : Pf Γ (Table.segment p t τ β) 24) (lt : Pf Γ (.mem β τ) 24)
    (h : Pf Γ (totalAt τ β) (2^219)) :
    Pf Γ (copied p t τ) (2^219+48) := by
  have u := totalSize τ β
  rw [totalAt,depth_ex] at u
  refine openAt (Q:=copied p t τ) (e:=96) h (by omega)
    ((copiedDepth ..).trans (by decide)) ?_
  intro Δ i r
  have q := carry i seg
  rw [Table.renSeg] at q
  rw [renCopied]
  exact mark (G:=0) q (carry i lt) r

private theorem segmentFromRaw (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n segmentLaw ∈ Γ) (h : Pf Γ (raw p) 1024) (l : Pf Γ (raw t) 1024)
    (co : Pf Γ (coordinateF τ) 0) :
    Pf Γ (ex (andF (Table.segment p.succ t.succ τ.succ 0) (.mem 0 τ.succ))) (2^113) := by
  let i := comp (plusHyp Γ (raw p)) (plusHyp (raw p :: Γ) (raw t))
  have z := outerSegment (p:=p) (t:=t) (k.map i) (i _ irr) (i _ law)
    (extra (raw t) (extra (raw p) co))
    ⟨get (.tail _ List.mem_cons_self),(depthRaw ..).trans (by decide)⟩
    ⟨get List.mem_cons_self,(depthRaw ..).trans (by decide)⟩
  exact pad ((z.inlineProof (extra (raw p) l)).inlineProof h) (by decide)

theorem copiesOfTotals (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n segmentLaw ∈ Γ) (h : Pf Γ (raw p) 1024) (l : Pf Γ (raw t) 1024)
    (tot : Totals Γ b) : Copies Γ b c p t := by
  intro m Δ f i τ hi _ co
  have hp := carry i h
  have ht := carry i l
  rw [renRaw] at hp ht
  have u := segmentFromRaw (k.map i) (i _ irr) (i _ law) hp ht co
  refine pad (openAt (Q:=copied (f p) (f t) τ) (e:=2^219+48) u
    (by simp only [depth_and,Table.depSegment,depth]; decide)
    ((copiedDepth ..).trans (by decide)) ?_) (by decide)
  intro Θ j z
  have w := Hit.mk z (by simp only [depth_and,Table.depSegment,depth]; decide)
  have v := carry j co
  rw [renCoord] at v
  have r := tot (comp i j) τ.succ 0 (carry j hi) v w.right.pf
  rw [renCopied]
  exact copyOfTotal w.left.pf w.right.pf r

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCopy

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMovePiece
section



/-! # Checking the recursion equation one ordered pair at a time -/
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

def piece (G τ β i j : Fin n) :=
  andF (.mem i τ) (andF (.mem j τ) (andF (Table.initial G i) (value G β i j)))

theorem sizePiece (G τ β i j : Fin n) : depth (piece G τ β i j) ≤ 100 := by
  simp only [piece,depth_and,Table.initial,depth_ex,depEntry,value,iffF,Table.earlier,Switch.orDepth,depth]
  decide

theorem renPiece (f : Fin n → Fin m) : rename f (piece G τ β i j) =
    piece (f G) (f τ) (f β) (f i) (f j) := by
  simp only [piece,Line.rename_and,rename]
  rfl

theorem readPiece (g : Pf Γ (admissible G τ β) 0) (a : Pf Γ (entry G i j) 0) :
    Hit Γ (piece G τ β i j) 5 := by
  have h := Hit.mk g ((depGraph ..).le.trans (by decide))
  exact ((h.atSlot i).atSlot j).ap a

theorem buildGraph (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i j, Pf Δ (entry (f G) i j) 0 →
    Pf Δ (piece (f G) (f τ) (f β) i j) d) : Pf Γ (admissible G τ β) (d+10) := by
  let j := comp (up Γ) (Order.added (entry G.succ.succ 1 0) _)
  have p := step j 1 0 (get List.mem_cons_self)
  have step : Goal Γ (admissible G τ β) (d+10) := (done p).imp.all.all
  exact step ((depGraph ..).le.trans (by decide))

/-- The entry of any admissible graph agrees with the value in any
other admissible graph covering that argument. -/
theorem recoverEntry (e : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible E τ β) 0)
    (a : Pf Γ (entry E i j) 0) (has : Pf Γ (ex (entry G.succ i.succ 0)) 256) :
    Pf Γ (entry G i j) 26000 := by
  refine pad (openAt (Q:=entry G i j) has (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (e:=24727) ?_) (by decide)
  intro Δ f v
  have l := carry f g
  have r := carry f h
  rw [renAdm] at l r
  have w : Pf Δ (entry E.succ i.succ j.succ) 0 := carry f a
  have eq := Table.fixedAgreement (e.map f) (ext.map f) (f _ law) l r v w
  exact changeFirst (e.map f) (entry (1 : Fin 3) 2 0) (of_decide_eq_true rfl)
    (two G.succ i.succ) eq v

theorem carryPiece (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (v : Pf Γ (piece G τ β i j) (2^140)) : Pf Γ (piece E τ β i j) (2^192) := by
  have a := Hit.mk v ((sizePiece ..).trans (by decide))
  have s := initialOfEntries l (pad a.right.right.left.pf (by decide))
  have t := valueOfEntries (β:=β) (j:=j) l r (pad a.right.right.right.pf (by decide))
  have u : Goal Γ (piece E τ β i j) (2^192) :=
    ((done a.left.pf).leftRight ((done a.right.left.pf).leftRight
      ((done s).leftRight (done t)))).raise (by decide)
  exact u ((sizePiece ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMovePiece

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdded
section




/-! # Admissibility after adjoining a missing key

Below an old key the new pair cannot occur, since the original
graph already covers every earlier key. Below the new key itself,
irreflexivity excludes the pair. Both recursion equations therefore
transfer by agreement on earlier entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf N get pad carry)
open SetArithmetic (three)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit)
open Table (admissible noSelf renAdm)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {G D i j x y τ β : Fin n}

private theorem existing (e : EqEnv Γ) (g : Pf Γ (admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (z : Inserted Γ G i j D) (a : Pf Γ (entry G x y) 0) :
    Pf Γ (piece D τ β x y) (2^192) := by
  have r : BelowEntries Γ D G x := by
    apply z.before
    intro m Δ f h t p q
    have v := carry h g
    rw [renAdm] at v
    exact notEarlier (i:=f i) (u:=f y) (e.map h) v (carry h absent) (carry h a) p q
  exact carryPiece (z.includes x) r (pad (readPiece g a).pf (by decide))

private theorem insertedAt (e : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D)
    (h : Pf Γ (andF (.eq x i) (.eq y j)) 0) :
    Pf Γ (piece D τ β x y) (2^192+12200) := by
  have r : BelowEntries Γ D G i := by
    apply z.before
    intro m Δ f a t p b
    exact notSelf (e.map a) (a _ irr) p b
  have v := carryPiece (z.includes i) r q
  have l := e.symm (h.left (of_decide_eq_true rfl))
  have w := e.symm (h.right (of_decide_eq_true rfl))
  exact changeTwo e (piece (2 : Fin 5) 3 4 0 1) ((sizePiece ..).trans (by decide))
    (three D τ β) l w v

private theorem adjoinAt (e : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D)
    (a : Pf Γ (entry D x y) 0) : Pf Γ (piece D τ β x y) (2^193) := by
  let P := entry G x y
  let Q := andF (.eq x i) (.eq y j)
  have k : Hit Γ (orF P Q) 1800 := ⟨z.invert a,of_decide_eq_true rfl⟩
  have left := existing (x:=x) (y:=y) (e.push P) (extra P g) (extra P absent)
    (z.map (Force.addContext Γ P)) (get List.mem_cons_self)
  have right := insertedAt (x:=x) (y:=y) (e.push Q) (.tail _ irr) (extra Q q)
    (z.map (Force.addContext Γ Q)) (get List.mem_cons_self)
  exact pad (Decide.Graph.casesOr (R:=piece D τ β x y) k
    ((sizePiece ..).trans (by decide)) left right) (by decide)

theorem adjoin (e : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (g : Pf Γ (Table.admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (q : Pf Γ (piece G τ β i j) (2^140)) (z : Inserted Γ G i j D) :
    Pf Γ (Table.admissible D τ β) (2^201) := by
  refine pad (buildGraph (G:=D) (τ:=τ) (β:=β) (d:=2^193) ?_) (by decide)
  intro m Δ f h x y a
  have v := carry h g
  have w := carry h q
  rw [renAdm] at v
  rw [renPiece] at w
  exact adjoinAt (i:=f i) (e.map h) (h _ irr) v (carry h absent) w (z.map h) a

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRegular
section



/-! # Bounding the outputs of an admissible graph at earlier keys

At i ∈ τ use the level U supplied by regularity. Every member of i
belongs to U by the hierarchy law. Agreement of two copies of the same
graph supplies functionality, and admissibility puts every output in τ.
Thus the bound from regularity applies to the whole prefix at once.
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

open Order.Compose (sub Ground uniform level regularAt ordOfReg ordinalDown regDepth)
open GraphKit.Orders (regularF)
open Search.Reflection.Operation.Forward.Joint
open private Line.rename_comp from Hub.ClassCost
variable {U r x y : Fin n}

def outputsBelow (G i r : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 i.succ.succ)
    (.imp (entry G.succ.succ 1 0) (.mem 0 r.succ.succ))))

def boundedOutputs (G i τ : Fin n) :=
  ex (andF (.mem 0 τ.succ) (outputsBelow G.succ i.succ 0))

theorem outputsSize (G i τ : Fin n) : depth (boundedOutputs G i τ) ≤ 100 := by
  simp only [boundedOutputs,outputsBelow,depth_and,depth_ex,Table.depEntry,depth]
  decide

private theorem outputAt (g : Pf Γ (Table.admissible G τ β) 0)
    (l : Hit Γ (sub i U) (2^100+30)) (a : Hit Γ (Live.clause G U τ r) 24)
    (old : Pf Γ (.mem x i) 0) (e : Pf Γ (entry G x y) 0) :
    Pf Γ (.mem y r) (2^100+36) := by
  have h := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have v : Pf Γ (.mem y τ) 53 := (((h.atSlot x).atSlot y).ap e).right.left.pf
  have k := ((l.atSlot x).ap old).pf
  exact (((((a.atSlot x).atSlot y).ap k).ap v).ap e).pf

private theorem allOutputs (g : Pf Γ (Table.admissible G τ β) 0)
    (l : Hit Γ (sub i U) (2^100+30)) (a : Hit Γ (Live.clause G U τ r) 24) :
    Goal Γ (outputsBelow G i r) (2^100+48) := by
  let P := HF.Formula.mem 1 i.succ.succ
  let Q := entry G.succ.succ 1 0
  let j := comp (Order.Compose.up Γ) (Order.added P _)
  let k := comp j (plusHyp _ Q)
  have v := carry k g
  rw [Table.renAdm] at v
  have b := outputAt (x:=1) (y:=0) (i:=i.succ.succ) (U:=U.succ.succ) (r:=r.succ.succ)
    v (l.map k) (a.map k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done b).imp.imp.all.all

private theorem boundAtTest (g : Pf Γ (Table.admissible G τ β) 0)
    (func : Pf Γ (functional G) 12519) (l : Hit Γ (sub i U) (2^100+30))
    (test : Hit Γ (Live.test U τ) 24) : Pf Γ (boundedOutputs G i τ) (2^100+132) := by
  have k := test.atSlot G
  rw [rename,Live.bound,Line.rename_comp,SetArithmetic.three_map] at k
  have b : Hit Γ (ex (andF (.mem 0 τ.succ) (Live.clause G.succ U.succ τ.succ 0)))
      12520 := k.ap func
  let P := andF (.mem 0 τ.succ) (Live.clause G.succ U.succ τ.succ 0)
  let f := Order.added P Γ
  have u := carry f g
  rw [Table.renAdm] at u
  have v := allOutputs (i:=i.succ) (U:=U.succ) (r:=0) u (l.map f) b.opened.right
  refine b.elim (p:=boundedOutputs G i τ) (e:=2^100+84) ?_
    ((outputsSize ..).trans (by decide))
  change Goal _ (boundedOutputs G.succ i.succ τ.succ) _
  refine Goal.witness 0 ?_
  exact (done b.opened.left.pf).leftRight v

private theorem atCoordinate (co : Pf Γ (coordinateF τ) 0) (lt : Pf Γ (.mem i τ) 24) :
    Hit Γ (Live.request i τ) 99 := by
  have r := Hit.mk (regularAt co) ((regDepth ..).trans (by decide))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot i
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  exact p.ap lt

theorem regularOutputs (k : Ground Γ) (ext : Ext Γ)
    (law : Order.closed n Table.equalAx ∈ Γ) (co : Pf Γ (coordinateF τ) 0)
    (lt : Pf Γ (.mem i τ) 24) (g : Pf Γ (Table.admissible G τ β) 0) :
    Pf Γ (boundedOutputs G i τ) (2^100+180) := by
  have func : Pf Γ (functional G) 12519 := Table.fixedGraph k.equality ext law g g
  have request := atCoordinate co lt
  let P := andF (level i.succ 0) (Live.test 0 τ.succ)
  let j := Order.added P Γ
  have o := ordinalDown (ordOfReg (regularAt co)) lt
  have lev := (k.map j).uniformAt (s:=i.succ) (carry j o)
  have l := (lev.values request.opened.left.pf).left
  have u := carry j g
  rw [Table.renAdm] at u
  have b := boundAtTest u (carry j func) l request.opened.right
  exact request.elim (p:=boundedOutputs G i τ) (done b)
    ((outputsSize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInduct
section


/-! # Ground instances for the total offset graph

The candidate filter collects existing pair codes in the upper level.
The next-output filter selects from τ, so its equation still has the
membership guard. In the induction step, transitivity of τ removes the
guard from the hypotheses at earlier keys.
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

open Line.Ground (inductionF)
open SetArithmetic (two three)
open Order.Compose (ordOfReg regularAt trans)

def candidate (z τ β : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (.mem z.succ 0))

def candidates (G M τ β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 G.succ) (andF (.mem 0 M.succ) (candidate 0 τ.succ β.succ)))

def nextPoint (x G i β : Fin n) :=
  orF (.mem x β) (Table.earlier G i x)

def nextSet (j τ G i β : Fin n) :=
  HF.Formula.all (iffF (.mem 0 j.succ)
    (andF (.mem 0 τ.succ) (nextPoint 0 G.succ i.succ β.succ)))

def candidateTest : HF.Formula 3 := candidate 0 1 2
def nextTest : HF.Formula 4 := nextPoint 0 1 2 3
def totalTest : HF.Formula 3 :=
  .imp (.mem 0 1) (ex (entry 3 1 0))

def candidateRule : GroundRules.Rule :=
  GroundRules.Rule.separate candidateTest (by decide) (of_decide_eq_true rfl)
def nextRule : GroundRules.Rule :=
  GroundRules.Rule.separate nextTest (by decide) (of_decide_eq_true rfl)
def inductionRule : GroundRules.Rule :=
  GroundRules.Rule.induct totalTest (by decide) (of_decide_eq_true rfl)

abbrev nextLaw := nextRule.sentence

theorem candidateAt (law : Order.closed n candidateRule.sentence ∈ Γ) (M τ β : Fin n) :
    Pf Γ (ex (candidates 0 M.succ τ.succ β.succ)) 6 :=
  PathSeparate.reopen candidateTest (by decide) (of_decide_eq_true rfl) M (two τ β) law

theorem nextAt (law : Order.closed n nextRule.sentence ∈ Γ) (τ G i β : Fin n) :
    Pf Γ (ex (nextSet 0 τ.succ G.succ i.succ β.succ)) 8 :=
  PathSeparate.reopen nextTest (by decide) (of_decide_eq_true rfl) τ (three G i β) law

def Advance (Γ : List (HF.Formula n)) (G τ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i, Pf Δ (.mem i (f τ)) 0 → Pf Δ (Table.initial (f G) i) 256 →
      Pf Δ (ex (entry (f G).succ i.succ 0)) (2^210)

theorem Advance.map (a : Advance Γ G τ) (h : Force.extend f Γ Δ) :
    Advance Δ (f G) (f τ) := fun j => a (comp h j)

private def oldAt (G τ i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ)
    (.imp (.mem 0 τ.succ) (ex (entry G.succ.succ 1 0))))

private theorem unguard (co : Pf Γ (coordinateF τ) 0)
    (lt : Pf Γ (.mem i τ) 0) (old : Pf Γ (oldAt G τ i) 0) :
    Pf Γ (Table.initial G i) 256 := by
  let P := HF.Formula.mem 0 i.succ
  let f := Order.added P Γ
  have l := trans (s:=τ.succ) (t:=i.succ) (x:=0) (carry f (ordOfReg (regularAt co)))
    (carry f lt) (get (d:=0) List.mem_cons_self)
  have a := Hit.mk old (of_decide_eq_true rfl)
  have v := ((a.fresh.under P).ap (get (d:=0) List.mem_cons_self)).ap l
  exact pad ((done v.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem initialByInduction (law : Order.closed n inductionRule.sentence ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (step : Advance Γ G τ) :
    Pf Γ (Table.initial G τ) (2^211) := by
  let P := oldAt G.succ τ.succ 0
  let Q := HF.Formula.mem 0 τ.succ
  let f := comp (Order.added P Γ) (plusHyp _ Q)
  have v := carry f co
  rw [renCoord] at v
  have l := unguard (i:=0) (G:=G.succ) v (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))
  have r := step f 0 (get List.mem_cons_self) l
  have a : Pf Γ (.all (P.imp (Q.imp (ex (entry G.succ.succ 1 0))))) (2^210+8) :=
    (done r).imp.imp.all (of_decide_eq_true rfl)
  have ax := Foundation.reopenAt (p:=inductionF totalTest) (two τ G) (of_decide_eq_true rfl) law
  exact pad (ap ax a) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRank
section


/-! # The ambient bound for pairs of indices at a coordinate

Both endpoints belong to the level at τ. An intermediate s with
τ ∈ s ∈ b gives the two rank increases for their ordered pair. This
bounds the existing entry code even if the candidate graph has
arbitrary other members.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf pad carry)
open Order.Compose (Hit done memOfIn)
open Decide
variable {n : Nat} {Γ : List (HF.Formula n)} {b M τ a w d : Fin n}

theorem pairAtCoordinate (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (l : Pf Γ (.mem a τ) 0) (r : Pf Γ (.mem w τ) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered a w d) 0) : Pf Γ (.mem d M) (2^115) := by
  have lt := pad hi (show 0 ≤ 24 by decide)
  have low := high.below lt
  have st := high.limit lt
  let P := andF (.mem τ.succ 0) (.mem 0 b.succ)
  have f := Order.added P Γ
  have top := high.map f
  have mid := top.below st.opened.right.pf
  have k := carry f o
  rw [Graph.orderedEq] at k
  have h := Order.Compose.Rank.pairRank (low.map f) mid top.layer
    st.opened.left.pf st.opened.right.pf
    (Hit.mk (pad k (by decide)) ((Graph.ordDepth ..).trans (by decide)))
    (Order.Compose.Rank.carryIn f (low.contains l))
    (Order.Compose.Rank.carryIn f (low.contains r))
  have out := memOfIn top.layer.unif top.lev h
  exact pad (st.elim (p:=.mem d M) ((done out).raise (e:=2^100+1786) (by decide))
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCandidate
section



/-! # Entries of the union of admissible offset graphs

Separate codes in the ambient level M. A code of an actual entry of an
admissible graph is in M because both endpoints are below the coordinate.
No bound is needed for the graph witnessing the Separation predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit Goal done iffF)
open Decide
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M b τ β G E u v z : Fin n} {Q : HF.Formula n}

def potential (τ β u v : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (entry 0 u.succ v.succ))

theorem potentialDepth (τ β u v : Fin n) : depth (potential τ β u v) ≤ 100 := by
  simp only [potential,depth_ex,depth_and,Table.depGraph,Table.depEntry]
  decide

theorem renPotential (f : Fin n → Fin m) :
    rename f (potential τ β u v) = potential (f τ) (f β) (f u) (f v) := by
  simp only [potential,Line.rename_ex,Line.rename_and,Table.renAdm]
  rfl

/-- The ambient level and the exact equation supplied by Separation. -/
def Candidate (Γ : List (HF.Formula n)) (E τ β : Fin n) : Prop :=
  ∃ b M, CheckRank.Frame Γ b M ∧ Pf Γ (.mem τ b) 0 ∧ Pf Γ (candidates E M τ β) 0

private theorem equationDepth (E M τ β : Fin n) : depth (candidates E M τ β) ≤ 100 := by
  simp only [candidates,iffF,candidate,depth_ex,depth_and,Table.depGraph,depth]
  decide

private theorem mapEquation (f : Fin n → Fin m) :
    rename f (candidates E M τ β) = candidates (f E) (f M) (f τ) (f β) := by
  simp only [candidates,iffF,candidate,Line.rename_and,Line.rename_ex,rename,Table.renAdm]
  rfl

theorem Candidate.map (c : Candidate Γ E τ β) (i : Force.extend f Γ Δ) :
    Candidate Δ (f E) (f τ) (f β) := by
  obtain ⟨b,M,high,hi,h⟩ := c
  have t := carry i h
  rw [mapEquation] at t
  exact ⟨f b, f M, high.map i, carry i hi, t⟩

private theorem spec (h : Pf Γ (candidates E M τ β) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z E) (andF (.mem z M) (candidate z τ β))) 2 := by
  have s := (Hit.mk h ((equationDepth ..).trans (by decide))).atSlot z
  simp only [iffF,candidate,Line.rename_and,Line.rename_ex,rename,Table.renAdm] at s
  exact s

theorem withCandidate (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (law : Order.closed n candidateRule.sentence ∈ Γ) (β : Fin n)
    (size : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ E, Candidate Δ E (f τ) (f β) → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 6 d + 48) := by
  refine openAt (candidateAt law M τ β) ((equationDepth ..).trans (by decide))
    (size.trans (by decide)) ?_
  intro Θ i s
  exact body i 0 ⟨b.succ,M.succ,high.map i,carry i hi,s⟩

private theorem readCode (h : Pf Γ (candidates E M τ β) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) (p : Pf Γ (.mem z E) 24) :
    Pf Γ (potential τ β u v) 144 := by
  have r := ((spec h z).left.ap p).right
  refine openAt (e:=96) r.pf (by simp only [depth_and,Table.depGraph,depth]; decide)
    ((potentialDepth ..).trans (by decide)) ?_
  intro Θ i a
  rw [renPotential]
  have k := Hit.mk a (by simp only [depth_and,Table.depGraph,depth]; decide)
  have p' := Graph.entryIntro (x:=u.succ) (y:=v.succ) (t:=z.succ) (carry i o) k.right.pf
  have t : Goal Θ (potential τ.succ β.succ u.succ v.succ) 96 := by
    refine Goal.witness 0 ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done k.left.pf).leftRight (done p')
  exact t ((potentialDepth ..).trans (by decide))

private theorem readPotential (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0) :
    Pf Γ (potential τ β u v) 192 := by
  refine openAt (e:=144) h (of_decide_eq_true rfl) ((potentialDepth ..).trans (by decide)) ?_
  intro Θ i a
  rw [renPotential]
  obtain ⟨_,_,_,_,s⟩ := c.map i
  exact readCode (z:=0) s (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl))

theorem Candidate.toEntry (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0) :
    Pf Γ (potential τ β u v) (2^116) :=
  pad (readPotential c h) (by decide)

/-- Open the witnessing graph with both facts available as height-zero hypotheses. -/
theorem Candidate.openEntry (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0)
    (size : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Table.admissible G (f τ) (f β)) 0 → Pf Δ (entry G (f u) (f v)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 512 d + 64) := by
  refine pad (openAt (e:=max 24 d + 6) (readPotential c h)
    (by simp only [depth_and,Table.depGraph,Table.depEntry]; decide)
    (size.trans (by decide)) ?_) (by omega)
  intro Θ i a
  let A := Table.admissible 0 τ.succ β.succ
  let B := entry 0 u.succ v.succ
  have k := Hit.mk a (by simp only [depth_and,Table.depGraph,Table.depEntry]; decide)
  have l := comp (plusHyp Θ A) (plusHyp _ B)
  have s : depth (rename Fin.succ Q) ≤ 1000 := by rw [depth_rename]; exact size
  have p := body (comp i l) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cite k.left.pf (k.left.size.trans (by decide)) s
    (cite (extra A k.right.pf) (k.right.size.trans (by decide)) s p)) (by omega)

private theorem codeInLevel (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (g : Pf Γ (Table.admissible G τ β) 0) (h : Pf Γ (entry G u v) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) :
    Pf Γ (.mem z M) (2^115 + 106) := by
  have k := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have a := ((k.atSlot u).atSlot v).ap h
  let A := HF.Formula.mem u τ
  let B := HF.Formula.mem v τ
  let C := VonNeumannArithmetic.ordered u v z
  let i := comp (comp (plusHyp Γ A) (plusHyp _ B)) (plusHyp _ C)
  have r := pairAtCoordinate (a:=u) (w:=v) (d:=z) (high.map i) (carry i hi)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((r.inlineProof (extra B (extra A o))).inlineProof (extra A a.right.left.pf)).inlineProof
    a.left.pf

private theorem writeCode (s : Pf Γ (candidates E M τ β) 0)
    (g : Pf Γ (Table.admissible G τ β) 0) (m : Pf Γ (.mem z G) 24)
    (l : Pf Γ (.mem z M) (2^115+106)) : Pf Γ (.mem z E) (2^115+131) := by
  have t : Goal Γ (candidate z τ β) 60 := by
    refine Goal.witness G ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done g).leftRight (done m)
  have k := (spec s z).right
  exact (k.ap (((done l).leftRight t) k.assume.size)).pf

theorem Candidate.fromEntry (c : Candidate Γ E τ β)
    (g : Pf Γ (Table.admissible G τ β) 0) (h : Pf Γ (entry G u v) 0) :
    Pf Γ (entry E u v) (2^116) := by
  refine pad (openAt (e:=2^115+167) h (of_decide_eq_true rfl)
    ((Table.depEntry ..).le.trans (by decide)) ?_) (by decide)
  intro Θ i a
  obtain ⟨_,_,high,hi,s⟩ := c.map i
  have g' := carry i g
  rw [Table.renAdm] at g'
  have o := a.left (of_decide_eq_true rfl)
  have l := codeInLevel (u:=u.succ) (v:=v.succ) (z:=0) high hi g' (carry i h) o
  exact Graph.entryIntro o (writeCode s g' (a.right (of_decide_eq_true rfl)) l)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCandidate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdmits
section



/-! # The union of all admissible ordinal offsets is admissible

An actual entry comes from some candidate G. At every earlier index,
G has a value, and any other candidate's value agrees with it. This
permits reading all earlier values in either graph before concluding
that their union itself satisfies the recursion equation.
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

private theorem backToOld (c : Candidate Γ E τ β) (e : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ) (g : Pf Γ (admissible G τ β) 0)
    (h : Pf Γ (Table.initial G i) 77) : BelowEntries Γ E G i := by
  intro m Δ f k a w lt member
  have a₀ : Hit Δ (Table.initial (f G) (f i)) 77 :=
    ⟨carry k h,of_decide_eq_true rfl⟩
  have existsOld : Pf Δ (ex (entry (f G).succ a.succ 0)) 256 :=
    pad ((a₀.atSlot a).ap lt).pf (by decide)
  refine pad ((c.map k).openEntry (Q:=entry (f G) a w) (d:=26000) member
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ j u H adm row
  have old := carry (comp k u) g
  rw [renAdm] at old
  exact recoverEntry (e.map (comp k u)) (ext.map (comp k u)) (comp k u _ law)
    old adm row (carry u existsOld)

theorem Candidate.admits (c : Candidate Γ E τ β) (e : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ) : Pf Γ (admissible E τ β) (2^201) := by
  refine pad (buildGraph (d:=2^200) ?_) (by decide)
  intro m Δ f u i j h
  refine pad ((c.map u).openEntry (Q:=piece (f E) (f τ) (f β) i j)
    (d:=2^192) h ((sizePiece ..).trans (by decide)) ?_) (by decide)
  intro k Θ v s G g row
  rw [renPiece]
  have p := readPiece g row
  have a := c.map (comp u s)
  have forward : BelowEntries Θ G (v (f E)) (v i) := by
    intro l Ξ w z b r _ entry
    have m := carry z g
    rw [renAdm] at m
    exact pad ((a.map z).fromEntry m entry) (by decide)
  have back : BelowEntries Θ (v (f E)) G (v i) := backToOld a (e.map (comp u s)) (ext.map (comp u s))
    (comp u s _ law) g p.right.right.left.pf
  exact carryPiece forward back (pad p.pf (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdmits
