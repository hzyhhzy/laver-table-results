import Hub.ForcingMeasureRegistryUnique
import Hub.GraphNameSet
import Q5Bounds.Choice.Relativize
import Hub.GenericZFDCFailure
import Hub.ForcingBearingPin
import Hub.CodeComposeCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryMap
section


/-! # The image of a set determined by a registered formula

Reflect at the early height to obtain an object in the domain of the
graph, transfer its set equation, then identify both endpoints by
Extensionality. The two local object witnesses are discharged here.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

structure Definition (P : HF.Formula 2) : Prop where
  reflect : Clause.reflect (Orders.setF P) ∈ tests.clauses
  send : Clause.move (Orders.setF P) ∈ tests.clauses
  small : depth P ≤ 470
  size : depth (Orders.setF P) ≤ 470

private theorem identify (g : Registry Γ e) (A : Equality Γ) (D : Definition P)
    (large : 560 ≤ h) (uv : Pf Γ (entry e u v) h)
    (a : Pf Γ (binary (Orders.setF P) z u) h)
    (b : Pf Γ (binary (Orders.setF P) j v) h)
    (x0 : Pf Γ (binary (Orders.setF P) x u) 24) (xy : Pf Γ (entry e x y) 0) :
    Pf Γ (entry e z j) (h+491) := by
  have t : Pf Γ (binary (Orders.setF P) y v) (h+74) :=
    Force.pad (g.send D.send D.size (Force.pad xy (Nat.zero_le h)) uv
      (Force.pad x0 (by omega))) (by omega)
  have left := A.unique D.small (Force.pad x0 (show 24 ≤ h+74 by omega))
    (Force.pad a (by omega))
  have right := A.unique D.small t (Force.pad b (by omega))
  exact A.rewriteEntry left right xy

theorem Registry.maps (g : Registry Γ e) (A : Equality Γ) (D : Definition P)
    (large : 560 ≤ h) (uv : Pf Γ (entry e u v) h)
    (a : Pf Γ (binary (Orders.setF P) z u) h)
    (b : Pf Γ (binary (Orders.setF P) j v) h) :
    Pf Γ (entry e z j) (h+587) := by
  let Q := Orders.setF P
  have found := g.obtainSource D.reflect D.size uv a
  let w := ready Q e.succ 0 u.succ
  let Δ := w :: Γ.map (rename Fin.succ)
  let Θ := entry e.succ.succ 1 0 :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have l : Force.extend Fin.succ Δ Θ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have il := Force.comp i l
  have x : Pf Δ w 0 := Force.get List.mem_cons_self
  have d : depth (image e.succ 0) = 27 := rfl
  have sm : depth Q ≤ 470 := D.size
  have cost : price w + 64 ≤ K := by
    simp only [w,ready,price,K,depth_and,d,binary,depth_rename]
    omega
  unfold w ready at x
  have m := x.left ((Nat.le_add_right _ 64).trans cost)
  have x0 := carry l (x.right ((Nat.le_add_right _ 64).trans cost))
  have a' := carry il a
  have b' := carry il b
  rw [renBinary] at a' b' x0
  have y : Pf Θ (entry e.succ.succ 1 0) 0 := Force.get List.mem_cons_self
  have uv' : Pf Θ (entry e.succ.succ u.succ.succ v.succ.succ) h := carry il uv
  have out := identify (g.map il) (A.map il) D large uv' a' b' x0 y
  have inner : Pf Δ (entry e.succ z.succ j.succ) (h+539) :=
    Force.pad (m.exE (q:=entry e.succ z.succ j.succ) out
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
  have cap : price (ex w) + 64 ≤ K := by
    rw [price,depth_ex]
    unfold price K at cost
    simp only [w,ready,depth_and,d,binary,depth_rename]
    unfold K
    omega
  exact Force.pad (found.exE (q:=entry e z j) inner cap (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents
section


/-! # Images of the three forcing site components

The setup context already contains Extensionality and the four equality
laws. The common graph links the two final heights, and the two actual
carriers are given in the retained projection. Only the descriptions of
the early order and name domain need to be supplied for those components.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open Prepared (shiftSlots)
open Orders (setF carrierF edgeF)
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Hub.CodeEquationForward

theorem carrierDef : Definition carrierF := by
  have s : depth carrierF ≤ 420 := (Orders.dep_relation 1 0 0).trans (by decide)
  exact ⟨List.mem_append_left _ List.mem_cons_self,
    List.mem_append_left _ (.tail _ List.mem_cons_self),
    s.trans (by decide), (Orders.dep_set _ s).trans (by decide)⟩

theorem orderDef : Definition edgeF :=
  ⟨List.mem_append_left _ (.tail _ (.tail _ List.mem_cons_self)),
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    Orders.dep_edge.trans (by decide), (Orders.dep_set _ Orders.dep_edge).trans (by decide)⟩

theorem namesDef : Definition NameTests.eligible :=
  ⟨List.mem_append_right _ List.mem_cons_self,
    List.mem_append_right _ (.tail _ List.mem_cons_self),
    NameTests.eligible_depth.trans (by decide), NameTests.names_depth.trans (by decide)⟩

private theorem extraClosed {w : HF.Formula 0} (t : closedAtInput w ∈ Ω) :
    Order.closed 19 w ∈ HeadSite.expanded Ω := by
  have a : rename (shiftSlots 1 5) (closedAtInput w) ∈ Prepared.localAt Ω HeadSite.R :=
    .tail _ (.tail _ (List.mem_map_of_mem (.tail _ t)))
  have b := HeadSite.localExtension Ω _ a
  rw [closedAtInput,Line.rename_comp,Line.rename_comp,
    show (shift ∘ shiftSlots 1 5) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at b
  exact b

theorem equalityAt (Ω : List (HF.Formula 1)) :
    Equality (HeadSite.expanded (setupTheory Ω)) := by
  have a := (orderInputs Ω).equality
  have ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ setupTheory Ω :=
    inductionKept (.tail _ (numbersKept (.tail _ List.mem_cons_self)))
  exact ⟨⟨extraClosed a.refl,extraClosed a.symm,extraClosed a.trans,extraClosed a.mem⟩,
    extraClosed ext⟩

abbrev projected := T+48

theorem finalComponents (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (binary (setF carrierF) 14 11) projected ∧
    Pf (HeadSite.expanded Ω) (binary (setF edgeF) 15 11) projected ∧
    Pf (HeadSite.expanded Ω) (binary NameTests.nameSet 16 11) projected := by
  have a := Order.Given.mk (HeadSite.facts Ω).finalOrder
    ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  have b := Order.Given.split a
  have c := Order.Given.split (Order.Given.right b)
  have x := Order.Given.pf (Order.Given.left b)
  have y := Order.Given.pf (Order.Given.left c)
  have z := Order.Given.pf (Order.Given.right c)
  rw [Line.rename_comp,SetArithmetic.two_map] at x y z
  exact ⟨Force.pad x (by decide),y,z⟩

theorem carrierAt (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded (setupTheory Ω)) (entry 5 3 14) (T+635) :=
  (registryAt _).maps (u:=9) (v:=11) (equalityAt Ω) carrierDef (by decide)
    (Force.pad (lastArrow _) (by decide))
    (Force.pad (HeadSite.facts _).sourceE (by decide)) (finalComponents _).1

theorem carrierImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ) :
    Pf Γ (entry (α 5) (α 3) (α 14)) (T+635) := carry i (carrierAt Ω)

theorem orderImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (r : Pf Γ (binary (setF edgeF) x (α 9)) projected) :
    Pf Γ (entry (α 5) x (α 15)) (T+635) := by
  have t := carry i (finalComponents (setupTheory Ω)).2.1
  rw [renBinary] at t
  have uv : Pf Γ (entry (α 5) (α 9) (α 11)) 144 := carry i (lastArrow _)
  exact ((registryAt _).map i).maps ((equalityAt Ω).map i) orderDef (by decide)
    (Force.pad uv (by decide)) r t

theorem namesImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (r : Pf Γ (binary NameTests.nameSet x (α 9)) projected) :
    Pf Γ (entry (α 5) x (α 16)) (T+635) := by
  have t := carry i (finalComponents (setupTheory Ω)).2.2
  rw [renBinary] at t
  have uv : Pf Γ (entry (α 5) (α 9) (α 11)) 144 := carry i (lastArrow _)
  exact ((registryAt _).map i).maps ((equalityAt Ω).map i) namesDef (by decide)
    (Force.pad uv (by decide)) r t

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinGraph
section


/-! # The graph supplies both carrier obligations of the pin proof

Specialize the membership clause at the arbitrary linked condition and
the two actual carriers. This yields the forward validity premise. The
same carrier entry gives the witness needed for the reverse direction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

theorem Registry.member (g : Registry Γ e)
    (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h) (xu : Pf Γ (.mem x u) h) :
    Pf Γ (.mem y v) (max 560 h + 74) := by
  have m : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  exact g.send (P:=.mem 0 1) (x:=x) (y:=y) (u:=u) (v:=v)
    (List.mem_append_right _ m) (by decide) xy uv xu

theorem Registry.carrier (g : Registry Γ e)
    (im : Pf Γ (entry e E.carrier F.carrier) h) :
    Pf Γ (carrierLaw E F e) (max 560 h + 86) := by
  let Δ := entry e.succ.succ 1 0 :: HF.Formula.mem 1 E.carrier.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro a h
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem h)))
  have xy : Pf Δ (entry e.succ.succ 1 0) h := Force.get List.mem_cons_self
  have xu : Pf Δ (.mem 1 E.carrier.succ.succ) h := Force.get (.tail _ List.mem_cons_self)
  have uv : Pf Δ (entry e.succ.succ E.carrier.succ.succ F.carrier.succ.succ) h := carry i im
  have t := (g.map i).member xy uv xu
  have size : depth (entry e.succ.succ 1 0) = 24 := rfl
  apply t.impI.impI.allI.allI.enlarge
  · simp only [price,depth,size,K]
    omega
  · exact le_rfl

theorem carrierLawAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (R S : Fin n) :
    Pf Γ (carrierLaw (sourceSite α R S) (targetSite α) (α 5)) (T+721) :=
  ((registryAt _).map i).carrier (E:=sourceSite α R S) (F:=targetSite α) (carrierImage i)

/-- The refreshed graph alone gives the membership transfer for any
linked argument of the two name domains. -/
theorem namedAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (s : Pf Γ (binary NameTests.nameSet z (α 9)) projected)
    (xy : Pf Γ (entry (α 5) x y) T) (xz : Pf Γ (.mem x z) T) :
    Pf Γ (named (targetSite α) y) (T+709) :=
  ((registryAt _).map i).member (Force.pad xy (by decide : T ≤ T+635))
    (namesImage i s) (Force.pad xz (by decide))

/-- At the same site as backwardSaved, eliminate the input specifying
the image of the early carrier. -/
theorem backwardGraph {k : Nat} (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (info : SiteInfo (setupTheory Ω)) (R S : Fin n) (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (meet : Pf Γ (liftLaw (sourceSite α R S) (targetSite α) q c) k)
    (signed : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ (N a)) k)
    (sm : depth a ≤ 2^220) (cost : k+7 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) :=
  backwardAt i info R S early vq qp vc (carrierImage i) (le_trans (by decide) large)
    (Refine.ofLaw meet (by omega) large)
    (Moves.ofAction signed (by simp only [depth]; omega) cost large) sm large yes

/-- Both the carrier entry and the preservation test have been discharged
before the positive transport is applied. -/
theorem forwardGraph {k : Nat} (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (info : SiteInfo (setupTheory Ω)) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (pos : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (cost : k+7 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) :=
  forwardAt i info R S vq qp vc qc (carrierImage i) (le_trans (by decide) large)
    (Preserves.ofLaw (carrierLawAt i R S) (le_trans (by decide) large) large)
    (Moves.ofAction pos (by omega) cost large) sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinRelations
section


/-! # From two linked evaluation sets to signed transport

The argument of Realize.transport evaluates Table.run twice. In an open
deduction its last step needs only two sets X,Y, the graph entry e(X,Y),
and each evaluation law at one point. Take that point to be the carrier
of the corresponding site. Use the graph's membership clause on those
points, then eliminate X and Y. The short bound works with either sign,
including the syntactic forcing translation of a negation.

The construction of X and Y by operations on the two rooms is separate.
In particular, one cannot use a move clause indexed by the whole
translation, as it is not among the registered tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open private Line.Ground.depth_bound from Hub.ClassCost
open private twoMore from Hub.ForcingBearingPin

def truthAt (E : Site n) (d X : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  andF ((tr E d σ a).imp (.mem E.carrier X)) ((HF.Formula.mem E.carrier X).imp (tr E d σ a))

def readings (E F : Site n) (e d y X Y : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  andF (entry e X Y) (andF (truthAt E d X σ a) (truthAt F y Y τ a))

def evaluated (E F : Site n) (e d y : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  ex (ex (readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore d) (twoMore y)
    1 0 (twoMore ∘ σ) (twoMore ∘ τ) a))

variable {X Y : Fin n}

theorem readingsDepth (E F : Site n) (e d y X Y : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :
    depth (readings E F e d y X Y σ τ a) ≤ 96 + 4*depth a := by
  have s : depth (tr E d σ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have t : depth (tr F y τ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have u : depth (entry e X Y) = 24 := rfl
  simp only [readings,truthAt,depth_and,depth,u]
  omega

theorem Registry.useReadings (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1) (sets : Pf Γ (readings E F e d y X Y σ τ a) 0)
    (yes : Pf Γ (tr E d σ a) 0) : Pf Γ (tr F y τ a) (h+75) := by
  have size := readingsDepth E F e d y X Y σ τ a
  simp only [readings,depth_and] at size
  unfold readings at sets
  have cost : price (readings E F e d y X Y σ τ a) ≤ K := by
    simp only [price,K,readings,depth_and]
    omega
  have both := sets.right cost
  have easy : price (andF (truthAt E d X σ a) (truthAt F y Y τ a)) ≤ K := by
    simp only [price,K,depth_and]
    omega
  have smallE : price (truthAt E d X σ a) ≤ K := by unfold price K; omega
  have smallF : price (truthAt F y Y τ a) ≤ K := by unfold price K; omega
  have l := (both.left easy).left smallE
  have r := (both.right easy).right smallF
  have onLeft := Force.ap l yes
  have member := g.member car (Force.pad (sets.left cost) (by omega))
    (Force.pad onLeft (by omega))
  exact Force.pad (Force.ap r member) (by omega)

theorem Registry.useEvaluated (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1) (sets : Pf Γ (evaluated E F e d y σ τ a) h)
    (yes : Pf Γ (tr E d σ a) 0) : Pf Γ (tr F y τ a) (h+171) := by
  let s := readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore d) (twoMore y)
    1 0 (twoMore ∘ σ) (twoMore ∘ τ) a
  let Δ := ex s :: Γ.map (rename Fin.succ)
  let Θ := s :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have j : Force.extend Fin.succ Δ Θ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have ij := Force.comp i j
  have links : Pf Θ (entry (twoMore e) (twoMore E.carrier) (twoMore F.carrier)) h :=
    carry ij car
  have both : Pf Θ s 0 := Force.get List.mem_cons_self
  have here := (g.map ij).useReadings (E:=E.map twoMore) (F:=F.map twoMore)
    (X:=1) (Y:=0) (d:=twoMore d) (y:=twoMore y)
    (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) large links sm both (carryTr ij yes)
  have out : Pf Θ (rename Fin.succ (rename Fin.succ (tr F y τ a))) (h+75) := by
    rw [tr,Line.Ground.renameTranslate,Line.Ground.renameTranslate]
    exact here
  have ds : depth s ≤ 96 + 4*depth a := readingsDepth ..
  have dt : depth (tr F y τ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have someY : Pf Δ (ex s) 0 := Force.get List.mem_cons_self
  have inner := someY.exE (q:=rename Fin.succ (tr F y τ a)) out
    (by rw [price,depth_ex]; unfold K; omega)
    (by rw [price,depth_rename]; unfold K; omega)
  have bothSets : Pf Γ (ex (ex s)) h := sets
  exact Force.pad (bothSets.exE (q:=tr F y τ a) inner
    (by rw [price,depth_ex,depth_ex]; unfold K; omega)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinRelations

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinAction
section


/-! # Closing the signed graph action in the original scope

The two fresh slots name an arbitrary early condition and its image.
Construction of the two evaluation sets is required in this context
before assuming either forcing test. No names for those sets occur
in the action subsequently supplied to backwardGraph or forwardGraph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open private Line.Ground.depth_bound from Hub.ClassCost
open private twoMore from Hub.ForcingBearingPin

def linked (Γ : List (HF.Formula n)) (E : Site n) (e : Fin n) :=
  entry e.succ.succ 1 0 :: valid (E.map twoMore) 1 ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)

def atImages (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  evaluated (E.map twoMore) (F.map twoMore) (twoMore e) 1 0
    (twoMore ∘ σ) (twoMore ∘ τ) a

theorem Registry.actionOfEvaluated (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1)
    (sets : Pf (linked Γ E e) (atImages E F e σ τ a) h) :
    Pf Γ (action E F e σ τ a) (h+185) := by
  let Δ := tr (E.map twoMore) 1 (twoMore ∘ σ) a :: linked Γ E e
  have i : Force.extend twoMore Γ Δ := by
    intro u m
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem m))))
  have im : Pf Δ (entry (twoMore e) (twoMore E.carrier) (twoMore F.carrier)) h := carry i car
  have pair : Pf Δ (atImages E F e σ τ a) h := sets.weaken (fun _ m => .tail _ m)
  have yes : Pf Δ (tr (E.map twoMore) 1 (twoMore ∘ σ) a) 0 := Force.get List.mem_cons_self
  unfold atImages at pair
  have t := (g.map i).useEvaluated (E:=E.map twoMore) (F:=F.map twoMore)
    (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) (d:=1) (y:=0) large im sm pair yes
  have d := actionDepth E F e σ τ a
  apply t.impI.impI.impI.allI.allI.enlarge
  · simp only [price,K,action,depth] at d ⊢
    omega
  · exact le_rfl

theorem actionAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (R S : Fin n) (large : T+635 ≤ h) (sm : depth a ≤ 2^220+1)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a) h) :
    Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) (h+185) :=
  ((registryAt _).map i).actionOfEvaluated (E:=sourceSite α R S) (F:=targetSite α)
    (le_trans (by decide) large)
    (Force.pad (carrierImage i) large) sm sets

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinAction

-- BEGIN Q5Bounds.Q5.Lower.GraphReading
section


/-! # Reading bounded forcing in a transitive set

The two set parameters E and M encode the atomic forcing relations.
All quantifiers in the remaining computation can run in any transitive
set containing the tables, the order and the list of names.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 VonNeumannArithmetic

variable {n : Nat}

def compile {k} : HF.Formula k → {n : Nat} →
    Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → (Fin k → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _, _, _, _ => .bot
  | .eq i j, _, p, _, _, _, e, _, σ => hasF e p (σ i) (σ j)
  | .mem i j, _, p, _, _, _, _, b, σ => hasF b p (σ i) (σ j)
  | .imp φ ψ, _, p, c, d, s, e, b, σ =>
    .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (compile φ 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ))
        (compile ψ 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, s, e, b, σ =>
    .all (.imp (.mem 0 s.succ)
      (compile φ p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))))

def run (φ : HF.Formula n) : HF.Formula (n+6) :=
  compile φ 0 1 2 3 4 5 (fun i => i.succ.succ.succ.succ.succ.succ)

end Q5Bounds.Q5.Lower.GraphKit.Table
end
-- END Q5Bounds.Q5.Lower.GraphReading

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedReading
section




/-! # Relating a compiled table query to the original forcing translation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

/-- Both implications, with one depth bound for use at the next connective. -/
structure Reading (Γ : List (HF.Formula n)) (u v : HF.Formula n) (k h : Nat) : Prop where
  left : depth u ≤ k
  right : depth v ≤ k
  read : Pf Γ (u.imp v) h
  write : Pf Γ (v.imp u) h

namespace Reading

theorem grow {b d : Nat} (x : Reading Γ u v k h) (l : k ≤ b) (r : h ≤ d) :
    Reading Γ u v b d :=
  ⟨x.left.trans l,x.right.trans l,Force.pad x.read r,Force.pad x.write r⟩

private theorem contra (x : Pf Γ (v.imp u) h) (y : Pf Γ (a.imp b) h)
    (p : depth u ≤ 2^240) (q : depth v ≤ 2^240) (r : depth a ≤ 2^240)
    (s : depth b ≤ 2^240) : Pf Γ ((u.imp a).imp (v.imp b)) (h+7) := by
  let Ξ := v :: u.imp a :: Γ
  have i : ∀ z ∈ Γ, z ∈ Ξ := fun _ l => .tail _ (.tail _ l)
  have g : Pf Ξ (u.imp a) 0 := get (.tail _ List.mem_cons_self)
  have t : Pf Ξ v 0 := get List.mem_cons_self
  have z := Force.ap (y.weaken i) (Force.ap g (Force.ap (x.weaken i) t))
  apply z.impI.impI.enlarge
  · simp only [price,K,depth]; omega
  · omega

theorem imp (x : Reading Γ u v k h) (y : Reading Γ a b k h) (sm : k ≤ 2^240) :
    Reading Γ (u.imp a) (v.imp b) (k+1) (h+7) :=
  ⟨Nat.succ_le_succ (max_le x.left y.left),Nat.succ_le_succ (max_le x.right y.right),
    contra x.write y.read (x.left.trans sm) (x.right.trans sm) (y.left.trans sm)
      (y.right.trans sm),
    contra x.read y.write (x.right.trans sm) (x.left.trans sm) (y.right.trans sm)
      (y.left.trans sm)⟩

/-- The usual quantifier in forcing is already bounded. Add the outer
room guard using containment, in a context with the original guard. -/
theorem guarded {P Q A B : HF.Formula (n+1)}
    (x : Reading (P :: Γ.map (rename Fin.succ)) A B k h)
    (room : Pf (P :: Γ.map (rename Fin.succ)) Q h) (sp : depth P = 0)
    (sq : depth Q = 0) (sm : k ≤ 2^240) :
    Reading Γ (.all (P.imp A)) (.all (Q.imp (P.imp B))) (k+3) (h+16) := by
  have sa := x.left
  have sb := x.right
  refine ⟨by simp only [depth,sp]; omega, by simp only [depth,sq,sp]; omega, ?_, ?_⟩
  · let H := HF.Formula.all (P.imp A)
    let Ξ := P :: Q :: (H :: Γ).map (rename Fin.succ)
    have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
    have b : Pf Ξ (P.imp A) 2 := by
      apply (t.fresh.weaken (Θ:=Ξ) (fun _ j => .tail _ (.tail _ j))).enlarge _ le_rfl
      simp only [price,K,depth,sp]; omega
    have w : Pf Ξ (A.imp B) h := x.read.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact List.mem_cons_self
      exact .tail _ (.tail _ (.tail _ i)))
    have t := Force.ap w (Force.ap b (get (d:=0) List.mem_cons_self))
    apply t.impI.impI.allI.impI.enlarge
    · simp only [price,K,depth,H,sp,sq]; omega
    · omega
  · let H := HF.Formula.all (Q.imp (P.imp B))
    let Ξ := P :: (H :: Γ).map (rename Fin.succ)
    have j : ∀ u ∈ P :: Γ.map (rename Fin.succ), u ∈ Ξ := by
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact List.mem_cons_self
      exact .tail _ (.tail _ i)
    have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
    have b : Pf Ξ (Q.imp (P.imp B)) 2 := by
      apply (t.fresh.weaken (Θ:=Ξ) (fun _ l => .tail _ l)).enlarge _ le_rfl
      simp only [price,K,depth,sp,sq]; omega
    have t := Force.ap (x.write.weaken j) (Force.ap (Force.ap b (room.weaken j)) (get (d:=0) List.mem_cons_self))
    apply t.impI.allI.impI.enlarge
    · simp only [price,K,depth,H,sp,sq]; omega
    · omega

end Reading

open GraphKit.Table (hasF)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer

def query : {r : Nat} → HF.Formula r → {n : Nat} → Site n →
    Fin n → Fin n → Fin n → Fin n → (Fin r → Fin n) → HF.Formula n
  | _, .bot, _, _, _, _, _, _, _ => .bot
  | _, .eq i j, _, _, U, X, _, p, σ => rel (hasF X p (σ i) (σ j)) U id
  | _, .mem i j, _, _, U, _, Y, p, σ => rel (hasF Y p (σ i) (σ j)) U id
  | _, .imp a b, _, E, U, X, Y, p, σ =>
    .all (.imp (.mem 0 U.succ) (.imp (.mem 0 E.carrier.succ)
      (.imp (rel (entry E.order.succ 0 p.succ) U.succ id)
        (.imp (query a (E.map Fin.succ) U.succ X.succ Y.succ 0 (Fin.succ ∘ σ))
          (query b (E.map Fin.succ) U.succ X.succ Y.succ 0 (Fin.succ ∘ σ))))))
  | _, .all a, _, E, U, X, Y, p, σ =>
    .all (.imp (.mem 0 U.succ) (.imp (.mem 0 E.names.succ)
      (query a (E.map Fin.succ) U.succ X.succ Y.succ p.succ (Fin.cases 0 (Fin.succ ∘ σ)))))

private theorem compileAt (a : HF.Formula r) (U : Fin n) (ρ : Fin m → Fin n)
    (p c d s x y : Fin m) (σ : Fin r → Fin m) :
    rel (GraphKit.Table.compile a p c d s x y σ) U ρ =
      query a ⟨ρ c,ρ d,ρ s⟩ U (ρ x) (ρ y) (ρ p) (ρ ∘ σ) := by
  induction a generalizing n m with
  | bot | eq | mem => rfl
  | imp a b i j =>
    rw [GraphKit.Table.compile,rel,rel,rel,rel,rel,i,j,query]
    rfl
  | all a i =>
    rw [GraphKit.Table.compile,rel,rel,i,query]
    have e : Fin.cases 0 (Fin.succ ∘ ρ) ∘ Fin.cases 0 (Fin.succ ∘ σ) =
        Fin.cases 0 (Fin.succ ∘ (ρ ∘ σ)) := funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl

def args (E : Site n) (X Y p : Fin n) (σ : Fin r → Fin n) : Fin (r+6) → Fin n :=
  Fin.cases p (Fin.cases E.carrier (Fin.cases E.order (Fin.cases E.names
    (Fin.cases X (Fin.cases Y σ)))))

theorem atRun (a : HF.Formula r) (σ : Fin r → Fin n) :
    rel (GraphKit.Table.run a) U (args E X Y p σ) = query a E U X Y p σ := by
  rw [GraphKit.Table.run,compileAt]
  rfl

/-- The only input deductions used in the conversion are three ordinary
atomic readings, and inclusion of both guard sets in the room. -/
structure Basis (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) : Prop where
  condition (p : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (.mem p U) h
  name (p : Fin n) : Pf Γ (named E p) (T+709) → Pf Γ (.mem p U) h
  order (p q : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (valid E q) (T+709) →
    Reading Γ (edge E q p) (rel (entry E.order q p) U id) 128 h
  equal (p x y : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (tr E p (two x y) (.eq 0 1)) (rel (hasF X p x y) U id) 128 h
  member (p x y : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (tr E p (two x y) (.mem 0 1)) (rel (hasF Y p x y) U id) 128 h

def Room (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Basis Δ (E.map f) (f U) (f X) (f Y) h

theorem Room.map {f : Fin n → Fin m} (b : Room Γ E U X Y h) (i : Force.extend f Γ Δ) :
    Room Δ (E.map f) (f U) (f X) (f Y) h :=
  fun j => b (Force.comp i j)

theorem readQuery (paid : 2 ≤ h) (a : HF.Formula r) (s : depth a ≤ 2^220+1) (σ : Fin r → Fin n)
    (g : Room Γ E U X Y h) (hp : Pf Γ (valid E p) (T+709))
    (hs : ∀ i, Pf Γ (named E (σ i)) (T+709)) :
    Reading Γ (tr E p σ a) (query a E U X Y p σ) (128+5*depth a) (h+30*depth a) := by
  induction a generalizing n with
  | bot =>
    have z : Pf Γ (HF.Formula.imp .bot .bot) h := by
      have u : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
      exact u.impI.enlarge (of_decide_eq_true rfl) (by omega)
    exact ⟨Nat.zero_le _,Nat.zero_le _,z,z⟩
  | eq i j =>
    rw [query,depth]
    exact (g (Force.sameContext Γ)).equal p (σ i) (σ j) hp (hs i) (hs j)
  | mem i j =>
    rw [query,depth]
    exact (g (Force.sameContext Γ)).member p (σ i) (σ j) hp (hs i) (hs j)
  | imp a b i j =>
    let P := HF.Formula.mem 0 E.carrier.succ
    let Γ' := P :: Γ.map (rename Fin.succ)
    have l := Order.added P Γ
    have hp' : Pf Γ' (valid (E.map Fin.succ) 0) (T+709) := get List.mem_cons_self
    have hs' (z) : Pf Γ' (named (E.map Fin.succ) ((Fin.succ ∘ σ) z)) (T+709) :=
      carry l (hs z)
    have g' : Room Γ' (E.map Fin.succ) U.succ X.succ Y.succ h := g.map l
    let D := max (depth a) (depth b)
    rw [depth] at s
    have t := i (by omega) (Fin.succ ∘ σ) g' hp' hs'
    have u := j (by omega) (Fin.succ ∘ σ) g' hp' hs'
    have k : 128+5*D+1 ≤ 2^240 := by unfold D; omega
    have m := Reading.imp (k:=128+5*D) (h:=h+30*D)
      (t.grow (by unfold D; omega) (by unfold D; omega))
      (u.grow (by unfold D; omega) (by unfold D; omega)) (by omega)
    have w := (g l).order p.succ 0 (Force.carryValid l hp) hp'
    have z := Reading.imp (k:=128+5*D+1) (h:=h+30*D+7) (w.grow (by omega) (by omega)) m k
    have v := Reading.guarded (P:=P) (Γ:=Γ) z
      (Force.pad ((g l).condition 0 hp') (by omega)) rfl rfl (by omega)
    rw [query, tr, Restricted.translate]
    simp only [depth]
    exact v.grow (by unfold D; omega) (by unfold D; omega)
  | all a i =>
    let P := HF.Formula.mem 0 E.names.succ
    let Γ' := P :: Γ.map (rename Fin.succ)
    have l := Order.added P Γ
    have hp' := Force.carryValid l hp
    have hs' (z) : Pf Γ' (named (E.map Fin.succ) (Fin.cases 0 (Fin.succ ∘ σ) z)) (T+709) :=
      by
      cases z using Fin.cases with
      | zero => exact get List.mem_cons_self
      | succ t => exact carry l (hs t)
    have g' : Room Γ' (E.map Fin.succ) U.succ X.succ Y.succ h := g.map l
    rw [depth] at s
    have u := i (by omega) (Fin.cases 0 (Fin.succ ∘ σ)) g' hp' hs'
    have v := Reading.guarded (P:=P) (Γ:=Γ) u
      (Force.pad ((g l).name 0 (get List.mem_cons_self)) (by omega)) rfl rfl (by omega)
    rw [query, tr, Restricted.translate]
    simp only [depth]
    exact v.grow (by omega) (by omega)

theorem readRun (paid : 2 ≤ h) (a : HF.Formula r) (s : depth a ≤ 2^220+1) (σ : Fin r → Fin n)
    (g : Room Γ E U X Y h) (hp : Pf Γ (valid E p) (T+709))
    (hs : ∀ i, Pf Γ (named E (σ i)) (T+709)) :
    Reading Γ (tr E p σ a) (rel (GraphKit.Table.run a) U (args E X Y p σ)) (128+5*depth a) (h+30*depth a) := by
  rw [atRun]
  exact readQuery paid a s σ g hp hs

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedReading

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedBox
section



/-! # Room closure and absoluteness for doubletons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (closedF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
variable {x y z w : Fin n}

structure Box (Γ : List (HF.Formula n)) (U : Fin n) (h : Nat) : Prop where
  eqs : EqEnv Γ
  ok : Pf Γ (closedF U) h
  paid : 100 ≤ h

theorem Box.map {f : Fin n → Fin m} (b : Box Γ U h) (i : Force.extend f Γ Δ) :
    Box Δ (f U) h := ⟨b.eqs.map i,carry i b.ok,b.paid⟩

theorem Box.push (b : Box Γ U h) (u : HF.Formula n) :
    Box (u :: Γ) U h := ⟨b.eqs.push u,extra u b.ok,b.paid⟩

theorem Box.below (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y x) h) : Pf Γ (.mem y U) (h+30) := by
  have g := (show Pf Γ (andF _ _) h from b.ok).left (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem x U).imp
      (.all (.imp (.mem 0 x.succ) (.mem 0 U.succ)))) (h+26) :=
    (g.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf Γ ((HF.Formula.mem y x).imp (.mem y U)) (h+29) :=
    ((Force.ap z l).allE y).enlarge (of_decide_eq_true rfl) (by omega)
  exact Force.pad (Force.ap t k) (by omega)

private theorem threeAt {u : HF.Formula (n+3)}
    (g : Pf Γ (.all (.all (.all u))) h) (x y z : Fin n) (s : depth u ≤ 64) :
    Pf Γ (rename (Fin.cases z (Fin.cases y (atSlot x))) u) (h+6) := by
  have t := (g.allE x).enlarge (r:=K) (by simp only [price,K,depth]; omega) le_rfl
  have v := t.specialise y (by simp only [price,K,depth]; omega)
  exact v.specialise z (by simp only [price,K,depth]; omega)

theorem Box.pair (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (o : Pf Γ (ordered x y z) 24) :
    Pf Γ (.mem z U) (h+33) := by
  have g := (show Pf Γ (andF _ _) h from b.ok).right (of_decide_eq_true rfl)
  have t : Pf Γ ((HF.Formula.mem x U).imp ((HF.Formula.mem y U).imp
      ((ordered x y z).imp (.mem z U)))) (h+30) :=
    threeAt g x y z (of_decide_eq_true rfl)
  exact Force.pad (Force.ap (Force.ap (Force.ap t l) k) o) (by omega)

theorem Box.grow (b : Box Γ U h) (r : h ≤ d) : Box Γ U d :=
  ⟨b.eqs,Force.pad b.ok r,b.paid.trans r⟩

private theorem orMember (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (a : Pf Γ (orF (.eq w x) (.eq w y)) 0) :
    Pf Γ (.mem w U) (h+25) := by
  have pay := b.paid
  have move {v : Fin n} (t : Pf Γ (.mem v U) h) :
      Pf (.eq w v :: Γ) (.mem w U) (h+1) := by
    have E := b.eqs.push (.eq w v)
    exact Force.pad (Force.ap (E.mem (E.symm (get (d:=0) List.mem_cons_self)) (E.refl U))
      (extra _ t)) (by omega)
  exact Force.pad (Order.orCases a (move l) (move k) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

def smallPair (U x y z : Fin n) := rel (doubleton x y z) U id

theorem doubleRead (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (m : Pf Γ (.mem z U) h) :
    Reading Γ (doubleton x y z) (smallPair U x y z) 32 (h+96) := by
  let P := HF.Formula.mem 0 z.succ
  let Q := orF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  let G := HF.Formula.mem 0 U.succ
  let W := andF (P.imp Q) (Q.imp P)
  let R := HF.Formula.all (G.imp W)
  let D := HF.Formula.all W
  change Reading Γ D R 32 (h+96)
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,?_,?_⟩
  · have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have u : Pf ((D :: Γ).map (rename Fin.succ)) W 2 :=
      t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    exact (extra G u).impI.allI.impI.enlarge (of_decide_eq_true rfl) (by omega)
  · let Λ := (R :: Γ).map (rename Fin.succ)
    have t : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have u : Pf Λ (G.imp W) 2 := t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have i (A : HF.Formula (n+1)) : Force.extend Fin.succ Γ (A :: Λ) :=
      fun _ hv => .tail _ (.tail _ (List.mem_map_of_mem hv))
    have p : Pf (P :: Λ) G (h+30) :=
      (b.map (i P)).below (carry (i P) m) (get List.mem_cons_self)
    have q : Pf (Q :: Λ) G (h+25) :=
      orMember (x:=x.succ) (y:=y.succ) (w:=0) (b.map (i Q)) (carry (i Q) l)
        (carry (i Q) k) (get List.mem_cons_self)
    have a := Force.ap ((Force.ap (extra P u) p).left (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have c := Force.ap ((Force.ap (extra Q u) q).right (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have a' : Pf Λ (P.imp Q) (h+60) := a.impI.enlarge (of_decide_eq_true rfl) (by omega)
    have c' : Pf Λ (Q.imp P) (h+60) := c.impI.enlarge (of_decide_eq_true rfl) (by omega)
    have w := a'.andI c' (of_decide_eq_true rfl)
    exact w.allI.impI.enlarge (of_decide_eq_true rfl) (by omega)

def askAt (U : Fin n) (a : HF.Formula (n+1)) : HF.Formula n :=
  .imp (.all (.imp (.mem 0 U.succ) (.imp a .bot))) .bot

theorem freshAt {A : HF.Formula (n+1)} {Ξ : List (HF.Formula (n+1))}
    (a : Pf Ξ (.mem 0 U.succ) d) (t : Pf Ξ A h) (s : depth A ≤ 96) :
    Pf Ξ (rename Fin.succ (askAt U A)) (max d h+8) := by
  let G := HF.Formula.mem 0 U.succ
  let Z := HF.Formula.all (G.imp (A.imp .bot))
  have o : Pf [Z] Z 0 := get List.mem_cons_self
  have r : Pf (rename Fin.succ Z :: Ξ) (G.imp (A.imp .bot)) 2 := by
    apply (o.fresh.enlarge _ le_rfl).weaken
    · intro p i
      obtain rfl := List.mem_singleton.mp i
      exact List.mem_cons_self
    · simp only [price,K,G,depth]; omega
  have w := Force.ap (Force.ap r (extra _ a)) (extra _ t)
  apply w.impI.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename,Z,G]; omega

theorem openAt {A : HF.Formula (n+1)} (f : Pf Γ (askAt U A) d)
    (b : Pf (A :: .mem 0 U.succ :: Γ.map (rename Fin.succ)) (rename Fin.succ v) h)
    (s : depth A ≤ 96) (r : depth v ≤ 96) : Pf Γ v (max d h+48) := by
  let Ω := v.imp .bot :: Γ
  let Ξ := A :: HF.Formula.mem 0 U.succ :: Ω.map (rename Fin.succ)
  have lifted : Pf Ξ ((rename Fin.succ v).imp .bot) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have body : Pf Ξ (rename Fin.succ v) h := by
    apply b.weaken
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons_self
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ ht))
  have no := (lifted.mp body).impI.impI.allI (Δ := Ω)
  have bad := (extra (v.imp .bot) f).mp no
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,depth]; omega

theorem combine {P Q A B : HF.Formula n} (d : depth P ≤ 64) (e : depth Q ≤ 64)
    (s : depth A ≤ 64) (r : depth B ≤ 64) (x : Pf Γ (P.imp A) h)
    (y : Pf Γ (Q.imp B) h) : Pf Γ ((andF P Q).imp (andF A B)) (h+52) := by
  let Z := andF P Q
  have t : Pf (Z :: Γ) (andF P Q) 0 := get List.mem_cons_self
  have k : price (andF P Q) ≤ K := by simp only [price,K,depth_and]; omega
  have l := Force.ap (extra Z x) (t.left k)
  have u := Force.ap (extra Z y) (t.right k)
  have a := l.andI u (by simp only [price,K,depth_and]; omega)
  apply a.impI.enlarge _ (by omega)
  simp only [price,K,depth,depth_and,Z]; omega

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedBox

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrdered
section


/-! # Relativization of an ordered pair in a closed room -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (closedF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
variable {x y z w : Fin n}

open private Line.rename_comp from Hub.ClassCost
variable {s t : Fin n}

def parts (x y z s t : Fin n) :=
  andF (doubleton x x s) (andF (doubleton x y t) (doubleton s t z))

def partsAt (U x y z s t : Fin n) :=
  andF (smallPair U x x s) (andF (smallPair U x y t) (smallPair U s t z))

private theorem inside (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mz : Pf Γ (.mem z U) h) (ms : Pf Γ (.mem s U) h) (mt : Pf Γ (.mem t U) h) :
    Reading Γ (parts x y z s t) (partsAt U x y z s t) 64 (h+200) := by
  have l := doubleRead b mx mx ms
  have m := doubleRead b mx my mt
  have r := doubleRead b ms mt mz
  have v := combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) m.read r.read
  have w := combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) m.write r.write
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,?_,?_⟩
  · exact combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Force.pad l.read (by omega)) v
  · exact combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Force.pad l.write (by omega)) w

set_option maxHeartbeats 840000 in
theorem ordRead (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mz : Pf Γ (.mem z U) h) :
    Reading Γ (ordered x y z) (rel (ordered x y z) U id) 64 (h+360) := by
  let A := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let B := partsAt U.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  let L := ex (ex A)
  let D := askAt U.succ B
  let R := askAt U D
  change Reading Γ L R 64 (h+360)
  have sa : depth A ≤ 48 := of_decide_eq_true rfl
  have sb : depth B ≤ 48 := of_decide_eq_true rfl
  have sl : depth L ≤ 64 := by simp only [L,depth_ex]; omega
  have sr : depth R ≤ 64 := by simp only [R,D,askAt,depth]; omega
  refine ⟨sl,sr,?_,?_⟩
  · let Λ := ex A :: (L :: Γ).map (rename Fin.succ)
    let Ξ := A :: Λ.map (rename Fin.succ)
    have i := Force.comp (added (ex A) (L :: Γ)) (added A Λ)
    have g := (b.push L).map i
    have l : Pf Ξ A 0 := get List.mem_cons_self
    have last := (l.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)
    have c : Pf Ξ (.mem z.succ.succ U.succ.succ) h := carry i (extra L mz)
    have pay := b.paid
    have ms := g.below (y:=1) c (Force.pad (g.eqs.leftMem last) (by omega))
    have mt := g.below (y:=0) c (Force.pad (g.eqs.rightMem last) (by omega))
    have q := inside (h:=h+30) (x:=x.succ.succ) (y:=y.succ.succ) (g.grow (by omega))
      (Force.pad (carry i (extra L mx)) (by omega)) (Force.pad (carry i (extra L my)) (by omega))
      (Force.pad c (by omega)) ms mt
    have t : Pf Ξ B (h+231) := Force.pad (Force.ap q.read l) (by omega)
    have v := freshAt (U:=U.succ) mt t (of_decide_eq_true rfl)
    have r : Pf Λ (ex A) 0 := get List.mem_cons_self
    have one : (1 : Fin (n+2)) = (0 : Fin (n+1)).succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by omega : 1 < n+2)
    rw [one] at ms
    have guard : Pf Ξ (rename (Fin.succ : Fin (n+1) → Fin (n+2)) (.mem 0 U.succ)) (h+30) := by
      rw [rename]
      exact ms
    have s := r.exE (q:=.mem 0 U.succ) (e:=h+30) guard
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have d := r.exE (q:=D) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have u := freshAt (U:=U) s d (of_decide_eq_true rfl)
    have f : Pf (L :: Γ) L 0 := get List.mem_cons_self
    exact (f.exE (q:=R) u (of_decide_eq_true rfl) (of_decide_eq_true rfl)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  · let Λ := D :: .mem 0 U.succ :: (R :: Γ).map (rename Fin.succ)
    let Ξ := B :: .mem 0 U.succ.succ :: Λ.map (rename Fin.succ)
    have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
      intro p h
      rw [← Line.rename_comp]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ (.tail _
        (List.mem_map_of_mem (.tail _ h))))))
    have ms : Pf Ξ (.mem 1 U.succ.succ) h := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    have mt : Pf Ξ (.mem 0 U.succ.succ) h := get (.tail _ List.mem_cons_self)
    have q := inside (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ)
      (b.map i) (carry i mx) (carry i my) (carry i mz) ms mt
    have t : Pf Ξ A (h+201) := Force.pad (Force.ap q.write (get (d:=0) List.mem_cons_self)) (by omega)
    have f : Pf Λ D 0 := get List.mem_cons_self
    have g := openAt (v:=ex A) f (t.exFresh (by rw [price,depth_ex]; unfold K; omega))
      (by omega) (by rw [depth_ex]; omega)
    have l : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have t := openAt (v:=L) l (g.exFresh (by change price L ≤ K; unfold price K; omega))
      (by simp only [D,askAt,depth]; omega) (by omega)
    apply t.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrdered

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingStart
section


/-! # The fixed part of the graph pins every proposed first head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest

variable {a : Fin 8 → Fin n}

/-- The level set at slot 7 is fixed by the common functional graph. -/
theorem fixed (h : Pf Γ (rename a anchor) d) :
    Pf Γ (.all (.imp (.mem 0 (a 7).succ) (entry (a 0).succ 0 0))) (d+168) ∧
    Pf Γ (functional (a 0)) (d+168) := by
  have b := Given.mk h
    ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have v := Given.right (Given.split u)
  have z := Given.right (Given.split (Given.left (Given.split v)))
  have w := Given.right (Given.split (Given.right (Given.split v)))
  exact ⟨pad (Given.pf z) (by omega), Given.pf (Given.left (Given.split w))⟩

private theorem acts (v : Pf Γ (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) d)
    (h : Pf Γ (functional e) d) (hp : Pf Γ (.mem p A) 0) (u : Pf Γ (entry e p y) 0) :
    Pf Γ (.eq p y) (d+8) := by
  have f := Hit.mk h (show depth (functional e) ≤ 430 from of_decide_eq_true rfl)
  have a := Hit.mk v (show depth (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) ≤ 430
    from of_decide_eq_true rfl)
  have b : Hit Γ ((HF.Formula.mem p A).imp (entry e p p)) (d+2) := a.atSlot p
  have c : Hit Γ ((entry e p p).imp ((entry e p y).imp (.eq p y))) (d+6) :=
    ((f.atSlot p).atSlot p).atSlot y
  exact pad ((c.ap (b.ap hp).pf).ap u).pf (by omega)

private theorem subst (eq : EqEnv Γ) (h : Pf Γ (.eq p y) (d+176))
    (t₀ : Pf Γ (entry W t p) 0) : Pf Γ (entry W t y) (d+534) := by
  let P : HF.Formula 3 := entry 0 1 2
  have a : depth P = 24 := rfl
  have b : Pf Γ ((entry W t p).imp (entry W t y)) (d+176+69+12*depth P) := by
    apply eq.substitute P (a.le.trans (by decide)) (three W t p) (three W t y)
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i)
    · exact pad (eq.refl W) (by omega)
    · exact pad (eq.refl t) (by omega)
    · exact h
  exact pad (ap b t₀) (by rw [a]; omega)

/-- It suffices to use the whole fixed level for the initial source.
No validity proof for the initial head is required for this pin. -/
theorem start (eq : EqEnv Γ) (h : Pf Γ (rename a anchor) d) (C S c : Fin n) :
    Pf Γ (test (a 7) C S (a 0) c) (d+556) := by
  apply close (d := d+534)
  intro m Δ f i p t y hp _ _ tp py
  have b := carry i h
  rw [Line.rename_comp] at b
  obtain ⟨v,l⟩ := fixed b
  have same := acts v l (get hp) (get py)
  exact subst (eq.map i) same (get tp)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
section



/-! # One pin step by three cuts, a commuting square and a trigger bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open Order.Compose (renCut)
variable {l h : Fin n}

/-- Budget for the individual ground order calculations. -/
abbrev P := 2^220

/-- The two cuts of an earlier source and its image commute with the
common graph. A condition below the source is below its restriction. -/
structure Square (Γ : List (HF.Formula n)) (A B C S e l h : Fin n) : Prop where
  source {p a} : Pf Γ (.mem p B) 0 → Pf Γ (cutF p l a) 0 → Pf Γ (.mem a A) P
  weaker {p a r} : Pf Γ (.mem p B) 0 → Pf Γ (cutF p l a) 0 →
    Pf Γ (.mem r C) P → Pf Γ (entry S r p) P → Pf Γ (entry S r a) (P+32)
  commute {p a y b} : Pf Γ (.mem p B) 0 → Pf Γ (entry e p y) 0 →
    Pf Γ (cutF p l a) 0 → Pf Γ (cutF y h b) 0 → Pf Γ (entry e a b) P

/-- The target projection and its interaction with the two inclusions. -/
structure Projection (Γ : List (HF.Formula n)) (B C D S W e h : Fin n) : Prop where
  valid {t r} : Pf Γ (.mem t D) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (.mem r C) P
  mono {t r q c} : Pf Γ (.mem t D) 0 → Pf Γ (.mem q D) P →
    Pf Γ (entry W t q) 0 → Pf Γ (cutF t h r) 0 →
    Pf Γ (cutF q h c) P → Pf Γ (entry S r c) (P+32)
  down {t r p} : Pf Γ (.mem t D) 0 → Pf Γ (.mem p B) 0 →
    Pf Γ (entry W t p) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (entry S r p) P
  up {t r p y b} : Pf Γ (.mem t D) 0 → Pf Γ (.mem p B) 0 →
    Pf Γ (entry e p y) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (cutF y h b) 0 →
    Pf Γ ((entry S r b).imp (entry W t b)) P

/-- Specialize the projection law before the last two proofs arrive.
Both may already use the whole ground budget. The two applications
fit the allowance used by `sees` for the old pin. -/
theorem applyMono {r : Fin n}
    (law : Pf Γ ((HF.Formula.mem q D).imp ((cutF q h c).imp (entry S r c))) P)
    (v : Pf Γ (.mem q D) P) (u : Pf Γ (cutF q h c) P) :
    Pf Γ (entry S r c) (P+32) :=
  pad (ap (ap law v) u) (by decide)

/-- The conditional bound of the mixed condition, with its additional
head hypothesis still required. -/
def Trigger (Γ : List (HF.Formula n)) (B D W e q h : Fin n) :=
  ∀ {p t y b}, Pf Γ (.mem p B) 0 → Pf Γ (.mem t D) 0 →
    Pf Γ (entry W t q) 0 → Pf Γ (entry W t p) 0 → Pf Γ (entry e p y) 0 →
    Pf Γ (cutF y h b) 0 → Pf Γ ((entry W t b).imp (entry W t y)) P

/-- The old pin sees the head of each shifted condition. This part is
independent of the existence or validity of the mixed condition. -/
theorem sees {r a b : Fin n} (old : Pf Γ (test A C S e c) d)
    (sq : Square Γ A B C S e l h)
    (vp : Pf Γ (.mem p B) 0) (ep : Pf Γ (entry e p y) 0)
    (pa : Pf Γ (cutF p l a) 0) (yb : Pf Γ (cutF y h b) 0)
    (vr : Pf Γ (.mem r C) P) (rc : Pf Γ (entry S r c) (P+32))
    (rp : Pf Γ (entry S r p) P) : Pf Γ (entry S r b) (max d P+43) := by
  have more {u : HF.Formula n} (x : Pf Γ u P) := pad x (Nat.le_add_right P 32)
  exact pad (applyAt old (more (sq.source vp pa)) (more vr) rc
    (sq.weaker vp pa vr rp) (more (sq.commute vp ep pa yb))) (by omega)

theorem bound {a r b : Fin n} (old : Pf Γ (test A C S e c) d)
    (sq : Square Γ A B C S e l h) (π : Projection Γ B C D S W e h)
    (mix : Trigger Γ B D W e q h) (vq : Pf Γ (.mem q D) P)
    (qc : Pf Γ (cutF q h c) P) (vp : Pf Γ (.mem p B) 0)
    (vt : Pf Γ (.mem t D) 0) (tq : Pf Γ (entry W t q) 0)
    (tp : Pf Γ (entry W t p) 0) (ep : Pf Γ (entry e p y) 0)
    (pa : Pf Γ (cutF p l a) 0) (tr : Pf Γ (cutF t h r) 0)
    (yb : Pf Γ (cutF y h b) 0) : Pf Γ (entry W t y) (max d P+45) := by
  have x := sees old sq vp ep pa yb (π.valid vt tr) (π.mono vt vq tq tr qc) (π.down vt vp tp tr)
  exact pad (ap (mix vp vt tq tp ep yb) (ap (π.up vt vp ep tr yb) x)) (by omega)

/-- The same cuts are needed after introducing arbitrary conditions. -/
def Cuts (Γ : List (HF.Formula n)) (l : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x : Fin m, Pf Δ (ex (cutF x.succ (f l).succ 0)) P

def Rules (Γ : List (HF.Formula n)) (A B C D S W e q l h : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Square Δ (f A) (f B) (f C) (f S) (f e) (f l) (f h) ∧
    Projection Δ (f B) (f C) (f D) (f S) (f W) (f e) (f h) ∧
    Trigger Δ (f B) (f D) (f W) (f e) (f q) (f h)

private def add (Γ : List (HF.Formula n)) (x l : Fin n) :=
  cutF x.succ l.succ 0 :: Γ.map (rename Fin.succ)

private theorem added (Γ : List (HF.Formula n)) (x l : Fin n) :
    Force.extend Fin.succ Γ (add Γ x l) :=
  fun _ i => .tail _ (List.mem_map_of_mem i)

private theorem takeCut (x l : Fin n) :
    Pf (add Γ x l) (cutF x.succ l.succ 0) 0 := get List.mem_cons_self

private theorem shiftCut {x a : Fin n} (i : Force.extend f Γ Δ) (u : Pf Γ (cutF x l a) d) :
    Pf Δ (cutF (f x) (f l) (f a)) d := by
  have j := carry i u
  rw [renCut] at j
  exact j

private theorem closeCut {x : Fin n} (v : Pf Γ (ex (cutF x.succ l.succ 0)) P)
    (k : Pf (add Γ x l) (entry W.succ t.succ y.succ) d) :
    Pf Γ (entry W t y) (max P d+48) := by
  have a : depth (ex (cutF x.succ l.succ 0)) ≤ 430 := by
    have l' := dep_cut x.succ l.succ 0
    rw [depth_ex]
    omega
  exact v.exE k (SetProof.Order.room a) (SetProof.Order.room
    (show depth (entry W t y) ≤ 430 from of_decide_eq_true rfl))

private theorem shiftEntry {u v w : Fin n} (i : Force.extend f Γ Δ)
    (a : entry u v w ∈ Γ) : Pf Δ (entry (f u) (f v) (f w)) 0 :=
  get (i _ a)

private theorem shiftMem {u v : Fin n} (i : Force.extend f Γ Δ)
    (a : HF.Formula.mem u v ∈ Γ) : Pf Δ (.mem (f u) (f v)) 0 :=
  get (i _ a)

private theorem closeCosts (d : Nat) :
    max P (max P (max P (max d P+45)+48)+48)+48 ≤ max d P+189 := by omega

/-- The three cut witnesses are entirely local to the five assumptions
of the pointwise pin proof. -/
theorem step (old : Pf Γ (test A C S e c) d)
    (ord : Rules Γ A B C D S W e q l h)
    (lo : Cuts Γ l) (hi : Cuts Γ h)
    (vq : Pf Γ (.mem q D) P) (qc : Pf Γ (cutF q h c) P) :
    Pf Γ (test B D W e q) (max d P+211) := by
  apply close (d := max d P+189)
  intro m Δ f i p t y vp vt tq tp py
  have a := added Δ p (f l)
  have r := added (add Δ p (f l)) t.succ (f h).succ
  have b := added (add (add Δ p (f l)) t.succ (f h).succ) y.succ.succ (f h).succ.succ
  have j := Force.comp r b
  have k := Force.comp a j
  have u := Force.comp i k
  obtain ⟨sq,π,trig⟩ := ord u
  have vp' := shiftMem k vp
  have vt' := shiftMem k vt
  have tq' := shiftEntry k tq
  have tp' := shiftEntry k tp
  have py' := shiftEntry k py
  have pa := shiftCut j (takeCut (Γ:=Δ) p (f l))
  have tr := shiftCut b (takeCut (Γ:=add Δ p (f l)) t.succ (f h).succ)
  have yb := takeCut (Γ:=add (add Δ p (f l)) t.succ (f h).succ) y.succ.succ (f h).succ.succ
  have w := bound (move old u) sq π trig (carry u vq) (shiftCut u qc)
    vp' vt' tq' tp' py' pa tr yb
  have x := closeCut (W:=(f W).succ.succ) (t:=t.succ.succ) (y:=y.succ.succ)
    (hi (Force.comp i (Force.comp a r)) y.succ.succ) w
  have v := closeCut (W:=(f W).succ) (t:=t.succ) (y:=y.succ)
    (hi (Force.comp i a) t.succ) x
  exact pad (closeCut (W:=f W) (t:=t) (y:=y) (lo i p) v) (closeCosts d)

open Q5Bounds.Frontend.SetProof.Order.Compose
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {s u x b : Fin n}

/-- The regular stage need not be a coordinate. The level law follows
from ordinality alone, so intersection gives the same cut. -/
private theorem fromMeet (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (v : Pf Γ (level t u) 24) (m : Hit Γ (meet y u b) 0) :
    Pf Γ (cutF y t b) (2^100+200) := by
  have h := m.fresh.left.start
  have j := m.fresh.right
  let p := HF.Formula.mem 0 b.succ
  let q := SetProof.Order.Compose.belongs 0 y.succ t.succ
  have u := Force.carry (SetProof.Order.added p Γ) v
  rw [renLevel] at u
  have i := inOfMem u h.right.pf
  have l := (k.uniformAt a).push q
  rw [renUniform] at l
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have r := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [q,SetProof.Order.Compose.belongs,depth_and,depth]; omega⟩
  have w := Force.carry (SetProof.Order.added q Γ) v
  rw [renLevel] at w
  have t₀ := memOfIn l w z.right.pf
  have e := ap (SetProof.Order.extra q j.pf)
    (((done z.left.pf).leftRight (done t₀)) j.assume.size)
  have f := (((done h.left.pf).leftRight (done i)).imp.leftRight (done e).imp).all
  exact pad (f (SetProof.Order.Compose.small (dep_cut y t b))) (by decide)

private theorem fromLevel (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (v : Pf Γ (level t u) 24) (y : Fin n) :
    Goal Γ (ex (cutF y.succ t.succ 0)) (2^100+260) := by
  have i := k.intersect y u
  let Q := meet y.succ u.succ 0
  have l := Force.carry (SetProof.Order.added Q Γ) v
  have r := Force.carry (SetProof.Order.added Q Γ) a
  rw [renLevel] at l
  rw [renOrd] at r
  have c := fromMeet (k.next Q) r l i.opened
  refine i.elim (e:=2^100+212) ?_
  rw [Line.rename_ex,renCut]
  apply Goal.witness (P:=cutF y.succ.succ t.succ.succ 0) 0
  rw [renCut]
  exact done c

private theorem fromRegular {v : HF.Formula (n+1)} {d : Nat}
    (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (j : Hit Γ (ex (andF (level t.succ 0) v)) d) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) (max d (2^100+260)+48) := by
  let Q := andF (level t.succ 0) v
  have r := Force.carry (SetProof.Order.added Q Γ) a
  rw [renOrd] at r
  have d : depth (ex (cutF y.succ t.succ 0)) ≤ 430 := by
    have b := dep_cut y.succ t.succ 0
    rw [depth_ex]
    omega
  refine j.elim (e:=2^100+260) ?_ d
  rw [Line.rename_ex,renCut]
  exact fromLevel (k.next Q) r j.opened.left.pf y.succ

private theorem existsAt (k : Ground Γ) (r : Pf Γ (regularF t) 512)
    (sreg : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 512) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) P := by
  have a := Hit.mk r (SetProof.Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at a
  have ord : Pf Γ (ordinalFormula t) 1024 := pad a.left.pf (by decide)
  have b := Hit.mk sreg (SetProof.Order.Compose.small (regDepth ..))
  simp only [regularF,GraphKit.Orders.regular,Line.rename_and] at b
  have u := b.right.right.right
  rw [rename] at u
  have c := u.atSlot t
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at c
  exact pad (fromRegular k ord (c.ap lt) y) (by decide)

theorem ofRegular (k : Ground Γ) (r : Pf Γ (regularF t) 512)
    (sreg : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 512) : Cuts Γ t := by
  intro m Δ f i y
  have a := carry i r
  have b := carry i sreg
  rw [renReg] at a b
  exact existsAt (k.map i) a b (carry i lt) y

section Pair

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose (Ground)
open Q5Bounds.Q5.Lower.GraphKit
open GraphKit.Orders (regularF)
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest

variable {a : Fin 8 → Fin n}

private theorem reg {x : Fin 8} (h : Given Γ (rename a (Premise.atIndex GraphKit.Orders.both x)) d)
    (le : d + 48 ≤ 512) : Pf Γ (regularF (a x)) 512 := by
  rw [Premise.atIndex,Line.rename_comp] at h
  exact pad (Given.pf (Given.left (Given.split (Given.right (Given.split h))))) le

/-- All four cut existence facts use the immediately following
height of the original graph as an upper bound. -/
theorem four (k : Ground Γ) (h : Pf Γ (rename a anchor) 0) :
    Cuts Γ (a 1) ∧ Cuts Γ (a 2) ∧ Cuts Γ (a 3) ∧ Cuts Γ (a 5) := by
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₁ := reg (Given.left (Given.split k₁)) (by decide)
  have r₂ := reg (Given.left (Given.split k₂)) (by decide)
  have r₃ := reg (Given.left (Given.split k₃)) (by decide)
  have r₄ := reg (Given.left (Given.split k₄)) (by decide)
  have r₅ := reg (Given.left (Given.split k₅)) (by decide)
  have r₆ := reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  exact ⟨ofRegular k r₁ r₂ (pad (Given.pf (Given.left (Given.split c₁))) (by decide)),
    ofRegular k r₂ r₃ (pad (Given.pf (Given.left (Given.split c₂))) (by decide)),
    ofRegular k r₃ r₄ (pad (Given.pf (Given.left (Given.split c₃))) (by decide)),
    ofRegular k r₅ r₆ (pad (Given.pf (Given.right (Given.split c₄))) (by decide))⟩

variable {g : Fin 19 → Fin n}

def graphFields (g : Fin 19 → Fin n) := (g ∘ shiftSlots 14 5) ∘ firstEight

/-- The two exact heads at the common named conditions. Fields in
the assignment g follow the order of the matrix of the pin block. -/
structure Steps (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) (C S c : Fin n) : Prop where
  ground : Ground Γ
  graph : Pf Γ (rename (graphFields g) anchor) 0
  middle : Rules Γ (g 12) (g 0) C (g 1) S (g 2) (g 5) (g 4) (g 6) (g 8) ∨
    Pf Γ (test (g 0) (g 1) (g 2) (g 5) (g 4)) P
  last : Rules Γ (g 0) (g 3) (g 1) (g 14) (g 2) (g 15) (g 5) (g 13) (g 7) (g 10) ∨
    Pf Γ (test (g 3) (g 14) (g 15) (g 5) (g 13)) P
  vd : Pf Γ (.mem (g 4) (g 1)) P
  dc : Pf Γ (cutF (g 4) (g 8) c) P
  vq : Pf Γ (.mem (g 13) (g 14)) P
  qd : Pf Γ (cutF (g 13) (g 10) (g 4)) P

/-- Two universal pins from the fixed level, the square laws, and
the conditional trigger bounds for the two mixed conditions. -/
theorem pair (z : Steps Γ g C S c) :
    Pf Γ (test (g 0) (g 1) (g 2) (g 5) (g 4)) (P+211) ∧
    Pf Γ (test (g 3) (g 14) (g 15) (g 5) (g 13)) (P+422) := by
  obtain ⟨lo,mid,hi,top⟩ := four z.ground z.graph
  have x : Pf Γ (test (g 12) C S (g 5) c) 556 := start z.ground.equality z.graph C S c
  have d : Pf Γ (test (g 0) (g 1) (g 2) (g 5) (g 4)) (P+211) :=
    z.middle.elim (fun r => step x r lo hi z.vd z.dc) (fun r => pad r (by decide))
  exact ⟨d,z.last.elim (fun r => step d r mid top z.vq z.qd) (fun r => pad r (by decide))⟩

open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
private theorem join {u v : HF.Formula n} {a b : Nat}
    (x : Prepared.Part Γ u d a) (y : Prepared.Part Γ v d b) :
    Prepared.Part Γ (andF u v) d (max a b+24) := Prepared.both x y

open GraphKit.Orders (setF carrierF edgeF)

def carrier (x t : Fin n) := rename (two x t) (setF carrierF)
def relation (x t : Fin n) := rename (two x t) (setF edgeF)

structure Tables (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) : Prop where
  sourceB : Pf Γ (carrier (g 0) (g 7)) P
  targetD : Pf Γ (carrier (g 1) (g 10)) P
  orderD : Pf Γ (relation (g 2) (g 10)) P
  sourceE : Pf Γ (carrier (g 3) (g 9)) P

private theorem cap {m : Nat} {u : HF.Formula m} (f : Fin m → Fin n) (h : depth u ≤ 740) :
    price (rename f u) ≤ K := by
  rw [price,depth_rename]
  unfold K
  omega

theorem pinRows (z : Steps Γ g C S c) (u : Tables Γ g) :
    Pf Γ (rename g pins) (P+566) := by
  obtain ⟨x,y⟩ := pair z
  have more {w : HF.Formula n} (a : Pf Γ w P) := Prepared.one (pad a (Nat.le_add_right P 422))
  have l : Prepared.Part Γ (rename g pins) (P+422) 144 := by
    simp only [pins,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,Atomic.mapFive,
      Compose.renCut]
    exact join (more u.sourceB) (join (more u.targetD)
      (join (more u.orderD) (join (more u.sourceE)
      (join (more z.qd) (join (Prepared.one (pad x (by decide))) (Prepared.one y))))))
  exact l (cap g (pinsDepth.trans (by decide)))

end Pair

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBase
section


/-! # Specializing a saved universal deduction after a change of parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

namespace Saved
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ρ : Fin k → Fin n} {p q : HF.Formula k}

/-- Keep the formula separate from its assignment through all specializations. -/
structure At (Γ : List (HF.Formula n)) (ρ : Fin k → Fin n) (p : HF.Formula k)
    (d : Nat) : Prop where
  pf : Pf Γ (rename ρ p) d
  size : depth p ≤ 560

private theorem room {p : HF.Formula k} (h : depth p ≤ 560) : price p ≤ K := by
  unfold price K
  omega

theorem At.map {f : Fin n → Fin m} (a : At Γ ρ p d) (i : Force.extend f Γ Δ) :
    At Δ (f ∘ ρ) p d := by
  refine ⟨?_,a.size⟩
  rw [← Line.rename_comp]
  exact carry i a.pf

theorem At.inst {b : HF.Formula (k+1)} (a : At Γ ρ (.all b) d) (i : Fin n) :
    At Γ (Fin.cases i ρ) b (d+2) := by
  refine ⟨a.pf.specialise i (room a.size),?_⟩
  have r := a.size
  rw [depth] at r
  omega

theorem At.split (a : At Γ ρ (andF p q) d) :
    At Γ ρ p (d+24) ∧ At Γ ρ q (d+24) := by
  have h := a.pf
  have cap : price (rename ρ (andF p q)) ≤ K := by
    rw [price,depth_rename]
    exact room a.size
  rw [Line.rename_and] at h cap
  have b := a.size
  rw [depth_and] at b
  exact ⟨⟨h.left cap,by omega⟩,⟨h.right cap,by omega⟩⟩

theorem At.read {j : Nat} {σ : Fin j → Fin k} {u : HF.Formula j}
    (a : At Γ ρ (rename σ u) d) : At Γ (ρ ∘ σ) u d := by
  have b := a.size
  rw [depth_rename] at b
  refine ⟨?_,b⟩
  rw [← Line.rename_comp]
  exact a.pf

theorem At.left (a : At Γ ρ (andF p q) d) : At Γ ρ p (d+24) := a.split.1
theorem At.right (a : At Γ ρ (andF p q) d) : At Γ ρ q (d+24) := a.split.2

theorem At.raise {e : Nat} (a : At Γ ρ p d) (b : d ≤ e) : At Γ ρ p e :=
  ⟨pad a.pf b,a.size⟩

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyLaws
section


/-! # The eight universal laws for one mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open GraphKit.Orders (cutF)
namespace Saved
/- All eight formulas share the ten free slots A, B, C, D, S, W, e, q, l, h.
In monoF the validity and cut of x come last since they can cost P each. -/

/-- Bind p, a in that order. -/
def sourceF : HF.Formula 10 :=
  .all <| .all <|
    .imp (.mem 1 3) <|
    .imp (cutF 1 10 0) <|
    .mem 0 2

/-- Bind p, a, r in that order. -/
def weakerF : HF.Formula 10 :=
  .all <| .all <| .all <|
    .imp (.mem 2 4) <|
    .imp (cutF 2 11 1) <|
    .imp (.mem 0 5) <|
    .imp (entry 7 0 2) <|
    entry 7 0 1

/-- Bind p, a, y, b in that order. -/
def commuteF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 5) <|
    .imp (entry 10 3 1) <|
    .imp (cutF 3 12 2) <|
    .imp (cutF 1 13 0) <|
    entry 10 2 0

/-- Bind t, r in that order. -/
def validF : HF.Formula 10 :=
  .all <| .all <|
    .imp (.mem 1 5) <|
    .imp (cutF 1 11 0) <|
    .mem 0 4

/-- Bind t, r, x, c in that order. -/
def monoF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 7) <|
    .imp (entry 9 3 1) <|
    .imp (cutF 3 13 2) <|
    .imp (.mem 1 7) <|
    .imp (cutF 1 13 0) <|
    entry 8 2 0

/-- Bind t, r, p in that order. -/
def downF : HF.Formula 10 :=
  .all <| .all <| .all <|
    .imp (.mem 2 6) <|
    .imp (.mem 0 4) <|
    .imp (entry 8 2 0) <|
    .imp (cutF 2 12 1) <|
    entry 7 1 0

/-- Bind t, r, p, y, b in that order. -/
def upF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <| .all <|
    .imp (.mem 4 8) <|
    .imp (.mem 2 6) <|
    .imp (entry 11 2 1) <|
    .imp (cutF 4 14 3) <|
    .imp (cutF 1 14 0) <|
    .imp (entry 9 3 0) <|
    entry 10 4 0

/-- Bind p, t, y, b in that order. -/
def triggerF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 5) <|
    .imp (.mem 2 7) <|
    .imp (entry 9 2 11) <|
    .imp (entry 9 2 3) <|
    .imp (entry 10 3 1) <|
    .imp (cutF 1 13 0) <|
    .imp (entry 9 2 0) <|
    entry 9 2 1

def laws : HF.Formula 10 :=
  andF sourceF <| andF weakerF <| andF commuteF <| andF validF <|
    andF monoF <| andF downF <| andF upF triggerF

private theorem depBoth {n d k : Nat} {p q : HF.Formula n} (a : depth p ≤ d)
    (b : depth q ≤ k) : depth (andF p q) ≤ max d (k+1)+2 := by
  rw [depth_and]
  exact Nat.add_le_add_right (max_le_max a (Nat.add_le_add_right b 1)) 2

private theorem depImp {n d k : Nat} {p q : HF.Formula n} (a : depth p ≤ d)
    (b : depth q ≤ k) : depth (p.imp q) ≤ max d k+1 :=
  Nat.add_le_add_right (max_le_max a b) 1

private theorem depAll {n d : Nat} {p : HF.Formula (n+1)} (a : depth p ≤ d) :
    depth (.all p) ≤ d+1 := Nat.add_le_add_right a 1

private theorem mem {n : Nat} (x y : Fin n) : depth (.mem x y) ≤ 0 := le_rfl
private theorem depEntry {n : Nat} (x y z : Fin n) : depth (entry x y z) ≤ 24 := le_rfl

theorem lawsDepth : depth laws ≤ 120 := by
  have source : depth sourceF ≤ 90 := by
    refine le_trans (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (mem _ _))))) ?_
    decide
  have weaker : depth weakerF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))) ?_
    decide
  have commute : depth commuteF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _))))))))) ?_
    decide
  have valid : depth validF ≤ 90 := by
    refine le_trans (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (mem _ _))))) ?_
    decide
  have mono : depth monoF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _)))))))))) ?_
    decide
  have down : depth downF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _)))))))) ?_
    decide
  have up : depth upF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))))))) ?_
    decide
  have trigger : depth triggerF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (depEntry _ _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))))))) ?_
    decide
  exact (depBoth source (depBoth weaker (depBoth commute (depBoth valid (depBoth mono (depBoth down (depBoth up trigger))))))).trans (by decide)

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyRules
section


/-! # Applying the eight laws at arbitrary condition and cut slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open GraphKit.Orders (cutF)
open Order.Compose (renCut)
open Pin (P)
namespace Saved
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 10 → Fin n}

theorem square (a : At Γ f sourceF 512) (b : At Γ f weakerF 512)
    (c : At Γ f commuteF 512) :
    Pin.Square Γ (f 0) (f 1) (f 2) (f 4) (f 6) (f 8) (f 9) := by
  constructor
  · intro p r vp pr
    unfold sourceF at a
    have h := ((a.inst p).inst r).pf
    simp only [rename,renCut] at h
    exact pad (ap (ap h vp) pr) (by decide)
  · intro p x r vp px vr rp
    unfold weakerF at b
    have h := (((b.inst p).inst x).inst r).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vp) px) vr) rp) (by decide)
  · intro p x y z vp py px yz
    unfold commuteF at c
    have h := ((((c.inst p).inst x).inst y).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vp) py) px) yz) (by decide)

theorem projection (a : At Γ f validF 512) (b : At Γ f monoF 512)
    (c : At Γ f downF 512) (d : At Γ f upF 512) :
    Pin.Projection Γ (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 9) := by
  constructor
  · intro t r vt tr
    unfold validF at a
    have h := ((a.inst t).inst r).pf
    simp only [rename,renCut] at h
    exact pad (ap (ap h vt) tr) (by decide)
  · intro t r x z vt vx tx tr xz
    unfold monoF at b
    have h := ((((b.inst t).inst r).inst x).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact Pin.applyMono (pad (ap (ap (ap h vt) tx) tr) (by decide)) vx xz
  · intro t r p vt vp tp tr
    unfold downF at c
    have h := (((c.inst t).inst r).inst p).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vt) vp) tp) tr) (by decide)
  · intro t r p y z vt vp py tr yz
    unfold upF at d
    have h := (((((d.inst t).inst r).inst p).inst y).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap (ap h vt) vp) py) tr) yz) (by decide)

theorem trigger (a : At Γ f triggerF 512) :
    Pin.Trigger Γ (f 1) (f 3) (f 5) (f 6) (f 7) (f 9) := by
  intro p t y b vp vt tq tp py yb
  unfold triggerF at a
  have h := ((((a.inst p).inst t).inst y).inst b).pf
  simp only [rename,renCut,Order.renameEntry] at h
  exact pad (ap (ap (ap (ap (ap (ap h vp) vt) tq) tp) py) yb) (by decide)

/-- A single proof in the original scope supplies both the order
projections and the conditional trigger in every extended scope. -/
theorem rules (h : At Γ f laws 256) :
    Pin.Rules Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) := by
  intro m Δ σ i
  have w := h.map i
  unfold laws at w
  obtain ⟨a,w⟩ := w.split
  obtain ⟨b,w⟩ := w.split
  obtain ⟨c,w⟩ := w.split
  obtain ⟨d,w⟩ := w.split
  obtain ⟨e,w⟩ := w.split
  obtain ⟨g,w⟩ := w.split
  obtain ⟨j,k⟩ := w.split
  exact ⟨square (a.raise (by decide)) (b.raise (by decide)) (c.raise (by decide)),
    projection (d.raise (by decide)) (e.raise (by decide)) (g.raise (by decide))
      (j.raise (by decide)), trigger (k.raise (by decide))⟩

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyRules
