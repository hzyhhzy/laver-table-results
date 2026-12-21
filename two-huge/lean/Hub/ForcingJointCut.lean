import Hub.ForcingJointSetup
import Hub.ForcingMeasureRegistryMap
import Hub.ForcingRetainedSetup
import Hub.GraphRank
import Hub.GraphNameSet
import Q5Bounds.Choice.AtomicConstruction
import Hub.CodeForcedFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointCut
section




/-! # Existence and validity of the cut from slot 11 to slot 9 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared.Bearing.HeadSite
open Measure.Pinned (joint)
open Force (T)
open GraphKit.Orders (relationF dep_relation dep_step dep_cut)
variable {α : Fin 19 → Fin n} {j : Fin n}

open Prepared.Bearing
open GraphKit.Orders (edgeF carrierF setF)
open Measure.Pinned (sourceSite targetSite)

open private renameId from Hub.CodeSetBlock

private theorem withCarriers (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    {X : HF.Formula n}
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      PinBuild.CutData Δ (α 3) (α 14) (α 9) (α 11) →
      Pf Δ (.mem (α 9) (α 11)) 512 → Pf Δ (.mem x (α 14)) 0 → Pf Δ X d) :
    Pf Γ X (T+48+d) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := Pin.carrier (α 3) (α 9)
  let E := Pin.carrier (α 14) (α 11)
  let V := HF.Formula.mem x (α 14)
  let Ξ := V :: E :: D :: C :: B :: A :: Γ
  have h : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))
  have a : Pf Γ A 896 := by
    have t := carry i (heights Ω).1
    rw [renReg] at t
    exact t
  have b : Pf Γ B 896 := by
    have t := carry i (heights Ω).2.1
    rw [renReg] at t
    exact t
  have l : Pf Γ D T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have r : Pf Γ E (T+48) := by
    have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
    rw [Measure.Pinned.renBinary] at t
    exact t
  have k : PinBuild.CutData Ξ (α 3) (α 14) (α 9) (α 11) :=
    ⟨(atSetup Ω).ground.map (Force.comp i h),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self)),get (.tail _ List.mem_cons_self)⟩
  apply (body h k (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)).supplyAll le_rfl
  intro u hu
  simp only [Ξ,List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | h'
  · exact pad vq (by decide)
  · exact r
  · exact pad l (by decide)
  · exact pad (carry i (heights Ω).2.2) (by decide)
  · exact pad b (by decide)
  · exact pad a (by decide)
  · exact get h'

theorem cutAt (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T) :
    Pf Γ (ex (cutF x.succ (α 9).succ 0)) (T+48+2^220) := by
  apply withCarriers i vq
  intro Δ _ k low _
  exact Pin.ofRegular k.ground k.reg k.big low (Force.sameContext Δ) x

theorem validCutAt (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (.mem c (α 3)) (2*T) := by
  apply pad (d:=T+48+(24+(2^100+2311))) _ (by decide)
  apply withCarriers i vq
  intro Δ j k _ h
  let P := cutF x (α 9) c
  have z := k.map (push Δ P)
  have b := z.point (extra P h) (get (u:=P) List.mem_cons_self)
  exact b.inlineProof (cut.weaken (by
    intro u hu
    have t := j u hu
    rwa [renameId] at t))

open Measure.Pinned (linked atImages actionAt backwardGraph)
open private Line.Ground.depth_bound from Hub.ClassCost

/-- The site supplies the carrier, cut validity and the joint refinement.
It remains to evaluate the two signed formulas on the linked arguments. -/
theorem backwardCut {k h l : Nat} {R S : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ)
    (info : SiteInfo (setupTheory (insert Ω)))
    (early : Force.Laws Γ (sourceSite α R S))
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ (Force.N a)) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : max (2^245+218) (k+185) + 7 ≤ h)
    (yes : Pf Γ (Force.tr (targetSite α) x τ a) h) :
    Pf Γ (Force.tr (sourceSite α R S) c σ a) (h+122) := by
  let V := HF.Formula.mem c (α 3)
  let j := push Γ V
  have signed := actionAt i R S room (a:=Force.N a)
    (by simp only [depth]; omega) sets
  have big : 2*T ≤ h := by unfold T; omega
  have meet := liftAt i S desc vq cut
  have o := Force.comp i j
  have use : Pf (V :: Γ) (Force.tr (sourceSite α R S) c σ a) (h+119) :=
    backwardGraph (α:=α) (Ω:=insert Ω) (q:=x) (σ:=σ) (τ:=τ) (c:=c)
      o info R S (early.map j) (extra V vq) (extra V qp) (get List.mem_cons_self)
      (pad (extra V meet) (le_max_left _ _)) (pad (extra V signed) (le_max_right _ _))
      sm cost big (extra V yes)
  apply ((validCutAt i vq cut).cut use).enlarge _ (by omega)
  have d : depth (Force.tr (sourceSite α R S) c σ a) ≤ 86 + 4 * depth a :=
    Line.Ground.depth_bound a c (α 3) R S σ
  simp only [price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder
section


/-! # Reading and writing an order from its two descriptions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Order.spec from Hub.CodeSetOrderPairs
open private Order.putBody from Hub.CodeSetOrderPairs

theorem writeAt {D s p q : Fin n} (edge : Pf Γ (Order.describes edgeF D s) 0)
    (h : pairLaw n ∈ Γ) (pq : Pf Γ (relationF s p q) d)
    (qq : Pf Γ (relationF s q q) d) : Pf Γ (entry D p q) (max d 512 + 256) := by
  let uv := VonNeumannArithmetic.ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have e := Force.carry (added uv Γ) edge
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at e
  have e' : Pf Δ (Order.describes edgeF D.succ s.succ) 128 := pad e (by decide)
  have law := (Order.spec e' 0 dep_edge).2
  rw [renameEdge] at law
  have ev := ap law (Order.putBody ord pp vv)
  have w := ord.andI ev (of_decide_eq_true rfl)
  have z := w.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs h p q).exE (q:=entry D p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem diagonalAt {C s p : Fin n} (desc : Pf Γ (Order.describes carrierF C s) 0)
    (v : Pf Γ (.mem p C) 0) : Pf Γ (relationF s p p) 155 := by
  have r : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have e := (Order.spec (pad desc (by decide)) p r).1
  rw [renameCarrier] at e
  exact ap e v

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedPreorder
section


/-! # The earlier order is a preorder at the slots of the head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open Prepared Prepared.Bearing
open Measure.Pinned (sourceSite)
open private readEntry from Hub.ForcingJointSetup

private theorem chainAt {s u q p v : Fin n} (l : Steps Ω) (a : Order.Inputs Ω Γ v)
    (reg : Pf Γ (regularF s) 4483) (r : Pf Γ (relationF s u q) (2^230+147))
    (b : Pf Γ (relationF s q q) 155) (c : Pf Γ (relationF s q p) (2^230+147)) :
    Pf Γ (relationF s u p) (2^232) := by
  let A := relationF s u q
  let B := relationF s q q
  let C := relationF s q p
  have z := l.chain (x:=u) (y:=q) (z:=p) (((a.push A).push B).push C)
    (extra C (extra B (extra A reg)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((z.inlineProof (extra B (extra A c))).inlineProof (extra A b)).inlineProof r)
    (by decide)

private theorem orderAtHead (i : Force.extend α (head Ω) Γ)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.OrderAt Γ (sourceSite α R S) := by
  have pair : Order.pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  constructor
  · intro p
    let P := HF.Formula.mem p (α 3)
    have d := diagonalAt (p:=p) (extra P car) (get List.mem_cons_self)
    exact (writeAt (extra P desc) (.tail _ pair) d d).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro p q u
    let Ξ := entry R q p :: entry R u q :: .mem u (α 3) :: .mem q (α 3) :: .mem p (α 3) :: Γ
    have j : Force.extend id Γ Ξ :=
      Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k)))))
    have keep : ∀ X ∈ Γ, X ∈ Ξ := fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))
    have k := Force.comp i j
    have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
    have w := inputAt k
    have y := desc.weaken keep
    have d := car.weaken keep
    have uq := readEntry (d:=u) (c:=q) h w y (get (.tail _ List.mem_cons_self))
    have qp := readEntry (d:=q) (c:=p) h w y (get List.mem_cons_self)
    have qq := diagonalAt (p:=q) d (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have pp := diagonalAt (p:=p) d (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    have reg := carry k (heights Ω).1
    rw [renReg] at reg
    have up := chainAt (earlySteps Ω) w (pad reg (by decide)) uq qq qp
    have z := writeAt y (keep _ pair) up (pad pp (by decide))
    apply z.impI.impI.impI.impI.impI.enlarge _ (by decide)
    have e (x y : Fin n) : depth (entry R x y) = 24 := rfl
    simp only [price,K,depth,e]
    decide

/-- No terminal-stage premise is used at the early height. -/
theorem earlyPreorder (i : Force.extend α (head Ω) Γ)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.Preorder Γ (sourceSite α R S) := by
  refine ⟨orderAtHead i car desc S, ?_⟩
  intro m Δ f j
  have u := carry j car
  have v := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u v
  exact orderAtHead (R:=f R) (Force.comp i j) u v (f S)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedPreorder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut
section


/-! # Equality expansion and the forcing laws at arbitrary site slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open Force (Pf Site valid K pad)
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)} {w : Site n}

/-- The three Collection instances can be used after any change of slots.
The two freshly bound arguments are the bounding domain and the family. -/
theorem Sets.expansionAt (sets : Sets Ω) (a : Instances Ω) (base : Closed Γ Ω)
    (w : Site n) : EqLogic.Expansion Γ w := by
  intro m Δ f j p x y
  let v := w.map f
  let Ξ := withDomain Δ v x y
  have i : Force.extend Fin.succ Δ Ξ := liftBind
  have i' : Force.extend Fin.succ Ξ (withFamily Δ v x y) := liftBind
  have k := Force.comp i i'
  have h := base.map j
  have e := sets.env h
  have bound := allBounded e (h _ sets.pairing) (sets.unions h) v x y
  have add : Adjoin (withFamily Δ v x y) (v.map (Fin.succ ∘ Fin.succ)) 0
      p.succ.succ x.succ.succ y.succ.succ := by
    refine adjoinWith (h.map k) (decode (e.map k)) sets.pairing ?_ _ _ _ _ _
    intro m' Δ' g l v' L k'
    exact pad (sets.filtered ((h.map k).map l) v' L k') (by decide)
  have r := Equation.reverse (p:=p) (pad bound (by decide)) (instances (h.map i) a _ _) add
  have u := Equation.forward Δ v p x y
  have lo := EqLogic.eqDepth v p x y
  have hi := bothDepth v p x y
  have pair := u.andI r (by simp only [price,depth_and,backwards,depth,K]; omega)
  apply (pair.weaken (Θ:=valid v p :: Δ) fun _ t => .tail _ t).impI.enlarge _ (by decide)
  simp only [price,depth_and,backwards,depth,K,valid]; omega

theorem lawsAt (o : Force.Preorder Γ w) (e : EqLogic.Expansion Γ w) : Force.Laws Γ w := by
  intro m Δ f j
  have t := o.map j
  have a : EqLogic.Expansion Δ (w.map f) := e.map j
  constructor
  · intro p
    exact pad (t.refl p) (by decide)
  · intro p q u
    exact pad (t.trans p q u) (by decide)
  · intro r b atom p q σ
    cases atom with
    | eq i k => exact pad (EqLogic.persist t a p q (σ i) (σ k)) (by decide)
    | mem i k => exact pad (memDownAt t p q (σ i) (σ k)) (by decide)
  · intro r b atom p σ
    cases atom with
    | eq i k => exact pad (EqLogic.regular t a (memberLaw t) p (σ i) (σ k)) (by decide)
    | mem i k => exact pad (memRegularAt t p (σ i) (σ k)) (by decide)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # Negative transport using only the two signed readings and the ordinary setup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open Prepared Prepared.Bearing
open Measure.Pinned (linked atImages sourceSite targetSite)
open GraphKit.Orders (cutF)
open Atoms.Equation (Instances Sets)
open private Line.Ground.depth_bound from Hub.ClassCost

theorem collectionAtHead (a : Instances Ω) : Instances (insert Ω) :=
  ⟨.tail _ (.tail _ a.inner), .tail _ (.tail _ a.middle), .tail _ (.tail _ a.outer)⟩

theorem earlyLaws (i : Force.extend α (head Ω) Γ) (col : Instances Ω)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.Laws Γ (sourceSite α R S) := by
  have data := graphInputs (collectionAtHead col)
  have sets : Sets (setupTheory (insert Ω)) :=
    ⟨inputEquality _,inputPairing _,data.union,data.filter⟩
  intro m Δ f j
  exact Atoms.Equation.lawsAt (earlyPreorder i car desc S)
    (sets.expansionAt data.instances ((headClosed _).map i) _) j

private theorem linkedPush {E : Force.Site n} {e : Fin n} {u : HF.Formula (n+2)}
    (X : HF.Formula n) (a : Pf (linked Γ E e) u d) : Pf (linked (X :: Γ) E e) u d := by
  apply a.weaken
  intro v hv
  rcases List.mem_cons.mp hv with rfl | ht
  · exact List.mem_cons_self
  rcases List.mem_cons.mp ht with rfl | ht
  · exact .tail _ List.mem_cons_self
  exact .tail _ (.tail _ (.tail _ ht))

private theorem closeTwo {A B G : HF.Formula n} {h : Nat}
    (p : depth A ≤ 430) (q : depth B ≤ 430) (u : depth G ≤ 86+4*2^220)
    (r : T+48 ≤ h) (a : Pf Γ A T) (b : Pf Γ B (T+48))
    (z : Pf (B :: A :: Γ) G (h+122)) : Pf Γ G (h+128) := by
  apply (a.cut ((extra A b).cut z)).enlarge _ (by omega)
  simp only [price,K,depth]
  omega

/-- Discharge the two order descriptions once around the whole negative proof. -/
theorem backwardOfImages {k h l : Nat} {S x c : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ) (col : Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ (Force.N a)) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : max (2^245+218) (k+185) + 7 ≤ h)
    (yes : Pf Γ (Force.tr (targetSite α) x τ a) h) :
    Pf Γ (Force.tr (sourceSite α R S) c σ a) (h+128) := by
  let A := Order.describes carrierF (α 3) (α 9)
  let B := Order.describes edgeF R (α 9)
  have car : Pf Γ A T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have j : Force.extend α (head Ω) (B :: A :: Γ) :=
    fun _ m => .tail _ (.tail _ (i _ m))
  have lws : Force.Laws (B :: A :: Γ) (sourceSite α R S) :=
    earlyLaws (R:=R) j col (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) S
  have use := backwardCut (R:=R) (S:=S) (x:=x) (c:=c) (σ:=σ) (τ:=τ) (a:=a)
    j (setupSite (collectionAtHead col)) lws (get List.mem_cons_self)
    (extra B (extra A vq)) (extra B (extra A qp)) (extra B (extra A cut))
    (linkedPush B (linkedPush A sets)) sm room cost (extra B (extra A yes))
  have p : depth A ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have q : depth B ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have u : depth (Force.tr (sourceSite α R S) c σ a) ≤ 86 + 4 * depth a :=
    Line.Ground.depth_bound a c (α 3) R S σ
  exact closeTwo p q (u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 86))
    (by omega) car desc use

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair
section



/-! # Turning the two room computations into signed forcing readings -/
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

open private twoMore from Hub.ForcingBearingPin

variable {F : Site n} {V Z W e q : Fin n} {a' : HF.Formula r} {σ τ : Fin r → Fin n}

def test (E : Site n) (U X Y p : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  rel (GraphKit.Table.run a) U (args E X Y p σ)

def value (u v : HF.Formula n) := andF (u.imp v) (v.imp u)

def result (E F : Site n) (U X Y V Z W e p q : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  andF (entry e.succ.succ 1 0)
    (andF (value (rename twoMore (test E U X Y p σ a)) (.mem E.carrier.succ.succ 1))
      (value (rename twoMore (test F V Z W q τ a)) (.mem F.carrier.succ.succ 0)))

def computation (E F : Site n) (U X Y V Z W e p q : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  ex (ex (result E F U X Y V Z W e p q σ τ a))

private theorem compose (s : depth u ≤ 2^240) (t : depth a ≤ 2^240)
    (x : Pf Γ (u.imp v) h) (y : Pf Γ (v.imp a) d) : Pf Γ (u.imp a) (max h d+4) := by
  have i : ∀ z ∈ Γ, z ∈ u :: Γ := fun _ l => .tail _ l
  have z := Force.ap (y.weaken i) (Force.ap (x.weaken i) (get (d:=0) List.mem_cons_self))
  apply z.impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

variable {Δ' : List (HF.Formula (n+2))}

private theorem transfer (x : Reading Γ u v k h) (sm : k ≤ 2^240)
    (i : Force.extend twoMore Γ Δ') (z : Fin (n+2)) (p : Fin n)
    (t : Pf Δ' (value (rename twoMore v) (.mem (twoMore p) z)) 48) :
    Pf Δ' (value (rename twoMore u) (.mem (twoMore p) z)) (max h 72+28) := by
  have a := x.left.trans sm
  have b := x.right.trans sm
  have cost : price (value (rename twoMore v) (.mem (twoMore p) z)) ≤ K := by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega
  have l := compose (u:=rename twoMore u) (v:=rename twoMore v) (a:=.mem (twoMore p) z)
    ((depth_rename ..).le.trans a) (Nat.zero_le _)
    (carry i x.read) (t.left cost)
  have r := compose (u:=.mem (twoMore p) z) (v:=rename twoMore v) (a:=rename twoMore u)
    (Nat.zero_le _) ((depth_rename ..).le.trans a)
    (t.right cost) (carry i x.write)
  apply Force.pad (l.andI r _) (by omega)
  simp only [price,K,depth_and,depth,depth_rename]; omega

private theorem both {u v u' v' : HF.Formula n} (x : Reading Γ u v k h)
    (y : Reading Γ u' v' k h) (sm : k ≤ 2^240) (e p q : Fin n)
    (i : Force.extend twoMore Γ Δ')
    (t : Pf Δ' (andF (entry (twoMore e) 1 0)
      (andF (value (rename twoMore v) (.mem (twoMore p) 1))
        (value (rename twoMore v') (.mem (twoMore q) 0)))) 0) :
    Pf Δ' (andF (entry (twoMore e) 1 0)
      (andF (value (rename twoMore u) (.mem (twoMore p) 1))
        (value (rename twoMore u') (.mem (twoMore q) 0)))) (max h 72+76) := by
  have a := x.left.trans sm
  have b := x.right.trans sm
  have c := y.left.trans sm
  have d := y.right.trans sm
  have fe : depth (entry (twoMore e) 1 0) = 24 := rfl
  have out := t.left (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega)
  have pair := t.right (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega)
  have l := transfer x sm i 1 p (pair.left (by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega))
  have r := transfer y sm i 0 q (pair.right (by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega))
  have z := l.andI r (by simp only [price,K,value,depth_and,depth,depth_rename]; omega)
  exact Force.pad (out.andI z (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega))
    (by omega)

private theorem exMap {A B : HF.Formula (n+2)} (a : depth A ≤ 2^244)
    (b : depth B ≤ 2^244) (t : Pf Γ (ex (ex A)) d)
    (go : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend twoMore Γ Δ →
      Pf Δ A 0 → Pf Δ B h) : Pf Γ (ex (ex B)) (max d h + 120) := by
  let Λ := ex A :: Γ.map (rename Fin.succ)
  have i := Order.added (ex A) Γ
  have j := Order.added A Λ
  have y := go (Force.comp i j) (get List.mem_cons_self)
  have y' := y.exFresh (by simp only [price,depth_ex,K]; omega)
  have w : Pf Λ (ex A) 0 := get List.mem_cons_self
  have z := w.exE (q:=ex B) y' (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,depth_ex]; omega)
  have z' := z.exFresh (by simp only [price,K,depth_ex]; omega)
  exact Force.pad (t.exE (q:=ex (ex B)) z' (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,depth_ex]; omega)) (by omega)

theorem evaluatedFrom (sm : depth a' ≤ 2^220+1) (paid : 2 ≤ h)
    (g : Room Γ E U X Y h) (g' : Room Γ F V Z W h)
    (vp : Pf Γ (valid E p) (T+709)) (vq : Pf Γ (valid F q) (T+709))
    (ls : ∀ i, Pf Γ (named E (σ i)) (T+709)) (lt : ∀ i, Pf Γ (named F (τ i)) (T+709))
    (z : Pf Γ (computation E F U X Y V Z W e p q σ τ a') d) :
    Pf Γ (evaluated E F e p q σ τ a') (max d (max (h+30*depth a') 72+76)+120) := by
  have l := readRun paid a' sm σ g vp ls
  have r := readRun paid a' sm τ g' vq lt
  have low : 128+5*depth a' ≤ 2^240 := by omega
  refine exMap (A:=result E F U X Y V Z W e p q σ τ a')
    (B:=readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore p) (twoMore q)
      1 0 (twoMore ∘ σ) (twoMore ∘ τ) a') (h:=max (h+30*depth a') 72+76) ?_ ?_ z ?_
  · have a := l.right
    have b := r.right
    have fe : depth (entry e.succ.succ 1 0) = 24 := rfl
    simp only [result,value,test,depth_and,depth,depth_rename,fe]; omega
  · exact (readingsDepth ..).trans (by omega)
  · intro Δ i t
    have p' := both l r low e E.carrier F.carrier i t
    simp only [tr,Line.Ground.renameTranslate] at p'
    exact p'

open Order.Compose.Joint.Ordinals (head backwardOfImages)
open GraphKit
open GraphKit.Orders (cutF edgeF)
open private Line.rename_comp from Hub.ClassCost
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {R S : Fin n}
    {W₁ U₁ X₁ Y₁ Z₁ V₁ : Fin (n+2)}

/-- The only tuple hypotheses are source liveness and the actual entry
of every variable. The target guards follow by the membership clause. -/
theorem images (i : Force.extend α (head Ω) Γ)
    (sn : Pf Γ (binary NameTests.nameSet S (α 9)) projected)
    (live : ∀ j, Pf Γ (.mem (σ j) S) T)
    (links : ∀ j, Pf Γ (entry (α 5) (σ j) (τ j)) T)
    (sm : depth a' ≤ 2^220+1) (paid : 2 ≤ h)
    (g : Room (linked Γ (sourceSite α R S) (α 5))
      ((sourceSite α R S).map twoMore) U₁ X₁ Y₁ h)
    (g' : Room (linked Γ (sourceSite α R S) (α 5))
      ((targetSite α).map twoMore) V₁ Z₁ W₁ h)
    (z : Pf (linked Γ (sourceSite α R S) (α 5))
      (computation ((sourceSite α R S).map twoMore) ((targetSite α).map twoMore)
        U₁ X₁ Y₁ V₁ Z₁ W₁ (twoMore (α 5)) 1 0 (twoMore ∘ σ) (twoMore ∘ τ) a') d) :
    Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a')
      (max d (max (h+30*depth a') 72+76)+120) := by
  let Ξ := linked Γ (sourceSite α R S) (α 5)
  have l : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have k := Force.comp i l
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((registryAt _).map k).member dy (carrierImage k) vd
  exact evaluatedFrom (E:=(sourceSite α R S).map twoMore) (F:=(targetSite α).map twoMore)
    (e:=twoMore (α 5)) (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ)
    sm paid g g' (Force.pad vd (by decide)) vy (fun j => Force.pad (carry l (live j)) (by decide))
    (fun j => carry l (namedAt i sn (links j) (live j))) z

/-- Both evaluations take place in the linked scope, before the negative
forcing premise is tried at any particular refinement. -/
theorem backwardOfRooms {c x : Fin n} {j : Nat} (i : Force.extend α (head Ω) Γ)
    (sn : Pf Γ (binary NameTests.nameSet S (α 9)) projected)
    (live : ∀ j, Pf Γ (.mem (σ j) S) T)
    (links : ∀ j, Pf Γ (entry (α 5) (σ j) (τ j)) T)
    (sm : depth a' ≤ 2^220) (paid : 2 ≤ h)
    (g : Room (linked Γ (sourceSite α R S) (α 5))
      ((sourceSite α R S).map twoMore) U₁ X₁ Y₁ h)
    (g' : Room (linked Γ (sourceSite α R S) (α 5))
      ((targetSite α).map twoMore) V₁ Z₁ W₁ h)
    (z : Pf (linked Γ (sourceSite α R S) (α 5))
      (computation ((sourceSite α R S).map twoMore) ((targetSite α).map twoMore)
        U₁ X₁ Y₁ V₁ Z₁ W₁ (twoMore (α 5)) 1 0 (twoMore ∘ σ) (twoMore ∘ τ) (Force.N a')) d)
    (col : Atoms.Equation.Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (valid (targetSite α) x) T)
    (qp : Pf Γ (edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (width : T+635 ≤ k)
    (space : max d (max (h+30*depth (Force.N a')) 72+76)+120 ≤ k)
    (cost : max (2^245+218) (k+185) + 7 ≤ j)
    (yes : Pf Γ (tr (targetSite α) x τ a') j) :
    Pf Γ (tr (sourceSite α R S) c σ a') (j+128) := by
  have o := images (R:=R) (a':=Force.N a') i sn live links
    (by simp only [depth]; omega) paid g g' z
  exact backwardOfImages (S:=S) (σ:=σ) (τ:=τ) (a:=a') i col desc vq qp cut
    (Force.pad o space) sm width cost yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair

-- BEGIN Q5Bounds.Q5.Lower.GraphAtomic
section




/-!
# Fixed cost of the actual atomic forcing tables

The only occurrence of the atomic predicate in the defining test is
under a renaming. Compute the extra depth once for an arbitrary input,
so the kernel never has to reduce a renamed forcing formula.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 Q5Bounds.Choice.SetForcing

theorem specF_depth (φ : HF.Formula 5) : depth (specF φ) = max 30 (depth φ) + 10 := by
  have code : depth (hasF 3 2 1 0 : HF.Formula 7) = 30 := by decide +kernel
  simp only [specF,Superhuge.both,depth,depth_and,depth_rename,code,Nat.zero_max]
  omega

theorem equal_depth : depth (specF atomic.equal) = 82 := by
  rw [specF_depth,show depth atomic.equal = 72 by decide +kernel]
  decide

theorem member_depth : depth (specF atomic.member) = 96 := by
  rw [specF_depth,show depth atomic.member = 86 by decide +kernel]
  decide

end Q5Bounds.Q5.Lower.GraphKit.Table
end
-- END Q5Bounds.Q5.Lower.GraphAtomic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedTable
section



/-! # Reading both atomic tests from the literal four-argument tables -/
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

open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (specF specF_depth hasF)
open private Line.rename_comp Line.rename_and from Hub.ClassCost


def spec (φ : HF.Formula 5) (E : Site n) (X : Fin n) :=
  rename (Fin.cases X (three E.carrier E.order E.names)) (specF φ)

theorem renameSpec (f : Fin n → Fin m) (φ : HF.Formula 5) (E : Site n) (X : Fin n) :
    rename f (spec φ E X) = spec φ (E.map f) (f X) := by
  rw [spec,spec,Line.rename_comp]
  congr 1
  exact funext (Fin.cases rfl (fun i => congrFun (SetArithmetic.three_map ..) i))

private theorem atOne {ρ : Fin m → Fin n} {v : Fin (m+1)} {A : HF.Formula (m+1)}
    (t : Pf Γ (rename ρ (.all (.imp (.mem 0 v) A))) h)
    (s : depth (.all (.imp (.mem 0 v) A)) ≤ 100)
    (p : Fin n) (pay : T+709 ≤ h)
    (vp : Pf Γ (.mem p (Fin.cases p ρ v)) (T+709)) :
    Pf Γ (rename (Fin.cases p ρ) A) (h+3) := by
  have g := t.specialise p (by unfold price K; omega)
  rw [rename] at g
  exact Force.pad (Force.ap g vp) (by omega)

private theorem atSpec {φ : HF.Formula 5} {x y : Fin n} (s : depth φ ≤ 86)
    (t : Pf Γ (spec φ E X) h) (pay : T+709 ≤ h)
    (vp : Pf Γ (valid E p) (T+709)) (vx : Pf Γ (named E x) (T+709))
    (vy : Pf Γ (named E y) (T+709)) :
    Pf Γ (Superhuge.both (hasF X p x y) (rename (five p x y E.carrier E.order) φ)) (h+9) := by
  have b : depth (specF φ) ≤ 100 := by rw [specF_depth]; omega
  unfold spec specF at t
  have l := atOne t b p pay vp
  simp only [specF,depth] at b
  have u := atOne l (by simp only [depth]; omega) x (by omega) vx
  have v := atOne u (by simp only [depth]; omega) y (by omega) vy
  simp only [Superhuge.both,Line.rename_and,rename,Line.rename_comp,mapFive] at v
  exact v

private theorem tableRead {φ : HF.Formula 5} {x y : Fin n} (s : depth φ ≤ 86)
    (t : Pf Γ (spec φ E X) h) (pay : T+709 ≤ h)
    (vp : Pf Γ (valid E p) (T+709)) (vx : Pf Γ (named E x) (T+709))
    (vy : Pf Γ (named E y) (T+709))
    (abs : Reading Γ (hasF X p x y) (rel (hasF X p x y) U id) 128 h) :
    Reading Γ (rename (five p x y E.carrier E.order) φ) (rel (hasF X p x y) U id) 128 (h+37) := by
  have z := atSpec s t pay vp vx vy
  unfold Superhuge.both at z
  have a : depth (rename (five p x y E.carrier E.order) φ) ≤ 86 := (depth_rename ..).le.trans s
  have c : depth (hasF X p x y) = 30 := rfl
  have m : price (Superhuge.both (hasF X p x y) (rename (five p x y E.carrier E.order) φ)) ≤ K := by
    simp only [price,K,Superhuge.both,depth_and,depth,c]; omega
  have l := compose (a.trans (by decide)) (abs.right.trans (by decide)) (z.right m) abs.read
  have r := compose (abs.right.trans (by decide)) (a.trans (by decide)) abs.write (z.left m)
  exact ⟨a.trans (by decide),abs.right,Force.pad l (by omega),Force.pad r (by omega)⟩

/-- The two tables need only absolute lookup, with no forcing relation
in the absoluteness hypotheses. -/
structure Lookups (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) : Prop where
  condition (p : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (.mem p U) h
  name (p : Fin n) : Pf Γ (named E p) (T+709) → Pf Γ (.mem p U) h
  order (p q : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (valid E q) (T+709) →
    Reading Γ (edge E q p) (rel (entry E.order q p) U id) 128 h
  triple (z : Fin n) : z = X ∨ z = Y → ∀ (p x y : Fin n),
    Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (hasF z p x y) (rel (hasF z p x y) U id) 128 h

theorem fromTables (pay : T+709 ≤ h)
    (eq : Pf Γ (spec atomic.equal E X) h) (mem : Pf Γ (spec atomic.member E Y) h)
    (look : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Lookups Δ (E.map f) (f U) (f X) (f Y) h) :
    Room Γ E U X Y (h+37) := by
  intro m Δ f j
  have e := carry j eq
  have b := carry j mem
  rw [renameSpec] at e b
  have w := look j
  refine ⟨fun p l => Force.pad (w.condition p l) (by omega), fun x l => Force.pad (w.name x l) (by omega),
    fun p q l r => (w.order p q l r).grow le_rfl (by omega), ?_, ?_⟩
  · intro p x y vp vx vy
    have s : depth atomic.equal ≤ 86 := by
      have t := GraphKit.Table.equal_depth
      rw [specF_depth] at t
      omega
    exact tableRead s e pay vp vx vy (w.triple _ (Or.inl rfl) p x y vp vx vy)
  · intro p x y vp vx vy
    have s : depth atomic.member ≤ 86 := by
      have t := GraphKit.Table.member_depth
      rw [specF_depth] at t
      omega
    exact tableRead s b pay vp vx vy (w.triple _ (Or.inr rfl) p x y vp vx vy)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedLookup
section




/-! # Entries and table lookups in a closed room -/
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

open GraphKit.Table (hasF)
open Q5Bounds.Choice.SetForcing (atomic)
variable {g t : Fin n}

private theorem convertAt {A B : HF.Formula (n+1)} (U : Fin n)
    (s : depth A ≤ 64) (r : depth B ≤ 64)
    (l : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ A 0 → Pf Δ (.mem 0 U.succ) h ∧ Pf Δ B h)
    (b : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (.mem 0 U.succ) 0 → Pf Δ B 0 → Pf Δ A h) :
    Reading Γ (ex A) (askAt U B) 96 (h+64) := by
  refine ⟨by rw [depth_ex]; omega,by simp only [askAt,depth]; omega,?_,?_⟩
  · let Ξ := A :: (ex A :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ Ξ := fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
    have f := l i (get List.mem_cons_self)
    have t := freshAt (U:=U) f.1 f.2 (by omega)
    have z : Pf (ex A :: Γ) (ex A) 0 := get List.mem_cons_self
    have u := z.exE (q:=askAt U B) t (by simp only [price,K,depth_ex]; omega)
      (by simp only [price,K,askAt,depth]; omega)
    apply u.impI.enlarge _ (by omega)
    simp only [price,K,depth_ex,askAt,depth]; omega
  · let Ξ := B :: .mem 0 U.succ :: (askAt U B :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ Ξ :=
      fun _ m => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
    have f := b i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have t := f.exFresh (by simp only [price,K,depth_ex]; omega)
    have z : Pf (askAt U B :: Γ) (askAt U B) 0 := get List.mem_cons_self
    have u := openAt (v:=ex A) z t (by omega) (by rw [depth_ex]; omega)
    apply u.impI.enlarge _ (by omega)
    simp only [price,K,depth_ex,askAt,depth]; omega

private theorem relBody (U : Fin n) (P Q : HF.Formula (n+1)) :
    rel (ex (andF P Q)) U id = askAt U (andF (rel P U.succ id) (rel Q U.succ id)) := by
  have i : (Fin.cases 0 (Fin.succ ∘ id) : Fin (n+1) → Fin (n+1)) = id :=
    funext (Fin.cases rfl fun _ => rfl)
  change rel (.imp (.all (.imp (andF P Q) .bot)) .bot) U id = _
  rw [rel,rel,rel,i]
  rfl

theorem entryRead (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mg : Pf Γ (.mem g U) h) :
    Reading Γ (entry g x y) (rel (entry g x y) U id) 96 (h+500) := by
  let P := ordered x.succ y.succ 0
  let Q := rel P U.succ id
  let M := HF.Formula.mem 0 g.succ
  have pay := b.paid
  change Reading Γ (ex (andF P M)) (rel (ex (andF P M)) U id) 96 (h+500)
  rw [relBody]
  have a0 : depth (andF P M) ≤ 64 := of_decide_eq_true rfl
  have a1 : depth (andF Q M) ≤ 64 := by
    have l := Measure.relDepth P U.succ id
    have l' : depth P = 19 := rfl
    simp only [depth_and,M,Q,depth]
    omega
  have c0 : price (andF P M) ≤ K := by unfold price K; omega
  have c1 : price (andF Q M) ≤ K := by unfold price K; omega
  refine convertAt (Γ:=Γ) (A:=andF P M) (B:=andF Q M) (h:=h+436) U
    a0 a1 ?_ ?_
  · intro Δ j a
    have k := b.map j
    have m : Pf Δ M 24 := a.right c0
    have o : Pf Δ P 24 := a.left c0
    have v := k.below (x:=g.succ) (y:=0) (carry j mg) (Force.pad m (by omega))
    have t := ordRead (x:=x.succ) (y:=y.succ) (h:=h+30)
      (k.grow (by omega)) (Force.pad (carry j mx) (by omega)) (Force.pad (carry j my) (by omega)) v
    have q : Pf Δ Q (h+391) := Force.pad (Force.ap t.read o) (by omega)
    exact ⟨Force.pad v (by omega),Force.pad (q.andI m c1) (by omega)⟩
  · intro Δ j v a
    have m : Pf Δ M 24 := a.right c1
    have o : Pf Δ Q 24 := a.left c1
    have t := ordRead (x:=x.succ) (y:=y.succ) (z:=0) (b.map j)
      (carry j mx) (carry j my) (Force.pad v (by omega))
    have q : Pf Δ P (h+361) := Force.pad (Force.ap t.write o) (by omega)
    exact Force.pad (q.andI m c0) (by omega)

theorem hasRead (b : Box Γ U h) (mp : Pf Γ (.mem p U) h)
    (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mt : Pf Γ (.mem t U) h) :
    Reading Γ (hasF t p x y) (rel (hasF t p x y) U id) 96 (h+680) := by
  let P := ordered p.succ x.succ 0
  let Q := entry t.succ 0 y.succ
  let P' := rel P U.succ id
  let Q' := rel Q U.succ id
  have pay := b.paid
  change Reading Γ (ex (andF P Q)) (rel (ex (andF P Q)) U id) 96 (h+680)
  rw [relBody]
  have a0 : depth (andF P Q) ≤ 64 := of_decide_eq_true rfl
  have a1 : depth (andF P' Q') ≤ 64 := by
    have l := Measure.relDepth P U.succ id
    have l' : depth P = 19 := rfl
    have m := Measure.relDepth Q U.succ id
    have m' : depth Q = 24 := rfl
    simp only [depth_and,P',Q']
    omega
  have c0 : price (andF P Q) ≤ K := by unfold price K; omega
  have c1 : price (andF P' Q') ≤ K := by unfold price K; omega
  refine convertAt (Γ:=Γ) (A:=andF P Q) (B:=andF P' Q') (h:=h+616) U
    a0 a1 ?_ ?_
  · intro Δ j a
    have k := b.map j
    have o : Pf Δ P 24 := a.left c0
    have m : Pf Δ Q 24 := a.right c0
    have v := k.pair (x:=p.succ) (y:=x.succ) (z:=0) (carry j mp) (carry j mx) o
    have r := ordRead (x:=p.succ) (y:=x.succ) (h:=h+33)
      (k.grow (by omega)) (Force.pad (carry j mp) (by omega)) (Force.pad (carry j mx) (by omega)) v
    have s := entryRead (y:=y.succ) (g:=t.succ) (h:=h+33)
      (k.grow (by omega)) v (Force.pad (carry j my) (by omega)) (Force.pad (carry j mt) (by omega))
    have f : Pf Δ P' (h+394) := Force.pad (Force.ap r.read o) (by omega)
    have g : Pf Δ Q' (h+534) := Force.pad (Force.ap s.read m) (by omega)
    exact ⟨Force.pad v (by omega),Force.pad (f.andI g c1) (by omega)⟩
  · intro Δ j v a
    have o : Pf Δ P' 24 := a.left c1
    have m : Pf Δ Q' 24 := a.right c1
    have r := ordRead (x:=p.succ) (y:=x.succ) (z:=0)
      (b.map j) (carry j mp) (carry j mx) (Force.pad v (by omega))
    have s := entryRead (x:=0) (y:=y.succ) (g:=t.succ)
      (b.map j) (Force.pad v (by omega)) (carry j my) (carry j mt)
    have f : Pf Δ P (h+361) := Force.pad (Force.ap r.write o) (by omega)
    have g : Pf Δ Q (h+501) := Force.pad (Force.ap s.write m) (by omega)
    exact Force.pad (f.andI g c0) (by omega)

private theorem localLookups (b : Box Γ U h) (pay : T+709 ≤ h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h) :
    Lookups Γ E U X Y (h+710) := by
  have cond (p) (v : Pf Γ (valid E p) (T+709)) := b.below c (Force.pad v pay)
  have name (x) (v : Pf Γ (named E x) (T+709)) := b.below s (Force.pad v pay)
  refine ⟨fun p v => Force.pad (cond p v) (by omega),fun x v => Force.pad (name x v) (by omega),?_,?_⟩
  · intro p q vp vq
    exact (entryRead (h:=h+30) (b.grow (by omega)) (cond q vq) (cond p vp) (Force.pad d (by omega))).grow
      (by decide) (by omega)
  · intro z i p x y vp vx vy
    have v : Pf Γ (.mem z U) h := i.elim (fun t => t.symm ▸ l) (fun t => t.symm ▸ r)
    exact (hasRead (h:=h+30) (b.grow (by omega)) (cond p vp) (name x vx) (name y vy)
      (Force.pad v (by omega))).grow (by decide) (by omega)

/-- Guarded room evaluation uses only closure, membership in the room and
the registered table definitions at the slots of the respective site. -/
theorem roomOfBox (b : Box Γ U h) (pay : T+709 ≤ h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h)
    (e : Pf Γ (spec atomic.equal E X) h) (m : Pf Γ (spec atomic.member E Y) h) :
    Room Γ E U X Y (h+747) := by
  intro n' Δ f i
  refine fromTables (U:=U) (h:=h+710) (by omega) (Force.pad e (by omega)) (Force.pad m (by omega)) ?_ i
  intro m' Λ g j
  exact localLookups (E:=E.map g) (X:=g X) (Y:=g Y) (b.map j) pay
    (carry j c) (carry j d) (carry j s) (carry j l) (carry j r)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedBits
section


/-! # Choosing a branch at the depth of the operation and table tests -/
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

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (extra)
open Force (N)

private theorem orLeft (s : depth a ≤ 512) (t : depth b ≤ 512) (l : Pf Γ a h) :
    Pf Γ (orF a b) (h+16) := by
  have f : Pf (N a :: Γ) (N a) 0 := get List.mem_cons_self
  have r := extra (N b) (Force.ap f (extra _ l))
  apply r.impI.classical.impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

private theorem orRight (s : depth a ≤ 512) (t : depth b ≤ 512) (l : Pf Γ b h) :
    Pf Γ (orF a b) (h+16) := by
  apply (extra (N a) l).impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

private theorem reject (s : depth a ≤ 512) (_t : depth b ≤ 512)
    (x : Pf Γ (orF a b) h) (j : Pf Γ (N b) h) : Pf Γ a (h+12) := by
  have z : Pf (N a :: Γ) (N a) 0 := get List.mem_cons_self
  have p := Force.ap (extra _ j) (Force.ap (extra _ x) z)
  apply p.impI.classical.enlarge _ (by omega)
  simp only [price,K,depth]; omega

def flag (i : Fin n) : Bool → HF.Formula n
  | false => empty i
  | true => N (empty i)

def fork (i : Fin n) (p q : HF.Formula n) :=
  orF (andF (empty i) p) (andF (N (empty i)) q)

theorem flagDepth (i : Fin n) (j : Bool) : depth (flag i j) ≤ 4 := by
  cases j <;> exact of_decide_eq_true rfl

theorem forkDepth (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) :
    depth (fork i a b) ≤ 490 := by
  have x : depth (empty i) = 2 := rfl
  change depth ((N (andF (empty i) a)).imp (andF (N (empty i)) b)) ≤ 490
  simp only [N,depth_and,depth,x]; omega

theorem putBit (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) (j : Bool)
    (f : Pf Γ (flag i j) h) (u : Pf Γ (if j then b else a) h) :
    Pf Γ (fork i a b) (h+40) := by
  have r : depth (empty i) = 2 := rfl
  have l : depth (andF (empty i) a) ≤ 512 := by rw [depth_and,r]; omega
  have k : depth (andF (N (empty i)) b) ≤ 512 := by
    simp only [N,depth,depth_and,r]; omega
  cases j with
  | false =>
    have h := (show Pf Γ (empty i) _ from f).andI (show Pf Γ a _ from u)
      (by unfold price K; omega)
    exact Force.pad (orLeft l k h) (by omega)
  | true =>
    have h := (show Pf Γ (N (empty i)) _ from f).andI (show Pf Γ b _ from u)
      (by unfold price K; omega)
    exact Force.pad (orRight l k h) (by omega)

theorem getBit (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) (j : Bool)
    (f : Pf Γ (flag i j) h) (u : Pf Γ (fork i a b) h) :
    Pf Γ (if j then b else a) (h+64) := by
  let A := andF (empty i) a
  let B := andF (N (empty i)) b
  have r : depth (empty i) = 2 := rfl
  have l : depth A ≤ 512 := by unfold A; rw [depth_and,r]; omega
  have k : depth B ≤ 512 := by simp only [B,N,depth,depth_and,r]; omega
  have la : price A ≤ K := by unfold price K; omega
  have lb : price B ≤ K := by unfold price K; omega
  cases j with
  | false =>
    have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have d : Pf Γ (N B) (h+27) := by
      apply (Force.ap (z.left lb) (extra B f)).impI.enlarge _ (by omega)
      simp only [price,K,depth]; omega
    have c := reject l k (Force.pad u (by omega : h ≤ h+27)) d
    exact Force.pad (c.right la) (by omega)
  | true =>
    have z : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have d : Pf Γ (N A) (h+27) := by
      apply (Force.ap (extra A f) (z.left la)).impI.enlarge _ (by omega)
      simp only [price,K,depth]; omega
    have c : Pf Γ B (h+28) := Force.pad (Force.ap u d) (by omega)
    exact Force.pad (c.right lb) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedBits

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedBranch
section


/-! # A single tagged move with one designated bit -/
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

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Source.Forcing.Realize (branch)
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open private twoMore from Hub.ForcingBearingPin
variable {P Q : HF.Formula 4} {i t : Fin n}

def payload (P : HF.Formula 4) (x y z w : Fin n) :=
  rename (NameTests.four x y z w) P

theorem renPayload (P : HF.Formula 4) (f : Fin n → Fin m) (x y z w : Fin n) :
    rename f (payload P x y z w) = payload P (f x) (f y) (f z) (f w) := by
  rw [payload,payload,Line.rename_comp,Source.Forcing.Realize.four_map]

def tagBody (P Q : HF.Formula 4) (i x t y z w : Fin n) :=
  andF (ordered i x t) (fork i (payload P x y z w) (payload Q x y z w))

theorem renBody (f : Fin n → Fin m) (P Q : HF.Formula 4) (i x t y z w : Fin n) :
    rename f (tagBody P Q i x t y z w) = tagBody P Q (f i) (f x) (f t) (f y) (f z) (f w) := by
  simp only [tagBody,fork,orF,LaverWA0.VonNeumannArithmetic.neg,Line.rename_and,rename,renPayload]
  rfl

theorem branchBody (P Q : HF.Formula 4) (t y z w : Fin n) :
    payload (Source.Forcing.Realize.branch P Q) t y z w = ex (ex
      (tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w))) := by
  simp only [payload,Source.Forcing.Realize.branch,Line.rename_ex,Line.rename_and,orF,LaverWA0.VonNeumannArithmetic.neg,rename,
    Line.rename_comp,Source.Forcing.Realize.four_map,tagBody,fork]
  rfl

private theorem bodyDepth (s : depth P ≤ 470) (r : depth Q ≤ 470) :
    depth (tagBody P Q i x t y z w) ≤ 500 := by
  have k := forkDepth i (show depth (payload P x y z w) ≤ 470 from (depth_rename ..).le.trans s)
    (show depth (payload Q x y z w) ≤ 470 from (depth_rename ..).le.trans r)
  have a : depth (ordered i x t) = 19 := rfl
  rw [tagBody,depth_and]
  omega

theorem pack (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool)
    (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (p : Pf Γ (payload (if j then Q else P) x y z w) h) :
    Pf Γ (payload (Source.Forcing.Realize.branch P Q) t y z w) (h+88) := by
  have q : Pf Γ (if j then payload Q x y z w else payload P x y z w) h := by
    cases j <;> exact p
  have a := putBit (a:=payload P x y z w) (b:=payload Q x y z w) i ((depth_rename ..).le.trans s) ((depth_rename ..).le.trans r) j l q
  have d : depth (tagBody P Q i x t y z w) ≤ 500 := bodyDepth s r
  have g : Pf Γ (tagBody P Q i x t y z w) (h+64) := by
    exact Force.pad (o.andI a (show price (tagBody P Q i x t y z w) ≤ K by unfold price K; omega))
      (by omega)
  rw [branchBody]
  have u : depth (tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w)) ≤ 500 :=
    bodyDepth s r
  refine Deriv.exI i ?_ (by simp only [price,K,depth_ex]; omega)
  rw [Line.rename_ex,renBody]
  refine Deriv.exI x ?_ ?_
  · rw [renBody]
    exact g
  rw [price,depth_ex]
  exact Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (bodyDepth s r) 3)) 24)
    (by decide)

private theorem readBody {i' : Fin n} (s : depth P ≤ 470) (r : depth Q ≤ 470)
    (j : Bool) (d : EqEnv Γ) (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (body : Pf Γ (tagBody P Q i' x' t y z w) 0) :
    Pf Γ (payload (if j then Q else P) x y z w) (h+8192) := by
  let A := ordered i x t
  let B := ordered i' x' t
  let Ξ := B :: A :: Γ
  have f := (d.push A).push B
  have eq := f.injective (x:=i) (y:=x) (w:=t) (u:=i') (v:=x')
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have iEq := f.substitute (flag 0 j : HF.Formula 1) ((flagDepth ..).trans (by decide))
    (fun _ => i) (fun _ => i') (fun _ => eq.1)
  have iL : Pf Ξ ((flag i j).imp (flag i' j)) (496+69+12*depth (flag (0:Fin 1) j)) := by
    cases j <;> exact iEq
  have m := Force.ap iL (extra B (extra A l))
  have bound := flagDepth (0 : Fin 1) j
  have il : Pf Ξ (flag i' j) (h+620) := Force.pad m (by omega)
  have c : price (tagBody P Q i' x' t y z w) ≤ K := by
    have g : depth (tagBody P Q i' x' t y z w) ≤ 500 := bodyDepth s r
    unfold price K; omega
  unfold tagBody at body
  have v := extra B (extra A (body.right c))
  let S := if j then Q else P
  have sd : depth S ≤ 470 := by unfold S; split <;> assumption
  have z' : Pf Ξ (payload S x' y z w) (h+684) := by
    have z' := getBit (a:=payload P x' y z w) (b:=payload Q x' y z w)
      i' ((depth_rename ..).le.trans s) ((depth_rename ..).le.trans r) j il
      (Force.pad v (by omega))
    unfold S
    cases j <;> exact z'
  have pass := f.substitute S (sd.trans (by decide))
    (NameTests.four x' y z w) (NameTests.four x y z w) (d:=501) (by
      refine Fin.cases (f.symm eq.2) (fun k => ?_)
      exact Force.pad (f.refl (three y z w k)) (by decide))
  have q := Force.ap pass z'
  apply (o.cut ((extra A (body.left c)).cut q)).enlarge _ (by omega)
  have da : depth A = 19 := rfl
  have db : depth B = 19 := rfl
  unfold A at da
  unfold B at db
  simp only [price,K,depth,depth_rename]
  omega

theorem unpack (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool)
    (d : EqEnv Γ) (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (a : Pf Γ (payload (Source.Forcing.Realize.branch P Q) t y z w) h) :
    Pf Γ (payload (if j then Q else P) x y z w) (h+8288) := by
  rw [branchBody] at a
  let A := tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w)
  let Λ := ex A :: Γ.map (rename Fin.succ)
  let Ξ := A :: Λ.map (rename Fin.succ)
  have u := Force.comp (added (ex A) Γ) (added A Λ)
  have lf : Pf Ξ (flag (twoMore i) j) h := by cases j <;> exact carry u l
  have z' := readBody s r j (d.map u) lf
    (show Pf Ξ (ordered (twoMore i) (twoMore x) (twoMore t)) h from carry u o)
    (show Pf Ξ A 0 from get List.mem_cons_self)
  let S := if j then Q else P
  have goal : Pf Ξ (rename Fin.succ (rename Fin.succ (payload S x y z w))) (h+8192) := by
    rw [renPayload,renPayload]
    exact z'
  have f : Pf Λ (ex A) 0 := get List.mem_cons_self
  have sb : depth A ≤ 500 := bodyDepth s r
  have sk : depth S ≤ 470 := by unfold S; split <;> assumption
  have c := f.exE (q:=rename Fin.succ (payload S x y z w)) goal
    (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,payload,depth_rename]; omega)
  have q : Pf Γ (ex (ex A)) h := a
  exact Force.pad (q.exE (q:=payload S x y z w) c
    (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,payload,depth_rename]; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedBranch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves
section


/-! # The two remaining move arities of the signed graph -/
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

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {e x y z w x' y' z' w' H H' V : Fin n}

open private Clause.keep Clause.slot Clause.moveLaw Clause.block Clause.each
  from Hub.LogicCost
open private capacity from Hub.ForcingBearingPin

private def links3 (e x y z x' y' z' : Fin n) :=
  andF (entry e x x') (andF (entry e y y') (andF (entry e z z') emptyTail))

private def links4 (e x y z w x' y' z' w' : Fin n) :=
  andF (entry e x x') (links3 e y z w y' z' w')

private def tri (P : HF.Formula 3) (x y z : Fin n) :=
  rename (three x y z) P

private theorem renTri (P : HF.Formula 3) (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (tri P x y z) = tri P (f x) (f y) (f z) := by
  rw [tri,tri,Line.rename_comp,SetArithmetic.three_map]

private theorem threeExact (P : HF.Formula 3) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.all (.all (.imp (links3 6 3 4 5 0 1 2)
        (Superhuge.both (tri P 3 4 5) (tri P 0 1 2)))))))) := by
  have a : Clause.keep (k:=4) 3 ∘ Clause.slot (k:=1) 3 =
      three (3 : Fin 7) 4 5 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  have b : Clause.slot (k:=4) 3 = three (0 : Fin 7) 1 2 := funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  simp only [Clause.law,Clause.moveLaw,Clause.block,Clause.each,a,b]
  rfl

private theorem fourExact (P : HF.Formula 4) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.all (.all (.all (.all
        (.imp (links4 8 4 5 6 7 0 1 2 3)
          (Superhuge.both (payload P 4 5 6 7) (payload P 0 1 2 3)))))))))) := by
  have a : Clause.keep (k:=5) 4 ∘ Clause.slot (k:=1) 4 =
      NameTests.four (4 : Fin 9) 5 6 7 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have b : Clause.slot (k:=5) 4 = NameTests.four (0 : Fin 9) 1 2 3 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  simp only [Clause.law,Clause.moveLaw,Clause.block,Clause.each,a,b]
  rfl

private theorem entryDepth (e x y : Fin n) : depth (entry e x y) = 24 := rfl

private theorem join3 (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (pay : 2 ≤ h) :
    Pf Γ (links3 e x y z x' y' z') (h+72) := by
  have a := k.andI (emptyProof Γ) (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)
  have b := j.andI a (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)
  exact Force.pad (l.andI b (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)) (by omega)

private theorem sendTri {P : HF.Formula 3} (g : Registry Γ e)
    (u : Clause.move P ∈ tests.clauses) (s : depth P ≤ 470) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (p : Pf Γ (tri P x y z) h) :
    Pf Γ (tri P x' y' z') (h+98) := by
  have a := g.read _ u
  rw [registered,threeExact] at a
  have b : depth (Clause.law (.move P)) ≤ 525 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*3)) 40)
  rw [threeExact] at b
  have t := a.specialise z (capacity (b.trans (by decide)))
  have t := t.specialise y (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capacity (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renTri] at t
  have f : Pf Γ ((links3 e x y z x' y' z').imp
      (Superhuge.both (tri P x y z) (tri P x' y' z'))) 564 := t
  have r := Force.ap f (join3 l j k (by omega))
  have c := r.left (capacity (by simp only [depth_and,depth,tri,depth_rename]; omega))
  exact Force.pad (Force.ap c p) (by omega)

theorem sendThree (g : Registry Γ e) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (p : Pf Γ (ordered x y z) h) :
    Pf Γ (ordered x' y' z') (h+98) := by
  have u : Clause.move (ordered 0 1 2 : HF.Formula 3) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact sendTri g (List.mem_append_right _ u) (by decide) pay l j k p

theorem sendFour {P : HF.Formula 4} (g : Registry Γ e)
    (u : Clause.move P ∈ tests.clauses) (s : depth P ≤ 470) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (m : Pf Γ (entry e w w') h)
    (p : Pf Γ (payload P x y z w) h) : Pf Γ (payload P x' y' z' w') (h+122) := by
  have a := g.read _ u
  rw [registered,fourExact] at a
  have b : depth (Clause.law (.move P)) ≤ 530 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*4)) 40)
  rw [fourExact] at b
  have t := a.specialise w (capacity (b.trans (by decide)))
  have t := t.specialise z (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise w' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capacity (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renPayload] at t
  have f : Pf Γ ((links4 e x y z w x' y' z' w').imp
      (Superhuge.both (payload P x y z w) (payload P x' y' z' w'))) 568 := t
  have r := Force.ap f (l.andI (join3 j k m (by omega)) (by simp only [price,K,links3,depth_and,entryDepth,emptyTail,depth]; decide))
  have c := r.left (capacity (by simp only [depth_and,depth,payload,depth_rename]; omega))
  exact Force.pad (Force.ap c p) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves
