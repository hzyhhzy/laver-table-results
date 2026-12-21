import Hub.CodeJointLowCut
import Hub.CodeFamilyCleanValue
import Hub.CodeJointMember
import Hub.CodeDecoderDifferenceInduction
import Hub.CodePathSeparate
import Hub.CodeEquationForward
import Hub.CodeForceCongruence
import Hub.CodeRowTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank
section



/-! # Closing a regular level under a singleton-labelled row

Choose a common bound h for child t and condition r. Enlarge h
twice inside c. The first new level contains t and {r}. The
second and c account for the two further levels of the pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
open Atoms.Equation (openOne makeSet)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
variable {h : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem atLayers (a : CheckRank.Frame Γ c L)
    (lo : Rank.Layer Γ h) (mid : Rank.Layer Γ u) (hi : Rank.Layer Γ v)
    (hu : Pf Γ (.mem h u) 24) (uv : Pf Γ (.mem u v) 24) (vc : Pf Γ (.mem v c) 24)
    (lt : Pf Γ (inLevelF t h) (2^100+256)) (lr : Pf Γ (inLevelF r h) (2^100+256))
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^110) := by
  have mt := mono mid.ground mid.ordinal mid.existsLevel hu lt
  have mz := Rank.doubleRank lo mid hu (pad b (by decide)) lr lr
  have p := Rank.pairRank mid hi a.layer uv vc
    ⟨pad o (by decide),of_decide_eq_true rfl⟩ mt (pad mz (by decide))
  exact pad (memOfIn a.layer.unif a.lev p) (by decide)

private theorem atBound (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem h c) 24)
    (l : Pf Γ (.mem α h) 48) (k : Pf Γ (.mem β h) 48)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^110+96) := by
  have low := a.below i
  have x := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound l st)
  have y := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound k sr)
  refine openOne (q:=.mem j L) (e:=2^110+48)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f U
  have p := Hit.mk U (of_decide_eq_true rfl)
  have m := (a.map f).below p.right.pf
  refine openOne (q:=.mem j.succ L.succ) (e:=2^110)
    ((a.map f).limit p.right.pf).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ g V
  have q := Hit.mk V (of_decide_eq_true rfl)
  have z' := comp f g
  have F := a.map z'
  exact atLayers (j:=j.succ.succ) (z:=z.succ.succ) F (low.map z') (m.map g)
    (F.below q.right.pf) (carry g p.left.pf) q.left.pf q.right.pf
    (Rank.carryIn z' x) (Rank.carryIn z' y) (carry z' b) (carry z' o)

private theorem atIndices (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem α c) 24) (k : Pf Γ (.mem β c) 24)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^123+495) := by
  let P := andF (.mem 0 c.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have p := Hit.mk (commonBelow a pair e l k) (of_decide_eq_true rfl)
  have i := Order.added P Γ
  have t' := carry i st
  have r' := carry i sr
  rw [renBounded] at t' r'
  have q := atBound (j:=j.succ) (z:=z.succ) (a.map i) p.opened.left.pf
    p.opened.right.left.pf p.opened.right.right.pf t' r' (carry i b) (carry i o)
  exact p.elim (p:=.mem j L) (done q) (of_decide_eq_true rfl)

theorem rowAtLevel (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) 512) (k : Pf Γ (.mem r L) 512)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^220) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := atIndices (x:=x.succ.succ) (j:=j.succ.succ) (z:=z.succ.succ)
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g b) (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointProjected
section



/-! # From a projected condition to retention by the ground filter

Cut the membership of the child in L before projection. Then keep
the projected condition fixed. The comparison for low conditions
retains activity and predicate descent supplies the translated test.
Open two applications of Pairing, use the rank bound, and discharge
both local assumptions after using the low-tag continuation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
open Atoms.Equation (openOne makeSet)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
open private Line.rename_comp from Hub.ClassCost

private theorem withRow (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) 512) (k : Pf Γ (.mem r L) 512)
    (X : HF.Formula n) (s : depth X ≤ 430)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z j, Pf Δ (doubleton (f r) (f r) z) 0 → Pf Δ (VonNeumannArithmetic.ordered (f t) z j) 0 →
        Pf Δ (.mem j (f L)) (2^220) → Pf Δ (rename f X) (39*T)) : Pf Γ X (39*T+96) := by
  let C := doubleton r.succ r.succ 0
  let B := VonNeumannArithmetic.ordered t.succ.succ 1 0
  have i := Order.added C Γ
  have j := Order.added B (C :: Γ.map (rename Fin.succ))
  have g := comp i j
  have b : Pf _ (doubleton r.succ.succ r.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf (B :: (C :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) B 0 :=
    get List.mem_cons_self
  have m := rowAtLevel (x:=x.succ.succ) (a.map g) (Graph.carryPair g pair)
    (carry g e) (carry g l) (carry g k) b o
  have h := give g 1 0 b o m
  have p := Order.room s
  have q : price (rename Fin.succ X) + 64 ≤ K :=
    Order.room (by rw [depth_rename]; exact s)
  have y := (Order.makePairs (Graph.carryPair i pair) t.succ 0).exE
    (e:=39*T) (q:=rename Fin.succ X) (by rw [Line.rename_comp]; exact h)
    (of_decide_eq_true rfl) q
  exact (makeSet pair r r).exE (q:=X) y (of_decide_eq_true rfl) p

private theorem projectedAt (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem A L) (2^120)) :
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 →
      Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T) →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r z j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (Force.edge (w.map (g ∘ f)) (g q) r) (2^239) →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))) 512 →
          Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T) →
          Pf Ξ (doubleton r r z) 0 → Pf Ξ (VonNeumannArithmetic.ordered (g t) z j) 0 →
          Pf Ξ (.mem j (g (f L))) (2^220) → Pf Ξ (rename g X) (39*T)) →
        Pf Δ X (41*T+2^121) := by
  intro m Δ f i q t v u b X s give
  let B := HF.Formula.mem (f A) (f L)
  let S := HF.Formula.mem t (f L)
  have j := Force.addContext Δ B
  have k := Force.addContext (B :: Δ) S
  have jk := comp j k
  have ijk := comp i jk
  have low : Pf (B :: Δ) B 512 := get List.mem_cons_self
  have th := Activity.child (a.map (comp i j)) low (Order.extra B u)
  have t' : Pf (S :: B :: Δ) S 512 := get List.mem_cons_self
  have u' := Order.extra S (Order.extra B u)
  apply pad (((p ijk q t (carryValid jk v) u' t' X s ?_).inlineProof th).inlineProof
    (carry i l)) (by unfold T; omega)
  intro n Ξ g h r lr vr qr cmp tr
  have ih := comp ijk h
  have projected := Activity.project (a.map ih) cmp vr (carry h (Order.extra S low))
    (Atoms.EqLogic.carryActive h u')
  have test := tr (Select.carryAt (comp jk h) b)
  let U := HF.Formula.mem r (g (f L))
  let Y := Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))
  have d₁ := Force.addContext Ξ U
  have d₂ := Force.addContext (U :: Ξ) Y
  have d := comp d₁ d₂
  have ℓ := comp ih d
  have a' : Pf (Y :: U :: Ξ) Y 512 := get List.mem_cons_self
  have m' : Pf (Y :: U :: Ξ) U 512 := get (.tail _ List.mem_cons_self)
  apply pad (((withRow (x:=g (f x)) (a.map ℓ) (Graph.carryPair ℓ pair)
    (carry ℓ e) (carry (comp h d) t') m' (rename g X)
    (by rw [depth_rename]; exact s) ?_).inlineProof (Order.extra U projected)).inlineProof lr)
    (by unfold T; omega)
  intro l Θ φ o z j b' e' m'
  have g' := comp d o
  rw [Line.rename_comp]
  have vf := carryValid g' vr
  have qf := Force.carryEdge g' qr
  have af := Atoms.EqLogic.carryActive o a'
  have tf := Select.carryAt g' test
  have fg : Force.extend (φ ∘ g) Δ Θ := comp (comp jk h) g'
  exact give fg (φ r) z j vf qf af tf b' e' m'

theorem Projected.low (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem A L) (2^120)) : Low Γ w L A ρ P := by
  intro m Δ f i q t v u b X s give
  exact pad (projectedAt p a pair e l i q t v u b X s give) (by decide)

/-- The empty set needed for the rank argument can be opened locally. -/
theorem Projected.ofZero (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (z : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem A L) (2^120)) : Low Γ w L A ρ P := by
  intro m Δ f i q t v u b X s give
  let E := empty (0 : Fin (m+1))
  have j := Order.added E Δ
  have g := comp i j
  have e : Pf (E :: Δ.map (rename Fin.succ)) E 0 := get List.mem_cons_self
  have h : Pf Δ (ex E) 512 := carry i z
  apply pad (h.exE (q:=X) (e:=41*T+2^121) ?_ (of_decide_eq_true rfl) (Order.room s))
    (by decide)
  have vf := carryValid j v
  have uf := Atoms.EqLogic.carryActive j u
  have bf := Select.carryAt j b
  apply projectedAt (x:=0) (p.map g) (a.map g) (Graph.carryPair g pair)
    e (carry g l) (Force.sameContext _) q.succ t.succ vf uf bf
    (rename Fin.succ X) (by rw [depth_rename]; exact s)
  intro k Ξ φ h r y d vr qr a' b' c' o' m'
  rw [Line.rename_comp]
  exact give (comp j h) r y d vr qr a' b' c' o' m'

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointProjected

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointHead
section



/-! # Reduction of boundedness to projection at one head

For each test and five live arguments expose the original order
frame, one smaller regular head and the level containing every
argument. The high order remains the one used to interpret the test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

open Force (progressSite)
open private setupLaws from Hub.CodeSearchProject
variable {Ω : List (HF.Formula 1)}

/-- A condition on all eleven tests, after factoring out the common rank
argument. Membership of each parameter in L is a local hypothesis. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ Filter.tests, ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (Filter.context Ω)) Δ →
    ∀ W κ U b M c L, FamilySite.Data Δ (progressSite.map f) W κ U b M →
      Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
      Pf Δ (cofinal b) 48 → Level Δ b M c L →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (progressSite.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) 0) →
        Filter.Low Δ (progressSite.map f) L (τ 0) (Select.tail τ) P

theorem AtHead.bounded (r : AtHead Ω) : Filter.Bounded Ω := by
  intro P h n Γ f i W κ U b M a frame co
  have s := (setupLaws (withCollection (base (Filter.context Ω)))).map i
  apply targets a s co
  intro m Δ g j c L τ lev live inside
  exact r P h (comp i j) _ _ _ _ _ c L (a.map j) (frame.map j)
    (carryCofinal j co) lev τ live inside

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointRegular
section




/-! # From a homogeneous projection to the complete list of filters

All five names are fixed before choosing the level. The condition
being restricted is arbitrary after the level has been chosen.
The order problem is independent of the eleven formula templates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private setupLaws from Hub.CodeSearchProject
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

abbrev above (Ω : List (HF.Formula 1)) := closedAtInput LowTag.law :: Ω

abbrev full (Ω : List (HF.Formula 1)) := Filter.context (above Ω)

theorem levelLaw (Ω : List (HF.Formula 1)) :
    Order.closed 12 LowTag.law ∈ site (full Ω) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ List.mem_cons_self))))))

def Orders (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full Ω)) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 → Homogeneous Δ (progressSite.map f) b M

theorem Orders.atHead (t : Orders Ω) : Head.AtHead (above Ω) := by
  intro P h n Γ f i W κ U b M c L a o co lev τ live low
  have d : Homogeneous Γ (progressSite.map f) b M := t i W κ U b M a o co
  have s := (setupLaws (withCollection (base (full Ω)))).map i
  have k := (setupNumbers (checks (full Ω))).map i
  have law := DecoderArithmetic.Values.closedMap i (levelLaw Ω)
  have r : Filter.Projected Γ (progressSite.map f) L (τ 0) (Select.tail τ) P :=
    Homogeneous.project d a.high o s.pair k.data.order k.closed law (Filter.bounds h)
      τ lev live (fun j => pad (low j) (by decide))
  intro m Δ g j
  exact Filter.Projected.ofZero r lev.frame s.pair (NumberCases.obtainZero s.nums.seed)
    (pad (low 0) (by decide)) j

theorem Orders.bounded (t : Orders Ω) : Filter.Bounded (above Ω) :=
  Head.AtHead.bounded (Orders.atHead t)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointExtra
section


/-! # Additional forced Separation instances

The order and rank arguments are uniform in the tested formula.
The initial context supplies its specific ground filter law. Then
the only syntactic side condition is the depth bound for that test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
open private Line.rename_comp from Hub.ClassCost
open private setupLaws from Hub.CodeSearchProject
open Order.Compose (Ground source levelsOf)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 12 → Fin n}
    {W κ U b M : Fin n} {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

private theorem extraTargets (r : Orders Ω) (s : depth P ≤ 9000)
    (i : Force.extend f (site (full Ω)) Γ)
    (a : FamilySite.Data Γ (progressSite.map f) W κ U b M)
    (o : Order.Frame Γ b (f progressSite.carrier) (f progressSite.order))
    (co : Pf Γ (Head.cofinal b) 48) : Filter.Targets Γ (progressSite.map f) M P := by
  have d : Homogeneous Γ (progressSite.map f) b M := r i W κ U b M a o co
  have l := (setupLaws (withCollection (base (full Ω)))).map i
  apply Head.targets a l co
  intro m Δ g j c L τ lev live low
  have t := l.map j
  have k := (setupNumbers (checks (full Ω))).map (comp i j)
  have law := DecoderArithmetic.Values.closedMap (comp i j) (levelLaw Ω)
  have u : Filter.Projected Δ (progressSite.map (g ∘ f)) L (τ 0) (Select.tail τ) P :=
    Homogeneous.project (Homogeneous.map d j) (a.map j).high (o.map j)
      t.pair k.data.order k.closed law s τ lev live (fun v => pad (low v) (by decide))
  intro l Θ φ j'
  exact Filter.Projected.ofZero u lev.frame t.pair (NumberCases.obtainZero t.nums.seed)
    (pad (low 0) (by decide)) j'

theorem Orders.extraOffers (r : Orders Ω) (s : depth P ≤ 9000)
    (h : closedAtInput (Filter.law P) ∈ Ω) :
    Select.Offers (site (full Ω)) progressSite P := by
  have hx : Order.closed 12 (Filter.law P) ∈ site (full Ω) :=
    Filter.retain (Ω:=Filter.augment (above Ω)) (P:=P)
      (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  intro n Γ f i τ live next
  let U := withCollection (base (full Ω))
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have sit : Pf (site (full Ω)) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i sit
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withFrame (q:=.bot) (w:=progressSite.map f) (d:=54*T)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j W κ L b M a frame co
  have e := comp i j
  have c := (setupLaws U).map e
  have o' := (setupSite (collectionInputs (base (full Ω)))).order.map e
  have laws : Force.Laws Δ (progressSite.map (g ∘ f)) := Force.Laws.map (checks (full Ω)).data.order e
  have back := DecoderArithmetic.Values.closedMap e hx
  have tar : Filter.Targets Δ (progressSite.map (g ∘ f)) M P := extraTargets r s e a frame co
  apply Filter.offersAt a c.pair c.unions o' laws s back tar (sameContext Δ)
    (g ∘ τ) (fun t => carry j (live t))
  intro l Θ b' z h' live' ok
  exact next (comp j z) h' live' ok

/-- Any further five-slot predicate can be used after adding its ground
filter instance to the original hypotheses, with no change to Filter.tests. -/
theorem Orders.extra (r : Orders Ω) (s : depth P ≤ 210)
    (h : closedAtInput (Filter.law P) ∈ Ω) :
    Pf (Row.Input.contextAt (full Ω))
      (tr progressSite 0 Fin.elim0 (RawSeparate.sepF P)) (2^253) := by
  let Δ := Prepare.site :: Row.Input.contextAt (full Ω)
  have i : Force.extend id (site (full Ω)) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory (full Ω))
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have t : AtEach (site (full Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
    Select.Offers.separate (Orders.extraOffers r (s.trans (by decide)) h)
      (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed (s.trans (by decide))
  have z : Pf Δ (tr progressSite 0 Fin.elim0 (RawSeparate.sepF P)) (60*T) := t i v'
  exact pad (z.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointExtra

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointArithmetic
section



/-! # Twenty closed inputs for the proof row

The two extra inductions let the eight-slot report use positive
differences, commute products and bound quotients. The required
filter formulas have ground proofs at the same fixed costs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private setupLaws from Hub.CodeSearchProject
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

open DecoderArithmetic

abbrev diff := Filter.lift (Difference.point 1 0)
abbrev commute := Filter.lift (Commutative.point 1 0)

def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput (Filter.law commute) :: closedAtInput (Filter.law diff) :: Ω

theorem background (a : Background Ω) : Background (augment Ω) :=
  (a.consClosed (Filter.atSetup (Difference.small.trans (by decide))) (by decide) (by decide)).consClosed
    (Filter.atSetup (Commutative.small.trans (by decide))) (by decide) (by decide)

abbrev theoryAt (Ω : List (HF.Formula 1)) := Operation.theory (full (augment Ω))

theorem input (a : Background Ω) : Background (base (full (augment Ω))) :=
  inputBackground (NoCycle.insert (Filter.background (LowTag.insert (background a))))

theorem assembleRow (i : Nonempty (SitePlan (theoryAt Ω)))
    (o : Orders (augment Ω)) (r : Row.Input.Remaining (Commutative.rowTheory 5)) :
    SetupProofs (withCollection (base (full (augment Ω)))) (Commutative.rowTheory 5) := by
  have s : Filter.Ready (above (augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := s.fixed
  have a := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have b := Orders.extra o Commutative.small List.mem_cons_self
  exact ⟨i,Commutative.fromRow (fun _ e => e) r,Commutative.rowDepth 5,
    Commutative.forcedRow k s.separated a b, equationsAt k⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointMonotoneExtra
section


/-! # Supplying additional closed Separation laws at a single joint site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force DecoderArithmetic
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {ps : List (HF.Formula 5)}

open private Force.trRename from Hub.CodeSiteTagRank

namespace Extra

def install (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :=
  ps.map (fun p => closedAtInput (Filter.law p)) ++ Ω

def row (ps : List (HF.Formula 5)) :=
  ps.map (fun p => Order.closed 5 (RawSeparate.sepF p)) ++ Commutative.rowTheory 5

theorem background (s : ∀ p ∈ ps, depth p ≤ 9000) (h : Background Ω) :
    Background (install ps Ω) := by
  intro a i
  rcases List.mem_append.mp i with i | i
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    exact h.consClosed (Filter.atSetup (s p j)) (by decide) (by decide) _ List.mem_cons_self
  exact h _ i

theorem contains (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ install ps Ω :=
  fun _ i => List.mem_append_left _
    (List.mem_map_of_mem (f:=fun p => closedAtInput (Filter.law p)) i)

theorem depthSeparation (p : HF.Formula 5) :
    depth (Order.closed 5 (RawSeparate.sepF p)) = depth p + 16 := by
  rw [Order.closed,depth_rename]
  simp only [RawSeparate.sepF,Atoms.Equation.closeFive,depth_ex,depth_and,depth_rename,depth]
  omega

theorem rowDepth (s : ∀ p ∈ ps, depth p ≤ 210) :
    ∀ a ∈ row ps, depth a ≤ 2^246 := by
  intro a i
  rcases List.mem_append.mp i with i | i
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    rw [depthSeparation]
    have k := s p j
    omega
  exact Commutative.rowDepth 5 a i

/-- Additional ground formulas may occur anywhere after the two leading
arithmetic laws. In particular an image law can intervene. -/
theorem assemble (s : ∀ p ∈ ps, depth p ≤ 210)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω)) (r : Row.Input.Remaining (row ps)) :
    SetupProofs (withCollection (base (full (Joint.augment Ω)))) (row ps) := by
  have ready : Filter.Ready (above (Joint.augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := ready.fixed
  have diff := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have comm := Orders.extra o Commutative.small List.mem_cons_self
  have old : ∀ p ∈ Commutative.rowTheory 5, p ∈ row ps :=
    fun _ j => List.mem_append_right _ j
  refine ⟨i,Commutative.fromRow old r,rowDepth s,?_,equationsAt k⟩
  intro a j
  rcases List.mem_append.mp j with j | j
  · obtain ⟨p,u,rfl⟩ := List.mem_map.mp j
    rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact Orders.extra o (s p u) (.tail _ (.tail _ (h p u)))
  exact Commutative.forcedRow k ready.separated diff comm a j

end Extra

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointMonotoneExtra

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLocal
section



/-! # Using a ground filter at the chosen condition before height padding -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

open private Prepared.point Prepared.fiveFields from Hub.CodeEquationForward
open private Prepared.bearingSize from Hub.CodeForceCongruence
open private Line.rename_comp from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6} {P : HF.Formula 5}

theorem Select.localExtension (Λ : List (HF.Formula 1)) (R : HF.Formula 6) :
    Force.extend Prepared.point (SetProof.atSite Λ) (Prepared.localAt Λ R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have e : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,e]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))

theorem Orders.separateLocal (r : Orders Ω) (s : depth P ≤ 9000)
    (h : closedAtInput (Filter.law P) ∈ Ω) (small : depth R ≤ 2^252) :
    Pf (Prepared.localAt (Operation.theory (full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput (RawSeparate.sepF P)))
      (60*T) := by
  let Λ := Operation.theory (full Ω)
  have h' := Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize small) (.tail _ List.mem_cons_self)
  have a : AtEach (site (full Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
    Select.Offers.separate (r.extraOffers s h)
      (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed (s.trans (by decide))
  rw [closedAtInput,Force.trRename,
    show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
  exact a (Select.localExtension Λ R) (p:=0) h'.2.2.1

def localLaws (ps : List (HF.Formula 5)) :=
  ps.map (fun p => closedAtInput (RawSeparate.sepF p))

theorem Orders.localFacts {ps : List (HF.Formula 5)} (r : Orders Ω)
    (s : ∀ p ∈ ps, depth p ≤ 9000)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (small : depth R ≤ 2^252) :
    ∀ u ∈ localLaws ps, depth u ≤ 2^246 ∧
      Pf (Prepared.localAt (Operation.theory (full Ω)) R)
        (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp hu
  refine ⟨?_,pad (r.separateLocal (s p i) (h p i) small) (by decide)⟩
  have e := Mono.Extra.depthSeparation p
  rw [Order.closed,depth_rename] at e
  rw [closedAtInput,depth_rename,e]
  have t := s p i
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLocal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneSetup
section


/-! # One Separation predicate for monotonicity of sums and products

The index i occupies slot 0 and the fixed parameter x occupies slot 1.
Open j,u,v to compare two outputs at j ≤ i. Each arithmetic graph
itself guards its three slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

def rule (R : HF.Formula 3) (x i j u v : Fin n) :=
  (rel R x j u).imp ((rel R x i v).imp (before u v))

def both (x i j u v : Fin n) :=
  andF (rule symbols.add x i j u v) (rule symbols.mul x i j u v)

def check (x i j u v : Fin n) := (before j i).imp (both x i j u v)

def last (x i j u : Fin n) :=
  HF.Formula.all (check x.succ i.succ j.succ u.succ 0)

def outputs (x i j : Fin n) :=
  HF.Formula.all (last x.succ i.succ j.succ 0)

def rows (x i : Fin n) := HF.Formula.all (outputs x.succ i.succ 0)

def point (x i : Fin n) := andF (number i) (rows x i)

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem ruleMap (f : Fin n → Fin m) (R : HF.Formula 3) (x i j u v : Fin n) :
    rename f (rule R x i j u v) = rule R (f x) (f i) (f j) (f u) (f v) := by
  rw [rule,rename,renRel,rename,renRel]
  rfl

theorem bothMap (f : Fin n → Fin m) (x i j u v : Fin n) :
    rename f (both x i j u v) = both (f x) (f i) (f j) (f u) (f v) := by
  rw [both,Line.rename_and,ruleMap,ruleMap,both]

theorem checkMap (f : Fin n → Fin m) (x i j u v : Fin n) :
    rename f (check x i j u v) = check (f x) (f i) (f j) (f u) (f v) := by
  rw [check,rename,bothMap]
  rfl

theorem lastMap (f : Fin n → Fin m) (x i j u : Fin n) :
    rename f (last x i j u) = last (f x) (f i) (f j) (f u) := by
  rw [last,rename,checkMap]
  rfl

theorem outputsMap (f : Fin n → Fin m) (x i j : Fin n) :
    rename f (outputs x i j) = outputs (f x) (f i) (f j) := by
  rw [outputs,rename,lastMap]
  rfl

theorem rowsMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (rows x i) = rows (f x) (f i) := by
  rw [rows,rename,outputsMap]
  rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,Line.rename_and,Line.rename_number,rowsMap,point]

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]; rfl

theorem ruleDepth (R : HF.Formula 3) (x i j u v : Fin n) :
    depth (rule R x i j u v) = max (depth R) 2 + 2 := by
  have h : depth (before u v) = 2 := rfl
  simp only [rule,depth,rel,depth_rename,h]
  omega

theorem bothDepth (x i j u v : Fin n) : depth (both x i j u v) = 134 := by
  rw [both,depth_and,ruleDepth,ruleDepth]
  decide +kernel

theorem checkDepth (x i j u v : Fin n) : depth (check x i j u v) = 135 := by
  rw [check,depth,bothDepth,show depth (before j i) = 2 from rfl]
  rfl

theorem lastDepth (x i j u : Fin n) : depth (last x i j u) = 136 := by
  rw [last,depth,checkDepth]

theorem outputsDepth (x i j : Fin n) : depth (outputs x i j) = 137 := by
  rw [outputs,depth,lastDepth]

theorem rowsDepth (x i : Fin n) : depth (rows x i) = 138 := by
  rw [rows,depth,outputsDepth]

theorem pointDepth (x i : Fin n) : depth (point x i) = 141 := by
  rw [point,depth_and,AddAdvance.numDepth,rowsDepth]
  rfl

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt,pointDepth]; decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryImage
section



/-! # Separating the image of an equality certificate

A triple is encoded as ⟨a,⟨u,v⟩⟩. Its condition moves along F and both
operands move along H. Only g, F and H are predicate parameters.
The bounding level B is supplied to Separation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Force (K Pf)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {B g F H G z : Fin n}

def row (g F H z a u v a' u' v' k : Fin n) :=
  andF (tripleF g a u v) (andF (entry F a a') (andF (entry H u u')
    (andF (entry H v v') (andF (VonNeumannArithmetic.ordered u' v' k)
      (VonNeumannArithmetic.ordered a' k z)))))

abbrev up (i : Fin n) := i.succ.succ.succ.succ.succ.succ.succ

def test (g F H z : Fin n) :=
  ex (ex (ex (ex (ex (ex (ex (row (up g) (up F) (up H) (up z) 6 5 4 3 2 1 0)))))))

/-- Slots are the candidate triple code, the source certificate, the
condition graph and the name graph. -/
def body : HF.Formula 4 := test 1 2 3 0

def law : HF.Formula 0 := PathSeparate.sepF body

theorem renRow (f : Fin n → Fin m) (a u v a' u' v' k : Fin n) :
    rename f (row g F H z a u v a' u' v' k) =
    row (f g) (f F) (f H) (f z) (f a) (f u) (f v) (f a') (f u') (f v') (f k) := by
  simp only [row,Line.rename_and]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test g F H z) = test (f g) (f F) (f H) (f z) := by
  simp only [test,Line.rename_ex,renRow]
  rfl

theorem atSlots (g F H z : Fin n) :
    rename (Fin.cases z (three g F H)) body = test g F H z := by
  rw [body,renTest]
  rfl

theorem rowDepth (g F H z a u v a' u' v' k : Fin n) :
    depth (row g F H z a u v a' u' v' k) = 35 := rfl

theorem testDepth (g F H z : Fin n) : depth (test g F H z) = 56 := by
  simp only [test,depth_ex,rowDepth]

theorem bodyDepth : depth body ≤ 1000 := (testDepth 1 2 3 (0 : Fin 4)).le.trans (by decide)

theorem atSetup :
    Source.Deduction ForcedFinish.start (Line.read law Fin.elim0) 32768 27133 :=
  PathSeparate.sepAtSetup body (by decide) bodyDepth

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput law :: Ω) :=
  h.consClosed atSetup (by decide) (by decide)

def describe (B g F H G : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 G.succ) (andF (.mem 0 B.succ) (test g.succ F.succ H.succ 0)))

theorem describeDepth (B g F H G : Fin n) : depth (describe B g F H G) = 64 := by
  simp only [describe,iffF,depth,depth_and,testDepth]
  rfl

theorem renDescribe (f : Fin n → Fin m) :
    rename f (describe B g F H G) = describe (f B) (f g) (f F) (f H) (f G) := by
  simp only [describe,iffF,rename,Line.rename_and,renTest]
  rfl

theorem schemaAt (B g F H : Fin n) :
    rename (Fin.cases B (three g F H)) (PathSeparate.schema body) =
      ex (describe B.succ g.succ F.succ H.succ 0) := by
  simp only [PathSeparate.schema,describe,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have s : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases B (three g F H))) : Fin 6 → Fin (n+2)) ∘
      PathSeparate.indices 3 = Fin.cases 0 (three g.succ.succ F.succ.succ H.succ.succ) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [s,atSlots]
  rfl

theorem reopen (h : Order.closed n law ∈ Γ) (B g F H : Fin n) :
    Pf Γ (ex (describe B.succ g.succ F.succ H.succ 0)) 8 := by
  rw [← schemaAt]
  exact PathSeparate.reopen body (by decide) bodyDepth B (three g F H) h

theorem atCode (h : Pf Γ (describe B g F H G) d) (z : Fin n) :
    Pf Γ (iffF (.mem z G) (andF (.mem z B) (test g F H z))) (d+2) := by
  have cap : price (describe B g F H G) ≤ K := by rw [price,describeDepth]; decide
  have k := (h.allE z).enlarge (max_le le_rfl cap) le_rfl
  simp only [iffF,Line.rename_and,rename,renTest] at k
  exact k

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryImage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryGood
section



/-! # Closing a certificate for the image graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Order.Compose (Goal done up)
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {G : Fin n}

theorem goodOfTriples
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p x y, Pf Δ (Certificate.tripleF (f G) p x y) 0 →
        Pf Δ (Atoms.Equation.sides (w.map f) (f G) p x y) (31*T)) :
    Pf Γ (Atoms.Equation.good w G) (31*T+100) := by
  let P := Certificate.tripleF G.succ.succ.succ 2 1 0
  have i := comp (comp (Order.Compose.up Γ) (Order.Compose.up _)) (Order.Compose.up _)
  have j := comp i (Force.addContext _ P)
  have k := h j 2 1 0 (get List.mem_cons_self)
  have a : Goal Γ (Atoms.Equation.good w G) (31*T+14) := (done k).imp.all.all.all
  exact pad (a ((Atoms.Equation.goodDepth w G).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryGood

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetrySide
section



/-! # Transporting a single side of an equality test

The two sides of a certificate use the same condition graph F and
name graph H. The order of the name arguments changes on the second
side. No symmetry property of the source certificate is needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Atoms.Equation (cert good side sides)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}

/-- Local transport at one triple. The source graph may have arbitrary
other entries. Both endpoints and the current condition move by their
own graphs, and the new certificate is the actual separated image. -/
def Side (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g G p x y q a b, Pf Δ (describe (f M) g (f F) (f H) G) 0 →
    Pf Δ (entry (f F) p q) (2^220) → Pf Δ (entry (f H) x a) (2^220) →
    Pf Δ (entry (f H) y b) (2^220) → Pf Δ (side (w.map f) g p x y) 600 →
    Pf Δ (side (w.map f) G q a b) (29*T)

theorem Side.map (t : Side Γ w M F H) (i : Force.extend f Γ Δ) :
    Side Δ (w.map f) (f M) (f F) (f H) := fun j => t (comp i j)

theorem Side.twice (t : Side Γ w M F H)
    (img : Pf Γ (describe M g F H G) 0) (ok : Pf Γ (good w g) 24)
    (old : Pf Γ (tripleF g p x y) 512) (cp : Pf Γ (entry F p q) (2^220))
    (cx : Pf Γ (entry H x a) (2^220)) (cy : Pf Γ (entry H y b) (2^220)) :
    Pf Γ (sides w G q a b) (30*T) := by
  have e := Atoms.EqLogic.keep (Γ:=Γ) (Δ:=Γ) fun _ h => h
  have r := Atoms.Equation.applyGood (pad ok (by decide)) old
  have cap := Atoms.Mem.cap (Atoms.Equation.sidesDepth w g p x y) (by decide)
  have l := t e g G p x y q a b img cp cx cy (pad (r.left cap) (by decide))
  have u := t e g G p y x q b a img cp cy cx (pad (r.right cap) (by decide))
  exact pad (l.andI u (Atoms.Mem.cap (Atoms.Equation.sidesDepth w G q a b) (by decide)))
    (by decide)

theorem carried (img : Pf Γ (describe M g F H G) 0) (i : Force.extend f Γ Δ) :
    Pf Δ (describe (f M) (f g) (f F) (f H) (f G)) 0 := by
  rw [← renDescribe]; exact carry i img

theorem renSides (f : Fin n → Fin m) :
    rename f (sides w G p x y) = sides (w.map f) (f G) (f p) (f x) (f y) := rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetrySide

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
section


/-! # Triple codes belong to the regular level containing their three entries. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing

open Atoms.Equation (openOne makeSet)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {x y z t r j h c L b M α β : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem atBound (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem h c) 24)
    (l : Pf Γ (.mem α h) 48) (k : Pf Γ (.mem β h) 48)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^110+96) := by
  have low := a.below i
  have x := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound l st)
  have y := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound k sr)
  apply pad (d:=max 99 (2^110)+48) _ (by decide)
  refine openOne (q:=.mem j L) (e:=2^110)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f U
  have p := Hit.mk U (of_decide_eq_true rfl)
  have F := a.map f
  have m := F.below p.right.pf
  have q := Rank.pairRank (low.map f) m F.layer p.left.pf p.right.pf
    (x:=t.succ) (y:=r.succ) (z:=j.succ) ⟨carry f o,of_decide_eq_true rfl⟩
    (Rank.carryIn f x) (Rank.carryIn f y)
  exact pad (memOfIn F.layer.unif F.lev q) (by decide)

private theorem atIndices (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem α c) 24) (k : Pf Γ (.mem β c) 24)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^123+495) := by
  let P := andF (.mem 0 c.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have p := Hit.mk (Filter.commonBelow a pair e l k) (of_decide_eq_true rfl)
  have i := Order.added P Γ
  have t' := carry i st
  have r' := carry i sr
  rw [renBounded] at t' r'
  have q := atBound (j:=j.succ) (a.map i) p.opened.left.pf
    p.opened.right.left.pf p.opened.right.right.pf t' r' (carry i o)
  exact p.elim (p:=.mem j L) (done q) (of_decide_eq_true rfl)

private theorem atLevel (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) (2^120)) (k : Pf Γ (.mem r L) (2^120))
    (o : Pf Γ (opair t r j) 48) :
    Pf Γ (.mem j L) (2^220) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := atIndices (x:=x.succ.succ) (j:=j.succ.succ) 
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

private theorem pairIn (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (l : Pf Γ (.mem x M) (2^221)) (u : Pf Γ (.mem y M) (2^221))
    (o : Pf Γ (opair x y j) 48) : Pf Γ (.mem j M) (2^223) := by
  let P := HF.Formula.mem x M
  let Q := HF.Formula.mem y M
  have i := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have t := atLevel (x:=z) (t:=x) (r:=y) (j:=j) (a.map (comp i k))
    (.tail _ (.tail _ pair)) (Order.extra Q (Order.extra P e))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (Order.extra Q (Order.extra P o))
  exact pad ((t.inlineProof (Order.extra P u)).inlineProof l) (by decide)

theorem codes (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    {p x y : Fin n} (l : Pf Γ (.mem p M) (2^120))
    (u : Pf Γ (.mem x M) (2^120)) (v : Pf Γ (.mem y M) (2^120))
    {X : HF.Formula n} (sm : depth X ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k z, Pf Δ (opair (f x) (f y) k) 48 → Pf Δ (opair (f p) k z) 48 →
      Pf Δ (.mem z (f M)) (2^225) → Pf Δ (rename f X) (2^226)) : Pf Γ X (2^227) := by
  have t := sm.trans (by decide : 100 ≤ 256)
  apply pad (d:=max 512 (2^226+96)+48) _ (by decide)
  refine openOne (e:=2^226+96) e (of_decide_eq_true rfl) t ?_
  intro Δ i E
  refine openOne (q:=rename Fin.succ X) (e:=2^226+48)
    (Order.makePairs (Graph.carryPair i pair) x.succ y.succ)
    (of_decide_eq_true rfl) (by rw [depth_rename]; exact t) ?_
  intro Θ j K
  have ij := comp i j
  have P := Graph.carryPair ij pair
  have k := atLevel (x:=1) (t:=x.succ.succ) (r:=y.succ.succ) (j:=0) (a.map ij) P
    (carry j E) (carry ij u) (carry ij v) (pad K (by decide))
  refine openOne (q:=rename Fin.succ (rename Fin.succ X)) (e:=2^226)
    (Order.makePairs P p.succ.succ 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact t) ?_
  intro Λ k' Z
  have g := comp ij k'
  have z := pairIn (z:=2) (x:=p.succ.succ.succ) (y:=1) (j:=0) (a.map g)
    (Graph.carryPair g pair) (carry (comp j k') E)
    (pad (carry g l) (by decide)) (pad (carry k' k) (by decide)) (pad Z (by decide))
  rw [Line.rename_comp,Line.rename_comp]
  exact go g 1 0 (pad (carry k' K) (by decide)) (pad Z (by decide)) (pad z (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPush
section




/-! # A triple in the image of a forcing certificate

Introduce the seven witnesses as a block using the actual mapped
condition, names and pair code. Apply the filter to the bounded
code, then cut its membership into Equation.put. This direction
does not require uniqueness of any graph value. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap)
open Certificate (tripleF)
open SetArithmetic (rename)
open GraphKit (depth)
open Prepared (closeBlock shiftSlots)
open Order.Compose (Goal done Hit)
open private renameId from Hub.CodeSetBlock
variable {n : Nat} {Γ : List (HF.Formula n)} {B g F H G p q x y a b k z : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem putCode (inner : Pf Γ (opair a b k) 48)
    (outer : Pf Γ (opair q k z) 48) (m : Pf Γ (.mem z G) (2^225+1024)) :
    Pf Γ (tripleF G q a b) (2^226) := by
  let M := HF.Formula.mem z G
  have t := Atoms.Equation.put (Order.extra M inner) (Order.extra M outer)
    (get (u:=M) List.mem_cons_self)
  exact (m.cut t).enlarge (of_decide_eq_true rfl) (by decide)

theorem push (h : Pf Γ (describe B g F H G) 0)
    (t : Pf Γ (tripleF g p x y) 24)
    (f : Pf Γ (entry F p q) (2^225))
    (l : Pf Γ (entry H x a) (2^225))
    (r : Pf Γ (entry H y b) (2^225))
    (inner : Pf Γ (opair a b k) 48)
    (outer : Pf Γ (opair q k z) 48)
    (m : Pf Γ (.mem z B) (2^225)) :
    Pf Γ (tripleF G q a b) (2^226) := by
  let σ : Fin (n+7) → Fin n :=
    Fin.cases k (Fin.cases b (Fin.cases a (Fin.cases q
      (Fin.cases y (Fin.cases x (Fin.cases p id))))))
  let d := shiftSlots n 7
  let R := row (d g) (d F) (d H) (d z) 6 5 4 3 2 1 0
  have facts : Goal Γ (row g F H z p x y q a b k) (2^225+96) :=
    (done t).leftRight ((done f).leftRight ((done l).leftRight
      ((done r).leftRight ((done inner).leftRight (done outer)))))
  have hit : Pf Γ (rename σ R) (2^225+96) := by
    dsimp only [R]
    rw [renRow]
    exact facts ((rowDepth ..).le.trans (by decide))
  have small : price (test g F H z) ≤ K := by rw [price,testDepth]; decide
  have code := closeBlock (r:=n) (m:=7) (f:=σ) (u:=R) hit small
  rw [show σ ∘ shiftSlots n 7 = id from rfl,renameId] at code
  have truth : Pf Γ (test g F H z) (2^225+180) := code
  have forward := (Hit.mk (atCode h z) (by
    simp only [Order.Compose.iffF,GraphKit.depth_and,depth,testDepth]
    decide)).right
  have mem := forward.ap (((done m).leftRight (done truth)) forward.assume.size)
  exact putCode inner outer (pad mem.pf (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPush

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPull
section




/-! # Pulling a triple back through the image graph

Open the received triple at a code z. Its membership in the image
supplies an original triple and three graph entries together with a
second reading of z. Compare the outer pairs and then the inner pairs.
Substituting the resulting coordinates in the entries identifies their
targets with the received slots. The original slots stay local to the
seven existential binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image

open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open Order.Compose (Hit)
open GraphKit (depth depth_rename)
open SetArithmetic (rename three)
open Certificate (tripleF)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {B g F H G p x y j z a b c a' b' c' k : Fin n}
    {X : HF.Formula n}

private theorem relabel (E : Order.EqEnv Γ) (e : Pf Γ (.eq a' p) 4096)
    (t : Pf Γ (entry F a a') 144) : Pf Γ (entry F a p) (2^220) := by
  have h : ∀ i, Pf Γ (.eq (three F a a' i) (three F a p i)) 4096 :=
    Fin.cases (pad (E.refl F) (by decide)) (Fin.cases (pad (E.refl a) (by decide))
      (Fin.cases e (fun i => i.elim0)))
  let A := entry (0 : Fin 3) 1 2
  have s : depth A ≤ 40 := by decide
  have u : Pf Γ ((entry F a a').imp (entry F a p)) (4096+69+12*depth A) :=
    E.substitute A (s.trans (by decide)) (three F a a') (three F a p) h
  exact pad (ap u t) (by omega)

private theorem compareCode (E : Order.EqEnv Γ)
    (l : Pf Γ (VonNeumannArithmetic.ordered a' k z) 144) (r : Pf Γ (VonNeumannArithmetic.ordered p j G) 48)
    (eq : Pf Γ (.eq G z) d) :
    Pf Γ (.eq a' p) (d+1168) ∧ Pf Γ (.eq k j) (d+1168) := by
  let P := VonNeumannArithmetic.ordered a' k z
  have t := Atoms.Equation.comparePairs (x:=a') (y:=k) (j:=z)
    (E.push P) (get List.mem_cons_self) (Order.extra P r) (Order.extra P eq)
  exact ⟨pad (t.1.inlineProof l) (by omega),pad (t.2.inlineProof l) (by omega)⟩

private theorem recover (E : Order.EqEnv Γ)
    (i : Pf Γ (VonNeumannArithmetic.ordered x y j) 48) (o : Pf Γ (VonNeumannArithmetic.ordered p j z) 48)
    (r : Pf Γ (row g F H z a b c a' b' c' k) 0) :
    Pf Γ (tripleF g a b c) 512 ∧ Pf Γ (entry F a p) (2^220) ∧
    Pf Γ (entry H b x) (2^220) ∧ Pf Γ (entry H c y) (2^220) := by
  have q := Hit.mk r (by rw [rowDepth]; decide)
  have t := q.right
  have l := t.right
  have s := l.right
  have u := s.right
  have v := u.left.pf
  have w := u.right.pf
  obtain ⟨ap',kj⟩ := compareCode E (pad w (by decide)) o (E.refl z)
  obtain ⟨bx,cy⟩ := compareCode E (pad v (by decide)) i (E.symm kj)
  exact ⟨pad (q.left.pf) (by decide),
    relabel E (pad ap' (by decide)) (pad (t.left.pf) (by decide)),
    relabel E (pad bx (by decide)) (pad (l.left.pf) (by decide)),
    relabel E (pad cy (by decide)) (pad (s.left.pf) (by decide))⟩

private theorem imageWitness (h : Pf Γ (describe B g F H G) 0)
    (m : Pf Γ (.mem z G) 48) : Pf Γ (test g F H z) 73 := by
  have spec := Hit.mk (atCode h z) (by
    simp only [Order.Compose.iffF,GraphKit.depth_and,depth,testDepth]
    decide)
  exact (spec.left.ap m).right.pf

theorem pull (eqs : Order.EqEnv Γ) (h : Pf Γ (describe B g F H G) 0)
    (u : Pf Γ (tripleF G p x y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a b c, Pf Δ (tripleF (f g) a b c) 512 →
        Pf Δ (entry (f F) a (f p)) (2^220) → Pf Δ (entry (f H) b (f x)) (2^220) →
        Pf Δ (entry (f H) c (f y)) (2^220) → Pf Δ (rename f X) (30*T))
    (sm : depth X ≤ 100) : Pf Γ X (31*T) := by
  refine pad (Atoms.Equation.openTriple (a:=X) (d:=30*T+339)
    (pad u (by decide)) (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f i j z inner outer mem
  have h' := carry i h
  rw [renDescribe] at h'
  have t := imageWitness h' mem
  let P := row (up (f g)) (up (f F)) (up (f H)) (up z) 6 5 4 3 2 1 0
  let D := P :: Δ.map (rename (Prepared.shiftSlots m 7))
  have l : Force.extend up Δ D := fun _ b => .tail _ (List.mem_map_of_mem b)
  have e := comp i l
  have s : Pf D (VonNeumannArithmetic.ordered (up (f x)) (up (f y)) (up j)) 48 := carry l inner
  have r : Pf D (VonNeumannArithmetic.ordered (up (f p)) (up j) (up z)) 48 := carry l outer
  have a : Pf D P 0 := get List.mem_cons_self
  obtain ⟨old,moved,first,second⟩ := recover (eqs.map e) s r a
  have out := go e 6 5 4 old moved first second
  refine Prepared.openBlock (m:=7) (u:=P) (v:=rename f X) (d:=73) (e:=30*T) t ?_ ?_ ?_
  · rw [Line.rename_comp]
    exact out
  · change price (test (f g) (f F) (f H) z) + 64 ≤ K
    rw [price,testDepth]
    decide
  · rw [price,depth_rename]
    unfold K
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPull

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryEq
section






/-! # The image of an arbitrary equality certificate

The old certificate is obtained by opening equality. The graph of
images is then constructed by one instance of Separation on the upper
level. Its root goes forward by pairing. For a general triple of the
new graph, recover a source triple, apply the original certificate
and transport the two sides independently. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Atoms.Equation (cert good side sides)
open Atoms.EqLogic (eqAt eqDepth renEq)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}

theorem preserved (k : Side Γ w M F H) (e : Order.EqEnv Γ)
    (img : Pf Γ (describe M g F H G) 0) (ok : Pf Γ (good w g) 24) :
    Pf Γ (good w G) (31*T+100) := by
  apply goodOfTriples
  intro m Δ f i u v z t
  refine pull (e.map i) (carried img i) t ?_
    ((Atoms.Equation.sidesDepth ..).trans (by decide))
  intro l Θ j s a b c old cp cx cy
  rw [renSides]
  have l := comp i s
  have u := Atoms.Equation.carryGood l ok
  have h := Side.twice (Side.map k l) (carried img l) u old cp cx cy
  exact h

/-- Data at the root of the image graph. No hypothesis on source
certificates is part of this input. -/
structure Match (Γ : List (HF.Formula n)) (w : Site n) (B M F H p x y q a b : Fin n) : Prop where
  frame : CheckRank.Frame Γ B M
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  closed : Order.closed n law ∈ Γ
  move : Side Γ w M F H
  condition : Pf Γ (entry F p q) (2^225)
  first : Pf Γ (entry H x a) (2^225)
  second : Pf Γ (entry H y b) (2^225)
  lowQ : Pf Γ (.mem q M) (2^120)
  lowA : Pf Γ (.mem a M) (2^120)
  lowB : Pf Γ (.mem b M) (2^120)

theorem Match.map (h : Match Γ w B M F H p x y q a b) (i : Force.extend f Γ Δ) :
    Match Δ (w.map f) (f B) (f M) (f F) (f H) (f p) (f x) (f y) (f q) (f a) (f b) :=
  ⟨h.frame.map i, Graph.carryPair i h.pair, carry i h.zero,
    DecoderArithmetic.Values.closedMap i h.closed, Side.map h.move i, carry i h.condition,
    carry i h.first, carry i h.second, carry i h.lowQ, carry i h.lowA, carry i h.lowB⟩

theorem Match.root (h : Match Γ w B M F H p x y q a b)
    (img : Pf Γ (describe M g F H G) 0) (t : Pf Γ (tripleF g p x y) 24) :
    Pf Γ (tripleF G q a b) (2^227) := by
  refine codes h.frame h.pair h.zero h.lowQ h.lowA h.lowB (of_decide_eq_true rfl) ?_
  intro m Δ f i k z inner outer r
  rw [Order.Compose.renTriple]
  have h' := h.map i
  exact push (carried img i) (carry i t) h'.condition h'.first h'.second inner outer r

private theorem Match.fromCert (h : Match Γ w B M F H p x y q a b)
    (u : Pf Γ (cert w g p x y) 0) : Pf Γ (eqAt w q a b) (31*T+200) := by
  have v := reopen h.closed M g F H
  have s : depth (ex (describe M.succ g.succ F.succ H.succ 0)) ≤ 256 := by
    rw [GraphKit.depth_ex,describeDepth]; decide
  apply pad (Atoms.Equation.openOne (e:=31*T+136) v s
    ((eqDepth w q a b).trans (by decide)) ?_) (by decide)
  intro Δ i img
  rw [renEq]
  have h' := h.map i
  have t : Pf Δ (cert (w.map Fin.succ) g.succ p.succ x.succ y.succ) 0 := carry i u
  have k := Atoms.Mem.cap (Atoms.Equation.certDepth (w.map Fin.succ) g.succ p.succ
    x.succ y.succ) (by decide)
  have ok := preserved h'.move h'.frame.ground.equality img (t.left k)
  exact Atoms.Equation.certify ok (h'.root img (t.right k))

theorem Match.equality (h : Match Γ w B M F H p x y q a b) :
    Pf Γ ((eqAt w p x y).imp (eqAt w q a b)) (32*T) := by
  let A := eqAt w p x y
  have i := addContext Γ A
  have u : Pf (A :: Γ) (eqAt w p x y) 0 := get List.mem_cons_self
  have t := eqDepth w p x y
  have s := eqDepth w q a b
  rw [Atoms.Equation.eqShape] at t u
  apply (Atoms.Equation.openOne (e:=31*T+200) (q:=eqAt w q a b) u
    (t.trans (by decide)) (s.trans (by decide)) ?_).impI.enlarge _ (by decide)
  · intro Δ j old
    rw [renEq]
    exact (h.map (comp i j)).fromCert old
  · change max K (price ((eqAt w p x y).imp (eqAt w q a b))) ≤ K
    have l := eqDepth w p x y
    rw [price,depth]; unfold K; omega

theorem Match.slots {σ τ : Fin r → Fin n} {i j : Fin r}
    (h : Match Γ w B M F H p (σ i) (σ j) q (τ i) (τ j)) :
    Pf Γ ((tr w p σ (.eq i j)).imp (tr w q τ (.eq i j))) (32*T) := by
  have a := h.equality
  unfold eqAt tr at a
  unfold tr
  exact a

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryEq

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryAction
section



/-! # Using two involutions on an actual forcing site

The condition graph and the name graph are chosen together. Reversing
a matched pair uses the other entry of the same graph. A lifted name
adds one slot while all other entries remain unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

/-- The entries in both directions are saved at the same cost. -/
structure Swap (Γ : List (HF.Formula n)) (M F x y : Fin n) : Prop where
  left : Pf Γ (.mem x M) (2^120)
  right : Pf Γ (.mem y M) (2^120)
  forward : Pf Γ (entry F x y) (2^225)
  back : Pf Γ (entry F y x) (2^225)

theorem Swap.flip (a : Swap Γ M F x y) : Swap Γ M F y x :=
  ⟨a.right,a.left,a.back,a.forward⟩

theorem Swap.map (a : Swap Γ M F x y) (i : Force.extend f Γ Δ) :
    Swap Δ (f M) (f F) (f x) (f y) :=
  ⟨carry i a.left,carry i a.right,carry i a.forward,carry i a.back⟩

structure Setup (Γ : List (HF.Formula n)) (w : Site n) (B M : Fin n) : Prop where
  frame : CheckRank.Frame Γ B M
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  image : Order.closed n law ∈ Γ
  data : Foundation.Data Γ w
  closed : NameClosure Γ w

theorem Setup.map (a : Setup Γ w B M) (i : Force.extend f Γ Δ) :
    Setup Δ (w.map f) (f B) (f M) :=
  ⟨a.frame.map i,Graph.carryPair i a.pair,carry i a.zero,
   DecoderArithmetic.Values.closedMap i a.image,a.data.map i,NameClosure.map a.closed i⟩

/-- Only single refinements, names, active children and one side of a
certificate need to be considered. No forced formula is an input. -/
structure Action (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop where
  side : Side Γ w M F H
  child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q x a y b, Swap Δ (f M) (f F) p q → Swap Δ (f M) (f H) x a →
    Swap Δ (f M) (f H) y b → Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ ((Atoms.EqLogic.active (w.map f) p x y).imp (Atoms.EqLogic.active (w.map f) q a b)) (32*T)
  below : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q t, Swap Δ (f M) (f F) p q →
    Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t q) 512 →
    ∀ X, depth X ≤ 40000 → 32*T ≤ d →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ s, Pf Θ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Θ (edge (w.map (g ∘ f)) s (g p)) 512 →
      Swap Θ (g (f M)) (g (f F)) s (g t) → Pf Θ (rename g X) d) → Pf Δ X (d+2^218)
  name : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y, Pf Δ (named (w.map f) y) 512 → ∀ X, depth X ≤ 40000 → 32*T ≤ d →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ x, Pf Θ (named (w.map (g ∘ f)) x) 512 →
      Swap Θ (g (f M)) (g (f H)) x (g y) → Pf Θ (rename g X) d) → Pf Δ X (d+2^218)

theorem Action.map (s : Action Γ w M F H) (i : Force.extend f Γ Δ) :
    Action Δ (w.map f) (f M) (f F) (f H) :=
  ⟨Side.map s.side i,fun j => s.child (comp i j),fun j => s.below (comp i j),
    fun j => s.name (comp i j)⟩

structure Context (Γ : List (HF.Formula n)) (w : Site n) (B M F H p q : Fin n)
    (σ τ : Fin r → Fin n) : Prop where
  facts : Setup Γ w B M
  action : Action Γ w M F H
  cond : Swap Γ M F p q
  args : ∀ i, Swap Γ M H (σ i) (τ i)
  src : Pf Γ (Force.valid w p) 512
  dst : Pf Γ (Force.valid w q) 512
  fromName : ∀ i, Pf Γ (named w (σ i)) 512
  toName : ∀ i, Pf Γ (named w (τ i)) 512

theorem Context.flip (a : Context Γ w B M F H p q σ τ) :
    Context Γ w B M F H q p τ σ :=
  ⟨a.facts,a.action,a.cond.flip,fun i => (a.args i).flip,a.dst,a.src,a.toName,a.fromName⟩

theorem Context.map (a : Context Γ w B M F H p q σ τ) (i : Force.extend f Γ Δ) :
    Context Δ (w.map f) (f B) (f M) (f F) (f H) (f p) (f q) (f ∘ σ) (f ∘ τ) :=
  ⟨a.facts.map i,a.action.map i,a.cond.map i,fun j => (a.args j).map i,carryValid i a.src,
    carryValid i a.dst,fun j => Foundation.carryName i (a.fromName j),
    fun j => Foundation.carryName i (a.toName j)⟩

def paired : Relation := fun Γ w p q σ τ => ∃ B M F H, Context Γ w B M F H p q σ τ

theorem incidence : Incidence paired where
  reindex := by
    rintro n m r Γ Δ f w p q σ τ ⟨B,M,F,H,h⟩ i
    exact ⟨_,_,_,_,h.map i⟩
  flip := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact ⟨_,_,_,_,h.flip⟩
  below := by
    rintro n r d Γ w p q t σ τ X ⟨B,M,F,H,h⟩ v e s l go
    refine h.action.below (sameContext Γ) p q t h.cond h.src h.dst v e X s l ?_
    intro m Δ f i u a b c
    have k := h.map i
    exact go i u a b ⟨_,_,_,_,k.facts,k.action,c,k.args,a,carryValid i v,k.fromName,k.toName⟩
  name := by
    rintro n r d Γ w p q y σ τ X ⟨B,M,F,H,h⟩ vy s l go
    refine h.action.name (sameContext Γ) y vy X s l ?_
    intro m Δ f i x vx c
    have k := h.map i
    exact go i x vx ⟨_,_,_,_,k.facts,k.action,k.cond,Fin.cases c k.args,k.src,k.dst,
      Fin.cases vx k.fromName,Fin.cases (Foundation.carryName i vy) k.toName⟩
  validity := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.src
  live := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.fromName
  data := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.facts.data
  closed := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.facts.closed
  eq := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩ i j
    have t : Match Γ w B M F H p (σ i) (σ j) q (τ i) (τ j) :=
      ⟨h.facts.frame,h.facts.pair,h.facts.zero,h.facts.image,h.action.side,
        h.cond.forward,(h.args i).forward,(h.args j).forward,h.cond.right,(h.args i).right,(h.args j).right⟩
    exact Match.slots t
  active := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩ i j
    exact h.action.child (sameContext Γ) _ _ _ _ _ _ h.cond (h.args i) (h.args j) h.src h.dst

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryAction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOrder
section



/-! # Reducing the order argument to two graphs at each refinement

Choose the refinement before the graphs. The five parameters are
fixed by the name graph, while the original condition need only
move to a condition compatible with that particular refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

open private setupLaws from Hub.CodeSearchProject
variable {Ω : List (HF.Formula 1)}

/-- The image Separation law can be added once to the input. -/
def context (Ω : List (HF.Formula 1)) := closedAtInput law :: Ω

abbrev inputs (Ω : List (HF.Formula 1)) := Joint.augment (context Ω)

theorem retained (Ω : List (HF.Formula 1)) :
    Order.closed 12 law ∈ site (full (inputs Ω)) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))

def Compatible (Γ : List (HF.Formula n)) (w : Site n) (M p q : Fin n)
    (σ : Fin r → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ F H p' z, Action Θ (w.map (g ∘ f)) (g (f M)) F H →
      Swap Θ (g (f M)) F (g (f p)) p' →
      (∀ i, Swap Θ (g (f M)) H (g (f (σ i))) (g (f (σ i)))) →
      Pf Θ (Force.valid (w.map (g ∘ f)) p') 512 →
      Pf Θ (Force.valid (w.map (g ∘ f)) z) 512 →
      Pf Θ (edge (w.map (g ∘ f)) z p') 512 →
      Pf Θ (edge (w.map (g ∘ f)) z (g t)) 512 →
      Pf Θ .bot (36*T+20000)) →
    Pf Δ .bot (37*T)

theorem dense (s : Setup Γ w B M) (a : Compatible Γ w M p q σ)
    (vp : Pf Γ (Force.valid w p) 512) (v : ∀ i, Pf Γ (named w (σ i)) 512) :
    Dense Γ w p q σ := by
  intro m Δ f i t vt tq go
  apply a i t vt tq
  intro k Θ g j F H p' z action cp fixNames valid vz zp zt
  have e := comp i j
  have live := fun l => Foundation.carryName e (v l)
  exact go j p' z valid vz zp zt incidence
    ⟨_,_,_,_,s.map e,action,cp,fixNames,carryValid e vp,valid,live,live⟩

/-- The remaining local construction at the term order. Its statement
mentions neither the translation of the tested predicate nor the
equality and membership proofs. -/
def Construction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full (inputs Ω))) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 →
    ∀ c L q r, Head.Level Δ b M c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (progressSite.map f) q) 512 →
      Pf Δ (Force.valid (progressSite.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (progressSite.map f) q r) (2^239) →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (progressSite.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) (2^120)) →
          Compatible Δ (progressSite.map f) M q r τ

open private Line.rename_comp from Hub.ClassCost

theorem orders (t : Construction Ω) : Joint.Orders (inputs Ω) := by
  intro m Δ f i W κ U b M a o co k Θ g j c L q r l cut v vr small qr τ live low
  have e := comp i j
  have lws := (setupLaws (withCollection (base (full (inputs Ω))))).map e
  have ns := (setupNumbers (checks (full (inputs Ω)))).map e
  have u : Setup Θ (progressSite.map (g ∘ f)) (g b) (g M) :=
    ⟨(a.map j).high,lws.pair,NumberCases.obtainZero lws.nums.seed,
      DecoderArithmetic.Values.closedMap e (retained Ω),ns.data,ns.closed⟩
  have co' := carry j co
  rw [Head.cofinal,Line.rename_comp] at co'
  have act : Compatible Θ (progressSite.map (g ∘ f)) (g M) q r τ :=
    t e (g W) (g κ) (g U) (g b) (g M) (a.map j) (o.map j) co' c L q r l cut v vr small qr τ live low
  intro l Λ h y
  exact dense u act v live y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointMonotone
section




/-! # A joint site supporting the twenty-first arithmetic law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force DecoderArithmetic
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)}

abbrev test := Filter.lift (Monotone.point 1 0)
def augment (Ω : List (HF.Formula 1)) := closedAtInput (Filter.law test) :: Ω
abbrev laws := Monotone.separation :: Row.Rejection.arithmeticLaws
abbrev rowTheory := Order.closed 5 Monotone.separation :: Commutative.rowTheory 5

theorem includeOld : ∀ p ∈ Commutative.rowTheory 5, p ∈ rowTheory :=
  fun _ h => .tail _ h

theorem lawAt : ∀ p ∈ laws, Order.closed 5 p ∈ rowTheory := by
  intro p h
  change Order.closed 5 p ∈ laws.map (Order.closed 5)
  exact List.mem_map_of_mem h

theorem background (h : Background Ω) : Background (augment Ω) :=
  h.consClosed (Filter.atSetup (Monotone.small.trans (by decide))) (by decide) (by decide)

theorem input (h : Background Ω) :
    Background (base (full (Joint.augment (augment Ω)))) :=
  Joint.input (background h)

theorem imageInput (h : Background Ω) :
    Background (base (full (Joint.augment (Symmetry.Image.context (augment Ω))))) :=
  Joint.input (Symmetry.Image.insert (background h))

theorem assembleAt (h : closedAtInput (Filter.law test) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω)) (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment Ω)))) rowTheory := by
  refine Extra.assemble (ps:=[test]) ?_ ?_ i o r
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Monotone.small
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

theorem assembleRow (i : Nonempty (SitePlan (Joint.theoryAt (augment Ω))))
    (o : Orders (Joint.augment (augment Ω))) (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment (augment Ω))))) rowTheory :=
  assembleAt List.mem_cons_self i o r

theorem assembleImageRow (i : Nonempty (SitePlan (Joint.theoryAt (Symmetry.Image.context (augment Ω)))))
    (o : Orders (Joint.augment (Symmetry.Image.context (augment Ω))))
    (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment (Symmetry.Image.context (augment Ω))))))
      rowTheory :=
  assembleAt (.tail _ List.mem_cons_self) i o r

open Row
variable {n : Nat} {Γ Δ : List (HF.Formula n)}

private theorem consIncl {α : Type} {A B : List α} (p : α)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ p :: A, u ∈ p :: B := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  exact .tail _ (i _ h)

private theorem mapIncl {α β : Type} {A B : List α} (f : α → β)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ A.map f, u ∈ B.map f := by
  intro q h
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (i _ j)

private theorem appendIncl {α : Type} {A B : List α} (L : List α)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ L ++ A, u ∈ L ++ B := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ (i _ h)

private theorem insideIncl (i : ∀ u ∈ Γ, u ∈ Δ) (k : Nat) (p : HF.Formula (n+k)) :
    ∀ u ∈ Recognize.inside Γ k p, u ∈ Recognize.inside Δ k p := by
  induction k with
  | zero => exact consIncl p i
  | succ k ih =>
    rw [Recognize.inside,Recognize.inside]
    exact consIncl _ (mapIncl _ (ih (ex p)))

theorem whereIncl {A B : List (HF.Formula 5)} (i : ∀ u ∈ A, u ∈ B) :
    ∀ u ∈ Recognize.whereAt A, u ∈ Recognize.whereAt B := by
  have ctx : ∀ u ∈ Row.context A, u ∈ Row.context B :=
    appendIncl _ (mapIncl _ i)
  have outer : ∀ u ∈ Row.other A, u ∈ Row.other B := consIncl _ ctx
  have inner : ∀ u ∈ Row.opened A, u ∈ Row.opened B :=
    consIncl _ (mapIncl _ (consIncl _ (mapIncl _ outer)))
  exact insideIncl inner 7 Recognize.fields

theorem remainingIncl {A B : List (HF.Formula 5)} (i : ∀ u ∈ A, u ∈ B)
    (h : Row.Input.Remaining A) : Row.Input.Remaining B := by
  have w := whereIncl i
  exact ⟨h.reject.weaken w,h.mp.weaken (consIncl _ w),h.generalize.weaken (consIncl _ w),
    h.weaken.weaken (consIncl _ w),h.substitute.weaken (consIncl _ w),
    fun j u => (h.prop j u).weaken (consIncl _ w),
    fun j u => (h.quant j u).weaken (consIncl _ w)⟩

theorem reportIncl {A B : List (HF.Formula 0)} (i : ∀ u ∈ A, u ∈ B)
    (h : Rejection.TagReport A) : Rejection.TagReport B :=
  Deriv.weaken h (appendIncl _ (consIncl _ (mapIncl _ i)))

theorem liftReport (h : Row.Rejection.TagReport Row.Rejection.arithmeticLaws) :
    Row.Rejection.TagReport laws :=
  reportIncl (fun _ i => .tail _ i) h

theorem liftRemaining (h : Row.Input.Remaining (Commutative.rowTheory 5)) :
    Row.Input.Remaining rowTheory :=
  remainingIncl includeOld h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointMonotone
