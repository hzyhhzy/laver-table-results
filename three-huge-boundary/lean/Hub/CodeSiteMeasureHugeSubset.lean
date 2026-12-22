import Hub.CodeSiteNumericBinderRows
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteRankCollectionListedNames
import Hub.ForcingSignedForward
import Hub.CodeSiteRankCollectionLogic
import Hub.CodeSiteBuildRows
import Hub.CodeSiteMeasureGraphBounds
import Two.Theory
import Hub.CodeSiteMeasureMovesRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeSubset
section


/-! # Closure of the old names under subsets at the upper limit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private Force.trRename from Hub.CodeSiteTagRank

namespace High

/-- The actual power-name lies in the old domain. The upper construction
gives its action on arbitrary names, including names outside the domain. -/
theorem withPower (s : State Γ α D S) (hx : Pf Γ (.mem x S) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f S)) T → Power.Rows Δ (targetSite (f ∘ α)) (f x) z →
      Pf Δ .bot k) : Pf Γ .bot (max k (6*T)+2^123) := by
  obtain ⟨ps,W,M,L,H,e,u,run,a⟩ := s.high
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h : Inside Ξ (targetSite α) L x (2^243) :=
    ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have b : Pf Ξ .bot (max k (3*T)+2^122) := by
    refine pad (Upper.allocate (d:=max k (3*T)+20) (comp e i) (Upper.move u i)
      Funded.powerPaid Funded.recodePaid run h ?_) (by unfold T; omega)
    intro m Δ f j J z l _ rows
    let R := HF.Formula.mem z (f S)
    have o := Force.addContext Δ R
    have t := go (comp (comp i j) o) z (get List.mem_cons_self) (rows.map o)
    exact (((a.map (comp i j)).old l).cut t).enlarge (of_decide_eq_true rfl)
      (by unfold T; omega)
  apply ((Cross.inside a hx).cut ((Order.extra P (s.live hx)).cut b)).enlarge
  · simp only [price,depth,K,Force.named]
    omega
  unfold T
  omega

private theorem guardSubsetOf (l : Fin r)
    (read : ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {τ : Fin (r+1) → Fin n},
      Force.Laws Γ w → Pf Γ (Force.valid w p) 512 → Pf Γ (tr w p τ G) (2*T) →
      Pf Γ (tr w p τ (Superhuge.subset 0 l.succ)) (3*T)) : Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx arg go
  have yes := read s.last.order v arg
  rw [show Superhuge.subset (0 : Fin (r+1)) l.succ =
      rename (two 0 l.succ) Power.query from rfl, Force.trRename,SetArithmetic.two_map] at yes
  refine pad (withPower (k:=k+400) s (ns l) ?_) (by unfold T at *;omega)
  intro m Δ f i z nz rows
  have s' := s.map i
  have v' := carryValid i v
  let P := tr (targetSite (f ∘ α)) (f p) (two (f x) (f (σ l))) Power.query
  have o := Force.addContext Δ P
  have h : Pf Δ P (3*T) := by
    have a := carryTr i yes
    rw [SetArithmetic.two_map] at a
    exact a
  have l' := s'.toState.last
  have refl := ap (l'.here.refl (f p) (f (σ l))) v'
  have mem := Power.backward (y:=f x) (x:=f (σ l)) (l'.map o) (rows.map o)
    (Order.extra P v') (Order.extra P (carry i nx))
    (pad (Order.extra P refl) (by decide)) (get List.mem_cons_self)
  have self := Force.self l'.order (pad v' (by decide))
  refine pad (Foundation.witness (k:=k+10) (mem.inlineProof h) (pad v' (by decide))
    self ?_) (by unfold T at *;omega)
  intro r Ξ g j q y vq qp act eq
  have child := (s'.toState.map j).child (p:=q) (y:=y) (carry j nz) act
  let Q := HF.Formula.mem y (g (f S))
  have o' := Force.addContext Ξ Q
  have bad := go (comp (comp i j) o') q y (Order.extra Q vq)
    (pad (Order.extra Q qp) (by decide)) (get List.mem_cons_self) (Order.extra Q eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *;omega)

theorem guardSubset (l : Fin r) : Guard (Superhuge.subset 0 l.succ) :=
  guardSubsetOf l fun _ _ yes => pad yes (by decide)

/-- A subset test still bounds the new variable when the guard also
requires a specified order type. -/
theorem guardSubsetAnd (l : Fin r) (small : depth G ≤ 1000) :
    Guard (andF (Superhuge.subset 0 l.succ) G) :=
  guardSubsetOf l fun laws v yes =>
    pad (firstAt laws v (of_decide_eq_true rfl) small yes) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeSubset

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeBound
section




/-! # Pair and union at the upper listing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

namespace High
open private setupLaws from Hub.CodeSearchProject
open private PairRows.withTags PairRows.below from Hub.CodeSiteRankPairLive
open private Upper.stages from Hub.CodeSiteRankPowerComparison
open Upper (index move head)
variable {U : Fin n} {ps : List (HF.Formula 5)}

/-- Form the pair at the upper listing using its rank estimate and the
unchanged ground pairing axioms. -/
private theorem withPairAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ (index α L) U W M)
    (l : Inside Γ (targetSite α) L x (57+2^120))
    (r : Inside Γ (targetSite α) L y (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Inside Δ (targetSite (f ∘ α)) (f L) z (2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+1200) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (PairRows.withTags (d:=d+96) k x y ?_) (by omega)
  intro m Δ f i c u v t h g j o
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) o (of_decide_eq_true rfl) ?_
  intro s Θ w r₀ b z p
  have e₀ := comp i r₀
  have L := l.map e₀
  have R := r.map e₀
  have F := (move a e₀).data
  have P : PairRows Θ (w (f x)) (w (f y)) z :=
    ⟨w c,w u,w v,carry r₀ h,carry r₀ g,carry r₀ j,p.both⟩
  have bound := PairRows.below (c:=w c) F.low (k.map e₀) (carry r₀ h)
    L.low R.low (carry r₀ g) (carry r₀ j) (carry r₀ o) p
  exact body e₀ z P (P.eligible (k.map e₀) F L.live R.live bound)

/-- Union only needs the forward row inclusion for the common bound. -/
private theorem withUnionAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ (index α L) U W M)
    (run : Upper.AtHead (Funded.inputs ps))
    (low : Inside Γ (targetSite α) L u (2^225))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Union.Compress Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+2^121) := by
  refine pad (Union.withOrder (d:=max d (2^243)+2^120+2048) e un.data.low.ground.equality ?_)
    (by omega)
  intro Δ i _ O
  let P := HF.Formula.mem u L
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 9)
  let S := Head.limitAt (α 9)
  let Ξ := S :: R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have ij : Force.extend id Γ Ξ := comp i j
  have lim : Pf Ξ S 0 := get List.mem_cons_self
  have co : Pf Ξ R 48 := get (.tail _ List.mem_cons_self)
  have m : Pf Ξ P 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have l : Pf Ξ Q 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have e' := comp e ij
  have un' := move un ij
  have b := Upper.stages (α:=α) (u:=u) (d:=d+160) e' un' (O.map j) lim co m l run Funded.recodePaid
    (by
      intro k Λ f h γ J st _
      have r := comp ij h
      have a := Union.readyAt Funded.unionPaid (comp e r)
      refine Union.withRows (Q:=.bot) (d:=d) a (targetSite (f ∘ α)) (f u) J
        (of_decide_eq_true rfl) ?_
      intro p Υ g g' z rows
      have b := comp r g'
      have u' := move un b
      have F := Upper.stageMap st g'
      have t := Upper.eligible (comp e b) u' F (rows.live u'.data.low.ground.equality) rows.sub
      have s : Inside Ξ (targetSite α) L u (57+2^120) :=
        ⟨pad m (by decide),pad l (by decide)⟩
      exact go b z t (Union.Rows.compress rows F u' (s.map (comp h g'))))
  have atHead := head (comp e i)
  have lim' : Pf Δ S 256 := atHead.1
  have co' : Pf Δ R 256 := atHead.2
  have a := (b.inlineProof (Order.extra R (Order.extra Q (Order.extra P lim')))).inlineProof
    (Order.extra Q (Order.extra P co'))
  have live : Pf Δ Q (2^243) := pad (carry i low.live) (by decide)
  have mem : Pf Δ P (2^243) := pad (carry i low.low) (by decide)
  apply (mem.cut ((Order.extra P live).cut a)).enlarge
  · simp only [Q,P,Force.named,price,depth,Force.K]
    omega
  omega

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCommon
section



/-! # An old common bound for two old sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

namespace High


private theorem carried (a : Foundation.Data Γ w) (e : Order.EqEnv Γ)
    (pair : PairRows Γ x y u) (rows : Union.Compress Γ w u z)
    {t : Fin n} (ht : t = x ∨ t = y) :
    Pf Γ (tr w p (two t z) Power.query) (12*T) := by
  unfold Power.query Superhuge.subset
  refine pad (forallI (d:=10*T+20) (by decide) ?_) (by decide)
  intro m Δ f i b _
  refine belowI (d:=10*T+10) (by decide) ?_
  intro l Θ g j q vq _ h
  rw [atomicAt] at h ⊢
  have ij := comp i j
  have D := a.map ij
  refine pad (Decide.regular (σ:=two (g b) (g (f z))) (d:=9*T) D vq
    (.mem 0 1) (by decide) ?_) (by decide)
  intro l' Ξ k' o r vr rq no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=8*T+900) (carryMem o h) vr rq ?_) (by decide)
  intro l'' Λ h' h'' s b' vs sr act eq
  have ext := comp ij (comp o h'')
  have d := a.map ext
  have both := (pair.map ext).both (e.map ext) (w.map (h' ∘ k' ∘ g ∘ f)) s
  have outer : Pf Λ (Atoms.EqLogic.active (w.map (h' ∘ k' ∘ g ∘ f)) s
      (h' (k' (g (f t)))) (h' (k' (g (f u))))) 512 := by
    rcases ht with rfl|rfl
    · exact both.1
    · exact both.2
  have yes := rows ext s _ b' vs outer act
  have mem := assignChild d vs (pad yes (by decide)) eq
  exact pad (denyMem vs sr (carryNotMem h'' no) mem) (by decide)

theorem withCommon (s : State Γ α D S) (hx : Pf Γ (.mem x S) T)
    (hy : Pf Γ (.mem y S) T) (p : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f S)) T →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (two (f x) z) Power.query) (12*T) →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (two (f y) z) Power.query) (12*T) →
      Pf Δ .bot k) : Pf Γ .bot (max k (6*T)+2^123) := by
  obtain ⟨ps,W,M,L,H,e,u,run,a⟩ := s.high
  let A := HF.Formula.mem x L
  let B := HF.Formula.mem y L
  let C := named (targetSite α) x
  let E := named (targetSite α) y
  let Θ := E :: C :: B :: A :: Γ
  have i : Force.extend id Γ Θ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  have l : Inside Θ (targetSite α) L x (57+2^120) :=
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get (.tail _ List.mem_cons_self)⟩
  have r : Inside Θ (targetSite α) L y (57+2^120) :=
    ⟨get (.tail _ (.tail _ List.mem_cons_self)),get List.mem_cons_self⟩
  have bad : Pf Θ .bot (max k (4*T)+2^122) := by
    refine pad (withPairAt (d:=max k (4*T)+2^121+200)
      (comp e i) (Upper.move u i) l r ?_) (by unfold T;omega)
    intro m Δ f j b pair low
    have ij := comp i j
    refine pad (withUnionAt (d:=max k (4*T)+10) (comp e ij) (Upper.move u ij) run low ?_)
      (by unfold T;omega)
    intro h Ξ g o z lz rows
    have ext := comp ij o
    let P := HF.Formula.mem z (g (f S))
    have t := Force.addContext Ξ P
    have ft := comp ext t
    have N := (s.map ft).toState.last
    have eq := (a.map ft).data.low.ground.equality
    have pr := pair.map (comp o t)
    have out := go ft z (get List.mem_cons_self)
      (carried N eq pr (rows.map t) (.inl rfl))
      (carried N eq pr (rows.map t) (.inr rfl))
    exact (((a.map ext).old lz).cut out).enlarge (of_decide_eq_true rfl) (by unfold T;omega)
  have left := Cross.inside a hx
  have right := Order.extra A (Cross.inside a hy)
  have first := Order.extra B (Order.extra A (s.live hx))
  have second := Order.extra C (Order.extra B (Order.extra A (s.live hy)))
  apply (left.cut (right.cut (first.cut (second.cut bad)))).enlarge
  · simp only [price,depth,K,Force.named]
    omega
  unfold T
  omega

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

/-! # Any map between subsets of a common bound lies in its third power -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High.Map
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (transitiveFormula)
open SetArithmetic (rename three)
open Measure (Pr specialize take ap pad)
open Measure.Seed.Support (Env doubletonOut orCases recordF equality)
open Superhuge (subset both)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v t a k l : Fin n}

open private Checked.Card.power Checked.Card.pairIn Checked.Card.includeSub
  from Hub.ForcingSignedForward

def graphTests : List (HF.Formula 7) :=
  [subset 0 2, subset 1 2, Superhuge.mapOn 3 0 1, rename (three 4 2 0) Power.claim,
    rename (three 5 4 0) Power.claim, rename (three 6 5 0) Power.claim] ++ equality

private theorem includeRow (s : Pr Γ (subset x y) 0) (h : Pr Γ (.mem z x) d) :
    Pr Γ (.mem z y) (d+4) :=
  pad (ap (specialize s z (of_decide_eq_true rfl)) h) (by omega)

private theorem rowIn (h : Env Γ) (l₁ : Pr Γ (Checked.Card.power l u) 0) (l₂ : Pr Γ (Checked.Card.power u v) 0)
    (ak : Pr Γ (subset a l) 0) (kl : Pr Γ (subset k l) 0)
    (row : Pr Γ (ex (ex (recordF z a k))) 80) : Pr Γ (.mem z v) 612 := by
  let body := recordF z a k
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} (p : Pr Γ P 0) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) 0 :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (Checked.Card.power l.succ.succ u.succ.succ) 0 := lift l₁
  have hi : Pr Θ (Checked.Card.power u.succ.succ v.succ.succ) 0 := lift l₂
  have ka : Pr Θ (subset a.succ.succ l.succ.succ) 0 := lift ak
  have lk : Pr Θ (subset k.succ.succ l.succ.succ) 0 := lift kl
  have raw : Pr Θ (recordF z a k) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have xl := includeRow ka (raw.left (of_decide_eq_true rfl))
  have yl := includeRow lk (rest.left (of_decide_eq_true rfl))
  have result := Checked.Card.pairIn E lo hi (pad xl (by decide)) (pad yl (by decide))
    (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ v.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact row.exE (q:=.mem z v) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem graphBound : Pr graphTests (.mem 3 6) 4000 := by
  have E : Env graphTests :=
    ⟨List.mem_append_right _ List.mem_cons_self,
     List.mem_append_right _ (.tail _ List.mem_cons_self),
     List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)),
     List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩
  have ak : Pr graphTests (subset 0 2) 0 := take List.mem_cons_self
  have kl : Pr graphTests (subset 1 2) 0 :=
    take (.tail _ List.mem_cons_self)
  have fn : Pr graphTests (Superhuge.mapOn 3 0 1) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have p₁ : Pr graphTests (Checked.Card.power 2 4) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p₂ : Pr graphTests (Checked.Card.power 4 5) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p₃ : Pr graphTests (Checked.Card.power 5 6) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  unfold Superhuge.mapOn at fn
  have rows : Pr graphTests (.all (.imp (.mem 0 4) (ex (ex (recordF 0 1 2))))) 72 :=
    Measure.pad ((fn.right (by decide +kernel)).right (by decide +kernel)) (by decide)
  let hit := HF.Formula.mem (0 : Fin 8) 4
  let Δ := hit :: graphTests.map (rename Fin.succ)
  have lift {P : HF.Formula 7} (h : Pr graphTests P 0) : Pr Δ (rename Fin.succ P) 0 :=
    Order.AtRank.extra hit (h.subst Fin.succ)
  have recd : Pr Δ (ex (ex (recordF 0 1 2))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have part : Pr Δ (.mem 0 6) 612 := rowIn (l:=3) (u:=5) (a:=1) (k:=2) (E.next hit)
    (lift p₁) (lift p₂) (lift ak) (lift kl) recd
  have sub : Pr graphTests (subset 3 5) 618 := part.impI.allI.enlarge (by decide) le_rfl
  exact pad (Checked.Card.includeSub p₃ sub) (by decide)

/-! ## Forcing the graph bound at the same seven names -/
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Force.trRename from Hub.CodeSiteTagRank
variable {h : Nat} {w : Site n} {ρ : Fin 7 → Fin n} {p : Fin n}

attribute [local irreducible] Force.tr

private theorem literalLaw {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

private theorem room : ∀ q ∈ graphTests, depth q ≤ 2^220 := by
  simp only [graphTests,equality,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem boundAt (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (names : ∀ j, Pf Γ (Force.named w (ρ j)) T)
    (left : Pf Γ (tr w p ρ (subset 0 2)) (60*T))
    (right : Pf Γ (tr w p ρ (subset 1 2)) (60*T))
    (fn : Pf Γ (tr w p ρ (Superhuge.mapOn 3 0 1)) (60*T))
    (p₁ : Pf Γ (tr w p ρ (rename (three 4 2 0) Power.claim)) (60*T))
    (p₂ : Pf Γ (tr w p ρ (rename (three 5 4 0) Power.claim)) (60*T))
    (p₃ : Pf Γ (tr w p ρ (rename (three 6 5 0) Power.claim)) (60*T)) :
    Pf Γ (tr w p ρ (.mem 3 6)) (61*T) := by
  have eq : ForcedUnique.Equalities Γ w p (60*T) := ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ graphTests (60*T) := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [graphTests,equality,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact left
    · exact right
    · exact fn
    · exact p₁
    · exact p₂
    · exact p₃
    · exact literalLaw eq.refl
    · exact literalLaw eq.symm
    · exact literalLaw eq.trans
    · exact literalLaw eq.mem
  exact Force.pad (b.force graphBound le_rfl room A.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High.Map
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeMap
section




/-! # Old representatives for maps with old source and target -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

namespace High
open private Force.trRename from Hub.CodeSiteTagRank
variable {a g v : Fin n}

private theorem shortNames (ns : ∀ i, Pf Γ (named w (σ i)) (5*T))
    (go : ∀ {Δ}, Force.extend id Γ Δ → (∀ i, Pf Δ (named w (σ i)) T) → Pf Δ .bot k) :
    Pf Γ .bot (max k (5*T)+4*r) := by
  induction r generalizing Γ with
  | zero =>
    exact pad (go (Force.sameContext Γ) fun i => i.elim0) (by omega)
  | succ r ih =>
    let P := named w (σ 0)
    have i := Force.addContext Γ P
    have next : Pf (P::Γ) .bot (max k (5*T)+4*r) := by
      refine ih (σ:=σ ∘ Fin.succ) (fun j => carry i (ns j.succ)) ?_
      intro Δ o a
      exact go (comp i o) (Fin.cases (carry o (get List.mem_cons_self)) a)
    exact ((ns 0).cut next).enlarge (of_decide_eq_true rfl) (by omega)

private theorem lawAt (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (rows : Power.Rows Γ (targetSite α) x y) (u : Fin n) :
    Pf Γ (tr (targetSite α) p (three y x u) Power.claim) (60*T) := by
  obtain ⟨ps,W,M,L,H,e,un,run,a⟩ := s.high
  have A := s.toState.last
  let P := eqAt (targetSite α) p x x
  have i := Force.addContext Γ P
  have h := Power.law (x:=x) (A.map i) ((Union.preorderAt e).map i) (rows.map i)
    (Order.extra P v) (get List.mem_cons_self) u
  exact pad (h.inlineProof (ap (A.here.refl p x) v)) (by decide)

private def slots (x y z g a b c : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases z (Fin.cases g (three a b c))))

private theorem boundMap (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (ρ : Fin 7 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) T)
    (left : Pf Γ (tr (targetSite α) p (two (ρ 0) (ρ 2)) Power.query) (12*T))
    (right : Pf Γ (tr (targetSite α) p (two (ρ 1) (ρ 2)) Power.query) (12*T))
    (fn : Pf Γ (tr (targetSite α) p (three (ρ 3) (ρ 0) (ρ 1))
      (Superhuge.mapOn 0 1 2)) (2*T))
    (a : Power.Rows Γ (targetSite α) (ρ 2) (ρ 4))
    (b : Power.Rows Γ (targetSite α) (ρ 4) (ρ 5))
    (c : Power.Rows Γ (targetSite α) (ρ 5) (ρ 6)) :
    Pf Γ (memAt (targetSite α) p (ρ 3) (ρ 6)) (61*T) := by
  obtain ⟨ps,W,M,L,H,e,un,run,domain⟩ := s.high
  have l := lawAt s v a (ρ 0)
  have m := lawAt s v b (ρ 0)
  have h := lawAt s v c (ρ 0)
  have out : Pf Γ (tr (targetSite α) p ρ (.mem 3 6)) (61*T) := by
    refine Map.boundAt s.toState.last un.closure (pad v (by decide)) names ?_ ?_ ?_ ?_ ?_ ?_
    · change Pf Γ (tr _ _ _ (rename (two 0 2) Power.query)) _
      rw [Force.trRename,SetArithmetic.two_map]
      exact pad left (by decide)
    · change Pf Γ (tr _ _ _ (rename (two 1 2) Power.query)) _
      rw [Force.trRename,SetArithmetic.two_map]
      exact pad right (by decide)
    · change Pf Γ (tr _ _ _ (rename (three 3 0 1) (Superhuge.mapOn 0 1 2))) _
      rw [Force.trRename,SetArithmetic.three_map]
      exact pad fn (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact l
    · rw [Force.trRename,SetArithmetic.three_map]
      exact m
    · rw [Force.trRename,SetArithmetic.three_map]
      exact h
  rw [atomicAt] at out
  exact out

private theorem useBound (hk : 80*T ≤ k) (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (ρ : Fin 7 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) (5*T))
    (left : Pf Γ (tr (targetSite α) p (two (ρ 0) (ρ 2)) Power.query) (12*T))
    (right : Pf Γ (tr (targetSite α) p (two (ρ 1) (ρ 2)) Power.query) (12*T))
    (fn : Pf Γ (tr (targetSite α) p (three (ρ 3) (ρ 0) (ρ 1))
      (Superhuge.mapOn 0 1 2)) (2*T))
    (a : Power.Rows Γ (targetSite α) (ρ 2) (ρ 4))
    (b : Power.Rows Γ (targetSite α) (ρ 4) (ρ 5))
    (c : Power.Rows Γ (targetSite α) (ρ 5) (ρ 6)) :
    Pf Γ (.mem (ρ 6) S) T → Seeking Γ α S p (ρ 3) k → Pf Γ .bot (k+1000) := by
  intro old seek
  refine pad (shortNames (σ:=ρ) (k:=k+900) names ?_) (by unfold T at *;omega)
  intro Δ i small
  have l : Pf Δ (memAt (targetSite α) p (ρ 3) (ρ 6)) (61*T) :=
    boundMap (s.map i) (carryValid i v) ρ small (carryTr i left) (carryTr i right)
      (carryTr i fn) (a.map i) (b.map i) (c.map i)
  let P := memAt (targetSite α) p (ρ 3) (ρ 6)
  have j := Force.addContext Δ P
  have ij := comp i j
  have data := (s.map ij).toState
  have t := carryValid ij v
  have bad := Seeking.close (Seeking.parent (seek.map ij) data t (get List.mem_cons_self))
    data t (carry ij old)
  apply (l.cut bad).enlarge _ (by unfold T at *;omega)
  have sm : depth (memAt (targetSite α) p (ρ 3) (ρ 6)) ≤ 86 := by
    unfold memAt tr
    exact (Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p
      (targetSite α).carrier (targetSite α).order (targetSite α).names (two (ρ 3) (ρ 6))).trans
      (by decide)
  simp only [price,depth,K]
  omega

private theorem throughMap (hk : 80*T ≤ k) (s : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (fn : Pf Γ (tr (targetSite α) p (three g x y) (Superhuge.mapOn 0 1 2)) (2*T))
    (seek : Seeking Γ α S p g k) : Pf Γ .bot (k+T) := by
  refine pad (withCommon (k:=k+4*2^123) s nx ny p ?_) (by unfold T at *;omega)
  intro m Δ f i z nz left right
  refine pad (withPower (k:=k+3*2^123) (s.map i) nz ?_) (by unfold T at *;omega)
  intro n₁ Ξ f₁ i₁ z₁ nz₁ pow₁
  have e₁ := comp i i₁
  refine pad (withPower (k:=k+2*2^123) (s.map e₁) nz₁ ?_) (by unfold T at *;omega)
  intro n₂ Λ f₂ i₂ z₂ nz₂ pow₂
  have e₂ := comp e₁ i₂
  refine pad (withPower (k:=k+1000) (s.map e₂) nz₂ ?_) (by unfold T at *;omega)
  intro n₃ Θ f₃ i₃ z₃ nz₃ pow₃
  have e := comp e₂ i₃
  have j := comp i₂ i₃
  have o := comp i₁ j
  let t := f₃ ∘ f₂ ∘ f₁ ∘ f
  let ρ := slots (t x) (t y) (f₃ (f₂ (f₁ z))) (t g) (f₃ (f₂ z₁)) (f₃ z₂) z₃
  have data := s.map e
  have names : ∀ u, Pf Θ (named (targetSite (t ∘ α)) (ρ u)) (5*T) :=
    Fin.cases (data.live (carry e nx)) (Fin.cases (data.live (carry e ny))
      (Fin.cases (data.live (carry o nz)) (Fin.cases (pad (carry e ng) (by decide))
        (Fin.cases (data.live (carry j nz₁)) (Fin.cases (data.live (carry i₃ nz₂))
          (Fin.cases (data.live nz₃) fun i => i.elim0))))))
  have l := carryTr o left
  have r := carryTr o right
  have m := carryTr e fn
  rw [SetArithmetic.two_map] at l r
  rw [SetArithmetic.three_map] at m
  exact useBound hk data (carryValid e v) ρ names l r m (pow₁.map j) (pow₂.map i₃)
    pow₃ nz₃ (seek.map e)

/-- Every graph with old domain and codomain is bounded. Extra conclusions,
including injectivity and order preservation, do not enter this argument. -/
private theorem guardVia (i j : Fin r)
    (getMap : ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
      {ρ : Fin (r+1) → Fin n}, Force.Laws Γ w → Pf Γ (Force.valid w p) 512 →
      Pf Γ (tr w p ρ G) (2*T) → Pf Γ (tr w p ρ (Superhuge.mapOn 0 i.succ j.succ)) (4*T)) :
    Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  have f := getMap s.toState.last.order v yes
  rw [show Superhuge.mapOn 0 i.succ j.succ =
    rename (three 0 i.succ j.succ) (Superhuge.mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at f
  let P := tr (targetSite α) p (three x (σ i) (σ j)) (Superhuge.mapOn 0 1 2)
  change Pf Γ P (4*T) at f
  have o := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (k+T) := by
    refine throughMap hk (s.map o) (carryValid o v) (carry o (ns i))
      (carry o (ns j)) (carry o nx) (get List.mem_cons_self) ?_
    intro m Δ g l q z vq qp nz eq
    exact go (comp o l) q z vq (pad qp (by decide)) nz eq
  apply (f.cut bad).enlarge _ (by unfold T at *;omega)
  have t : depth P ≤ 86+4*depth (Superhuge.mapOn (0 : Fin 3) 1 2) := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have sm : depth (Superhuge.mapOn (0 : Fin 3) 1 2) ≤ 100 := by decide +kernel
  simp only [K,price,depth]
  omega

theorem guardMap (i j : Fin r) : Guard (Superhuge.mapOn 0 i.succ j.succ) :=
  guardVia i j (fun _ _ h => pad h (by decide))

private theorem mapFromBijection
    (a : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (yes : Pf Γ (tr w p σ (Superhuge.bijective l i j)) d) :
    Pf Γ (tr w p σ (Superhuge.mapOn l i j)) (max d T+81000) := by
  have sm := bijectiveSize l i j
  unfold Superhuge.bijective at yes sm
  rw [GraphKit.depth_and] at sm
  exact firstAt a v (by omega) (by omega) yes

theorem guardBijection (i j : Fin r) : Guard (Superhuge.bijective 0 i.succ j.succ) :=
  guardVia i j (fun a v h => pad (mapFromBijection a v h) (by decide))

theorem guardOrder (i j : Fin r) (Q : HF.Formula (r+1)) (sm : depth Q ≤ 500) :
    Guard (andF (Superhuge.bijective 0 i.succ j.succ) Q) := by
  refine guardVia i j ?_
  intro n Γ w p ρ a v h
  have b := firstAt a v ((bijectiveSize 0 i.succ j.succ).trans (by decide))
    (sm.trans (by decide)) h
  exact pad (mapFromBijection a v b) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCardSucc
section


/-! # Successor and its bounded membership test in the cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private Force.trRename from Hub.CodeSiteTagRank

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Cross.split Cross.merge from Hub.CodeSiteRankCollectionLogic

private theorem guardSuccMember (i : Fin r) : Guard (orF (.mem 0 i.succ) (.eq 0 i.succ)) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  have no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N (.mem 0 i.succ))) (k+210) := by
    refine belowI (d:=k+200) (of_decide_eq_true rfl) ?_
    intro m Δ f l q vq qp mem
    rw [Union.botAt]
    rw [atomicAt] at mem
    have a := s.map l
    have refl := Force.self a.last.order (pad vq (by decide))
    refine pad (Foundation.witness (k:=k+3) (x:=f x) (y:=f (σ i)) mem
      (pad vq (by decide)) refl ?_) (by unfold T at *; omega)
    intro b Ξ g j r y vr rq act eq
    have lj := comp l j
    have rp := Collection.nextEdge (s.map lj).last (carryValid j vq) vr
      (pad (carryValid lj v) (by decide)) rq (carryEdge j qp)
    have child := (s.map lj).child (p:=r) (y:=y) (carry lj (ns i)) act
    let P := HF.Formula.mem y (g (f S))
    have o := Force.addContext Ξ P
    have bad := go (comp lj o) r y (Order.extra P vr) (Order.extra P rp)
      (get List.mem_cons_self) (Order.extra P eq)
    exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)
  have refl := Force.self s.last.order (pad v (by decide))
  have right := Force.mp (a:=N (.mem 0 i.succ)) (b:=.eq 0 i.succ)
    (e:=k+210) (of_decide_eq_true rfl) yes (pad v (by unfold T at hk; omega))
    (pad refl (by unfold T at hk ⊢; omega)) no
  rw [eqTr] at right
  let P := eqAt (targetSite α) p x (σ i)
  have l := Force.addContext Γ P
  have bad := go l p (σ i) (Order.extra P v) (pad (Order.extra P refl) (by decide))
    (Order.extra P (ns i)) (get List.mem_cons_self)
  apply (right.cut bad).enlarge _ (by unfold T at hk ⊢; omega)
  have sm : depth (eqAt (targetSite α) p (Fin.cases x σ 0)
      (Fin.cases x σ i.succ)) ≤ 86 := Atoms.EqLogic.eqDepth ..
  simp only [price,K,depth]
  omega

private theorem upSuccMember (i : Fin r) : Up (orF (.mem 0 i.succ) (.eq 0 i.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upImp (downNot (upMem 0 i.succ) (of_decide_eq_true rfl))
    (upEq 0 i.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem downSuccMember (i : Fin r) : Down (orF (.mem 0 i.succ) (.eq 0 i.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downImp (upNot (downMem 0 i.succ) (of_decide_eq_true rfl))
    (downEq 0 i.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upSucc (i l : Fin r) : Up (VonNeumannArithmetic.successor i l) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 l.succ
  let H : HF.Formula (r+1) := orF (.mem 0 i.succ) (.eq 0 i.succ)
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := Cross.split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (33*T) :=
    Up.raise (upGuard (guardMem l) (downMem 0 l.succ) (upSuccMember i)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (33*T) :=
    Up.raise (upGuard (guardSuccMember i) (downSuccMember i) (upMem 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (Cross.merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem downSucc (i l : Fin r) : Down (VonNeumannArithmetic.successor i l) (10*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAnd
    (downImp (upMem 0 l.succ) (downSuccMember i) (of_decide_eq_true rfl))
    (downImp (upSuccMember i) (downMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

end Cross
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCardSucc

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCard
section




/-! # Upward transfer of uncountable cardinality using the checked set of numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private Force.trRename from Hub.CodeSiteTagRank

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Cross.split Cross.merge from Hub.CodeSiteRankCollectionLogic

private theorem upEmpty (l : Fin r) : Up (VonNeumannArithmetic.empty l) (33*T) :=
  Up.raise (upGuard (guardMem l) (downMem 0 l.succ) upBot (of_decide_eq_true rfl)) (by decide)

private theorem downEmpty (l : Fin r) : Down (VonNeumannArithmetic.empty l) (9*T) :=
  Down.raise (downAll (downNot (upMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

theorem upInductive (l : Fin r) : Up (LaverWA0.VonNeumannArithmetic.inductiveSet l) (37*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd
    (upEx (upAnd (upEmpty 0) (upMem 0 l.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (upGuard (guardMem l) (downMem 0 l.succ)
      (upEx (upAnd (upSucc 1 0) (upMem 0 l.succ.succ) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem guardRight (l : Fin r) (sm : depth (andF G (.mem 0 l.succ)) ≤ 1000) :
    Guard (andF G (.mem 0 l.succ)) :=
  guardShows (j:=l) (ShowsMember.right (memberShows 0 l.succ) sm) (by decide)

theorem downInductive (l : Fin r) : Down (LaverWA0.VonNeumannArithmetic.inductiveSet l) (34*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have start : Guard (andF (VonNeumannArithmetic.empty 0) (.mem 0 l.succ)) :=
    guardRight l (of_decide_eq_true rfl)
  have step : Guard (andF (VonNeumannArithmetic.successor 1 0) (.mem 0 l.succ.succ)) :=
    guardRight l.succ (of_decide_eq_true rfl)
  exact pad (downAnd
    (downEx start (downAnd (downEmpty 0) (downMem 0 l.succ) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (downAll (downImp (upMem 0 l.succ)
      (downEx step (downAnd (downSucc 1 0) (downMem 0 l.succ.succ) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downNumber (l : Fin r) : Down (number l) (38*T) :=
  Down.raise (downAll (downImp (upInductive 0) (downMem l.succ 0)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

/-- The old universal test for a number applies to each old set in the
ambient forcing. We will specialize this to the check of ω. -/
theorem numberOver (l : Fin r)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ (number l)) 512) :
    Over Γ α S p σ (.imp (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (.mem l.succ 0)) (35*T) := by
  intro m Δ f i y old
  exact pad (overAll (upImp (downInductive 0) (upMem l.succ 0) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes i y old) (by decide)

namespace High

open private Line.rename_number from Hub.ClassCost
variable {C : Fin n}

private theorem atNumber (σ : Fin r → Fin n) (i : Fin r) (w : Site n) (p : Fin n) :
    tr w p σ (number i) = Decide.numeric w p (σ i) := by
  have e := Force.trRename (σ:=σ) (w:=w) (p:=p) (fun _ : Fin 1 => i) (number 0)
  rw [Line.rename_number] at e
  exact e

/-- Check the ground set of numbers below the old level. This single
check is both an old name and the family used by the decision rules. -/
private theorem withNumbers (s : State Γ α D S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C W, Pf Δ (.mem C (f S)) T → Pf Δ (named (targetSite (f ∘ α)) C) (2^243) →
      FamilyRules Δ (targetSite (f ∘ α)) C W → Numericity.Facts Δ (targetSite (f ∘ α)) →
      Pf Δ .bot k) : Pf Γ .bot (max k (2*T)+2600) := by
  obtain ⟨ps,W,M,L,H,e,_,_,a⟩ := s.high
  let P := HF.Formula.mem W (α 9)
  have i := Force.addContext Γ P
  have aux : Pf (P :: Γ) .bot (max (max k (2*T)+5) T+2500) := by
    refine Upper.withOrdinal (d:=max k (2*T)+5) (x:=W) (comp e i) (a.data.map i) Funded.checkPaid
      Funded.checkLowPaid (get List.mem_cons_self) ?_
    intro m Δ f j C ck live
    let ij := comp i j
    let Ξ := full (Joint.augment (baseList (site (Funded.inputs ps))))
    let Λ := withCollection (Operation.base Ξ)
    have h := comp (Select.headExtension (setupTheory Λ)) (comp e ij)
    have checks := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
    have r : FamilyRules Δ (targetSite (f ∘ α)) C (f W) :=
      ⟨(setupGround Λ).map h,checks.map h,(a.map ij).data.nums,pad ck (by decide)⟩
    let Q := HF.Formula.mem C (f S)
    have l := Force.addContext Δ Q
    have bad := go (comp ij l) C (f W) (get List.mem_cons_self)
      (Order.extra Q live.live) (r.map l) (((setupNumbers checks).map h).map l)
    exact (((a.map ij).old live).cut bad).enlarge (of_decide_eq_true rfl)
      (by unfold T; omega)
  exact (a.data.small.cut aux).enlarge (of_decide_eq_true rfl) (by omega)

/-- Every forced number belongs to the checked inductive family. Its
active labels therefore supply old representatives at refinements. -/
theorem guardNumber : Guard (number (0 : Fin (r+1))) := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  rw [atNumber] at yes
  change Pf Γ (Decide.numeric (targetSite α) p x) _ at yes
  refine pad (withNumbers (k:=k+500) s ?_) (by unfold T at *; omega)
  intro m Δ f i C W old live r facts
  have vp := carryValid i v
  have family : InductiveAt Δ (targetSite (f ∘ α)) C :=
    forceInd successorLaw r.checks.data r.zero r.step
  let P := Decide.numeric (targetSite (f ∘ α)) (f p) (f x)
  have o := Force.addContext Δ P
  have value : Pf Δ P (2*T) := carryTr (σ:=fun _ : Fin 1 => x) (a:=number 0) i yes
  have h := Decide.atFamily (U:=C) (x:=f x) (facts.data.map o).order (Order.extra P vp)
    (get List.mem_cons_self) (pad (Order.extra P live) (by decide))
    (family o (f p) (f x) (Order.extra P vp))
  have refl := Force.self facts.data.order (pad vp (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=f x) (y:=C) (h.inlineProof value)
    (pad vp (by decide)) refl ?_) (by unfold T at *; omega)
  intro b Ξ g j q y vq qp act eq
  have child := (s.map (comp i j)).toState.child (p:=q) (y:=y) (carry j old) act
  let Q := HF.Formula.mem y (g (f S))
  have ex := Force.addContext Ξ Q
  have bad := go (comp (comp i j) ex) q y (Order.extra Q vq) (pad (Order.extra Q qp) (by decide))
    (get List.mem_cons_self) (Order.extra Q eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)

private theorem asMember (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (old : Pf Γ (.mem C S) T) (lx : Pf Γ (.mem x S) T)
    (r : FamilyRules Γ (targetSite α) C W)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (yes : Pf Γ (Decide.numeric (sourceSite α D S) c x) 512) :
    Pf Γ (memAt (targetSite α) p x C) (36*T) := by
  have family : InductiveAt Γ (targetSite α) C :=
    forceInd successorLaw r.checks.data r.zero r.step
  have ind := family (Force.sameContext Γ) p x vp
  have all := numberOver (σ:=fun _ : Fin 1 => x) 0 s.toState pt (fun _ => lx) yes
    (Force.sameContext Γ) C old
  have refl := Force.self s.last.order pt.live
  have t := Force.mp (a:=Decide.ind) (b:=.mem 1 0) (e:=2^247) (by decide +kernel)
    all (pad vp (by decide)) (pad refl (by decide)) ind
  rw [atomicAt] at t
  exact pad t (by decide)

private theorem fromOld (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (old : Pf Γ (.mem C S) T) (lx : Pf Γ (.mem x S) T)
    (r : FamilyRules Γ (targetSite α) C W) (facts : Numericity.Facts Γ (targetSite α))
    (yes : Pf Γ (Decide.numeric (sourceSite α D S) c x) 512) :
    Pf Γ (Decide.numeric (targetSite α) p x) (68*T) := by
  let P := Force.valid (targetSite α) p
  let Q := named (targetSite α) x
  let R := memAt (targetSite α) p x C
  have a := Force.addContext Γ P
  have b := Force.addContext (P :: Γ) Q
  have d := Force.addContext (Q :: P :: Γ) R
  let i := comp (comp a b) d
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have mem : Pf (P :: Γ) R (36*T) := asMember (s.map a) (pt.map a) (Order.extra P old) (Order.extra P lx)
    (r.map a) vp (Order.extra P yes)
  have v : Pf (R :: Q :: P :: Γ) (Decide.numeric (targetSite α) p x) (2^250+90000) :=
    FamilyName.fromFamily (x:=x) (p:=p) (facts.map i) (r.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have f := (Order.extra Q mem).cut v
  have e := (Order.extra P (s.live lx)).cut f
  apply (pt.live.cut e).enlarge _ (by decide)
  have m := Decide.numericDepth (targetSite α) p x
  have u : depth R ≤ 86 := by unfold R memAt; exact Atoms.Mem.memDepth ..
  simp only [price,depth,K,Force.named]
  omega

theorem upNumber (l : Fin r) : Up (number l) (70*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atNumber] at yes ⊢
  let Q := (Decide.numeric (targetSite α) p (σ l)).imp .bot
  have a := Force.addContext Γ Q
  have fail : Pf (Q :: Γ) .bot (69*T) := by
    refine pad (withNumbers (k:=68*T+1) (s.map a) ?_) (by decide)
    intro m Δ f i C W old _ r facts
    let ai := comp a i
    have h : Pf Δ (Decide.numeric (sourceSite (f ∘ α) (f D) (f S)) (f c) (f (σ l))) 512 :=
      carryTr (σ:=fun _ : Fin 1 => σ l) (a:=number 0) ai yes
    have v := fromOld (s.map ai) (pt.map ai) old (carry ai (ns l)) r facts h
    have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
    have neg := carry i no
    unfold Q Decide.numeric at neg
    rw [rename,tr,Line.Ground.renameTranslate] at neg
    unfold Decide.numeric tr at v
    exact ap neg v
  apply fail.impI.classical.enlarge _ (by decide)
  have m := Decide.numericDepth (targetSite α) p (σ l)
  simp only [Q,price,depth,K]
  omega

end High

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)

private theorem upTransitive (i : Fin r) : Up (transitiveFormula i) (34*T) :=
  Up.raise (upGuard (guardMem i) (downMem 0 i.succ)
    (upGuard (guardMem 0) (downMem 0 (1 : Fin (r+2)))
      (upMem 0 i.succ.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upOrdinal (i : Fin r) : Up (ordinalFormula i) (35*T) :=
  Up.raise (upAnd (upTransitive i)
    (upGuard (guardMem i) (downMem 0 i.succ) (upTransitive 0) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

namespace High

/-- Use membership to guard the forward implication and the checked
family to guard the converse. -/
private theorem upNumbers (i : Fin r) :
    Up (.all (Superhuge.both (.mem 0 i.succ) (number 0))) (88*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 i.succ
  let H : HF.Formula (r+1) := number 0
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := Cross.split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (86*T) :=
    Up.raise (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ) (upNumber 0)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (86*T) :=
    Up.raise (upGuard guardNumber (liftDown (downNumber 0)) (upMem 0 i.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (Cross.merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem upCard (i : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (bijective 0 a.succ b.succ)) :
    Up (uncountableCardinal i) (220*T) := by
  have b := bijectiveSize 0 (0 : Fin (r+1)).succ i.succ.succ
  have ord : depth (ordinalFormula i) ≤ 100 := of_decide_eq_true rfl
  have num : depth (number (0 : Fin (r+2))) ≤ 100 := of_decide_eq_true rfl
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd (liftUp (upOrdinal i))
    (upAnd
      (upEx (upAnd (upMem 0 i.succ) (upNumbers 0) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
        (upNot (downEx (guard 0 i.succ) (liftDown (downBijection 0 1 i.succ.succ))
          (by rw [GraphKit.depth_ex]; omega))
          (by simp only [depth,GraphKit.depth_ex]; omega))
        (by simp only [depth,GraphKit.depth_ex]; omega))
      (by simp only [depth,GraphKit.depth_and,GraphKit.depth_ex,Superhuge.both]; omega))
    (by simp only [depth,GraphKit.depth_and,GraphKit.depth_ex,Superhuge.both]; omega) s pt ns yes)
    (by decide)

end High

end Cross
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeDomain
section






/-! The two directions of the domain equivalence have different bounds
on the quantified argument. A member of the domain is old, and so is
any subset of the upper cardinal, up to equality at a refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (T pad)
open Superhuge (subset)
open Two (orderType)

namespace Cross.High
open private Cross.split Cross.merge from Hub.CodeSiteRankCollectionLogic
open private Cross.entrySize from Hub.CodeSiteRankCollectionLogic
variable {r : Nat}

private theorem upEquivalence {G H : HF.Formula (r+1)}
    (sm : depth (.all (Superhuge.both G H)) ≤ 1000)
    (g : Guard G) (h : Guard H) (a : Up G (160*T)) (b : Up H (160*T))
    (c : Down G (190*T)) (d : Down H (190*T)) :
    Up (.all (Superhuge.both G H)) (210*T) := by
  intro n Γ α D S p z σ s pt ns yes
  obtain ⟨left,right⟩ := Cross.split (G:=G.imp H) (H:=H.imp G) s.old (s.valid pt) sm yes
  have size := sm
  rw [depth,Superhuge.both,GraphKit.depth_and] at size
  have sz₁ : depth (.all (G.imp H)) ≤ 1000 := by rw [depth]; omega
  have sz₂ : depth (.all (H.imp G)) ≤ 1000 := by rw [depth]; omega
  have t := Up.take (upGuard g c b sz₁) sz₁ s pt ns left
  have u := Up.take (upGuard h d a sz₂) sz₂ s pt ns right
  exact pad (Cross.merge (G:=G.imp H) (H:=H.imp G) s.last.order pt.live sm t u) (by decide)

private theorem smallDomain (i j l : Fin r) :
    depth (Two.domain i j l) ≤ 1000 := by
  change depth (SetArithmetic.rename (SetArithmetic.three i j l) (Two.domain 0 1 2)) ≤ 1000
  rw [GraphKit.depth_rename]
  decide +kernel

private theorem downSubset (i j : Fin r) : Down (subset i j) (12*T) :=
  Down.raise (downAll (downImp (upMem 0 i.succ) (downMem 0 j.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upDomain (i j l : Fin r)
    (downOrd : ∀ {m} (x y : Fin m), Down (orderType x y) (180*T)) :
    Up (Two.domain i j l) (210*T) := by
  have sm := smallDomain i j l
  have h : depth (andF (subset 0 l.succ) (orderType 0 j.succ)) ≤ 1000 := by
    unfold Two.domain Superhuge.both at sm
    rw [depth,GraphKit.depth_and,depth] at sm
    omega
  have sz : depth (orderType 0 j.succ) ≤ 1000 := by rw [GraphKit.depth_and] at h; omega
  intro n Γ α D S p c σ s pt ns yes
  exact upEquivalence sm (liftGuard (guardMem i)) (guardSubsetAnd l sz)
    (Up.raise (upMem 0 i.succ) (by decide))
    (Up.raise (upAnd (liftUp (SeedTests.upSubset 0 l.succ))
      (liftUp (upPointed 0 j.succ)) h) (by decide))
    (Down.raise (downMem 0 i.succ) (by decide))
    (Down.raise (downAnd (downSubset 0 l.succ) (downOrd 0 j.succ) h) (by decide)) s pt ns yes

end Cross.High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeNormal
section




/-! Normality ascends by reflecting the regressive graph and retaining
the original constant value and large fiber as witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (T)

namespace Cross.High
variable {r : Nat}

private theorem downRegressive (f : Fin r) :
    Down (.all (.all (.imp (entry f.succ.succ 1 0) (.mem 0 1)))) (40*T) :=
  Down.raise (downAll (downAll (downImp (liftUp (Cross.upEntry f.succ.succ 1 0))
    (downMem 0 1) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

private theorem upConstant (i j f a : Fin r) :
    Up (ex (ex (andF (.mem 1 j.succ.succ)
      (andF (.mem 0 i.succ.succ) (andF (Superhuge.subset 0 a.succ.succ)
        (.all (.imp (.mem 0 1) (entry f.succ.succ.succ 0 2)))))))) (90*T) :=
  Up.raise (upEx (upEx (upAnd (upMem 1 j.succ.succ)
    (upAnd (upMem 0 i.succ.succ)
      (upAnd (liftUp (SeedTests.upSubset 0 a.succ.succ))
        (upGuard (liftGuard (guardMem 0)) (downMem 0 1)
          (liftUp (Cross.upEntry f.succ.succ.succ 0 2)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upNormal (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (Superhuge.mapOn 0 a.succ b.succ))
    (down : ∀ {m} (f a b : Fin m), Down (Superhuge.mapOn f a b) (170*T)) :
    Up (Superhuge.normal i j) (210*T) :=
  Up.raise (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
    (upGuard (guard 0 j.succ) (down 0 1 j.succ.succ)
      (upImp (downRegressive 0) (upConstant i.succ.succ j.succ.succ 0 1)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

end Cross.High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeNormal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnFilter
section





/-! Fineness and ultrafilter ascent including the non-leading subset guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt
variable {i j : Fin r} {G H : HF.Formula (r+1)}

theorem supportedMem (i j : Fin r) (sm : depth B ≤ 1000) :
    Supported ((HF.Formula.mem i j).imp B) i j 900 := by
  intro n Γ α D S p σ k s v nx ny seek
  refine pad (belowI (d:=max k (32*T)+880) (by simp only [depth, Force.B]; omega) ?_)
    (by omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  rw [atomicAt] at yes
  have h : Seeking Δ (f ∘ α) (f S) q (f (σ i)) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) t (carryValid o v) vq qp
  have seekY : Seeking Δ (f ∘ α) (f S) q (f (σ j)) (max (max k (2*T)+3) (20*T)+200) :=
    Seeking.parent h t vq (pad yes (by decide))
  have bad := Seeking.close seekY t vq (carry o ny)
  let P := tr ((targetSite α).map f) q (f ∘ σ) B
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

namespace High

/-- A possibly non-leading guard on the new variable. We keep every
old argument in its domain while exposing the implications preceding it. -/
def Safe (G : HF.Formula (r+1)) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n}
    {σ : Fin r → Fin n} {k : Nat}, State Γ α D S →
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (named (targetSite α) x) 512 → Names Γ S σ →
    Seeking Γ α S p x k → Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (max k (80*T)+d)

theorem safeAt (i : Fin r) (h : Supported G 0 i.succ d) : Safe G d := by
  intro n Γ α D S p x σ k s v nx ns seek
  exact pad (h (σ:=Fin.cases (motive:=fun _=>Fin n) x σ)
    s.toState v nx (ns i) seek) (by unfold T;omega)

theorem Safe.imp (b : Safe H d) (sm : depth (G.imp H) ≤ 1000) :
    Safe (G.imp H) (d+20) := by
  intro n Γ α D S p x σ k s v nx ns seek
  refine pad (belowI (d:=max k (80*T)+d+5) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f o q vq qp _
  have t := s.map o
  rw [insertMap]
  exact pad (b t vq (carry o nx) (ns.map o)
    (Seeking.lower (seek.map o) t.toState (carryValid o v) vq qp)) (by unfold T; omega)

theorem safeGuard (a : Guard G) (sm : depth (G.imp H) ≤ 1000) :
    Safe (G.imp H) (4*T) := by
  intro n Γ α D S p x σ k s v nx ns seek
  refine pad (belowI (d:=max k (80*T)+3*T+20) (sm.trans (by decide)) ?_) (by unfold T;omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  rw [insertMap] at yes
  have h : Seeking Δ (f ∘ α) (f S) q (f x) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) t.toState (carryValid o v) vq qp
  have bad : Pf Δ .bot (max k (80*T)+10+3*T) := by
    refine a (k:=max k (80*T)+10) (by omega) t (ns.map o) vq (carry o nx)
      (pad yes (by decide)) ?_
    intro l Θ g j b y vb bq ny eq
    let R := edge (targetSite (g ∘ f ∘ α)) b (g q)
    have ext := Force.addContext Θ R
    have z := h (comp j ext) b y (Order.extra R vb) (get List.mem_cons_self)
      (Order.extra R ny) (Order.extra R eq)
    exact (bq.cut z).enlarge (of_decide_eq_true rfl) (by unfold T; omega)
  let P := tr ((targetSite α).map f) q (f ∘ Fin.cases (motive:=fun _ => Fin n) x σ) H
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth H := by unfold P tr; exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [K,price,depth]
  omega

private theorem solveSafe (g : Safe G d)
    (z : Over Γ α S p σ G h) (sm : depth G ≤ 1000)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N G)) 512) :
    Pf Γ .bot (max h (80*T)+d+70000) := by
  have seek : Seeking Γ α S p x (max h (80*T)+60000) := by
    intro m Δ f i q y vq qp ny eq
    have data : Over Δ (f ∘ α) (f S) q (f ∘ σ) G (max h T+10000) :=
      z.lower sm s.toState (pad vp (by decide)) i vq (pad qp (by decide))
    have arg : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) G)
        (max h T+10000) := data (Force.sameContext Δ) y ny
    have t := changed (s.map i).toState (ns.map i) vq (carry i nx) ny eq sm arg
    have no' := carryTr i no
    rw [insertMap] at no'
    exact pad (contradict sm vq qp no' t) (by unfold T;omega)
  have out := g s vp nx ns seek
  exact pad (contradict sm vp (Force.self s.last.order (pad vp (by decide))) no out)
    (by unfold T;omega)

/-- An arbitrary name can be tested against a law for old arguments. Either
it has a representative covered by the law or its guard is false. -/
theorem upSafe (g : Safe G d)
    (a : Up G h) (sm : depth (.all G) ≤ 1000) :
    Up (.all G) (max h (80*T)+d+T+180000) := by
  intro n Γ α D S p c σ s pt ns yes
  have z : Over Γ α S p σ G (max h T+6) := overAll a sm s pt ns yes
  have sz : depth G ≤ 1000 := by rw [depth] at sm;omega
  refine pad (forallI (d:=max h (80*T)+d+T+179000) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i x nx
  let P := Force.valid (targetSite (f ∘ α)) (f p)
  have j := Force.addContext Δ P
  have v : Pf (P :: Δ) (Force.valid (targetSite (f ∘ α)) (f p)) 512 :=
    get List.mem_cons_self
  refine pad (Deriv.inlineProof (d:=max h (80*T)+d+178000) ?_ (carry i pt.live))
    (by unfold T; omega)
  refine pad (smallStable (s.map (comp i j)).last.order v sz
    (belowI (d:=max h (80*T)+d+91000) (by simp only [depth,Force.B];omega) ?_))
    (by unfold T;omega)
  intro k Θ f' o q vq qp no
  have io := comp i (comp j o)
  have t : Over Θ (f' ∘ f ∘ α) (f' (f S)) q ((f' ∘ f) ∘ σ) G
      (max (max h T+6) T+10000) :=
    z.lower sz s.toState pt.live io vq (pad qp (by decide))
  rw [Union.botAt]
  rw [insertMap] at no
  exact pad (solveSafe g t sz (s.map io) (ns.map io) vq
    (carry (comp j o) nx) no) (by unfold T;omega)

open Superhuge (subset notF)

private theorem under (i j : Fin r) : Down (subset i j) (12*T) :=
  Down.raise (downAll (downImp (upMem 0 i.succ) (downMem 0 j.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upFine (i j : Fin r) : Up (Superhuge.fine i j) (210*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem j)) (downMem 0 j.succ)
    (upEx (upAnd (upMem 0 i.succ.succ)
      (upGuard (liftGuard (guardMem 0)) (downMem 0 1) (upMem 2 0)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem proper (i j : Fin r) :
    Up (.all (.imp (.mem 0 i.succ)
      (andF (subset 0 j.succ) (ex (.mem 0 1))))) (90*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
    (upAnd (liftUp (SeedTests.upSubset 0 j.succ))
      (upEx (upMem 0 1) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

/-- The second subset guard is exposed only after the first two implications.
The first variable already has an old representative at this point. -/
private theorem upward (i j : Fin r) :
    Up (.all (.all (.imp (.mem 1 i.succ.succ)
      (.imp (subset 1 0) (.imp (subset 0 j.succ.succ) (.mem 0 i.succ.succ)))))) (95*T) := by
  let B := (subset 0 j.succ.succ).imp (.mem 0 i.succ.succ)
  let C := (subset 1 0).imp B
  let P := (HF.Formula.mem 1 i.succ.succ).imp C
  have g : Safe B (4*T) := safeGuard (guardSubset j.succ) (of_decide_eq_true rfl)
  have h : Safe P (4*T+20+20) :=
    Safe.imp (Safe.imp g (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u : Up P (14*T) := Up.raise (upImp (downMem 1 i.succ.succ)
    (upImp (under 1 0) (upImp (under 0 j.succ.succ) (upMem 0 i.succ.succ)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  have l : Safe (.all P) 906 :=
    safeAt i (Supported.all (i:=0) (l:=i.succ)
      (supportedMem 1 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSafe l (upSafe h u (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem meet (i : Fin r) :
    Up (.all (.all (.imp (.mem 1 i.succ.succ) (.imp (.mem 0 i.succ.succ)
      (ex (andF (.mem 0 i.succ.succ.succ) (andF (subset 0 2) (subset 0 1)))))))) (95*T) := by
  let B := ex (andF (.mem 0 i.succ.succ.succ) (andF (subset 0 2) (subset 0 1)))
  let C := (HF.Formula.mem 0 i.succ.succ).imp B
  let P := (HF.Formula.mem 1 i.succ.succ).imp C
  have u : Up P (39*T) := Up.raise (upImp (downMem 1 i.succ.succ)
    (upImp (downMem 0 i.succ.succ) (upEx (upAnd (upMem 0 i.succ.succ.succ)
      (upAnd (liftUp (SeedTests.upSubset 0 2)) (liftUp (SeedTests.upSubset 0 1))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  have h : Safe P 920 := safeAt i.succ
    (Supported.imp (supportedMem 0 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  have l : Safe (.all P) 906 :=
    safeAt i (Supported.all (i:=0) (l:=i.succ)
      (supportedMem 1 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSafe l (upSafe h u (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem complement (i j : Fin r) :
    Up (.all (.imp (subset 0 j.succ)
      (orF (.mem 0 i.succ) (ex (andF (.mem 0 i.succ.succ)
        (.all (.imp (.mem 0 1) (notF (.mem 0 2))))))))) (95*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardSubset j) (under 0 j.succ)
    (upImp (downNot (upMem 0 i.succ) (of_decide_eq_true rfl))
      (upEx (upAnd (upMem 0 i.succ.succ)
        (upGuard (liftGuard (guardMem 0)) (downMem 0 1)
          (upNot (downMem 0 2) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upUltra (i j : Fin r) : Up (Superhuge.ultrafilter i j) (210*T) :=
  Up.raise (upAnd (upMem j i)
    (upAnd (proper i j)
      (upAnd (upward i j)
        (upAnd (meet i) (complement i j) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnNormal
section





/-! Completeness ascends using old representatives for both arguments of the selected graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Hub.ClassCost
open private basis from Hub.CodeSiteBuildRows
open private Line.Ground.depth_bound from Hub.ClassCost

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open private singleDown totalDown rangeDown
  from Hub.CodeSiteMeasureGraphBounds

namespace High

theorem downMap (f a b : Fin r) : Down (Superhuge.mapOn f a b) (170*T) :=
  Down.raise (liftDown (Cross.downAnd (singleDown f 2 1 2 0 1 0)
    (Cross.downAnd (totalDown f a b 1 0) (rangeDown f a b) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl))) (by decide)

/-- Both graph ports are bounded; no guard on arbitrary raw pairs is needed. -/
private theorem intersects (f a : Fin r) :
    Up (.all (.all (.imp (entry f.succ.succ 1 0)
      (Superhuge.subset a.succ.succ 0)))) (48*T) := by
  let B := Superhuge.subset a.succ.succ 0
  let P := (entry f.succ.succ 1 0).imp B
  have h : Cross.Up P (36*T) := Cross.Up.raise
    (Cross.upImp (downEntry f.succ.succ 1 0) (SeedTests.upSubset a.succ.succ 0)
      (of_decide_eq_true rfl)) (by decide)
  have right : Supported P 0 f.succ.succ 900 :=
    supportedEntry f.succ.succ (.inr rfl) (of_decide_eq_true rfl)
  have left : Supported (.all P) 0 f.succ 906 :=
    Supported.all (i:=0) (l:=f.succ) (supportedEntry f.succ.succ
      (.inl rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSupported f left
    (upSupported f.succ right h (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s.toState pt ns yes) (by decide)

theorem upComplete (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (Superhuge.mapOn 0 a.succ b.succ))
    (down : ∀ {m} (f a b : Fin m), Down (Superhuge.mapOn f a b) (170*T)) :
    Up (Superhuge.complete i j) (210*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem j)) (downMem 0 j.succ)
    (upGuard (guard 0 i.succ) (down 0 1 i.succ.succ)
      (upEx (upAnd (upMem 0 i.succ.succ.succ)
        (intersects 1 0) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnNormal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHuge
section









/-! # Upward preservation of the complete huge-cardinal assertion

Each of the two existential witnesses can be retained literally. The
universal tests for arbitrary ambient subsets and functions use the
old representatives provided by the common bound and upper powers. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (T)
variable {r d h : Nat} {A B : HF.Formula r} {G : HF.Formula (r+1)}

private def SmallUp (A : HF.Formula r) (d : Nat) := depth A ≤ 1000 → Up A d

private theorem ready (a : Up A d) : SmallUp A d := by
  intro _ n Γ α D S p c σ s pt ns yes
  exact a s pt ns yes

private theorem join (a : SmallUp A d) (b : SmallUp B h) :
    SmallUp (andF A B) (max (max d h) (8*T)+165000) := by
  intro sm n Γ α D S p c σ s pt ns yes
  have sz := sm
  rw [GraphKit.depth_and] at sz
  exact upAnd (a (by omega)) (b (by omega)) sm s pt ns yes

private theorem witness (g : SmallUp G d) : SmallUp (ex G) (max d (8*T)+83000) := by
  intro sm n Γ α D S p c σ s pt ns yes
  have sz := sm
  rw [GraphKit.depth_ex] at sz
  exact upEx (g (by omega)) sm s pt ns yes

theorem upHuge (i j : Fin r) : Up (Two.hugeAt i j) (239*T) := by
  have sm : depth (Two.hugeAt i j) ≤ 1000 := by
    change depth (SetArithmetic.rename (SetArithmetic.two i j) (Two.hugeAt 0 1)) ≤ 1000
    rw [GraphKit.depth_rename]
    decide +kernel
  have dom : Up (Two.domain 1 i.succ.succ j.succ.succ) (210*T) :=
    upDomain 1 i.succ.succ j.succ.succ (fun x y => downPointed x y guardOrder)
  have measure := join (ready dom)
    (join (ready (upUltra (0 : Fin (r+2)) 1))
      (join (ready (upFine 0 j.succ.succ))
        (join (ready (upComplete 0 i.succ.succ guardMap downMap))
          (ready (upNormal 0 j.succ.succ guardMap downMap)))))
  intro n Γ α D S p c σ s pt ns yes
  exact Force.pad (join (ready (upMem i j))
    (join (ready (upCard i guardBijection))
      (join (ready (upCard j guardBijection)) (witness (witness measure))))
    sm s pt ns yes) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHuge
