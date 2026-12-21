import Hub.CodeSiteMeasureMovesRead
import Hub.CodeSiteRankCollectionLogic
import Hub.CodeSiteMeasureRegressionRows
import Hub.ForcingMeasureMonotone
import Hub.CodeSiteNumericBinderRows
import Hub.ForcingSignedForward
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportRank
section


/-! # The graph of a short sequence of measure sets belongs to the fifth power -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Measure (Pr take pad ap specialize)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open Q5Bounds.Theory (transitiveFormula)
open private Fifth.row Fifth.raise from Hub.CodeSiteMeasureMovesRead
open private Nested.pw Nested.first Nested.step Nested.trans
  from Hub.CodeSiteMeasureGraphTwice
open private Checked.Card.power Checked.Card.includeSub
  from Hub.ForcingSignedForward

-- g, δ, i, A, the six levels and the seven selected slots.
def tests : List (HF.Formula 17) :=
  [mapOn 0 1 13, .mem 1 11, .mem 11 4, transitiveFormula 4, defines 13 14 15 16,
    rename (two 6 14) covers, Nested.pw 4 5, Nested.pw 5 6, Nested.pw 6 7, Nested.pw 7 8,
    Nested.pw 8 9, closed 17 Order.eqRefl,closed 17 Order.eqSymm,
    closed 17 Order.eqTrans,closed 17 Order.eqMem]

theorem sizes : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem env : Env tests :=
  ⟨List.get_mem tests (11 : Fin 15),List.get_mem tests (12 : Fin 15),
    List.get_mem tests (13 : Fin 15),List.get_mem tests (14 : Fin 15)⟩

private theorem map : Pr tests (mapOn 0 1 13) 0 := take List.mem_cons_self

theorem indices : Pr tests (indexed 0 1) 715 := Env.indices env map

theorem function : Pr tests (functional 0) 24 :=
  map.left (by decide +kernel)

private theorem smallIndices : Pr tests (subset 1 6) 180 := by
  have δk : Pr tests (.mem 1 11) 0 := take (List.get_mem tests (1 : Fin 15))
  have kl : Pr tests (.mem 11 4) 0 := take (List.get_mem tests (2 : Fin 15))
  have law : Pr tests (transitiveFormula 4) 0 := take (List.get_mem tests (3 : Fin 15))
  have p₁ : Pr tests (Nested.pw 4 5) 0 := take (List.get_mem tests (6 : Fin 15))
  have p₂ : Pr tests (Nested.pw 5 6) 0 := take (List.get_mem tests (7 : Fin 15))
  have l₁ := Nested.first law p₁
  have l₂ := Nested.step p₁ p₂ l₁
  have d : Pr tests (.mem 1 4) 6 :=
    ap (specialize (ap (specialize law 11 (by decide)) kl) 1 (by decide)) δk
  have dl : Pr tests (subset 1 4) 7 := ap (specialize law 1 (by decide)) d
  exact pad (Nested.trans (Nested.trans dl l₁) l₂) (by decide)

private theorem smallValues : Pr tests (subset 13 6) 72 := by
  let P := HF.Formula.mem (0 : Fin 18) 14
  let Ξ := P :: tests.map (rename Fin.succ)
  have a : Pr tests (defines 13 14 15 16) 0 := take (List.get_mem tests (4 : Fin 15))
  have b : Pr tests (.all (.imp (subset 0 15) (.mem 0 7))) 0 := take (List.get_mem tests (5 : Fin 15))
  have d : Pr Ξ (both P (andF (subset 0 15) (hit 16 17 0))) 2 :=
    Order.AtRank.extra P (a.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl)
  have cover : Pr Ξ (.imp (subset 0 15) (.mem 0 7)) 2 :=
    Order.AtRank.extra P (b.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl)
  have ss := (ap (d.left (by decide +kernel)) (take (d:=0) List.mem_cons_self)).left
    (by decide +kernel)
  exact (ap cover ss).impI.allI.enlarge (by decide +kernel) (by decide)

private theorem graph (h : Pr tests (subset 1 6) 180) (v : Pr tests (subset 13 6) 72) :
    Pr tests (.mem 0 9) 1000 := by
  let A := subset (1 : Fin 17) 6
  let B := subset (13 : Fin 17) 6
  let Θ := B :: A :: tests
  have p₃ : Pr Θ (Nested.pw 6 7) 0 := take (.tail _ (.tail _ (List.get_mem tests (8 : Fin 15))))
  have p₄ : Pr Θ (Nested.pw 7 8) 0 := take (.tail _ (.tail _ (List.get_mem tests (9 : Fin 15))))
  have p₅ : Pr Θ (Nested.pw 8 9) 0 := take (.tail _ (.tail _ (List.get_mem tests (10 : Fin 15))))
  have fn : Pr Θ (mapOn 0 1 13) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have rows : Pr Θ (.all (.imp (.mem 0 1) (ex (ex (recordF 0 2 14))))) 48 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let P := HF.Formula.mem (0 : Fin 18) 1
  let Δ := P :: Θ.map (rename Fin.succ)
  have next {Q : HF.Formula 17} {b : Nat} (h : Pr Θ Q b) :
      Pr Δ (rename Fin.succ Q) b := Order.AtRank.extra P (h.subst Fin.succ)
  have raw : Pr Δ (ex (ex (recordF 0 2 14))) 80 := by
    have r := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra P r) (take (d:=0) List.mem_cons_self)) (by decide)
  have a : Pr Θ A 27 := take (.tail _ List.mem_cons_self)
  have b : Pr Θ B 40 := take List.mem_cons_self
  have z : Pr Δ (.mem 0 9) 612 :=
    Fifth.row (u:=7) (v:=8) (r:=9) (a:=2) (l:=14) (z:=0)
      (((env.push A).push B).next P) (next p₃) (next p₄) (next a) (next b) raw
  have sub : Pr Θ (subset 0 8) 618 := z.impI.allI.enlarge (by decide) le_rfl
  have out := Checked.Card.includeSub (u:=8) (v:=9) p₅ sub
  exact pad ((out.inlineProof (Order.AtRank.extra A v)).inlineProof h) (by decide)

theorem graphIn : Pr tests (.mem 0 9) 1000 := graph smallIndices smallValues

theorem valueIn : Pr (entry 0 2 3 :: tests) (.mem 3 9) 1000 := by
  have a := ((env.push (entry 0 2 3)).supported (i:=2) (a:=3)
    (Order.AtRank.extra _ map) (take List.mem_cons_self)).right (by decide +kernel)
  have p₁ : Pr tests (Nested.pw 4 5) 0 := take (List.get_mem tests (6 : Fin 15))
  have p₂ : Pr tests (Nested.pw 5 6) 0 := take (List.get_mem tests (7 : Fin 15))
  have p₃ : Pr tests (Nested.pw 6 7) 0 := take (List.get_mem tests (8 : Fin 15))
  have p₄ : Pr tests (Nested.pw 7 8) 0 := take (List.get_mem tests (9 : Fin 15))
  have p₅ : Pr tests (Nested.pw 8 9) 0 := take (List.get_mem tests (10 : Fin 15))
  have law : Pr tests (transitiveFormula 4) 0 := take (List.get_mem tests (3 : Fin 15))
  have b := Nested.step p₁ p₂ (Nested.first law p₁)
  have c := Nested.step p₂ p₃ b
  have d := Nested.step p₃ p₄ c
  have f := Nested.step p₄ p₅ d
  have l := Nested.trans (Nested.trans (Nested.trans smallValues c) d) f
  exact pad (Fifth.raise (Order.AtRank.extra _ l) a) (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBounds
section




/-! # Both bounds under a common forced map hypothesis -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Q5Bounds.Theory (transitiveFormula)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw from Hub.CodeSiteMeasureGraphTwice
open private Checked.Card.above from Hub.CodeSiteMeasureGraphTwice
open private closedAt from Hub.ForcingMeasureSimplify

private def supportArgs (g δ i a : Fin n) (t : Fin 6 → Fin n) (ρ : Fin 7 → Fin n) : Fin 17 → Fin n :=
  Fin.cases g (Fin.cases δ (Fin.cases i (Fin.cases a
    (Fin.cases (t 0) (Fin.cases (t 1) (Fin.cases (t 2) (Fin.cases (t 3)
    (Fin.cases (t 4) (Fin.cases (t 5) ρ)))))))))

private theorem transitive (c : Frame ps Γ α W M L H t ρ j) (g δ i a q : Fin n) :
    Pf Γ (tr (targetSite α) q (supportArgs g δ i a t ρ) (transitiveFormula 4)) (52*T) := by
  let P := HF.Formula.mem (α 8) (α 9)
  have e := Force.addContext Γ P
  have o := Order.Compose.ordOfReg c.head.high.data.low.reg
  have l := Order.Compose.ordinalDown (Order.extra P o)
    (t:=α 8) (get (d:=0) List.mem_cons_self)
  have z := Checked.Card.transitiveAt (p:=q) (supportArgs g δ i a t ρ) 4
    (comp c.head.origin e) (c.head.un.map e)
    (pad (Order.extra P c.head.right.live) (by decide))
    (pad (Order.extra P c.head.cl) (by decide)) (pad l (by decide))
  exact pad (z.inlineProof (Checked.Card.above c.head.origin c.head.un)) (by decide)

structure Given (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) (q δ g : Fin n) : Prop where
  live : Pf Γ (Force.valid (targetSite α) q) 512
  pin : Pf Γ (edge (targetSite α) q (α 13)) (T+5)
  index : Pf Γ (named (targetSite α) δ) 512
  graph : Pf Γ (named (targetSite α) g) 512
  low : Pf Γ (memAt (targetSite α) q δ (ρ 1)) (10*T)
  law : Pf Γ (tr (targetSite α) q (three g δ (ρ 3)) (mapOn 0 1 2)) (10*T)

theorem Given.map (h : Given Γ α ρ q δ g) (e : Force.extend f Γ Δ) :
    Given Δ (f ∘ α) (f ∘ ρ) (f q) (f δ) (f g) := by
  have t := carryTr e h.law
  rw [SetArithmetic.three_map] at t
  exact ⟨carryValid e h.live,carryEdge e h.pin,carry e h.index,carry e h.graph,
    Foundation.carryMem e h.low,t⟩

private theorem context (c : Frame ps Γ α W M L H t ρ j) (h : Given Γ α ρ q δ g)
    (ni : Pf Γ (named (targetSite α) i) 512) (na : Pf Γ (named (targetSite α) a) 512) :
    Bundle.Ready Γ (targetSite α) q (supportArgs g δ i a t ρ) tests (52*T) := by
  have A := Listing.basis c.head.origin
  have v := pad h.live (show 512 ≤ T by decide)
  have pw (b : Fin 5) : Pf Γ (tr (targetSite α) q (three (t b.succ) (t b.castSucc) g)
      Power.claim) (52*T) :=
    pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin (c.law b g)) (by decide +kernel)
  have live (b : Fin 6) := pad (c.head.chain.inside b).live (show _ ≤ T by decide)
  refine ⟨⟨fun P hp => ?_⟩,v,Fin.cases (pad h.graph (by decide)) (Fin.cases (pad h.index (by decide))
    (Fin.cases (pad ni (by decide)) (Fin.cases (pad na (by decide))
    (Fin.cases (live 0) (Fin.cases (live 1) (Fin.cases (live 2)
    (Fin.cases (live 3) (Fin.cases (live 4) (Fin.cases (live 5) c.ready.names)))))))))⟩
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show mapOn (0 : Fin 17) 1 13 = rename (three 0 1 13) (mapOn 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad h.law (by decide)
  · rw [Listing.atomicAt]
    exact pad h.low (by decide)
  · have z := Force.down A.order (by decide +kernel) c.ready.live v h.pin c.edge
    rw [Listing.atomicAt] at z ⊢
    change Pf Γ (memAt _ _ (ρ 1) (t 0)) _
    rw [c.slot]
    exact pad z (by decide)
  · exact transitive c g δ i a q
  · let f : Fin 7 → Fin 17 := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    rw [show defines (13 : Fin 17) 14 15 16 = rename f (defines 3 4 5 6) from rfl,Force.trRename]
    have idx : supportArgs g δ i a t ρ ∘ f = ρ := funext fun _ => rfl
    rw [idx]
    exact pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin c.measureLaw)
      (by decide +kernel)
  · rw [Force.trRename,SetArithmetic.two_map]
    exact pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin c.domainCover)
      (by decide +kernel)
  · rw [show Nested.pw (4 : Fin 17) 5 = rename (three 5 4 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 0
  · rw [show Nested.pw (5 : Fin 17) 6 = rename (three 6 5 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 1
  · rw [show Nested.pw (6 : Fin 17) 7 = rename (three 7 6 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 2
  · rw [show Nested.pw (7 : Fin 17) 8 = rename (three 8 7 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 3
  · rw [show Nested.pw (8 : Fin 17) 9 = rename (three 9 8 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 4
  · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
  · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)

theorem Given.outputs (h : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (memAt (targetSite α) q g (t 5)) (55*T) ∧
    Pf Γ (tr (targetSite α) q (three g δ g) (indexed 0 1)) (55*T) ∧
    Pf Γ (tr (targetSite α) q (three g g g) (functional 0)) (55*T) := by
  have b := context c h h.graph h.graph
  have A := Listing.basis c.head.origin
  have m := b.force graphIn le_rfl sizes A.order (by decide)
  have e := b.force indices le_rfl sizes A.order (by decide)
  have k := b.force function le_rfl sizes A.order (by decide)
  rw [Listing.atomicAt] at m
  rw [show indexed (0 : Fin 17) 1 = rename (three 0 1 0) (indexed 0 1) from rfl,
    Force.trRename,SetArithmetic.three_map] at e
  rw [show functional (0 : Fin 17) = rename (three 0 0 0) (functional 0) from rfl,
    Force.trRename,SetArithmetic.three_map] at k
  exact ⟨pad m (by decide),pad e (by decide),pad k (by decide)⟩

theorem Given.value (h : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j)
    (ni : Pf Γ (named (targetSite α) i) 512) (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T)) :
    Pf Γ (memAt (targetSite α) q a (t 5)) (55*T) := by
  have b := context c h ni na
  have r : Bundle.Ready Γ (targetSite α) q (supportArgs g δ i a t ρ) (entry 0 2 3 :: tests) (52*T) := by
    refine ⟨⟨fun P m => ?_⟩,b.live,b.names⟩
    rcases List.mem_cons.mp m with rfl|m
    · rw [show entry (0 : Fin 17) 2 3 = rename (three 0 2 3) (entry 0 1 2) from rfl,
        Force.trRename,SetArithmetic.three_map]
      exact pad row (by decide)
    exact b.lookup P m
  have z := r.force valueIn le_rfl (by
    intro P m
    rcases List.mem_cons.mp m with rfl|m
    · decide +kernel
    exact sizes P m) (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at z
  exact pad z (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFixed
section


/-! # Literal representatives fixed below the checked critical point -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt

theorem TraceFrame.withFixed (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) (T+5))
    (na : Pf Γ (named (targetSite α) a) 512)
    (mem : Pf Γ (memAt (targetSite α) q a (ρ 1)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) r (f q)) 512 →
      Pf Δ (named (targetSite (f ∘ α)) x) T →
      Pf Δ (.mem x (f S)) T → Pf Δ (entry (f (α 5)) x x) T →
      Pf Δ (eqAt (targetSite (f ∘ α)) r (f a) x) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (70*T) + 600) := by
  have h := c.frame.head
  have A := Listing.basis h.origin
  have low := Checked.low (ρ:=ρ) h.origin Funded.checkLowPaid h.un
    (pad h.ck (by decide)) (pad h.left.live (by decide))
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 2) (.mem 0 (1 : Fin 8)))
    (by decide) low na
  have m : Pf Γ (tr (targetSite α) q (Fin.cases a ρ) (.mem 0 2)) (60*T) := by
    rw [Listing.atomicAt]
    exact mem
  have old := Force.mp (a:=.mem 0 2) (b:=.mem 0 1) (by decide) r (pad vq (by decide))
    (pad qp (by decide)) m
  rw [Listing.atomicAt] at old
  have self := Force.self A.order (pad vq (by decide))
  refine pad (Foundation.witness (x:=a) (y:=ρ 0) (k:=d) old (pad vq (by decide)) self ?_)
    (by unfold T;omega)
  intro m Δ f e r x vr rq act eq
  have now := c.map e
  have inside := now.frame.head.un.read (p:=r) (y:=x) act
  have name := pad inside.live (show _ ≤ T by decide)
  exact go e r x vr rq name (now.dom.small now.frame.head.un inside)
    (Collection.fixed now.frame.head.origin inside) eq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeRows
section



/-! # Three graph rows at a common refinement

Each choice yields a literal source and image, with an equality to
the initial argument and a forced trace entry. Retain the last choice
and descend the preceding two to its condition. Cut the composite
edge once, so persistence from the original condition uses the same
rank bound as persistence over two edges.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

open private Listing.atomicAt from Hub.CodeSiteBuildRows

structure RowAt (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S J p a x b : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) x) T
  image : Pf Γ (named (targetSite α) b) T
  old : Pf Γ (.mem x S) T
  link : Pf Γ (entry (α 5) x b) T
  same : Pf Γ (eqAt (targetSite α) p a x) (2*T)
  row : Pf Γ (tr (targetSite α) p (three J a b) (entry 0 1 2)) (310*T)

theorem Representative.atLower (z : Representative Γ α S J p a x b)
    (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5)) :
    RowAt Γ α S J q a x b := by
  have v := pad vp (show 512 ≤ T by decide)
  have u := pad vq (show 512 ≤ T by decide)
  have h : Pf Γ (tr (targetSite α) p (two a x) (.eq 0 1)) 512 := by
    rw [Collection.Cross.eqTr]
    exact z.same
  have t := Force.down A.order (by decide) v u qp h
  rw [Collection.Cross.eqTr] at t
  have row := Force.down A.order (by decide +kernel) v u qp z.row
  exact ⟨z.live,z.image,z.old,z.link,pad t (by decide),pad row (by decide +kernel)⟩

theorem Representative.here (z : Representative Γ α S J p a x b) :
    RowAt Γ α S J p a x b :=
  ⟨z.live,z.image,z.old,z.link,pad z.same (by decide),pad z.row (by decide)⟩

private theorem lower {w : Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (T+5)) (mem : Pf Γ (memAt w q g x) (56*T)) :
    Pf Γ (memAt w r g x) (60*T) := by
  have h : Pf Γ (tr w q (two g x) (.mem 0 1)) (56*T) := by
    rw [Listing.atomicAt]
    exact mem
  have k := Force.down A.order (by decide) (pad vq (by decide)) (pad vr (by decide)) rq h
  rw [Listing.atomicAt] at k
  exact pad k (by decide)

theorem TraceFrame.withThree {i : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (ma : Pf Γ (memAt (targetSite α) q a (t 5)) (56*T))
    (mg : Pf Γ (memAt (targetSite α) q g (t 5)) (56*T))
    (mi : Pf Γ (memAt (targetSite α) q i (t 5)) (56*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s x y z x' y' z', Pf Δ (Force.valid (targetSite (f ∘ α)) s) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) s (f q)) (T+5) →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f a) x x' →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f g) y y' →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f i) z z' → Pf Δ .bot d) :
    Pf Γ .bot (max d (60*T) + 1300) := by
  refine pad (c.withRepresentative (d:=max d (60*T)+900) vq (pad qp (by decide)) na
    (pad ma (by decide)) ?_) (by omega)
  intro m Δ f e r x b vr rq left
  let h := c.map e
  have A := Listing.basis h.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e vq) vr h.frame.ready.live rq (carryEdge e qp)
  have mg' := lower A (carryValid e vq) vr (pad rq (by decide)) (Foundation.carryMem e mg)
  refine pad (h.withRepresentative (d:=max d (60*T)+500) vr (pad rp (by decide)) (carry e ng)
    mg' ?_) (by omega)
  intro l Ξ k j' s y b' vs sr middle
  let ej := comp e j'
  let h' := c.map ej
  have B := Listing.basis h'.frame.head.origin
  have sq := Collection.nextEdge B (carryValid j' vr) vs (pad (carryValid ej vq) (by decide))
    sr (carryEdge j' rq)
  have sp := Foundation.chain B h'.frame.ready.live (pad (carryValid ej vq) (by decide))
    (pad vs (by decide)) sq (carryEdge ej qp)
  have mi' := lower B (carryValid ej vq) vs sq (Foundation.carryMem ej mi)
  refine pad (h'.withRepresentative (d:=max d (60*T)+80) vs (pad sp (by decide)) (carry ej ni)
    mi' ?_) (by omega)
  intro n' Ψ w u' v z b'' vv vs' right
  let ju := comp j' u'
  let all := comp ej u'
  let now := c.map all
  have D := Listing.basis now.frame.head.origin
  have vr' := Collection.nextEdge D (carryValid u' vs) vv (pad (carryValid ju vr) (by decide))
    vs' (carryEdge u' sr)
  let P := edge (targetSite (w ∘ k ∘ f ∘ α)) (w s) (w (k (f q)))
  have ix := Force.addContext Ψ P
  let all' := comp all ix
  let ux := comp u' ix
  let jux := comp ju ix
  have st := Order.extra P vv
  have D' : Foundation.Data (P::Ψ) (targetSite (w ∘ k ∘ f ∘ α)) := D.map ix
  have vq' := Collection.nextEdge D' (Order.extra P (carryValid (f:=w) u' vs)) st (pad (Order.extra P (carryValid (f:=w ∘ k ∘ f) all vq)) (by decide))
    (Order.extra P vs') (Force.get (d:=512) List.mem_cons_self)
  have out := go all' v (w (k x)) (w y) z (w (k b)) (w b') b'' st vq'
    ((left.map jux).atLower D' (carryValid jux vr) st (Order.extra P vr'))
    ((middle.map ux).atLower D' (carryValid ux vs) st (pad (Order.extra P vs') (by decide)))
    (right.map ix).here
  apply ((carryEdge u' sq).cut out).enlarge _ (by unfold T; omega)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeSend
section



/-! # Transferring a formula on three graph rows

Forced equality moves the three original arguments to literal old
representatives before the signed computation is applied.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

open Collection.Cross (Run ReadyRooms Down)
open GraphKit (depth)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

theorem TraceFrame.sendThree {P : HF.Formula 3} {i z x' y' z' : Fin n}
    (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (pin : Pf Γ (edge (targetSite α) s (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (left : RowAt Γ α S (ρ 5) s a x x') (middle : RowAt Γ α S (ρ 5) s g y y')
    (right : RowAt Γ α S (ρ 5) s i z z')
    (small : depth P ≤ 99) (down : Down P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) s (three a g i) P) (70*T)) :
    Pf Γ (tr (targetSite α) s (three x' y' z') P) (270*T) := by
  have A := Listing.basis c.frame.head.origin
  have rel : Force.Related Γ (targetSite α) s (three a g i) (three x y z) (2^249) := by
    refine Force.Congruence.relate A.congruence (pad vs (by decide)) ?_ ?_ ?_
    · exact Fin.cases (pad na (by decide)) (Fin.cases (pad ng (by decide))
        (Fin.cases (pad ni (by decide)) fun i => i.elim0))
    · exact Fin.cases (pad left.live (by decide)) (Fin.cases (pad middle.live (by decide))
        (Fin.cases (pad right.live (by decide)) fun i => i.elim0))
    · exact Fin.cases (pad left.same (by decide)) (Fin.cases (pad middle.same (by decide))
        (Fin.cases (pad right.same (by decide)) fun i => i.elim0))
  have moved := Collection.changeSlots A vs rel (small.trans (by decide)) yes
  have live := Collection.Cross.atThree (Q:=fun v => Pf Γ (.mem v S) T)
    (x:=x) (y:=y) (z:=z) left.old middle.old right.old
  have links := Collection.Cross.atLinks (x:=x) (y:=y) (z:=z) (x':=x') (y':=y') (z':=z')
    left.link middle.link right.link
  exact run.send (σ:=three x y z) (τ:=three x' y' z') rooms paid c.frame.head.origin c.dom
    (pad vs (by decide)) pin live links small down cost (pad moved (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeSend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLink
section



/-! # Graph links modulo forced equality on either side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

structure Tools (ps : List (HF.Formula 5)) : Prop where
  run : Run
  rooms : ReadyRooms (Funded.inputs ps)
  paid : Collection.Payment (Funded.inputs ps)

structure Link (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S p a b : Fin n) (h : Nat) : Prop where
  live : Pf Γ (named (targetSite α) a) T
  image : Pf Γ (named (targetSite α) b) T
  reps : ∃ x y, Pf Γ (named (targetSite α) x) T ∧ Pf Γ (named (targetSite α) y) T ∧
    Pf Γ (.mem x S) T ∧ Pf Γ (entry (α 5) x y) T ∧
    Pf Γ (eqAt (targetSite α) p a x) h ∧ Pf Γ (eqAt (targetSite α) p b y) h

theorem Link.fixed (na : Pf Γ (named (targetSite α) a) 512)
    (nx : Pf Γ (named (targetSite α) x) T) (sx : Pf Γ (.mem x S) T)
    (xx : Pf Γ (entry (α 5) x x) T) (ax : Pf Γ (eqAt (targetSite α) p a x) 512) :
    Link Γ α S p a a (2*T) :=
  ⟨pad na (by decide),pad na (by decide),x,x,nx,nx,sx,xx,pad ax (by decide),pad ax (by decide)⟩

theorem Link.ofRow (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (h : RowAt Γ α S J p a x b) :
    Link Γ α S p a b (2*T) :=
  ⟨pad na (by decide),h.image,x,b,h.live,h.image,h.old,h.link,h.same,
    pad (Force.ap (A.here.refl p b) vp) (by decide)⟩

theorem Link.map (bnd : Link Γ α S p a b h) (e : Force.extend f Γ Δ) :
    Link Δ (f ∘ α) (f S) (f p) (f a) (f b) h := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  exact ⟨carry e bnd.live,carry e bnd.image,f x,f y,carry e nx,carry e ny,carry e sx,
    carry e xy,carryEq e ax,carryEq e by'⟩

theorem Link.grow (bnd : Link Γ α S p a b h) (k : h ≤ d) : Link Γ α S p a b d := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  exact ⟨bnd.live,bnd.image,x,y,nx,ny,sx,xy,pad ax k,pad by' k⟩

theorem Link.lower (bnd : Link Γ α S p a b h) (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5)) :
    Link Γ α S q a b (max h T+30) := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  have desc {i j : Fin n} (v : Pf Γ (eqAt (targetSite α) p i j) h) :
      Pf Γ (eqAt (targetSite α) q i j) (max h T+30) := by
    have k : Pf Γ (tr (targetSite α) p (two i j) (.eq 0 1)) h := by
      rw [Collection.Cross.eqTr]; exact v
    have z := Force.down A.order (by decide) (pad vp (by decide)) (pad vq (by decide)) qp k
    rw [Collection.Cross.eqTr] at z
    exact pad z (by simp only [depth];omega)
  exact ⟨bnd.live,bnd.image,x,y,nx,ny,sx,xy,desc ax,desc by'⟩

private theorem relate {a' b' c' : Fin n} (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (na : Pf Γ (named (targetSite α) a) T)
    (nb : Pf Γ (named (targetSite α) b) T)
    (nc : Pf Γ (named (targetSite α) C) T)
    (na' : Pf Γ (named (targetSite α) a') T)
    (nb' : Pf Γ (named (targetSite α) b') T)
    (nc' : Pf Γ (named (targetSite α) c') T)
    (ea : Pf Γ (eqAt (targetSite α) p a a') h)
    (eb : Pf Γ (eqAt (targetSite α) p b b') h)
    (ec : Pf Γ (eqAt (targetSite α) p C c') h) (sz : h ≤ 2^248) :
    Force.Related Γ (targetSite α) p (three a b C) (three a' b' c') (2^249) := by
  refine Force.Congruence.relate A.congruence (pad vp (by decide)) ?_ ?_ ?_
  · exact Fin.cases (pad na (by decide)) (Fin.cases (pad nb (by decide))
      (Fin.cases (pad nc (by decide)) fun i => i.elim0))
  · exact Fin.cases (pad na' (by decide)) (Fin.cases (pad nb' (by decide))
      (Fin.cases (pad nc' (by decide)) fun i => i.elim0))
  exact Fin.cases (pad ea sz) (Fin.cases (pad eb sz) (Fin.cases (pad ec sz) fun i => i.elim0))

theorem Tools.send (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (lx : Link Γ α S p x X h) (ly : Link Γ α S p y Y h) (lz : Link Γ α S p z Z h)
    (small : h ≤ 2^248) (sh : depth P ≤ 99) (dr : Down P d) (budget : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p (three x y z) P) (70*T)) :
    Pf Γ (tr (targetSite α) p (three X Y Z) P) (271*T) := by
  have A := Listing.basis c.frame.head.origin
  obtain ⟨a,a',na,na',sa,la,xa,xa'⟩ := lx.reps
  obtain ⟨b,b',nb,nb',sb,lb,yb,yb'⟩ := ly.reps
  obtain ⟨l,l',nl,nl',sl,ll,zl,zl'⟩ := lz.reps
  have start := relate A vp lx.live ly.live lz.live na nb nl xa yb zl small
  have last := relate A vp lx.image ly.image lz.image na' nb' nl' xa' yb' zl' small
  have old := Collection.changeSlots A vp start (sh.trans (by decide)) yes
  have live := Collection.Cross.atThree (Q:=fun t => Pf Γ (.mem t S) T)
    (x:=a) (y:=b) (z:=l) sa sb sl
  have links := Collection.Cross.atLinks (x:=a) (y:=b) (z:=l) (x':=a') (y':=b') (z':=l')
    la lb ll
  have sent := Run.send (σ:=three a b l) (τ:=three a' b' l') tfr.run tfr.rooms tfr.paid
    c.frame.head.origin c.dom (pad vp (by decide)) (pad pin (by decide))
    live links sh dr budget (pad old (by decide))
  exact pad (Collection.changeSlots A vp last.flip (sh.trans (by decide)) sent) (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFrozen
section



/-! # Selecting a subset after opening all trace arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt

open private Image.filterReceipt from Hub.CodeSiteMeasureRegressionRows

theorem TraceFrame.withFrozen (c : TraceFrame ps Γ α W M L H t ρ j S u)
    {P : HF.Formula 5} (paid : P ∈ ps) (sm : depth P ≤ 210) (τ : Fin 5 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (τ i)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ x, Pf Δ (named (targetSite (f ∘ α)) x) 512 →
       Pf Δ (Select.frozen (targetSite (f ∘ α)) x (f ∘ τ) P) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max (55*T+10) d+48) := by
  have r : Orders (Joint.augment (baseList (site (Funded.inputs ps)))) :=
    seedOrders [] (endowed (Funded.inputs ps))
  exact r.withFrozenAtHead (P:=P) (u:=.bot) (d:=d)
    sm (Image.filterReceipt paid) c.frame.head.origin τ names (of_decide_eq_true rfl)
    (fun i => go i)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFrozen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBase
section


/-! # The image laws for a short intersection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Q5Bounds.Frontend.SetProof.Order (closed)

def test : HF.Formula 5 := inAll 0 1 2

theorem small : depth test ≤ 210 := by decide +kernel

def every (x g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem x.succ.succ 0)))

def accept (C D g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 D.succ) (.imp (every 0 g.succ) (.mem 0 C.succ)))

def value (J G i a : Fin n) :=
  ex (andF (entry J.succ a.succ 0) (entry G.succ i.succ 0))

def bridge (g G J : Fin n) :=
  HF.Formula.all (.all (.imp (entry g.succ.succ 1 0) (value J.succ.succ G.succ.succ 1 0)))

-- Slots J, s, δ, g, C, D, C′, D′, G.
def receipt : List (HF.Formula 9) :=
  [closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,closed 9 Order.eqMem,
    functional 0, functional 8, entry 0 4 6, entry 0 5 7, indexed 8 2, bridge 3 8 0,
    accept 6 7 8, sliced 4 5 2 3]

theorem receiptSize : ∀ q ∈ receipt, depth q ≤ 2^220 := by
  simp only [receipt,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

def goal (D δ g J s : Fin n) :=
  ex (traced 0 D.succ δ.succ g.succ J.succ s.succ)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLogic
section







/-! # Retaining the short-map hypotheses through refinements -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Hub.ClassCost
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Measure.Seed.Support.Pick (args argsMap)

theorem short {P : HF.Formula n} (a : Pf Γ P h) (small : depth P ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ P 512 → Pf Δ .bot d) : Pf Γ .bot (max d h+3) := by
  apply (a.cut (go (Force.addContext Γ P) (get List.mem_cons_self))).enlarge _ (by omega)
  simp only [price,depth,Force.K]
  omega

theorem Given.below (a : Given Γ α ρ p δ g) (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (edge (targetSite α) q (α 13)) 512 →
      Given Δ α ρ q δ g → Pf Δ .bot d) : Pf Γ .bot (max d (11*T)+12) := by
  have A := Listing.basis c.head.origin
  have v := pad a.live (show 512 ≤ T by decide)
  have w := pad vq (show 512 ≤ T by decide)
  have e := Foundation.chain A c.ready.live v w qp a.pin
  have m : Pf Γ (tr (targetSite α) p (two δ (ρ 1)) (.mem 0 1)) (10*T) := by
    rw [Listing.atomicAt]; exact a.low
  have low := Force.down A.order (by decide) v w qp m
  have law := Force.down A.order (by decide +kernel) v w qp a.law
  have dep : depth (tr (targetSite α) q (three g δ (ρ 3)) (mapOn 0 1 2)) ≤ 1000 := by
    unfold tr
    exact (Line.Ground.depth_bound ..).trans (by decide +kernel)
  refine pad (short (d:=max d (11*T)+8) e (of_decide_eq_true rfl) ?_) (by unfold T; omega)
  intro Δ i pin
  refine pad (short (d:=max d (11*T)+4) (carryTr i low) (by
    unfold tr
    exact (Line.Ground.depth_bound ..).trans (by decide)) ?_)
    (by simp only [depth];unfold T;omega)
  intro Ξ l el
  let il := comp i l
  refine pad (short (d:=d) (carryTr il law) dep ?_) ?_
  · intro Λ j' ej
    rw [Listing.atomicAt] at el
    let ij := comp il j'
    have ee := carryEdge (comp l j') pin
    exact go ij ee ⟨carryValid ij vq,pad ee (by decide),carry ij a.index,carry ij a.graph,
      pad (Foundation.carryMem j' el) (by decide),pad ej (by decide)⟩
  have sm : depth (mapOn (0 : Fin 3) 1 2) ≤ 100 := by decide +kernel
  unfold T;omega

theorem Given.belowIndex (a₀ : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T)) :
    Pf Γ (memAt (targetSite α) q i (ρ 1)) (60*T) := by
  have A := Listing.basis c.head.origin
  have e := Force.self A.order (pad a₀.live (by decide))
  have h := (a₀.outputs c).2.1
  unfold indexed at h
  have m := Force.allE (by decide +kernel) (Force.allE (by decide +kernel) h ni) na
  have r : Pf Γ (tr (targetSite α) q (Fin.cases a (Fin.cases i (three g δ g)))
      (entry 2 1 0)) (10*T) := by
    rw [show entry (2 : Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact row
  have iδ := Force.mp (by decide +kernel) m (pad a₀.live (by decide)) (pad e (by decide)) r
  rw [Listing.atomicAt] at iδ
  have trn := Checked.Card.transitiveAt (p:=q) ρ 1 c.head.origin c.head.un
    (pad c.head.left.live (by decide)) (pad c.head.ck (by decide))
    (pad (Order.Compose.ordOfReg c.head.un.data.low.reg) (by decide))
  unfold Q5Bounds.Theory.transitiveFormula at trn
  have low : Pf Γ (tr (targetSite α) q (Fin.cases δ ρ) (.mem 0 2)) (10*T) := by
    rw [Listing.atomicAt]; exact a₀.low
  have v := Force.mp (by decide) (Force.allE (by decide) trn a₀.index)
    (pad a₀.live (by decide)) (pad e (by decide)) low
  have j₀ : Pf Γ (tr (targetSite α) q (Fin.cases i (Fin.cases δ ρ)) (.mem 0 1)) (56*T) := by
    rw [Listing.atomicAt]; exact pad iδ (by decide)
  have y := Force.mp (by decide) (Force.allE (by decide) v ni)
    (pad a₀.live (by decide)) (pad e (by decide)) j₀
  rw [Listing.atomicAt] at y
  exact pad y (by decide)

/-! ## Descending the part of the intersection law used at the seed -/
open Collection.Cross (downImp downMem upMem downEq upImp downEntry upEntry
  Supported supportedEntry upSupported)

private theorem upEvery (x g : Fin r) : Up (every x g) (42*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G := (entry g.succ.succ 1 0).imp (.mem x.succ.succ 0)
  have h₀ : Supported G 0 g.succ.succ 900 :=
    supportedEntry g.succ.succ (.inr rfl) (of_decide_eq_true rfl)
  have h₁ : Supported (.all G) 0 g.succ 906 :=
    Supported.all (i:=0) (l:=g.succ)
      (supportedEntry g.succ.succ (.inl rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have a : Up G (36*T) := Up.raise (upImp (downEntry g.succ.succ 1 0)
    (upMem x.succ.succ 0) (of_decide_eq_true rfl)) (by decide)
  exact pad (upSupported g h₁ (upSupported g.succ h₀ a (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downAccept : Down (accept (0 : Fin 3) 1 2) (43*T) := by
  exact Down.raise (Collection.Cross.downAll (downImp (upMem (r:=4) 0 2)
    (downImp (upEvery 0 3) (downMem 0 1) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide)

theorem downIndexed : Down (indexed (0 : Fin 3) 1) (40*T) := by
  exact Down.raise (Collection.Cross.downAll (Collection.Cross.downAll (downImp (upEntry (r:=5) 2 1 0)
    (downMem 1 3) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

theorem downFunctional : Down (functional (0 : Fin 3)) (40*T) := by
  exact Down.raise (Collection.Cross.downAll (Collection.Cross.downAll (Collection.Cross.downAll (downImp (upEntry (r:=6) 3 2 1)
    (downImp (upEntry 3 2 0) (downEq 1 0) (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

/-! ## The chosen intersection and its one-way membership law -/
open Measure (Pr take ap)
open private Measure.Seed.fromSlice from Hub.ForcingMeasureMonotone

def four (C D δ g : Fin n) : Fin 4 → Fin n := Fin.cases C (three D δ g)

theorem fourMap (f : Fin n → Fin m) (C D δ g : Fin n) :
    f ∘ four C D δ g = four (f C) (f D) (f δ) (f g) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem selected {w : Force.Site n} (v : Pf Γ (Force.valid w q) 512)
    (fr : Pf Γ (Select.frozen w C (args D δ g D) test) 0) :
    Pf Γ (tr w q (four C D δ g) (sliced 0 1 2 3)) T := by
  have h := Select.frozenAt (small.trans (by decide)) fr (Force.sameContext Γ) v
  rw [show sliced (0 : Fin 4) 1 2 3 =
    rename (Fin.cases 0 (args 1 2 3 1)) (.all (Select.iffAt test)) from rfl,
    Force.trRename,show four C D δ g ∘ Fin.cases 0 (args 1 2 3 1) =
      Fin.cases C (args D δ g D) from funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad h (by decide)

private def source : List (HF.Formula 4) := [sliced 0 1 2 3]

private theorem sourceSize : ∀ u ∈ source, depth u ≤ 2^220 := by
  simp only [source,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem covers : Pr source (accept 0 1 3) 120 := by
  have h : Pr source (sliced 0 1 2 3) 0 := take List.mem_cons_self
  have t := h.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
  have j := t.right (by decide +kernel)
  let Δ := every 0 4 :: HF.Formula.mem 0 2 :: source.map (rename Fin.succ)
  have e : Pr Δ (every 0 4) 0 := take List.mem_cons_self
  have d : Pr Δ (.mem 0 2) 0 := take (.tail _ List.mem_cons_self)
  have m := e.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
  have i : Pr Δ (inAll 0 3 4) 12 := by
    have y : Pr (HF.Formula.mem 0 4 :: Δ.map (rename Fin.succ))
        (.all (.imp (entry 6 1 0) (.mem 2 0))) 2 := m.weaken (fun _ k => .tail _ k)
    exact y.impI.allI.enlarge (by decide +kernel) (by decide)
  have x := d.andI i (by decide +kernel)
  have c := ap (j.weaken (fun _ k => .tail _ (.tail _ k))) x
  exact c.impI.impI.allI.enlarge (by decide +kernel) (by decide)

theorem split {w : Force.Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (nc : Pf Γ (named w C) 512) (nd : Pf Γ (named w D) 512)
    (ni : Pf Γ (named w δ) 512) (ng : Pf Γ (named w g) 512)
    (fr : Pf Γ (Select.frozen w C (args D δ g D) test) 0) :
    Pf Γ (tr w q (two C D) (subset 0 1)) (3*T) ∧
    Pf Γ (tr w q (three C D g) (accept 0 1 2)) (3*T) := by
  have h : Bundle.Ready Γ w q (four C D δ g) source (2*T) := by
    refine ⟨⟨fun P hp => ?_⟩,pad vq (by decide),Fin.cases (pad nc (by decide))
      (Fin.cases (pad nd (by decide)) (Fin.cases (pad ni (by decide))
        (Fin.cases (pad ng (by decide)) fun i => i.elim0)))⟩
    obtain rfl := List.mem_singleton.mp hp
    exact pad (selected vq fr) (by decide)
  have src : Pr source (sliced 0 1 2 3) 24 := take List.mem_cons_self
  have a := h.force (Measure.Seed.fromSlice src) le_rfl sourceSize A.order le_rfl
  have b := h.force covers le_rfl sourceSize A.order le_rfl
  rw [show subset (0 : Fin 4) 1 = rename (two 0 1) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at a
  rw [show accept (0 : Fin 4) 1 3 = rename (three 0 1 3) (accept 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at b
  exact ⟨pad a (by decide),pad b (by decide)⟩

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBridge
section


/-! # Reading the image sequence at each fixed index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Hub.ClassCost
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Measure.Seed.Support.Pick (args argsMap)


private def deny : HF.Formula 5 :=
  .all (.imp (andF (entry 5 1 0) (entry 4 2 0)) .bot)

private theorem reject {w : Force.Site n} {σ : Fin 5 → Fin n}
    (A : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s q) (T+5))
    (no : Pf Γ (tr w q σ deny) 512)
    (nb : Pf Γ (named w b) T)
    (left : Pf Γ (tr w s (three (σ 4) (σ 0) b) (entry 0 1 2)) (301*T))
    (right : Pf Γ (tr w s (three (σ 3) (σ 1) b) (entry 0 1 2)) (271*T)) :
    Pf Γ .bot (302*T) := by
  have l : Pf Γ (tr w s (Fin.cases b σ) (entry 5 1 0)) (301*T) := by
    rw [show entry (5 : Fin 6) 1 0 = rename (three 5 1 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact left
  have r : Pf Γ (tr w s (Fin.cases b σ) (entry 4 2 0)) (301*T) := by
    rw [show entry (4 : Fin 6) 2 0 = rename (three 4 2 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad right (by decide)
  have y := Decide.both A.order vs (by decide +kernel) (by decide +kernel) l r
  unfold deny at no
  have t := Force.mp (by decide +kernel) (Force.allE (by decide +kernel) no nb)
    (pad vs (by decide)) (pad sq (by decide)) y
  rw [Union.botAt] at t
  exact pad t (by decide)

private theorem valueAt (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (lg : Link Γ α S q g G (3*T))
    (ni : Pf Γ (named (targetSite α) i) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T))
    (no : Pf Γ (tr (targetSite α) q (Fin.cases a (Fin.cases i (three g G (ρ 5)))) deny) 512) :
    Pf Γ .bot (305*T) := by
  have old := giv.belowIndex c.frame ni na row
  have rank := giv.value c.frame ni na row
  refine pad (c.withFixed (d:=304*T) giv.live giv.pin ni old ?_) (by decide)
  intro m Δ f e r x vr rq nx sx xx ix
  let now := c.map e
  have A := Listing.basis now.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e giv.live) vr now.frame.ready.live rq
    (carryEdge e giv.pin)
  have ma := lower A (carryValid e giv.live) vr (pad rq (by decide))
    (pad (Foundation.carryMem e rank) (by decide))
  have li := Link.fixed (α:=f ∘ α) (S:=f S) (p:=r) (a:=f i) (carry e ni) nx sx xx ix
  refine pad (now.withRepresentative (d:=303*T) vr (pad rp (by decide)) (carry e na) ma ?_)
    (by decide)
  intro l Ξ k z s y b vs sr rep
  let ez := comp e z
  let last := c.map ez
  have B := Listing.basis last.frame.head.origin
  have sq := Collection.nextEdge B (carryValid z vr) vs (pad (carryValid ez giv.live) (by decide))
    sr (carryEdge z rq)
  have graph := (lg.map ez).lower B (carryValid ez giv.live) vs sq
  have idx := (li.map z).lower B (carryValid z vr) vs (pad sr (by decide))
  have val := Link.ofRow B vs (carry ez na) rep.here
  have er := carryTr ez row
  rw [SetArithmetic.three_map] at er
  have trn := Force.down B.order (by decide +kernel) (pad (carryValid ez giv.live) (by decide))
    (pad vs (by decide)) sq er
  refine pad ((giv.map ez).below (d:=302*T) last.frame vs sq ?_) (by decide)
  intro Λ j' _ cur
  have proof := tfr.send (last.map j') cur.live cur.pin
    ((graph.map j').grow (show _ ≤ 4*T by decide)) ((idx.map j').grow (by decide))
    ((val.map j').grow (by decide)) (by decide) (by decide +kernel)
    (Collection.Cross.downEntry 0 1 2) (by decide) (pad (carryTr j' trn) (by decide +kernel))
  have denial := carryTr (comp ez j') no
  have image := carryTr j' rep.row
  exact reject (B.map j') cur.live (carryEdge j' sq) denial
    (carry j' rep.image) image proof

theorem transferValues (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ p δ g)
    (lg : Link Γ α S p g G (2*T)) :
    Pf Γ (tr (targetSite α) p (three g G (ρ 5)) (bridge 0 1 2)) (307*T) := by
  unfold bridge
  refine pad (Decide.forallI (d:=306*T+26) (by decide +kernel) ?_) (by decide)
  intro m Δ f e i ni
  refine Decide.forallI (d:=306*T+20) (by decide +kernel) ?_
  intro l Ξ k v a na
  refine Decide.belowI (d:=306*T+10) (by decide +kernel) ?_
  intro j₀ Λ r z q vq qp er
  change Pf _ (tr _ _ _ (HF.Formula.imp deny .bot)) _
  refine Decide.belowI (d:=306*T) (by decide +kernel) ?_
  intro j₁ Υ w o s vs sq no
  rw [Union.botAt]
  let all := comp (comp e v) (comp z o)
  let last := c.map all
  have A := Listing.basis last.frame.head.origin
  have vp := carryValid all giv.live
  have sp := Collection.nextEdge A (carryValid o vq) vs (pad vp (by decide)) sq (carryEdge o qp)
  have link := (lg.map all).lower A vp vs sp
  rw [show entry ((0 : Fin 3).succ.succ) 1 0 = rename (three 2 1 0) (entry 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at er
  have t₀ := carryTr o er
  rw [SetArithmetic.three_map] at t₀
  have row := Collection.advance A (carryValid o vq) vs sq t₀ (by decide +kernel)
  simp only [Foundation.mapCases,SetArithmetic.three_map] at no
  refine pad ((giv.map all).below (d:=305*T) last.frame vs sp ?_) (by decide)
  intro Φ e' _ h
  exact valueAt tfr (last.map e') h ((link.map e').grow (by decide))
    (carry (comp (comp v (comp z o)) e') ni) (carry (comp (comp z o) e') na)
    (pad (carryTr e' row) (by decide)) (carryTr e' no)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportReceipt
section



/-! # The two graph images and the seed at one condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Hub.ClassCost
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Measure.Seed.Support.Pick (args argsMap)
open private closedAt from Hub.ForcingMeasureSimplify

def slots (D δ g J s : Fin n) : Fin 5 → Fin n :=
  Fin.cases D (Fin.cases δ (three g J s))

theorem slotsMap (f : Fin n → Fin m) (D δ g J s : Fin n) :
    f ∘ slots D δ g J s = slots (f D) (f δ) (f g) (f J) (f s) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

def denial : HF.Formula 5 := .all (.imp (traced 0 1 2 3 4 5) .bot)

theorem combine (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (nd : Pf Γ (named (targetSite α) (ρ 4)) 512)
    (nc : Pf Γ (named (targetSite α) C) 512)
    (fr : Pf Γ (Select.frozen (targetSite α) C (args (ρ 4) δ g (ρ 4)) test) 0)
    (idx : Link Γ α S q δ δ (3*T))
    (left : RowAt Γ α S (ρ 5) q C x X)
    (middle : RowAt Γ α S (ρ 5) q (ρ 4) y Y)
    (right : RowAt Γ α S (ρ 5) q g z G) :
    Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) (denial.imp .bot)) (316*T) := by
  have A := Listing.basis c.frame.head.origin
  have v := pad giv.live (show 512 ≤ T by decide)
  have lc := Link.ofRow A giv.live nc left
  have ld := Link.ofRow A giv.live nd middle
  have lg := Link.ofRow A giv.live giv.graph right
  have vals := transferValues tfr c giv lg
  have src := (split A giv.live nc nd giv.index giv.graph fr).2
  have all := tfr.send c giv.live giv.pin lc ld lg (by decide) (by decide +kernel) downAccept
    (by decide) (pad src (by decide))
  obtain ⟨_,ind,fn⟩ := giv.outputs c.frame
  have funG := tfr.send c giv.live giv.pin lg lg lg (by decide) (by decide +kernel) downFunctional
    (by decide) (pad fn (by decide))
  have lg' := lg.grow (show 2*T ≤ 3*T by decide)
  have onIndex := tfr.send c giv.live giv.pin lg' idx lg' (by decide) (by decide +kernel)
    downIndexed (by decide) (pad ind (by decide))
  let σ : Fin 9 → Fin n := Fin.cases (ρ 5) (Fin.cases (ρ 6) (Fin.cases δ (Fin.cases g
    (Fin.cases C (Fin.cases (ρ 4) (three X Y G))))))
  have env : Bundle.Ready Γ (targetSite α) q σ receipt (315*T) := by
    refine ⟨⟨fun P hp => ?_⟩,v,?_⟩
    · simp only [receipt,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
      · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
      · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
      · rw [show functional (0 : Fin 9) = rename (fun _ => 0) (functional (0 : Fin 1))
          from rfl,Force.trRename]
        exact pad (Force.down A.order (by decide +kernel) c.frame.ready.live v giv.pin
          c.graph.fn) (by decide +kernel)
      · rw [show functional (8 : Fin 9) = rename (three 8 8 8) (functional 0)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact pad funG (by decide)
      · rw [show entry (0 : Fin 9) 4 6 = rename (three 0 4 6) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad left.row (by decide)
      · rw [show entry (0 : Fin 9) 5 7 = rename (three 0 5 7) (entry 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad middle.row (by decide)
      · rw [show indexed (8 : Fin 9) 2 = rename (three 8 2 8) (indexed 0 1) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad onIndex (by decide)
      · rw [show bridge (3 : Fin 9) 8 0 = rename (three 3 8 0) (bridge 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad vals (by decide)
      · rw [show accept (6 : Fin 9) 7 8 = rename (three 6 7 8) (accept 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
        exact pad all (by decide)
      · rw [show sliced (4 : Fin 9) 5 2 3 = rename (four 4 5 2 3) (sliced 0 1 2 3) from rfl,
          Force.trRename,fourMap]
        exact pad (selected giv.live fr) (by decide)
    · exact Fin.cases (c.frame.ready.names 5) (Fin.cases (c.frame.ready.names 6)
        (Fin.cases (pad giv.index (by decide)) (Fin.cases (pad giv.graph (by decide))
          (Fin.cases (pad nc (by decide)) (Fin.cases (pad nd (by decide))
            (Fin.cases left.image (Fin.cases middle.image fun _ => right.image)))))))
  have out := env.force derive le_rfl receiptSize A.order (by decide)
  rw [show goal (5 : Fin 9) 2 3 0 1 = rename (slots 5 2 3 0 1) (denial.imp .bot) from rfl,
    Force.trRename,slotsMap] at out
  exact pad out (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportReceipt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportChosen
section


/-! # Choosing images for a short intersection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Hub.ClassCost
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.Support.Pick.argsLive
  from Hub.ForcingMeasureMonotone

private theorem keepRow (row : RowAt Γ α S J p a x b) (e : Force.extend f Γ Δ) :
    RowAt Δ (f ∘ α) (f S) (f J) (f p) (f a) (f x) (f b) := by
  have h := carryTr e row.row
  rw [SetArithmetic.three_map] at h
  exact ⟨carry e row.live,carry e row.image,carry e row.old,carry e row.link,
    carryEq e row.same,h⟩

private theorem atThree (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nd : Pf Γ (named (targetSite α) (ρ 4)) 512)
    (nc : Pf Γ (named (targetSite α) C) 512)
    (fr : Pf Γ (Select.frozen (targetSite α) C (args (ρ 4) δ g (ρ 4)) test) 0)
    (idx : Link Γ α S q δ δ (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) (2*T)) :
    Pf Γ .bot (318*T) := by
  have sub := (split (Listing.basis c.frame.head.origin) giv.live nc nd giv.index giv.graph fr).1
  have mc := c.frame.subsetFifth giv.live pin nc sub
  have md := c.frame.domainFifth giv.live pin
  have mg := (giv.outputs c.frame).1
  refine pad (c.withThree (d:=317*T) giv.live pin nc nd giv.graph (pad mc (by decide)) md
    (pad mg (by decide)) ?_) (by decide)
  intro m Δ f i s x y z X Y G vs sq lc ld lg
  let last := c.map i
  have A := Listing.basis last.frame.head.origin
  have vq := carryValid i giv.live
  have index := (idx.map i).lower A vq vs sq
  have n := carryTr i no
  rw [slotsMap] at n
  have deny := Force.down A.order (by decide +kernel) (pad vq (by decide)) (pad vs (by decide)) sq n
  refine pad ((giv.map i).below (d:=316*T+10) last.frame vs sq ?_) (by decide)
  intro Λ j' _ here
  let ij := comp i j'
  have frozen := carry ij fr
  rw [Select.frozenMap,argsMap] at frozen
  have result := combine derive tfr (c.map ij) here (carry ij nd) (carry ij nc) frozen
    ((index.map j').grow (by decide)) (keepRow lc j') (keepRow ld j') (keepRow lg j')
  have self := Force.self (A.map j').order (pad here.live (by decide))
  have bad := Force.mp (e:=3*T) (by decide +kernel) result (pad here.live (by decide))
    (pad self (by decide)) (pad (carryTr j' deny) (by decide +kernel))
  rw [Union.botAt] at bad
  exact pad bad (by decide)

private theorem atFixed (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (idx : Link Γ α S q δ δ (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) (2*T)) :
    Pf Γ .bot (319*T) := by
  refine pad (short (d:=318*T+50) (c.frame.ready.names 4) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i nd
  refine pad ((c.map i).withFrozen (d:=318*T) paid small (args (ρ 4) δ g (ρ 4))
    (Measure.Seed.Support.Pick.argsLive nd (carry i giv.index) (carry i giv.graph) nd) ?_)
    (by decide)
  intro m Δ f e C nc fr
  let ie := comp i e
  rw [argsMap] at fr
  have denial := carryTr ie no
  rw [slotsMap] at denial
  exact atThree derive tfr (c.map ie) (giv.map ie) (carryEdge ie pin) (carry e nd)
    nc fr (idx.map ie) denial

theorem atMap (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) 512) :
    Pf Γ .bot (320*T) := by
  refine pad (c.withFixed (d:=319*T+20) giv.live giv.pin giv.index (pad giv.low (by decide)) ?_)
    (by decide)
  intro m Δ f e r x vr rq nx sx xx ix
  let now := c.map e
  have A := Listing.basis now.frame.head.origin
  have idx := Link.fixed (α:=f ∘ α) (S:=f S) (p:=r) (a:=f δ) (carry e giv.index) nx sx xx ix
  have n := carryTr e no
  rw [slotsMap] at n
  have bad := Force.down A.order (by decide +kernel) (pad (carryValid e giv.live) (by decide))
    (pad vr (by decide)) (pad rq (by decide)) n
  refine pad ((giv.map e).below (d:=319*T) now.frame vr (pad rq (by decide)) ?_) (by decide)
  intro Ξ j' pin curr
  exact atFixed derive paid tfr (now.map j') curr pin (idx.map j')
    (pad (carryTr j' bad) (by decide +kernel))

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportChosen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportOpen
section


/-! # Forcing the support assertion for every short map -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.atomicAt from Hub.CodeSiteBuildRows
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Hub.ClassCost
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open Measure.Seed.Support.Pick (args argsMap)

private theorem challenge (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g) :
    Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) (denial.imp .bot)) (320*T+30) := by
  refine Decide.belowI (d:=320*T+20) (by decide +kernel) ?_
  intro m Δ f i r vr rq no
  rw [Union.botAt]
  rw [slotsMap] at no
  refine pad ((giv.map i).below (d:=320*T) (c.map i).frame vr (pad rq (by decide)) ?_) (by decide)
  intro Ξ e _ h
  exact atMap derive paid tfr (c.map (comp i e)) h (carryTr e no)

theorem fromProof (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) :
    Required ps (Measure.Seed.Support.test 1 3 4 5 6) := by
  intro n Γ α W M L H t ρ j S u c
  change Pf Γ (tr _ _ ρ (.all (.imp (.mem 0 2)
    (.all (.imp (mapOn 0 1 5) (goal 6 1 0 7 8)))))) _
  refine pad (Decide.forallI (d:=320*T+56) (by decide +kernel) ?_) (by decide)
  intro m Δ f e δ nd
  refine Decide.belowI (d:=320*T+46) (by decide +kernel) ?_
  intro l Ξ k v q vq qp low
  refine Decide.forallI (d:=320*T+40) (by decide +kernel) ?_
  intro z Λ r b g ng
  refine Decide.belowI (d:=320*T+30) (by decide +kernel) ?_
  intro a Θ w o s vs sq law
  let vo := comp b o
  let all := comp (comp e v) vo
  let now := c.map all
  have A := Listing.basis now.frame.head.origin
  have root := Collection.nextEdge A (carryValid vo vq) vs now.frame.ready.live sq (carryEdge vo qp)
  have mem := Force.down A.order (by decide) (pad (carryValid vo vq) (by decide))
    (pad vs (by decide)) (pad sq (by decide)) (carryTr vo low)
  rw [Listing.atomicAt] at mem
  rw [show mapOn (0 : Fin 9) 1 5 = rename (three 0 1 5) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at law
  have h : Given Θ ((w ∘ r ∘ k ∘ f) ∘ α) ((w ∘ r ∘ k ∘ f) ∘ ρ) s (w (r (k δ))) (w g) :=
    ⟨vs,root,carry (comp v vo) nd,carry o ng,pad mem (by decide),pad law (by decide)⟩
  rw [show goal (6 : Fin 9) 1 0 7 8 = rename (slots 6 1 0 7 8) (denial.imp .bot) from rfl,
    Force.trRename,slotsMap]
  exact challenge derive paid tfr now h

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlicePure
section



/-! # Evaluating an image equation at the seed -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open Q5Bounds.Frontend.SetProof.Order (closed)

private theorem pointOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J a a') 0) (yes : Pr Γ (point J s a) 0) :
    Pr Γ (.mem a' s) 85 := by
  let P := andF (entry J.succ a.succ 0) (.mem 0 s.succ)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have f : Pr Θ (functional J.succ) 0 := move e fn
  have r : Pr Θ (entry J.succ a.succ a'.succ) 0 := move e row
  have t : Pr Θ P 0 := take List.mem_cons_self
  have use : Pr Θ (.imp (entry J.succ a.succ 0)
      (.imp (entry J.succ a.succ a'.succ) (.eq 0 a'.succ))) 6 :=
    specialize (specialize (specialize f a.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) a'.succ (of_decide_eq_true rfl)
  have same := ap (ap use (t.left (of_decide_eq_true rfl))) r
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have mem := ap (Order.AtRank.mem (by decide) (eq.map e) same id)
    (t.right (of_decide_eq_true rfl))
  have found : Pr Γ (ex P) 0 := yes
  exact found.exE (q:=.mem a' s) mem (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem rowHit (row : Pr Γ (entry J a a') 0) (mem : Pr Γ (.mem s a') d) :
    Pr Γ (hit J s a) (d+36) := by
  let P := andF (entry J.succ a.succ 0) (.mem s.succ 0)
  have pair := row.andI mem (of_decide_eq_true rfl)
  exact Measure.pad (Deriv.exI (p:=P) a' pair (of_decide_eq_true rfl)) (by omega)

private theorem literalOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J b b') 0) (yes : Pr Γ (value z J s b) 0) :
    Pr Γ (literal z s b') 85 := by
  cases z with
  | meet => exact hitOnRow eq fn row yes
  | cone => exact pointOnRow eq fn row yes
  | complement =>
    let Θ := HF.Formula.mem s b' :: Γ
    have t : Pr Θ (.mem s b') 0 := take List.mem_cons_self
    have no : Pr Θ (notF (hit J s b)) 0 := yes.weaken (fun _ i => .tail _ i)
    have absurd := ap no (rowHit (row.weaken (fun _ i => .tail _ i)) t)
    exact absurd.impI.enlarge (by measure_bound) (by decide)

private theorem pickMember (law : Pr Γ (equation z c' a' b') 0)
    (source : Pr Γ (.mem s a') 85) (guard : Pr Γ (literal z s b') 85) :
    Pr Γ (.mem s c') 110 := by
  have h : Pr Γ (both (.mem s c') (andF (.mem s a') (literal z s b'))) 2 := by
    have v := specialize law s (by cases z <;> measure_bound)
    cases z <;> exact v
  exact ap (h.right (by cases z <;> measure_bound))
    (source.andI guard (by cases z <;> measure_bound))

/-- Slots are C, J, s, A, B, C′, A′ and B′. -/
def tests (z : Slice) : List (HF.Formula 8) :=
  [closed 8 Order.eqRefl, closed 8 Order.eqSymm, closed 8 Order.eqTrans, closed 8 Order.eqMem,
   functional 1, entry 1 0 5, entry 1 3 6, entry 1 4 7,
   equation z 0 3 4, equation z 5 6 7]

theorem smallTests (z : Slice) : ∀ q ∈ tests z, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  cases z <;> decide +kernel

theorem evaluate (z : Slice) : Pr (tests z) (receipt z 1 2 3 4 0) 180 := by
  let Θ := value z (1 : Fin 8) 2 4 :: hit 1 2 3 :: tests z
  have inΘ : ∀ p ∈ tests z, p ∈ Θ := fun _ t => .tail _ (.tail _ t)
  have eq : Order.EqEnv Θ :=
    ⟨inΘ _ (List.get_mem (tests z) (0 : Fin 10)),inΘ _ (List.get_mem (tests z) (1 : Fin 10)),
      inΘ _ (List.get_mem (tests z) (2 : Fin 10)),inΘ _ (List.get_mem (tests z) (3 : Fin 10))⟩
  have fn : Pr Θ (functional 1) 0 := take (inΘ _ (List.get_mem (tests z) (4 : Fin 10)))
  have left := hitOnRow (a:=3) (a':=6) (s:=2) eq fn
    (take (inΘ _ (List.get_mem (tests z) (6 : Fin 10))))
    (take (.tail _ List.mem_cons_self))
  have right := literalOnRow (z:=z) (b:=4) (b':=7) (s:=2) eq fn
    (take (inΘ _ (List.get_mem (tests z) (7 : Fin 10)))) (take List.mem_cons_self)
  have h := pickMember (c':=5)
    (take (inΘ _ (List.get_mem (tests z) (9 : Fin 10)))) left right
  have yes := rowHit (J:=1) (a:=0)
    (take (inΘ _ (List.get_mem (tests z) (5 : Fin 10)))) h
  have implication : Pr (tests z) (.imp (hit 1 2 3) (.imp (value z 1 2 4) (hit 1 2 0))) 156 :=
    yes.impI.impI.enlarge (by cases z <;> measure_bound) (by decide)
  have law : Pr (tests z) (equation z 0 3 4) 0 := take (List.get_mem (tests z) (8 : Fin 10))
  exact law.andI implication (by cases z <;> measure_bound)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlicePure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberPure
section




/-! # The fiber equation on three linked arguments

Every entry has its first coordinate in the domain of the map. Thus
the equation on b implies a rule on just b,g,i. At their three images,
functionality identifies the two witnesses of traceIndex. The image of b
then contains the seed, as required for the fiber receipt.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Hub.CodeSiteTagRank

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

def rule (b g i : Fin n) : HF.Formula n :=
  .all (.imp (entry g.succ 0 i.succ) (.mem 0 b.succ))

theorem makeRule (E : Env Γ) (fn : Pr Γ (mapOn g a l) 0)
    (eq : Pr Γ (fiberEquation b a g i) 0) :
    Pr Γ (rule b g i) 780 := by
  let P := entry g.succ 0 i.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have r : Pr Δ P 0 := take List.mem_cons_self
  have f : Pr Δ (mapOn g.succ a.succ l.succ) 0 := move (Order.added P Γ) fn
  have dom := Env.supported (E.next P) f r
  have m := dom.left (of_decide_eq_true rfl)
  have k : Pr (Γ.map (rename Fin.succ))
      (Superhuge.both (.mem 0 b.succ) (andF (.mem 0 a.succ) P)) 2 :=
    eq.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have back := Order.AtRank.extra P (k.right (of_decide_eq_true rfl))
  have w := ap back (m.andI r (of_decide_eq_true rfl))
  exact w.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem subDomain (e : Pr Γ (fiberEquation b a g i) 0) (s : Pr Γ (subset a D) 0) :
    Pr Γ (subset b D) 120 := by
  let P := HF.Formula.mem 0 b.succ
  have k : Pr (Γ.map (rename Fin.succ)) (Superhuge.both P
      (andF (.mem 0 a.succ) (entry g.succ 0 i.succ))) 2 :=
    e.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap (Order.AtRank.extra P (k.left (of_decide_eq_true rfl)))
    (take (d:=0) List.mem_cons_self)
  have sub : Pr Γ (subset b a) 60 :=
    (t.left (of_decide_eq_true rfl)).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact Measure.pad (Measure.Seed.subTrans sub s) (by decide)

private theorem unique (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J x y) 0) (other : Pr Γ (entry J x z) 24) :
    Pr Γ (.eq z y) 32 := by
  have use : Pr Γ (.imp (entry J x z) (.imp (entry J x y) (.eq z y))) 6 :=
    specialize (specialize (specialize fn x (of_decide_eq_true rfl)) z
      (of_decide_eq_true rfl)) y (of_decide_eq_true rfl)
  exact Measure.pad (ap (ap use other) row) (by decide)

private theorem readEntry (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J g g') 0) (eq : Pr Γ (.eq z i') 32)
    (h : Pr Γ (Measure.Seed.traceEntry J s g z) 24) :
    Pr Γ (entry g' s i') 488 := by
  let P := andF (entry J.succ g.succ 0) (entry 0 s.succ z.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Order.added P Γ
  have e := E.next P
  have k : Pr Δ P 0 := take List.mem_cons_self
  have fr : Pr Δ (functional J.succ) 0 := move j fn
  have r : Pr Δ (entry J.succ g.succ g'.succ) 0 := move j row
  have first := unique (z:=0) fr r (k.left (by regress_bound))
  have last : Pr Δ (.eq z.succ i'.succ) 32 := move j eq
  have mid := Env.refl e s.succ
  have rel : Order.AtRank.Agree Measure.R Δ (three 0 s.succ z.succ)
      (three g'.succ s.succ i'.succ) 40 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨Measure.pad first (by decide),Measure.pad (Env.symm e first) (by decide)⟩
    · exact ⟨Measure.pad mid (by decide),Measure.pad mid (by decide)⟩
    · exact ⟨Measure.pad last (by decide),Measure.pad (Env.symm e last) (by decide)⟩
  have trn := Order.AtRank.congr e (entry 0 1 2 : HF.Formula 3) (by decide)
    (three 0 s.succ z.succ) (three g'.succ s.succ i'.succ) rel (by decide)
  have raw : Pr Δ (entry 0 s.succ z.succ) 24 := k.right (by regress_bound)
  have good : Pr Δ (entry g'.succ s.succ i'.succ) 440 :=
    Measure.pad (ap trn raw) (by decide)
  exact h.exE (p:=P) (q:=entry g' s i') good (by unfold P; regress_bound) (by regress_bound)

private theorem readIndexAtSeed (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (gr : Pr Γ (entry J g g') 0) (ir : Pr Γ (entry J i i') 0)
    (h : Pr Γ (traceIndex J s g i) 0) : Pr Γ (entry g' s i') 536 := by
  let P := andF (entry J.succ i.succ 0) (Measure.Seed.traceEntry J.succ s.succ g.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Order.added P Γ
  have k : Pr Δ P 0 := take List.mem_cons_self
  have fr : Pr Δ (functional J.succ) 0 := move j fn
  have r : Pr Δ (entry J.succ i.succ i'.succ) 0 := move j ir
  have sm : price P ≤ Measure.R := by unfold P; regress_bound
  have u := unique (z:=0) fr r (k.left sm)
  have r' : Pr Δ (entry J.succ g.succ g'.succ) 0 := move j gr
  have out := readEntry (s:=s.succ) (g:=g.succ) (z:=0) (i':=i'.succ) (E.next P) fr r' u (k.right sm)
  exact h.exE (p:=P) (q:=entry g' s i') out (by unfold P; regress_bound) (by regress_bound)

theorem receipt (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (br : Pr Γ (entry J b b') 0) (gr : Pr Γ (entry J g g') 0) (ir : Pr Γ (entry J i i') 0)
    (law : Pr Γ (rule b' g' i') 0) (eq : Pr Γ (fiberEquation b a g i) 0) :
    Pr Γ (fiberReceipt J s a g i b) 700 := by
  let P := hit J s a
  let Q := traceIndex J s g i
  let Δ := Q :: P :: Γ
  have add {u : HF.Formula n} (h : Pr Γ u 0) : Pr Δ u 0 :=
    Order.AtRank.extra Q (Order.AtRank.extra P h)
  have t : Pr Δ Q 0 := take List.mem_cons_self
  have z := readIndexAtSeed (s:=s) (i:=i) (g:=g) ((E.push P).push Q) (add fn) (add gr) (add ir) t
  have app : Pr Δ (.imp (entry g' s i') (.mem s b')) 2 :=
    specialize (add law) s (of_decide_eq_true rfl)
  have both := (add br).andI (ap app z) (of_decide_eq_true rfl)
  have yes : Pr Δ (hit J s b) 573 :=
    Deriv.exI (p:=andF (entry J.succ b.succ 0) (.mem s.succ 0)) b'
      both (of_decide_eq_true rfl)
  have imp : Pr Γ (.imp P (.imp Q (hit J s b))) 580 :=
    yes.impI.impI.enlarge (by unfold P Q; fiber_bound) (by decide)
  exact Measure.pad (eq.andI imp (by fiber_bound)) (by decide)

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberPure
