import Hub.CodeSiteRankOmegaRules
import Hub.CodeForceCongruence
import Q5Bounds.Q5.Lower.Frontend.ForcingSaddle
import Hub.CodeSiteChooseFire
import Hub.CodeInitialExclusionTablesScope
import Hub.ForcingSignedForward
import Hub.ForcingJointCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection
section



/-! # The two bounded tests on concrete names

Only the relation needs a representative in the upper level. The input
and all its elements are represented already at the critical level. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K Site named get ap pad carry comp carryValid carryEdge carryTr tr edge N)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Tag (collectionF collectOn)
open private basis lower from Hub.CodeSiteBuildRows
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q t r x y z a b R u v : Fin n}
attribute [local irreducible] Force.tr memAt eqAt

def total : HF.Formula 3 := collectOn 0 1 2
def bound : HF.Formula 3 := ex (andF (.mem 0 3) (collectOn 1 2 0))

/-- The local goal after replacing both arguments by ground names. -/
def OnNames (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T →
      Inside Γ (targetSite α) (α 12) x (57+2^120) →
      Pf Γ (tr (targetSite α) p (three R x U) total) (33*T) →
      Pf Γ (tr (targetSite α) p (three R x U) bound) (310*T)

theorem nextEdge (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : Pf Γ (Force.valid w q) 512) (b : Pf Γ (Force.valid w r) T)
    (link : Pf Γ (edge w q p) 512) (h : Pf Γ (edge w p r) d) : Pf Γ (edge w q r) (max T d + 5) := by
  exact pad (Foundation.chain A b (pad v (by decide)) (pad s (by decide)) link h)
    (by unfold T;omega)

theorem advance {P : HF.Formula 3} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (s : Pf Γ (Force.valid w q) 512)
    (link : Pf Γ (edge w q p) 512) (h : Pf Γ (tr w p (three R x U) P) d)
    (sm : depth P ≤ 100) : Pf Γ (tr w q (three R x U) P) (max d T+1000) := by
  exact pad (Force.down A.order (sm.trans (by decide)) (pad v (by decide))
    (pad s (by decide)) (pad link (by decide)) h) (by omega)

theorem relate (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (named w R) T) (m : Pf Γ (named w x) T) (nU : Pf Γ (named w U) T)
    (l' : Pf Γ (named w a) T) (m' : Pf Γ (named w b) T)
    (one : Pf Γ (eqAt w p R a) (2*T)) (two' : Pf Γ (eqAt w p x b) (2*T)) :
    Force.Related Γ w p (three R x U) (three a b U) (2^249) := by
  apply Force.Congruence.relate A.congruence (pad v (by decide))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad l (by decide)
    · exact pad m (by decide)
    · exact pad nU (by decide)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad l' (by decide)
    · exact pad m' (by decide)
    · exact pad nU (by decide)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact pad one (by decide)
    · exact pad two' (by decide)
    · exact pad (ap (A.here.refl p U) v) (by decide)

theorem changeSlots {σ τ : Fin 3 → Fin n} {P : HF.Formula 3}
    (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Force.Related Γ w p σ τ (2^249)) (sz : depth P ≤ 100)
    (yes : Pf Γ (tr w p σ P) d) : Pf Γ (tr w p τ P) (max (32*T+5000) d + 1) := by
  have r := h.transfer A.order A.congruence le_rfl (pad v (by decide)) (sz.trans (by decide))
  exact pad (ap r yes) (by unfold T;omega)
theorem onMembers (jump : OnNames Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u₀ : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (hr : Pf Γ (memAt (targetSite α) p R z) (50*T))
    (hx : Pf Γ (memAt (targetSite α) p x U) (2*T))
    (all : Pf Γ (tr (targetSite α) p (three R x U) total) 512) :
    Pf Γ (tr (targetSite α) p (three R x U) bound) (312*T) := by
  let A := basis e
  refine pad (Decide.smallStable A.order vp (by decide)
    (Decide.belowI (d:=311*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=311*T-160) (carryMem i hr) vq qp ?_) (by decide)
  intro k Ξ g j s a vs sq act ra
  have ij := comp i j
  have D := A.map ij
  have hi' := Upper.move hi ij
  have old : Inside Ξ (targetSite (g ∘ f ∘ α)) (g (f L)) a (2^243+2^121) :=
    (inside.map ij).child hi'.data act
  have vqj := carryValid j vq
  have linkj := carryEdge j qp
  have sp := Force.join D.order (pad (carryValid ij vp) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=311*T-320) (carryMem ij hx)
    (pad vs (by decide)) sp ?_) (by decide)
  intro l Θ h o t b vt ts child xb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have u := u₀.map io
  have sm := u.read child
  have ra' := carryEq o ra
  have r := C.lowerEq vs' vt ts ra'
  have names := relate C vt (pad (carry io nr) (by decide)) (pad (carry io nx) (by decide))
    (pad u.name (by decide)) (pad old'.live (by decide)) (pad sm.live (by decide))
    (pad r (by decide)) (pad xb (by decide))
  have part := carryTr ij all
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide) (pad (carryValid ij vp) (by decide))
    (pad vs (by decide)) sp part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := advance C vs' vt ts step' (by decide)
  have arg := changeSlots C vt names (by decide) now
  have link := Foundation.chain D (carryValid ij (validAt e))
    (pad (carryValid ij vp) (by decide)) (pad vs (by decide)) sp (carryEdge ij pin)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (carryValid io (validAt e)) ts link'
  have high := Upper.move hi io
  have ans := jump (comp e io) u high t (h a) b vt (pad tp (by decide))
    ⟨pad old'.low (by decide),pad old'.live (by decide)⟩ sm (pad arg (by decide))
  have out := changeSlots C vt names.flip (by decide) ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (by decide) vt tq neg out) (by decide)

open private Family.tagSubset from Hub.CodeFamilyCleanValue
open private Force.trRename from Hub.CodeSiteTagRank
open private Line.Ground.depth_bound from Hub.ClassCost

private theorem insideUpper (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (lt : Pf Γ (.mem (α 8) (α 9)) 0) : Inside Γ (targetSite α) L U (2^243) := by
  have kl : Pf Γ (.mem (α 6) (α 8)) 950 := carry e (Measure.Seed.Support.groundCardEdge _)
  have ord := Order.Compose.ordOfReg hi.data.low.reg
  have ka := Order.Compose.trans (s:=α 9) ord lt kl
  exact ⟨pad (Decide.CheckRank.subsetIn u.data.low hi.data.low ka (Family.tagSubset u.law)) (by decide),
    pad u.name (by decide)⟩

private theorem subAt (w : Site n) (p : Fin n) (σ : Fin 2 → Fin n) :
    tr w p σ (Superhuge.subset 0 1) = tr w p (two (σ 0) (σ 1)) Power.query := by
  have h : σ = two (σ 0) (σ 1) := funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))
  exact congrArg (fun τ => tr w p τ Power.query) h

private theorem form (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) :
    tr w p σ ((collectOn 1 0 2).imp (ex (andF (.mem 0 3) (collectOn 2 1 0)))) =
    tr w p (three (σ 1) (σ 0) (σ 2)) (total.imp bound) := by
  change tr w p σ (rename (three 1 0 2) (total.imp bound)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem withPower (jump : OnNames Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243)) (rows : Power.Rows Γ (targetSite α) U z) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) collectionF) (313*T) := by
  unfold collectionF
  refine pad (Decide.forallI (d:=312*T+36) (by decide) ?_) (by decide)
  intro m Δ f i R nr
  refine Decide.belowI (d:=312*T+26) (by decide) ?_
  intro k Θ g j p vp pin sub
  rw [subAt] at sub
  have a := comp i j
  have A := basis (comp e a)
  have self := pad (ap (A.here.refl p (g (f U))) vp) (show _ ≤ 2^245 by decide)
  have hr := Power.backward (y:=g R) A (rows.map a) vp (carry j nr) self sub
  refine Decide.forallI (d:=312*T+20) (by decide) ?_
  intro l Ξ h o x nx
  refine Decide.belowI (d:=312*T+10) (by decide) ?_
  intro r Λ b s q vq qp hx
  rw [atomicAt] at hx
  rw [form]
  refine Decide.belowI (d:=312*T) (by decide) ?_
  intro r' Λ' c t v vv vq' all
  rw [SetArithmetic.three_map] at all ⊢
  have a' := comp o s
  have j' := comp a' t
  have k' := comp a j'
  have e' := comp e k'
  have D := basis e'
  have v₀ := carryValid j' vp
  have v₁ := carryValid t vq
  have pq := nextEdge D v₁ vv (pad v₀ (by decide)) vq' (carryEdge t qp)
  have vpin := Foundation.chain D (validAt e') (pad v₀ (by decide))
    (pad vv (by decide)) pq (carryEdge j' pin)
  have xU := lower D v₁ vv vq' (carryMem t hx)
  have Rz := lower D v₀ vv pq (carryMem j' hr)
  have high := Upper.move hi k'
  exact onMembers jump e' (u.map k') high (inside.map k') vv
    (pad vpin (by decide)) (carry (comp j j') nr) (carry (comp s t) nx)
    (pad Rz (by decide)) (pad xU (by decide)) all

theorem ofNames {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (jump : OnNames (Funded.inputs ps)) : Test (Funded.inputs ps) collectionF := by
  intro n Γ α e U W M u
  let P := tr (targetSite α) (α 13) (fun _ => U) collectionF
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (315*T) := by
    refine pad (Upper.withListing (d:=314*T) (comp e i) (u.map i) ?_) (by decide)
    intro m Δ f j L H hi lt
    have a := comp i j
    have low := insideUpper (comp e a) (u.map a) hi lt
    refine pad (Upper.allocate (d:=313*T+1) (comp e a) hi
      Funded.powerPaid Funded.recodePaid run low ?_) (by decide)
    intro k Ξ g l J z old _ rows
    have b := comp a l
    have high := Upper.move hi l
    have yes := withPower jump (comp e b) (u.map b) high old rows
    have denied := carry (comp j l) no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact ap denied yes
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth collectionF := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth collectionF ≤ 100 := by decide
  simp only [Q,price,Force.K,depth]
  omega

variable {J V : Fin n}

def row : HF.Formula 3 := entry 2 0 1

/-- The forward jump fixes both arguments of the relation. -/
def Rows (Γ : List (HF.Formula n)) (w : Site n) (p L R J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2*T) →
      Inside Δ (w.map f) (f L) y (57+2^120) → Inside Δ (w.map f) (f L) z (57+2^120) →
      Pf Δ (tr (w.map f) q (three y z (f R)) row) (34*T) →
      Pf Δ (tr (w.map f) q (three y z (f J)) row) (250*T)

/-- The only backward transfer is the existential statement specifying
the bound. V denotes the image of the listing, J that of the relation. -/
structure Image (Γ : List (HF.Formula n)) (w : Site n) (p L R x U J V : Fin n) : Prop where
  name : Pf Γ (named w J) T
  member : Pf Γ (memAt w p U V) (250*T)
  over : Rows Γ w p L R J
  back : Pf Γ (tr w p (three J x V) bound) (280*T) →
    Pf Γ (tr w p (three R x U) bound) (290*T)

/-- Request images of the two parameters at a common condition. -/
def Lift (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J V, Image Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) (f x) (f U) J V →
        Pf Δ .bot (291*T)) → Pf Γ .bot (309*T)

private theorem onRows (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rp : Pf Γ (edge (targetSite α) r p) (T+100))
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ny : Pf Γ (named (targetSite α) y) 512) (nz : Pf Γ (named (targetSite α) z) 512)
    (hy : Pf Γ (memAt (targetSite α) r y U) (50*T))
    (hz : Pf Γ (memAt (targetSite α) r z U) (2*T))
    (rel : Pf Γ (tr (targetSite α) r (three y z R) row) (2*T)) :
    Pf Γ (tr (targetSite α) r (three y z J) row) (252*T) := by
  let A := basis e
  refine pad (Decide.smallStable A.order vr (by decide)
    (Decide.belowI (d:=251*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qr no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=251*T-160) (carryMem i hy) vq qr ?_) (by decide)
  intro k Ξ g j s a vs sq act ya
  have ij := comp i j
  have D := A.map ij
  have old := (u.map ij).read act
  have vqj := carryValid j vq
  have linkj := carryEdge j qr
  have sr := Force.join D.order (pad (carryValid ij vr) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=251*T-320) (carryMem ij hz)
    (pad vs (by decide)) sr ?_) (by decide)
  intro l Θ h o t b vt ts child zb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have sm := (u.map io).read child
  have ya' := carryEq o ya
  have hya := C.lowerEq vs' vt ts ya'
  have names {v : Fin n} (nv : Pf Γ (named (targetSite α) v) T) :=
    relate C vt (pad (carry io ny) (by decide)) (pad (carry io nz) (by decide))
      (carry io nv) (pad old'.live (by decide)) (pad sm.live (by decide))
      (pad hya (by decide)) (pad zb (by decide))
  have part := carryTr ij rel
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide) (pad (carryValid ij vr) (by decide))
    (pad vs (by decide)) sr part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := advance C vs' vt ts step' (by decide)
  have arg := changeSlots C vt (names nr) (by decide) now
  have link := Foundation.chain D (pad (carryValid ij vp) (by decide))
    (pad (carryValid ij vr) (by decide)) (pad vs (by decide)) sr (carryEdge ij rp)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (pad (carryValid io vp) (by decide)) ts
    link'
  have ans := jump io t (h a) b vt (pad tp (by decide)) old' sm (pad arg (by decide))
  have out := changeSlots C vt (names nj).flip (by decide) ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (by decide) vt tq neg out) (by decide)

private def answer : HF.Formula 4 := andF (.mem 0 3) (entry 1 2 0)
private def ask : HF.Formula 3 := ex answer

private theorem cellAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (entry 1 2 0) = tr w p (three (σ 2) (σ 0) (σ 1)) row := by
  change tr w p σ (rename (three 2 0 1) row) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem askAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (ex (andF (.mem 0 (2 : Fin 3).succ.succ) (entry (0 : Fin 3).succ.succ 1 0))) =
    tr w p (three (σ 1) (σ 0) (σ 3)) ask := by
  change tr w p σ (rename (three 1 0 3) ask) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem carryRows (h : Rows Γ w p L R J) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f p) (f L) (f R) (f J) := by
  intro k Ξ g j
  exact h (comp i j)

private theorem send (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ny : Pf Γ (named (targetSite α) y) 512)
    (hy : Pf Γ (memAt (targetSite α) q y U) (40*T))
    (r : Pf Γ (tr (targetSite α) q (three R y U) ask) (34*T)) :
    Pf Γ (tr (targetSite α) q (three J y U) ask) (255*T) := by
  unfold ask ex at r ⊢
  refine pad (Decide.belowI (d:=254*T+5) (by decide) ?_) (by decide)
  intro m Δ f i s vs sq no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have r' := carryTr i r
  rw [SetArithmetic.three_map] at r'
  rw [← Union.botAt ((targetSite α).map f) s (three (f R) (f y) (f U))]
  refine pad (Force.mp (a:=.all (N answer)) (b:=.bot) (e:=254*T) (by decide) r' (pad vs (by decide))
    (pad sq (by decide)) ?_) (by decide)
  refine pad (Decide.forallI (d:=253*T+10) (by decide) ?_) (by decide)
  intro k Θ g j z nz
  refine Decide.belowI (d:=253*T) (by decide) ?_
  intro l Ξ h o t vt ts pair
  rw [Union.botAt]
  have a := comp i (comp j o)
  have D := basis (comp e a)
  have vs' := carryValid (comp j o) vs
  have sq' := carryEdge (comp j o) sq
  have tq := nextEdge D vs' vt (pad (carryValid a vq) (by decide)) ts sq'
  have tp := Foundation.chain D (pad (carryValid a vp) (by decide))
    (pad (carryValid a vq) (by decide)) (pad vt (by decide)) tq (carryEdge a qp)
  have yl := lower D (carryValid a vq) vt tq (carryMem a hy)
  unfold answer at pair
  have zl := Decide.firstAt D.order vt (by decide) (by decide) pair
  have row' := Decide.secondAt D.order vt (by decide) (by decide) pair
  rw [atomicAt] at zl
  rw [cellAt] at row'
  have out := onRows (comp e a) (u.map a) (carryRows jump a)
    (carryValid a vp) vt (pad tp (by decide)) (carry a nr) (carry a nj)
    (carry a ny) (carry o nz) (pad yl (by decide)) (pad zl (by decide)) (pad row' (by decide))
  have denied := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at denied
  refine pad (Decide.forbid (u:=answer) (y:=h z) (d:=252*T+9100) (by decide)
    denied (carry o nz) vt ts ?_) (by decide)
  unfold answer
  refine Decide.both (d:=252*T) D.order vt (by decide) (by decide) ?_ ?_
  · rw [atomicAt];exact pad zl (by decide)
  · rw [cellAt];exact out

private theorem cover (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (jump : Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (x₀ : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (r : Pf Γ (tr (targetSite α) p (three R x U) total) (33*T)) :
    Pf Γ (tr (targetSite α) p (three J x U) total) (256*T) := by
  unfold total collectOn at r ⊢
  refine pad (Decide.forallI (d:=255*T+10) (by decide) ?_) (by decide)
  intro m Δ f i y ny
  refine Decide.belowI (d:=255*T) (by decide) ?_
  intro k Θ g j q vq qp yx
  rw [askAt]
  have a := comp i j
  have src := carryTr a r
  rw [SetArithmetic.three_map] at src
  have ny' : Pf Θ (named (targetSite (g ∘ f ∘ α)) (g y)) 512 := carry j ny
  have step := Force.allE (x:=g y) (by decide) src ny'
  rw [atomicAt] at yx
  have yes := Force.mp (by decide) step vq qp (by rw [atomicAt];exact yx)
  rw [askAt] at yes
  have v := carryValid a vp
  let P := memAt (targetSite (g ∘ f ∘ α)) (g (f p)) (g (f x)) (g (f U))
  have b := Force.addContext Θ P
  have ua := u.map a
  have sm := x₀.map a
  have xU := ua.force (comp e a) sm v
  have vb := carryValid b v
  have vqb := carryValid b vq
  have qpb := carryEdge b qp
  have yxb := carryMem b yx
  have ub := ua.map b
  have z := under (x:=g (f x)) (y:=g y) (p:=g (f p)) (s:=q) (comp (comp e a) b) ub
    vb vqb qpb (get List.mem_cons_self) yxb
  exact send (y:=g y) (R:=g (f R)) (J:=g (f J)) (comp e a) ua (carryRows jump a) v vq qp
    (carry a nr) (carry a nj) ny' (pad (z.inlineProof xU) (by decide))
    (pad yes (by decide))

private theorem coverAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (collectOn 1 2 0) = tr w p (three (σ 1) (σ 2) (σ 0)) total := by
  change tr w p σ (rename (three 1 2 0) total) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem useBound (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nU : Pf Γ (named w U) 0) (uV : Pf Γ (memAt w p U V) (250*T))
    (ans : Pf Γ (tr w p (three J x U) total) (256*T)) :
    Pf Γ (tr w p (three J x V) bound) (280*T) := by
  unfold bound ex
  refine pad (Decide.belowI (d:=259*T) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have s := carryTr i ans
  rw [SetArithmetic.three_map] at s
  have D := A.map i
  refine pad (Decide.forbid (y:=f U) (d:=257*T+9100) (by decide) no
    (pad (carry i nU) (by decide)) vq (Force.self D.order (pad vq (by decide))) ?_) (by decide)
  refine Decide.both (d:=257*T) D.order vq (by decide) (by decide) ?_ ?_
  · rw [atomicAt]
    exact pad (lower D (carryValid i vp) vq qp (carryMem i uV)) (by decide)
  · rw [coverAt]
    exact pad (advance D (carryValid i vp) vq qp s (by decide)) (by decide)

theorem onNames (images : Lift Ω) : OnNames Ω := by
  intro n Γ α e U W M u L H hi p R x vp pin old sm all
  let P := tr (targetSite α) p (three R x U) bound
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (309*T) := by
    have high := Upper.move hi i
    refine images (comp e i) (u.map i) high p R x
      (carryValid i vp) (carryEdge i pin) (old.map i) (sm.map i) ?_
    intro m Δ f j J V img
    have a := comp i j
    have h := carryTr a all
    rw [SetArithmetic.three_map] at h
    have yes := cover (comp e a) (u.map a) img.over (carryValid a vp)
      (old.map a).live img.name (sm.map a) h
    have ans := img.back (useBound (basis (comp e a)) (carryValid a vp)
      (u.map a).name img.member yes)
    have denied := carry j no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate,SetArithmetic.three_map] at denied
    unfold tr at ans
    exact pad (ap denied ans) (by decide)
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth bound := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth bound ≤ 100 := by decide
  simp only [Q,price,Force.K,depth]
  omega

theorem ofLift {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (images : Lift (Funded.inputs ps)) : Test (Funded.inputs ps) collectionF :=
  ofNames run (onNames images)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionImage
section



/-! # The intermediate listing for Collection

Allocate the empty-tag listing at λ alongside those at κ and a, in the
same final name domain. The old listing is a literal subset of Vκ and
therefore lives in Vλ. Its empty tag is active at every condition.

The remaining input `Transfer` uses only two formulas. For the positive
test send an entry of R on two names in Vκ to an entry of its image J.
For the negative test reflect the existence of a bound in the λ listing
for J back to one in the κ listing for R. Both tests must use the same
J. A proof through the signed graph action at the cut must also compare
these two formulas on old names between the cut and the final order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open GraphKit.Orders (regularF)
open Order.Compose (done trans)
open Order.Compose.Joint.Ordinals (regulars headClosed)
open Force (Pf T named get pad carry comp carryValid carryEdge tr edge)
open Decide
open Atoms.EqLogic (memAt)
open Measure.Pinned (targetSite)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (expanded graphSlots)
open private setupLaws from Hub.CodeSearchProject
open private basis from Hub.CodeSiteBuildRows
open private Line.rename_comp from Hub.ClassCost
open private Order.Given Order.Given.mk Order.Given.left Order.Given.right Order.Given.split
  from Hub.CodeEquationForward
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
open private Prepared.Bearing.Pin.reg from Hub.ForcingMeasureRegistryMap
open private Upper.positions from Hub.CodeSiteRankPowerComparison
open private Measure.Seed.Support.firstEdge from Hub.ForcingMeasureMonotone
open private Family.tagSubset from Hub.CodeFamilyCleanValue

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {U W M V L p : Fin n}

attribute [local irreducible] Force.tr memAt

def middle (α : Fin 19 → Fin n) (L θ : Fin n) (j : Fin 19) :=
  if j = 6 then θ else if j = 12 then L else α j

structure MiddleAt (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (L V W M θ : Fin n) : Prop where
  un : Universe Γ (middle α L θ) V W M
  arrow : Pf Γ (entry (α 5) (α 6) θ) 192
  above : Pf Γ (.mem (α 6) θ) 950

def Middle (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (L V W M : Fin n) : Prop :=
  ∃ θ, MiddleAt Γ α L V W M θ

theorem MiddleAt.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {θ} (u : MiddleAt Γ α L V W M θ) (i : Force.extend f Γ Δ) :
    MiddleAt Δ (f ∘ α) (f L) (f V) (f W) (f M) (f θ) :=
  ⟨⟨u.un.data.map i,carry i u.un.name,Decide.CheckSeparation.carryDescription i u.un.law⟩,
    carry i u.arrow,carry i u.above⟩

private theorem place {j : Fin 8 → Fin n} (a : Pf Γ (rename j anchor) 0)
    (low : Pf Γ (.mem W (j 1)) 24) :
    Pf Γ (regularF (j 3)) 512 ∧ Pf Γ (.mem (j 3) (j 6)) 596 ∧
      Pf Γ (.mem W (j 3)) 596 := by
  have t := Order.Given.mk a ((GraphKit.depth_rename j anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split t)
  have stages := Order.Given.left (Order.Given.split u)
  have s := Order.Given.right (Order.Given.split stages)
  have r := Order.Given.right (Order.Given.split s)
  have reg := Prepared.Bearing.Pin.reg (Order.Given.left (Order.Given.split r)) (by decide)
  have h := regulars a
  have up := Prepared.Bearing.HeadSite.PinBuild.ordinal h.2.1
  have down := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have la := (Upper.positions a low).2.2.2
  exact ⟨reg,trans up h.2.2 la,trans down (Measure.Seed.Support.firstEdge a) low⟩

private theorem listing (θ : Fin n) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (reg : Pf Γ (regularF θ) 24)
    (rise : Pf Γ (.mem θ (α 11)) 24)
    (small : Pf Γ (.mem W θ) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L V, Universe Δ (middle (f ∘ α) L (f θ)) V (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^142+4096) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have fr := un.data.high.below rise
  have t := fr.existsLevel
  have i := Union.opening t
  have reg' := carry i reg
  rw [Order.Compose.renReg] at reg'
  have low : CheckRank.Frame _ θ.succ 0 :=
    ⟨fr.ground.map i,reg',pad t.opened.pf (by decide)⟩
  have ext := comp e i
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) ext)
  have u := un.data.map i
  have h : FamilySite.Data _ ((targetSite α).map Fin.succ) W.succ θ.succ 0 (α 11).succ M.succ :=
    ⟨low,u.high,carry i small,carry i rise,u.nums,u.carrier,u.names⟩
  have res := Listing.choose (q:=.bot) (d:=d) h k (setupSeparation Λ)
    ((headClosed (setupTheory Λ)).map ext) (of_decide_eq_true rfl) (by
      intro m Δ f j V law live
      exact go (comp i j) (f 0) V ⟨h.map j,live,law⟩)
  exact pad (t.elim (p:=.bot) (done res) (of_decide_eq_true rfl)) (by omega)

theorem placeFirst {θ z y τ w : Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (r : Prepared.Bearing.Saddle Γ (α ∘ graphSlots) θ z y τ w) :
    Pf Γ (regularF θ) 512 ∧ Pf Γ (.mem θ (α 11)) 1088 ∧ Pf Γ (.mem W θ) 1024 ∧
      Pf Γ (.mem (α 6) θ) 950 ∧ Pf Γ (.mem θ (α 8)) 1024 ∧
      Pf Γ (.mem τ (α 8)) 1024 := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨reg,rise,_⟩ := place (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have t := Prepared.Bearing.stageRegular r.ls
  have ot := Prepared.Bearing.HeadSite.PinBuild.ordinal t
  have o := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have tt := trans o (Order.extra P r.wr) (Order.extra P r.tw)
  have yt := trans o tt (Order.extra P r.yt)
  have lt := (trans o yt (Order.extra P r.ly)).inlineProof a
  have top := Order.Compose.ordOfReg un.data.high.reg
  have k := trans ot r.zl r.kz
  exact ⟨t,pad (trans top (rise.inlineProof a) lt) (by decide),
    pad (trans ot k un.data.small) (by decide),pad k (by decide),pad lt (by decide),
    pad (tt.inlineProof a) (by decide)⟩

theorem withMiddle (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L V, Middle Δ (f ∘ α) L V (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^143) := by
  refine pad (Prepared.Bearing.withExpandedSaddle (d:=d+2^142+12000) e ?_) (by omega)
  intro m Δ f i θ z y τ w saddle
  have t := un.map i
  have u := comp e i
  obtain ⟨reg,rise,small,kl,_⟩ := placeFirst u t saddle
  let Q := regularF θ
  let R := HF.Formula.mem θ (f (α 11))
  let S := HF.Formula.mem (f W) θ
  let Ξ := S :: R :: Q :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have iu := comp u j
  have tj := t.map j
  have r := listing θ (d:=d) (α:=f ∘ α) iu tj
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (by
      intro k Θ g a L V v
      have b := comp j a
      exact go (comp i b) L V ⟨g θ,v,carry b saddle.low,carry b kl⟩)
  have b := r.inlineProof (Order.extra R (Order.extra Q small))
  exact pad ((b.inlineProof (Order.extra Q rise)).inlineProof reg) (by omega)

theorem memberAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (mid : Middle Γ α L V W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (memAt (targetSite α) p U V) (4*T) := by
  obtain ⟨θ,mid,_,kl⟩ := mid
  have inside : Inside Γ (targetSite α) L U (2^243) :=
    ⟨pad (CheckRank.subsetIn un.data.low mid.data.low kl (Family.tagSubset un.law)) (by decide),
      pad un.name (by decide)⟩
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map e
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  have act := inside.activate mid.data mid.law pair zero p
  exact pad (childMember (basis e) vp act) (by decide)

/-- The three listings have been chosen in one context. The only extra
name requested here is the image of the representative relation. -/
def Transfer (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    ∀ {A H}, Universe Γ (Upper.index α A) H W M →
    ∀ {L V}, Middle Γ α L V W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) A R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J, Pf Δ (named (targetSite (f ∘ α)) J) T →
        Rows Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) J →
        (Pf Δ (tr (targetSite (f ∘ α)) (f p) (three J (f x) (f V)) bound) (280*T) →
          Pf Δ (tr (targetSite (f ∘ α)) (f p) (three (f R) (f x) (f U)) bound) (290*T)) →
        Pf Δ .bot (291*T)) → Pf Γ .bot (308*T)

theorem Transfer.lift (h : Transfer Ω) : Lift Ω := by
  intro n Γ α e U W M un A H hi p R x vp below old low go
  refine pad (withMiddle (d:=308*T) e un ?_) (by decide)
  intro m Δ f i L V mid
  have e' := comp e i
  have un' := un.map i
  have hi' := Upper.move hi i
  have v := carryValid i vp
  have member := memberAt e' un' mid v
  refine h e' un' hi' mid (f p) (f R) (f x) v (carryEdge i below) (old.map i) (low.map i) ?_
  intro k Θ g j J live over back
  have mem := Foundation.carryMem j member
  exact go (comp i j) J (g V) ⟨live,pad mem (by decide),over,back⟩

theorem ofTransfer {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (h : Transfer (Funded.inputs ps)) : Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofLift run h.lift

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionImage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionEarly
section




/-! # An old name in the final domain is a name at the cut

Use the intersection of the final name domain with the ground level
as a single clean family. Each tag condition in the family lies in
that level and is therefore its own cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (regularF cutF carrierF)
open Order.Compose (done Hit Goal ordOfReg meet)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.PinBuild (CutData)
open Greatest.Permutation.Diagonal (down components)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Hub.CodeSiteChooseFire
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Hub.CodeFamilyCleanValue

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {W a L b M C S N x y z c p : Fin n}

namespace Early

private theorem tag (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (lo : Pf Γ (.mem p L) (2^110)) (valid : Pf Γ (.mem p w.carrier) (2^110)) :
    Pf Γ (.mem p C) (2^112) := by
  have k : CutData Γ C w.carrier a b := ⟨data.low.ground,
    pad data.low.reg (by decide),pad data.high.reg (by decide),pad data.rise (by decide),
    pad src (by decide),pad data.carrier (by decide)⟩
  let P := cutF p a p
  let Q := HF.Formula.mem p w.carrier
  have i : Force.extend id Γ (P :: Q :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h : Pf (P :: Q :: Γ) (.mem p C) (2^100+2311) :=
    (k.map i).point (p:=p) (a:=p) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have cut : Pf Γ P (2^110+2^101) := by
    let q := HF.Formula.mem p L
    have j := Force.addContext Γ q
    have t := data.low.map j
    have low : Pf (q :: Γ) (.mem p L) 0 := get List.mem_cons_self
    have r := Prepared.Bearing.HeadSite.Five.fixedLow t.ground
      (pad (ordOfReg t.reg) (by decide))
      (pad (Order.Compose.inOfMem t.lev low) (by decide))
    exact r.inlineProof lo
  exact pad ((h.inlineProof (Order.extra Q cut)).inlineProof valid) (by decide)

private theorem descend (data : CheckRank.Frame Γ a L)
    (lo : Pf Γ (.mem x L) 512) (e : Pf Γ (entry x y c) 0) :
    Pf Γ (.mem y L) (2^106) ∧ Pf Γ (.mem c L) (2^106) := by
  have h := Hit.mk e (Order.Compose.small (Graph.entDepth ..))
  have i := Union.opening h
  have l := down (data.map i) (carry i lo) h.opened.right.pf
  have r := components (data.map i) l h.opened.left.pf
  exact ⟨pad (h.elim (p:=.mem y L) (done r.1) (of_decide_eq_true rfl)) (by decide),
    pad (h.elim (p:=.mem c L) (done r.2) (of_decide_eq_true rfl)) (by decide)⟩

private theorem label (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (lo : Pf Γ (.mem c L) (2^106)) (ok : Pf Γ (Live.label w.carrier c) (2^103)) :
    Pf Γ (Live.label C c) (2^112+6) := by
  let P := doubleton 0 0 c.succ
  have i := Order.added P Γ
  have k := data.map i
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 48 := get List.mem_cons_self
  have v : Pf (P :: Γ.map (rename Fin.succ)) (.mem 0 w.carrier.succ) (2^103+3) :=
    ap (Order.extra P (ok.fresh.enlarge (of_decide_eq_true rfl) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have m := down k.low (carry i lo) (k.low.ground.equality.leftMem h)
  have u := carry i src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  have t := tag k u (pad m (by decide)) (pad v (by decide))
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem atMeet (law : Pf Γ (meet L w.names N) 0) (y : Fin n) :
    Hit Γ (Order.Compose.iffF (.mem y N) (andF (.mem y L) (.mem y w.names))) 2 := by
  have h := Hit.mk law (show depth (meet L w.names N) ≤ 430 from of_decide_eq_true rfl)
  exact h.atSlot y

private theorem oldEntry (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (law : Pf Γ (meet L w.names N) 0) (m : Pf Γ (.mem x N) 0)
    (e : Pf Γ (entry x y c) 0) : Pf Γ (Family.entryClauses C N y c) (2^113) := by
  have h := (atMeet (w:=w) law x).left.ap m
  obtain ⟨hy,hc⟩ := descend data.low (pad h.left.pf (by decide)) e
  have l := Live.oldRow (x:=x) (y:=y) (c:=c) data (pad h.right.pf (by decide)) e
  have u := Hit.mk l (show depth (Family.entryClauses w.carrier w.names y c) ≤ 430 from of_decide_eq_true rfl)
  have l' := label (c:=c) data src hc (pad u.right.pf (by decide))
  have r := (atMeet (w:=w) law y).right
  have v := ap r.pf (((done hy).leftRight (done u.left.pf)) r.assume.size)
  exact pad (v.andI l' (of_decide_eq_true rfl)) (by decide)

private theorem cleanAt (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (law : Pf Γ (meet L w.names N) 0) :
    Pf Γ (NameChild.clean C N) (2^113+16) := by
  let P := HF.Formula.mem 0 N.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ Θ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 N.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have u := carry f src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  have p := oldEntry (N:=N.succ.succ.succ) (x:=2) (y:=1) (c:=0)
    (data.map f) u (carry f law) m (get List.mem_cons_self)
  have goal : Goal Γ (NameChild.clean C N) (2^113+16) :=
    (done p).imp.all.all.imp.all
  exact goal (of_decide_eq_true rfl)

private theorem withFamily (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (sn : Pf Γ (rename (two S a) GraphKit.NameTests.nameSet) 0)
    (law : Pf Γ (meet L w.names N) 0) (l : Inside Γ w L x 0) :
    Pf Γ (.mem x S) (2^114) := by
  have h := (NameChild.atName sn x).right
  have mem := (atMeet (w:=w) law x).right
  have inN := ap mem.pf (((done l.low).leftRight (done l.live)) mem.assume.size)
  have cl := cleanAt data src law
  have fam : Goal Γ (NameChild.family x C) (2^113+52) := by
    refine Goal.witness (P:=andF (.mem x.succ 0) (NameChild.clean C.succ 0)) N ?_
    rw [Line.rename_and]
    exact (done inN).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified x a) (2^113+88) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 a.succ) (NameChild.family x.succ 0))
      C ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done src).leftRight fam
  have yes := ((done (Order.Compose.inOfMem data.low.lev l.low)).leftRight witness) h.assume.size
  exact pad (ap h.pf yes) (by decide)

theorem restrictName (data : FamilySite.Data Γ w W a L b M)
    (src : Pf Γ (Order.describes carrierF C a) 0)
    (sn : Pf Γ (rename (two S a) GraphKit.NameTests.nameSet) 0)
    (l : Inside Γ w L x d) : Pf Γ (.mem x S) (d+d+2^115) := by
  let P := HF.Formula.mem x L
  let Q := named w x
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have m := (data.low.ground.map i).intersect L w.names
  have j := Union.opening m
  have k := comp i j
  have c := carry k src
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  have nms := carry k sn
  rw [Line.rename_comp,SetArithmetic.two_map] at nms
  have old : Inside Ξ w L x 0 :=
    ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have z := withFamily (N:=0) (data.map k) c nms m.opened.pf (old.map j)
  have r := m.elim (p:=.mem x S) (done z) (of_decide_eq_true rfl)
  exact pad ((r.inlineProof (Order.extra P l.live)).inlineProof l.low) (by omega)

end Early

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionEarly

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
section


/-! # The graph on the old name domain

The name-set Separation instance paid for in the original site can
be instantiated at a. The graph links that set with the final name
carrier, so downward closure supplies an image for any old name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (carrierF)
open Order.Compose (done Hit Goal ordOfReg level)
open Order.Compose.Joint.Ordinals (headClosed)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded graphSlots)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.fixes Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Hub.CodeSiteChooseFire
open private Family.tagSubset from Hub.CodeFamilyCleanValue
open private Upper.positions from Hub.CodeSiteRankPowerComparison
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {U W M H L S x p R J : Fin n}

structure Domain (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (W M L S : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W (α 9) L (α 11) M
  carrier : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  namesAt : Pf Γ (names S (α 9)) 0
  rise : Pf Γ (.mem (α 6) (α 9)) (2^120)

theorem Domain.map (h : Domain Γ α W M L S) (i : Force.extend f Γ Δ) :
    Domain Δ (f ∘ α) (f W) (f M) (f L) (f S) := by
  have a := carry i h.carrier
  have b := carry i h.namesAt
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  rw [namesMap] at b
  exact ⟨h.data.map i,a,b,carry i h.rise⟩

theorem Domain.old (h : Domain Γ α W M L S)
    (l : Inside Γ (targetSite α) L x d) : Pf Γ (.mem x S) (d+d+2^115) :=
  Early.restrictName h.data h.carrier h.namesAt l

theorem Domain.small (h : Domain Γ α W M L S) (u : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120)) : Pf Γ (.mem x S) T := by
  have low : Inside Γ (targetSite α) L x (2^123) :=
    ⟨pad (CheckRank.memberIn u.data.low h.data.low h.rise l.low) (by decide),
      pad l.live (by decide)⟩
  exact pad (h.old low) (by decide)

theorem Domain.listed (h : Domain Γ α W M L S) (u : Universe Γ α U W M) :
    Pf Γ (.mem U S) T := by
  have low : Inside Γ (targetSite α) L U (2^123) :=
    ⟨pad (CheckRank.subsetIn u.data.low h.data.low h.rise (Family.tagSubset u.law)) (by decide),
      pad u.name (by decide)⟩
  exact pad (h.old low) (by decide)

theorem fixed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120)) : Pf Γ (entry (α 5) x x) T := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof h
  have t := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((t.atSlot x).ap l.low).pf (by decide)

private theorem levelExists (a : CheckRank.Frame Γ (α 9) L) :
    Hit Γ (ex (level (α 9).succ 0)) 1024 := by
  exact ⟨pad a.layer.existsLevel.pf (by decide),a.layer.existsLevel.size⟩

private theorem riseAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) :
    Pf Γ (.mem (α 6) (α 9)) (2^120) := by
  let P := rename (α ∘ graphSlots) Prepared.Bearing.anchor
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have r := Upper.positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have t : Pf Γ (.mem (α 6) (α 8)) 950 :=
    carry e (Measure.Seed.Support.groundCardEdge _)
  have u := Order.Compose.trans (Prepared.Bearing.HeadSite.PinBuild.ordinal r.1)
    r.2.2.2 (Order.extra P t)
  exact pad (u.inlineProof a) (by decide)

theorem withDomain (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Domain Δ (f ∘ α) (f W) (f M) (f L) S → Pf Δ .bot d) :
    Pf Γ .bot (d+2*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (headClosed (setupTheory Λ)).map e
  have paid : closedAtInput domainLaw ∈ site Ω := retained List.mem_cons_self
  have law : Order.closed n domainLaw ∈ Γ := k _ (setupKept (keptInitial paid))
  have data : FamilySite.Data Γ (targetSite α) W (α 9) L (α 11) M := hi.data
  have s := nameDomain data.low.ground (pad (ordOfReg data.low.reg) (by decide))
    (levelExists (α:=α) data.low) law
  let P := names 0 (α 9).succ
  let Q := Order.describes carrierF (α 3).succ (α 9).succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Force.addContext Ξ Q
  have a := comp i j
  have entryC := carry (comp e i) (Prepared.Bearing.HeadSite.facts _).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at entryC
  have t : Domain (Q :: Ξ) ((id ∘ Fin.succ) ∘ α) W.succ M.succ L.succ 0 :=
    ⟨data.map a,get List.mem_cons_self,get (.tail _ List.mem_cons_self),carry a (riseAt e un)⟩
  have out := (go a 0 t).inlineProof entryC
  have h : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) out h (of_decide_eq_true rfl)) (by unfold T;omega)

theorem Domain.withImage (h : Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) L R T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (.mem (f R) (f S)) 0 → Pf Δ (entry (f (α 5)) (f R) J) 0 →
        Pf Δ (named (targetSite (f ∘ α)) J) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+8*T) := by
  let P := HF.Formula.mem R S
  let Ξ := P :: Γ
  let Q := entry (α 5).succ R.succ 0
  let Θ := Q :: Ξ.map (rename Fin.succ)
  let A := named (targetSite (Fin.succ ∘ α)) 0
  have i := Force.addContext Γ P
  have j := Order.added Q Ξ
  have k := Force.addContext Θ A
  have t := comp i j
  have z := comp t k
  have im := Measure.Pinned.namesImage e (x:=S) (pad h.namesAt (by decide))
  have down : Pf Γ (Measure.Pinned.downward (α 5)) 192 :=
    carry e (Measure.Pinned.downwardAt _)
  have yes : Pf Ξ (Measure.Pinned.image (α 5) R) (T+635+8) :=
    Measure.Pinned.Signed.belowImage (pad (Order.extra P down) (by decide))
      (Order.extra P im) (get List.mem_cons_self)
  have s' := h.map t
  have mem : Pf Θ (.mem R.succ S.succ) 0 :=
    carry j (get (u:=P) List.mem_cons_self)
  have l' : Pf Θ A (T+709) :=
    Measure.Pinned.namedAt (x:=R.succ) (z:=S.succ) (y:=0) (comp e t)
      (pad s'.namesAt (by decide)) (get List.mem_cons_self) (pad mem (by decide))
  have b := go z 0 (Order.extra A mem) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r := yes.exE (q:=.bot) (b.inlineProof l') (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (r.inlineProof (h.old l)) (by unfold T;omega)

open Measure.Pinned (validAt)
open private basis from Hub.CodeSiteBuildRows
variable {A V : Fin n}

attribute [local irreducible] tr

theorem mapMiddle (u : Middle Γ α L V W M) (i : Force.extend f Γ Δ) :
    Middle Δ (f ∘ α) (f L) (f V) (f W) (f M) := by
  obtain ⟨θ,k⟩ := u
  exact ⟨f θ,k.map i⟩

/-- On both tuples all source slots belong to the chosen old domain.
The relation has its actual graph image J, while the critical arguments
have been shown to be fixed by this same graph. -/
structure Action (Ω : List (HF.Formula 1)) : Prop where
  positive : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {p y z R J},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem y S) T → Pf Γ (.mem z S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) y y) T → Pf Γ (entry (α 5) z z) T →
    Pf Γ (tr (targetSite α) p (three y z R) row) (34*T) →
    Pf Γ (tr (targetSite α) p (three y z J) row) (250*T)
  negative : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Middle Γ α L V W M → ∀ {p R x J},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem x S) T → Pf Γ (.mem U S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) x x) T →
    Pf Γ (tr (targetSite α) p (three J x V) bound) (280*T) →
    Pf Γ (tr (targetSite α) p (three R x U) bound) (290*T)

theorem Action.rows (h : Action Ω) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (a : Domain Γ α W M A S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (r : Pf Γ (.mem R S) 0) (j : Pf Γ (entry (α 5) R J) 0) :
    Rows Γ (targetSite α) p (α 12) R J := by
  intro m Δ f i q y z vq qp ly lz yes
  have e' := comp e i
  have u' := u.map i
  have a' := a.map i
  have D := basis e'
  have link := Foundation.chain D (validAt e') (pad (carryValid i vp) (by decide))
    (pad vq (by decide)) qp (carryEdge i pin)
  exact h.positive e' a' vq (pad link (by decide)) (pad (carry i r) (by decide))
    (a'.small u' ly) (a'.small u' lz) (pad (carry i j) (by decide))
    (fixed e' ly) (fixed e' lz) yes

theorem Action.transfer (h : Action Ω) : Transfer Ω := by
  intro n Γ α e U W M u A H hi L V mid p R x vp pin old low go
  refine pad (withDomain (d:=305*T) e u hi ?_) (by decide)
  intro m Δ f i S a
  have e' := comp e i
  refine pad (a.withImage (d:=295*T) e' (old.map i) ?_) (by decide)
  intro k Θ g j J mem link live
  have z := comp i j
  have e'' := comp e z
  have u' := u.map z
  have a' := a.map j
  have mid' := mapMiddle mid z
  have sm := low.map z
  have v := carryValid z vp
  have l := carryEdge z pin
  refine pad (go z J (pad live (by decide)) (h.rows e'' u' a' v l mem link) ?_) (by decide)
  exact h.negative e'' a' u' mid' v (pad l (by decide))
    (pad mem (by decide)) (a'.small u' sm) (a'.listed u')
    (pad link (by decide)) (fixed e'' sm)

theorem ofAction {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (h : Action (Funded.inputs ps)) : Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofTransfer run h.transfer

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross
section





/-! # Moving between the two orders at the chosen pin

The two ordinal inductions used by the order comparison already occur
in the head assignments. The additional induction compares the two
atomic forcing tables on old names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (Hit Goal done)
open Order.Compose.Joint.Ordinals (headClosed head)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Measure.Pinned (sourceSite targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five (keptInitial)
open private Prepared.Bearing.HeadSite.Five.ordinalRule
  from Hub.CodeSiteSeedImage
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω Λ : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W M L A S x y z p c R J V D : Fin n}

attribute [local irreducible] tr

def Payment (Ω : List (HF.Formula 1)) : Prop :=
  ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω

namespace Cross
open Order.Compose.Joint.Ordinals
open Hierarchy.FirstHead (edgeOfPower hierarchyLaw powerLaw table)

abbrev earlyTheory (Ω : List (HF.Formula 1)) := Prepared.Bearing.HeadSite.Five.initial (site Ω)

theorem paidCollection (Ω : List (HF.Formula 1)) : Atoms.Equation.Instances (earlyTheory Ω) :=
  collectionInputs _

private theorem more {Ψ : List (HF.Formula n)} {u : HF.Formula n} (h : Γ ⊆ Ψ) :
    u :: Γ ⊆ u :: Ψ := by
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  · exact .tail _ (h m)

private theorem mono (h : Ω ⊆ Λ) : setupTheory Ω ⊆ setupTheory Λ := by
  repeat apply more
  exact h

private theorem headMono (h : Ω ⊆ Λ) : expanded Ω ⊆ expanded Λ := by
  have m {n k : Nat} {Γ Ξ : List (HF.Formula n)} {f : Fin n → Fin k}
      (i : Γ ⊆ Ξ) : Γ.map (rename f) ⊆ Ξ.map (rename f) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (i hy)
  exact more (m (more (m (more (more (m (more h)))))))

theorem oldHead (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Force.extend α (Order.Compose.Joint.Ordinals.head (earlyTheory Ω)) Γ := by
  have a := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have b := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have sub : Order.Compose.Joint.Ordinals.insert (earlyTheory Ω) ⊆ earlyTheory Ω := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact a
    rcases List.mem_cons.mp hp with rfl|hp
    · exact b
    exact hp
  exact fun _ hp => e _ (headMono (mono sub) hp)

theorem paidAt (e : Force.extend α (expanded (target (site Ω))) Γ) (h : Payment Ω) :
    GroundRules.Ready Γ rules := by
  have c := (headClosed (setupTheory (earlyTheory Ω))).map e
  exact fun r hr => c _ (setupKept (keptInitial (retained (.tail _ (.tail _ (h r hr))))))

theorem compareAt (h : Payment Ω) :
    Foundation.Chain.ordinaryInput Literal.P ∈ earlyTheory Ω :=
  keptInitial (retained (.tail _ (.tail _ (h Paid.compare List.mem_cons_self))))

open private Line.rename_ex from Hub.ClassCost

theorem withEdge (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Pf Δ (Order.describes edgeF D (f (α 9))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^114) := by
  let P := Q5Bounds.Theory.ordinalFormula (α 9)
  let Q := Order.Compose.level (α 9) L
  let Ξ := Q :: P :: Γ
  have j : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have g := comp e j
  have k := (headClosed (setupTheory (earlyTheory Ω))).map g
  have ind : Order.closed n hierarchyLaw ∈ Ξ := k _ (orderInputs _).levels
  have paid := paidAt g h
  have pow : Order.closed n powerLaw ∈ Ξ := paid Paid.power (.tail _ List.mem_cons_self)
  have eg : Order.closed n (PathSeparate.sepF edgeF) ∈ Ξ :=
    paid Paid.edge (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have c := edgeOfPower (s:=α 9) (L:=L) (a.data.low.ground.equality.map j)
    ind eg pow (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (c.inlineProof (Order.extra P a.data.low.lev)).inlineProof
    (Order.Compose.ordOfReg a.data.low.reg)
  have ids : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ (fun _ : Fin 1 => α 9)) = two 0 (α 9).succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [table,Line.rename_ex,ids] at t
  let E := Order.describes edgeF 0 (α 9).succ
  have r := go (Order.added E Γ) 0 (get List.mem_cons_self)
  have b : depth E ≤ 430 := (depth_rename ..).le.trans
    (GraphKit.Orders.dep_set _ GraphKit.Orders.dep_edge)
  have z : price (ex E) + 64 ≤ Force.K := by
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (t.exE (q:=.bot) r z (of_decide_eq_true rfl)) (by omega)

theorem withPoint (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Literal.Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) : Pf Γ .bot (d+2*T) := by
  have c := cutAt (oldHead e) (pad vp (by decide))
  let P := cutF p.succ (α 9).succ 0
  have i := Order.added P Γ
  have o := go i 0 ⟨pad (carry i vp) (by decide),get List.mem_cons_self⟩
  have z : price (ex P) + 64 ≤ Force.K := by
    have b : depth P ≤ 430 := Order.Compose.small (GraphKit.Orders.dep_cut ..)
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (c.exE (q:=.bot) o z (of_decide_eq_true rfl)) (by unfold T;omega)

theorem graphFacts (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (q : Literal.Point Γ α p c) (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T) :
    Hit Γ (Literal.both α D S p c x y) (2*T+1167) :=
  ⟨Literal.atoms (oldHead e) (paidCollection Ω) (compareAt h) (pad desc (by decide))
      (pad a.namesAt (by decide)) nx ny q,Order.Compose.small (Literal.bothDepth ..)⟩

open private Line.Ground.depth_bound from Hub.ClassCost

private theorem runAt {τ : Fin 3 → Fin n} {B : HF.Formula 3}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M A S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T)) (sm : depth B ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D c, Pf Δ (Order.describes edgeF D (f (α 9))) 0 →
        Literal.Point Δ (f ∘ α) (f p) c →
        Pf Δ (edge (targetSite (f ∘ α)) (f p) (f (α 13))) T →
        Pf Δ (tr (targetSite (f ∘ α)) (f p) (f ∘ τ) B) d) :
    Pf Γ (tr (targetSite α) p τ B) (d+7*T) := by
  let P := tr (targetSite α) p τ B
  let Q := P.imp .bot
  let R := edge (targetSite α) p (α 13)
  let Ξ := R :: Q :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ z)
  have no : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have link : Pf Ξ (edge (targetSite α) p (α 13)) T := get List.mem_cons_self
  have bad : Pf Ξ .bot (d+1+2*T+2^114) := by
    refine withEdge (comp e i) h (a.map i) ?_
    intro m Δ f j D desc
    have s := comp i j
    refine withPoint (comp e s) (carryValid s v) ?_
    intro k Θ g o c pt
    have dt := carry o desc
    rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
    have l' := carryEdge (comp j o) link
    have ans := go (comp s o) (g D) c dt pt l'
    have denied := carry (comp j o) no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at ans
    exact ap denied ans
  have z := bad.inlineProof (Order.extra Q l)
  apply z.impI.classical.enlarge _ (by unfold T;omega)
  have b : depth P ≤ 86+4*depth B := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  simp only [Q,price,depth,Force.K]
  omega

/-- The two comparisons with the cut and the signed evaluation in the
linked scope. The latter is only requested on the two formulas used by
Collection. -/
structure Comparison (Ω : List (HF.Formula 1)) : Prop where
  images : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)
  listed : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Middle Γ α L V W M → Pf Γ (entry (α 5) U V) (60*T)
  down : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (targetSite α) p σ row) (34*T) →
      Pf Γ (tr (sourceSite α D S) c σ row) (242*T)
  up : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (sourceSite α D S) c σ bound) (280*T+128) →
      Pf Γ (tr (targetSite α) p σ bound) (282*T)

private theorem atThree {Q : Fin n → Prop}
    (hx : Q x) (hy : Q y) (hz : Q z) : ∀ i, Q (three x y z i) :=
  Fin.cases hx (Fin.cases hy (Fin.cases hz fun i => i.elim0))

private theorem atLinks {x' y' z' g : Fin n}
    (hx : Pf Γ (entry g x x') T) (hy : Pf Γ (entry g y y') T) (hz : Pf Γ (entry g z z') T) :
    ∀ i, Pf Γ (entry g (three x y z i) (three x' y' z' i)) T :=
  Fin.cases hx (Fin.cases hy (Fin.cases hz fun i => i.elim0))

set_option maxHeartbeats 1200000 in
theorem Comparison.action (k : Comparison Ω) (paid : Payment Ω) : Action Ω := by
  constructor
  · intro n Γ α e W M A S a p y z R J vp l r s t j fy fz yes
    refine pad (runAt (d:=242*T+74) e paid a vp l (by decide) ?_) (by decide)
    intro m Δ f i D c desc q link
    have e' := comp e i
    have a' := a.map i
    have h := Force.carryTr i yes
    rw [SetArithmetic.three_map] at h ⊢
    have live : ∀ v, Pf Δ (.mem (three (f y) (f z) (f R) v) (f S)) T :=
      atThree (x:=f y) (y:=f z) (z:=f R) (Q:=fun x => Pf Δ (.mem x (f S)) T) (carry i s) (carry i t) (carry i r)
    have links : ∀ v, Pf Δ (entry (f (α 5)) (three (f y) (f z) (f R) v)
        (three (f y) (f z) (f J) v)) T :=
      atLinks (x:=f y) (y:=f z) (z:=f R) (x':=f y) (y':=f z) (z':=f J)
        (carry i fy) (carry i fz) (carry i j)
    have old := k.down e' a' desc q _ live h
    have sets := k.images e' a' desc _ _ row (Or.inl rfl) live links
    exact forwardOfImages (a:=row) (R:=D) (S:=f S) (x:=f p) (c:=c)
      (σ:=three (f y) (f z) (f R)) (τ:=three (f y) (f z) (f J))
      (k:=220*T) (h:=242*T) (oldHead e') (paidCollection Ω) (pad desc (by decide))
      q.live link q.cut sets (by decide) (by decide) (by decide) (by decide) old
  · intro n Γ α e W M A S a U u L V mid p R x J vp l r s t j fx yes
    refine pad (runAt (d:=283*T) e paid a vp l (by decide) ?_) (by decide)
    intro m Δ f i D c desc q link
    let P := entry (f (α 5)) (f U) (f V)
    let Ξ := P :: Δ
    have im := k.listed (comp e i) (a.map i) (u.map i) (mapMiddle mid i)
    have o := Force.addContext Δ P
    have io := comp i o
    have e' := comp e io
    have a' := a.map io
    have h := Order.extra P (Force.carryTr i yes)
    rw [SetArithmetic.three_map] at h ⊢
    have live : ∀ v, Pf Ξ (.mem (three (f R) (f x) (f U) v) (f S)) T :=
      atThree (x:=f R) (y:=f x) (z:=f U) (Q:=fun z => Pf Ξ (.mem z (f S)) T)
        (carry io r) (carry io s) (carry io t)
    have uv : Pf Ξ P T := get List.mem_cons_self
    have links : ∀ v, Pf Ξ (entry (f (α 5)) (three (f R) (f x) (f U) v)
        (three (f J) (f x) (f V) v)) T :=
      atLinks (x:=f R) (y:=f x) (z:=f U) (x':=f J) (y':=f x) (z':=f V)
        (carry io j) (carry io fx) uv
    have dt := Order.extra P desc
    have sets := k.images e' a' dt _ _ (Force.N bound) (Or.inr rfl) live links
    have old := backwardOfImages (a:=bound) (R:=D) (S:=f S) (x:=f p) (c:=c)
      (σ:=three (f R) (f x) (f U)) (τ:=three (f J) (f x) (f V))
      (k:=220*T) (h:=280*T) (oldHead e') (paidCollection Ω) (pad dt (by decide))
      (Order.extra P q.live) (Order.extra P link) (Order.extra P q.cut)
      sets (by decide) (by decide) (by decide) h
    have out := k.up e' a' dt (q.map o) _ live old
    apply (im.cut out).enlarge _ (by decide)
    have y : depth P = 24 := rfl
    have z : depth (tr (targetSite ((id ∘ f) ∘ α)) (f p) (three (f R) (f x) (f U)) bound)
        ≤ 86+4*depth bound := by unfold tr; exact Line.Ground.depth_bound ..
    have t' : depth bound ≤ 100 := by decide
    change max (max Force.K (price (P.imp
      (tr (targetSite ((id ∘ f) ∘ α)) (f p) (three (f R) (f x) (f U)) bound)))) Force.K ≤ Force.K
    simp only [price,depth,Force.K]
    omega

end Cross

theorem ofComparison {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (paid : Payment (Funded.inputs ps)) (h : Cross.Comparison (Funded.inputs ps)) :
    Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofAction run (h.action paid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLate
section


/-! # Every name at the cut is a name at the final stage

The old domain itself is a clean family for the final carrier. A
singleton tag on one of its entries belongs to the old carrier by
cleanliness and hence to the final carrier by the order comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Order.Compose.Joint.Ordinals (crossValid)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Hub.ClassCost
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName NameChild.eligible
  from Hub.CodeFamilyCleanValue

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross

private theorem labelUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S)
    (nx : Pf Γ (.mem x S) 0) (r : Pf Γ (entry x y z) 0) :
    Pf Γ (Live.label (α 14) z) (3*T+200) := by
  let P := doubleton 0 0 z.succ
  have i := Order.added P Γ
  have a' := a.map i
  have e' := comp e i
  have y₀ := Order.Compose.Joint.Ordinals.tagValid
    (x:=x.succ) (u:=y.succ) (z:=z.succ) (y:=0) (oldHead e')
    (pad a'.namesAt (by decide)) (pad (carry i nx) (by decide))
    (pad (carry i r) (by decide)) (get List.mem_cons_self)
  let Q := HF.Formula.mem 0 (α 3).succ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have t := crossValid (x:=(α 13).succ) (y:=0) (oldHead (comp e' j))
    (validAt (comp e' j)) (get List.mem_cons_self)
  exact (t.inlineProof y₀).impI.allI.enlarge (of_decide_eq_true rfl) (by unfold T; omega)

private theorem cleanUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
    Pf Γ (NameChild.clean (α 14) S) (4*T) := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ Θ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have a' := a.map f
  have r : Pf Ξ (entry 2 1 0) 0 := get List.mem_cons_self
  have ch := NameChild.ofEntry (x:=2) (y:=1) (c:=0) a'.data.low.ground
    (ordOfReg a'.data.low.reg) a'.namesAt (pad m (by decide)) (pad r (by decide))
  have ok := labelUp (x:=2) (y:=1) (z:=0) (comp e f) a' m r
  have goal : Goal Γ (NameChild.clean (α 14) S) (3*T+240) :=
    ((done ch).leftRight (done ok)).imp.all.all.imp.all
  exact pad (goal (of_decide_eq_true rfl)) (by decide)

theorem inside (a : Domain Γ α W M L S) (nx : Pf Γ (.mem x S) d) :
    Pf Γ (.mem x L) (max d T + 300) := by
  have h := (NameChild.atName a.namesAt x).left.ap nx
  exact pad (memOfIn a.data.low.layer.unif a.data.low.lev h.left.pf) (by unfold T; omega)

theorem live (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (nx : Pf Γ (.mem x S) T) :
    Pf Γ (named (targetSite α) x) (5*T) := by
  have h := (NameChild.atName a.data.names x).right
  have lo := CheckRank.memberIn a.data.low a.data.high a.data.rise (inside a nx)
  have cl := cleanUp e a
  have fam : Goal Γ (NameChild.family x (α 14)) (4*T+36) := by
    refine Goal.witness (P:=andF (.mem x.succ 0) (NameChild.clean (α 14).succ 0)) S ?_
    rw [Line.rename_and]
    exact (done nx).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified x (α 11)) (4*T+72) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 (α 11).succ) (NameChild.family x.succ 0))
      (α 14) ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.data.carrier).leftRight fam
  have yes := ((done (inOfMem a.data.high.lev lo)).leftRight witness) h.assume.size
  exact pad (ap h.pf yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionState
section


/-! # Comparisons under changes of condition and context -/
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

structure State (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (D S : Fin n) : Prop where
  frame : ∃ Ω W M L, Payment Ω ∧ Force.extend α (expanded (target (site Ω))) Γ ∧
    Domain Γ α W M L S
  desc : Pf Γ (Order.describes edgeF D (α 9)) 0
  member : ∃ x, Pf Γ (.mem x S) T

theorem State.map (s : State Γ α D S) (i : Force.extend f Γ Δ) :
    State Δ (f ∘ α) (f D) (f S) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  obtain ⟨x,m⟩ := s.member
  have u := carry i s.desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u
  exact ⟨⟨Ω,f W,f M,f L,h,comp e i,a.map i⟩,u,⟨f x,carry i m⟩⟩

theorem State.old (s : State Γ α D S) : Force.Laws Γ (sourceSite α D S) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact earlyLaws (oldHead e) (paidCollection Ω) a.carrier s.desc S

theorem State.last (s : State Γ α D S) : Foundation.Data Γ (targetSite α) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact basis e

theorem State.valid (s : State Γ α D S) (q : Literal.Point Γ α p c) :
    Pf Γ (Force.valid (sourceSite α D S) c) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact validCutAt (oldHead e) q.live q.cut

theorem State.live (s : State Γ α D S) (m : Pf Γ (.mem x S) T) :
    Pf Γ (named (targetSite α) x) (5*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact Cross.live e a m

theorem State.atoms (s : State Γ α D S) (q : Literal.Point Γ α p c)
    (m : Pf Γ (.mem x S) T) (l : Pf Γ (.mem y S) T) :
    Hit Γ (Literal.both α D S p c x y) (2*T+1167) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact graphFacts e h a s.desc q m l

private theorem State.scope (s : State Γ α D S) :
    ∃ Ω x, Literal.Scope Γ Ω α D S x := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  obtain ⟨x,m⟩ := s.member
  exact ⟨earlyTheory Ω,x,oldHead e,paidCollection Ω,a.carrier,s.desc,pad a.namesAt (by decide),m⟩

theorem State.cut (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Literal.Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) :
    Pf Γ .bot (max (T+48+2^220) d+48) := by
  obtain ⟨_,_,t⟩ := s.scope
  exact t.withCut v go

theorem State.joint (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (l : Pf Γ (edge (sourceSite α D S) b c) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (targetSite (f ∘ α)) q) T →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) T →
        Pf Δ (edge (targetSite (f ∘ α)) q (f b)) T → Pf Δ .bot d) :
    Pf Γ .bot (max (2*T+210) d+48) := by
  obtain ⟨_,_,t⟩ := s.scope
  exact t.withJoint (u:=b) pt l go

theorem State.project (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (v : Pf Γ (Force.valid (sourceSite α D S) b) T)
    (l : Pf Γ (edge (targetSite α) p b) T) :
    Pf Γ (edge (sourceSite α D S) c b) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact crossDown (x:=p) (y:=b) (oldHead e) (pad s.desc (by decide)) pt.live pt.cut v l

theorem State.restrict (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (qt : Literal.Point Γ α q u) (l : Pf Γ (edge (targetSite α) q p) T) :
    Pf Γ (edge (sourceSite α D S) u c) (2*T+32) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  exact monotoneCut (x:=p) (z:=q) (oldHead e) (pad s.desc (by decide))
    pt.live pt.cut qt.live qt.cut l

def Names (Γ : List (HF.Formula n)) (S : Fin n) (σ : Fin r → Fin n) :=
  ∀ i, Pf Γ (.mem (σ i) S) T

theorem Names.map (h : Names Γ S σ) (i : Force.extend f Γ Δ) :
    Names Δ (f S) (f ∘ σ) := fun j => carry i (h j)

theorem Names.add (h : Names Γ S σ) (hx : Pf Γ (.mem x S) T) :
    Names Γ S (Fin.cases x σ) := Fin.cases hx h

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

private theorem reset {w w' : Site n} (sz : depth A ≤ 1000)
    (yes : Pf Γ (tr w p σ A) h)
    (out : Pf (tr w p σ A :: Γ) (tr w' q σ A) d) :
    Pf Γ (tr w' q σ A) (max d h + 3) := by
  apply (yes.cut out).enlarge _ (by omega)
  have s : depth (tr w p σ A) ≤ 86+4*depth A := by unfold tr; exact Line.Ground.depth_bound ..
  have t : depth (tr w' q σ A) ≤ 86+4*depth A := by unfold tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

theorem Up.take (a : Up A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (sourceSite α D S) c σ A)
  exact reset sz yes (a (s.map i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

theorem Down.take (a : Down A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := by
  have i := Force.addContext Γ (tr (targetSite α) p σ A)
  exact reset sz yes (a (s.map i) (pt.map i) (hσ.map i) (get List.mem_cons_self))

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionState
