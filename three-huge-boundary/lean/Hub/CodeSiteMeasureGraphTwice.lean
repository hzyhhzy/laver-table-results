import Hub.ForcingMeasureSimplify
import Hub.CodeSiteRankCollection
import Hub.CodeSiteRankOmegaRules
import Hub.CodeHeadBoundsSubset
import Hub.ForcingSignedForward
import Two.Theory
import Hub.CodeInitialExclusionTablesScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTwice
section


/-! # Comparing two entries of the same trace

Open the first entry, lower the second entry to that condition,
then open it. All four equality proofs are retained at the final
refinement. This step is shared by functionality, injectivity and
the two directions of membership transfer. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open Atoms.EqLogic (carryEq)
variable {t' : Fin n}

private theorem lowerRow {w : Force.Site n} (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2*T))
    (h : Pf Γ (tr w p (three G x y) (entry 0 1 2)) (4*T)) :
    Pf Γ (tr w q (three G x y) (entry 0 1 2)) (60*T) := by
  let P := edge w q p
  have i := Force.addContext Γ P
  have a := Force.down (A.map i).order (by decide) (pad (carryValid i vp) (by decide))
    (pad (carryValid i vq) (by decide)) (get List.mem_cons_self) (Order.extra P h)
  exact pad (a.inlineProof qp) (by decide)

theorem Resolve.map (a : Resolve Γ α S U G) (i : Force.extend f Γ Δ) :
    Resolve Δ (f ∘ α) (f S) (f U) (f G) :=
  fun j => a (comp i j)

theorem Resolve.twice (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (nt : Pf Γ (named (targetSite α) t') T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (4*T))
    (second : Pf Γ (tr (targetSite α) p (three G z t') (entry 0 1 2)) (4*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a b c v, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) r (f p)) (3*T) →
        Pf Δ (edge (targetSite (f ∘ α)) r (f (α 13))) (4*T) →
        Pf Δ (.mem a (f S)) T → Pf Δ (.mem c (f S)) T →
        Pf Δ (entry (f (α 5)) a b) T → Pf Δ (entry (f (α 5)) c v) T →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f x) a) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f y) b) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f z) c) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f t') v) (52*T) →
        Pf Δ (named (targetSite (f ∘ α)) a) T → Pf Δ (named (targetSite (f ∘ α)) b) T →
        Pf Δ (named (targetSite (f ∘ α)) c) T → Pf Δ (named (targetSite (f ∘ α)) v) T →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (110*T) + 2^170) := by
  refine pad (h (d:=max d (100*T)+2^160) (Force.sameContext Γ) p x y vp nx ny
    (pad first (by decide)) ?_) (by unfold T; omega)
  intro m Δ f i q a b vq qp sa ab na nb _ xa yb
  have t := carryTr i second
  rw [SetArithmetic.three_map] at t
  have next := lowerRow (Listing.basis (comp e i)) (carryValid i vp) vq qp t
  refine h (d:=d) i q (f z) (f t') vq (carry i nz) (carry i nt) next ?_
  intro l Ξ g j r c v vr rq sc cv nc nv _ zc tv
  have ij := comp i j
  have A := Listing.basis (comp e ij)
  have p' := carryValid ij vp
  have q' := carryValid j vq
  have rp := Foundation.chain A (pad p' (by decide)) (pad q' (by decide))
    (pad vr (by decide)) rq (carryEdge j qp)
  have pin' := Foundation.chain A (validAt (comp e ij)) (pad p' (by decide))
    (pad vr (by decide)) rp (carryEdge ij pin)
  refine go ij r (g a) (g b) c v vr (pad rp (by decide)) (pad pin' (by decide))
    (carry j sa) sc (carry j ab) cv ?_ ?_ (pad zc (by decide)) (pad tv (by decide))
    (carry j na) (carry j nb) nc nv
  · exact pad (A.lowerEq q' vr rq (carryEq j xa)) (by decide)
  · exact pad (A.lowerEq q' vr rq (carryEq j yb)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTwice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphFn
section


/-! # Functionality of the trace

At any refinement, open the two putative rows at a common lower
condition. Their literal inputs must be equal there. The forward
equality transfer identifies their literal images at the same point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr ap)
open private Foundation.symmetric from Hub.CodeForceCongruence

theorem entryAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ g) (σ i) (σ j)) (entry 0 1 2) := by
  change tr w p σ (rename (three g i j) (entry 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem eqAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j : Fin l) :
    tr w p σ (.eq i j) = tr w p (two (σ i) (σ j)) (.eq 0 1) := by
  change tr w p σ (rename (two i j) (.eq 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]

private theorem single (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G x z) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p (two y z) (.eq 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T) (σ:=two y z) (Listing.basis e) vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i ny) (carry i nx) (carry i nz) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa yb xc zv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have flip := ap (Foundation.symmetric D (pad vr (by decide)) (g (f x)) a) xa
  have same := ap (ap (ap (D.here.trans r a (g (f x)) c) vr) flip) xc
  have im := jump.eq ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad same (by decide))
  have rev := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) v) zv
  have matchLeft := ap (ap (ap (D.here.trans r (g (f y)) b v) vr) yb) im
  have result := ap (ap (ap (D.here.trans r (g (f y)) v (g (f z))) vr) matchLeft) rev
  have reject := Decide.carryNotEq (w:=(targetSite α).map f) j no
  exact pad (Decide.denyEq vr rq reject result) (by decide)

theorem Resolve.singleValued (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (functional (0 : Fin 1))) (310*T) := by
  unfold functional
  refine pad (Decide.forallI (d:=300*T+32) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=300*T+26) (by decide) ?_
  intro l Ξ g j y ny
  refine Decide.forallI (d:=300*T+20) (by decide) ?_
  intro k Θ u a z nz
  refine Decide.belowI (d:=300*T+10) (by decide) ?_
  intro r Λ b c p vp pp first
  refine Decide.belowI (d:=300*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  rw [eqAtSlots]
  have cd := comp c d
  have acd := comp a cd
  have jacd := comp j acd
  have all := comp i jacd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  exact single (h.map all) e' (jump.map all) vq link
    (pad (carry jacd nx) (by decide)) (pad (carry acd ny) (by decide))
    (pad (carry cd nz) (by decide)) (pad p' (by decide)) (pad second (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphFn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRows
section




/-! A graph registered on low names preserves the entries at all pairs
of members of the critical ordinal. The test accepts arbitrary names.
The low listing supplies representatives for both coordinates. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis Listing.lower from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q r x y z a b R J k l : Fin n}

attribute [local irreducible] Force.tr memAt eqAt Force.checkAt

open private Checked.member from Hub.ForcingMeasureSimplify
open private Collection.onRows Collection.carryRows
  from Hub.CodeSiteRankCollection

theorem smallMember
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nk : Pf Γ (named (targetSite α) k) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x k) 512) :
    Pf Γ (memAt (targetSite α) p x U) (20*T) := by
  have ready : GroundRules.Ready Γ laws := fun a h =>
    BoundedName.receipt e (Funded.checkLowPaid a h) a List.mem_cons_self
  exact Checked.member e u ready ck nk vp m

private theorem rowAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ i) (σ j) (σ g)) Collection.row := by
  change tr w p σ (rename (three i j g) Collection.row) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem stays
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (jump : Collection.Rows Γ (targetSite α) p (α 12) R J)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nr : Pf Γ (named (targetSite α) R) T) (nj : Pf Γ (named (targetSite α) J) T)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512) :
    Pf Γ (tr (targetSite α) p (three R J k) (unchanged 0 1 2)) (274*T) := by
  unfold unchanged
  refine pad (Decide.forallI (d:=273*T+100) (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ e₁ x nx
  refine Decide.forallI (d:=273*T+94) (by decide) ?_
  intro n₂ Γ₂ f₂ e₂ y ny
  refine Decide.belowI (d:=273*T+84) (by decide) ?_
  intro n₃ Γ₃ f₃ e₃ q vq qp xk
  rw [Listing.atomicAt] at xk
  have a := comp (comp e₁ e₂) e₃
  have hx := smallMember (comp e a) (u.map a) (Decide.carryCheck (f:=f₃ ∘ f₂ ∘ f₁) a ck) (carry a nk) vq xk
  refine Decide.belowI (d:=273*T+74) (by decide) ?_
  intro n₄ Γ₄ f₄ e₄ s vs sq yk
  rw [Listing.atomicAt] at yk
  have b := comp a e₄
  have hy := smallMember (comp e b) (u.map b) (Decide.carryCheck (f:=f₄ ∘ f₃ ∘ f₂ ∘ f₁) b ck) (carry b nk) vs yk
  have hs := Collection.nextEdge (Listing.basis (comp e b)) (carryValid e₄ vq) vs
    (pad (carryValid b vp) (by decide)) sq (carryEdge e₄ qp)
  have ux := Listing.lower (Listing.basis (comp e b)) (carryValid e₄ vq) vs sq (carryMem e₄ hx)
  refine Decide.belowI (d:=273*T+64) (by decide) ?_
  intro n₅ Γ₅ f₅ e₅ t vt ts rel
  rw [rowAt] at rel ⊢
  have c := comp b e₅
  have D := Listing.basis (comp e c)
  have pt := carryValid c vp
  have st := carryValid e₅ vs
  have ht := Collection.nextEdge D st vt (pad pt (by decide)) ts (carryEdge e₅ hs)
  have ux' := Listing.lower D st vt ts (carryMem e₅ ux)
  have uy := Listing.lower D st vt ts (carryMem e₅ hy)
  let X := f₅ (f₄ (f₃ (f₂ x)))
  let Y := f₅ (f₄ (f₃ y))
  let P := memAt (targetSite (f₅ ∘ f₄ ∘ f₃ ∘ f₂ ∘ f₁ ∘ α)) t Y
    (f₅ (f₄ (f₃ (f₂ (f₁ U)))))
  have i := Force.addContext Γ₅ P
  have g := comp c i
  have ans := Collection.onRows (y:=X) (z:=Y) (r:=t)
    (comp e g) (u.map g) (Collection.carryRows jump g)
    (carryValid g vp) (carryValid i vt) (pad (carryEdge i ht) (by decide))
    (carry g nr) (carry g nj) (carry (comp (comp (comp e₂ e₃) e₄) (comp e₅ i)) nx)
    (carry (comp (comp e₃ e₄) (comp e₅ i)) ny)
    (pad (Order.extra P ux') (by decide)) (get List.mem_cons_self)
    (pad (Order.extra P rel) (by decide))
  exact pad (ans.inlineProof uy) (by decide)
open Q5Bounds.Frontend.Source.Forcing.Decoder (four four_map)
open Superhuge (bijective)
open private Union.botAt from Hub.CodeSiteRankPowerEntry
open private Line.Ground.depth_bound from Hub.ClassCost

/-- The first check is local. Its name need not be one of the public slots. -/
def FirstCheck (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (l : Fin n) : Prop :=
  ∃ θ, Pf Γ (entry (α 5) (α 6) θ) 192 ∧
    Pf Γ (.mem (α 6) θ) 950 ∧ Pf Γ (.mem θ (α 8)) 1024 ∧ Pf Γ (checkAt l θ) 0

theorem FirstCheck.map {l} (t : FirstCheck Γ α l) (i : Force.extend f Γ Δ) :
    FirstCheck Δ (f ∘ α) (f l) := by
  obtain ⟨θ,j,q,r,v⟩ := t
  exact ⟨f θ,carry i j,carry i q,carry i r,Decide.carryCheck i v⟩

abbrev bij : HF.Formula 3 := bijective 0 1 2
abbrev out : HF.Formula 4 := lifted 2 1 3 0

/-- The two relevant graph tests are bijectivity and pointwise evaluation.
Only names in the supplied ground levels are passed to the action. -/
def Lift (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ {L H}, Universe Γ (Upper.index α L) H W M →
    ∀ p R x k l, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) L R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      Pf Γ (named (targetSite α) k) 512 → Pf Γ (checkAt k (α 6)) 512 →
      Pf Γ (named (targetSite α) l) 512 → FirstCheck Γ α l →
      Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J, Pf Δ (named (targetSite (f ∘ α)) J) 512 →
        Collection.Rows Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) J →
        Pf Δ (tr (targetSite (f ∘ α)) (f p) (three J (f x) (f l)) bij) (280*T) →
        Pf Δ .bot (291*T)) → Pf Γ .bot (309*T)

theorem bijAt {u : Nat} (w : Site n) (p : Fin n) (σ : Fin u → Fin n) (g i j : Fin u) :
    tr w p σ (bijective g i j) = tr w p (three (σ g) (σ i) (σ j)) bij := by
  change tr w p σ (rename (three g i j) bij) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem outAt {u : Nat} (w : Site n) (p : Fin n) (σ : Fin u → Fin n) (a g k l : Fin u) :
    tr w p σ (lifted a g k l) = tr w p (four (σ l) (σ g) (σ a) (σ k)) out := by
  change tr w p σ (rename (four l g a k) out) = _
  rw [Force.trRename,four_map]

private theorem stayAt (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ (unchanged (1 : Fin 4).succ 0 (3 : Fin 4).succ) = tr w p (three (σ 2) (σ 0) (σ 4)) (unchanged 0 1 2) := by
  change tr w p σ (rename (three 2 0 4) (unchanged 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

private theorem give (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (live : Pf Γ (named w J) 512) (b : Pf Γ (tr w p (three J x l) bij) (280*T))
    (rows : Pf Γ (tr w p (three R J k) (unchanged 0 1 2)) (274*T)) :
    Pf Γ (tr w p (four l R x k) out) (286*T) := by
  unfold out lifted ex
  refine pad (Decide.belowI (d:=285*T) (by decide +kernel) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [four_map] at no
  have D := A.map i
  refine pad (Decide.forbid (y:=f J) (d:=281*T+9100) (by decide +kernel) no
    (carry i live) vq (Force.self D.order (pad vq (by decide))) ?_) (by decide)
  refine Decide.both (d:=281*T) D.order vq (by decide +kernel) (by decide) ?_ ?_
  · rw [bijAt]
    have a := carryTr i b
    rw [SetArithmetic.three_map] at a
    exact pad (Collection.advance D (carryValid i vp) vq qp a (by decide +kernel)) (by decide)
  · rw [stayAt]
    have a := carryTr i rows
    rw [SetArithmetic.three_map] at a
    exact pad (Collection.advance D (carryValid i vp) vq qp a (by decide)) (by decide)

theorem onNames (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (old : Inside Γ (targetSite α) L R T)
    (sm : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) l) 512) (cl : FirstCheck Γ α l)
    (b : Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T)) :
    Pf Γ (tr (targetSite α) p (four l R x k) out) (310*T) := by
  let P := tr (targetSite α) p (four l R x k) out
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (309*T) := by
    have h := carryTr i b
    rw [SetArithmetic.three_map] at h
    refine jump (comp e i) (u.map i) (Upper.move hi i) p R x k l
      (carryValid i vp) (carryEdge i pin) (old.map i) (sm.map i) (carry i nk)
      (Decide.carryCheck (f:=id) i ck) (carry i nl) (cl.map i) h ?_
    intro m Δ f j J nj rows bj
    have a := comp i j
    have v := carryValid a vp
    have same := stays (comp e a) (u.map a) rows v (old.map a).live (pad nj (by decide))
      (Decide.carryCheck (f:=f ∘ id) a ck) (carry a nk)
    have yes := give (Listing.basis (comp e a)) v nj bj same
    have denied := carry j no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate,four_map] at denied
    unfold tr at yes
    exact pad (ap denied yes) (by decide)
  apply bad.impI.classical.enlarge _ (by decide)
  have h : depth P ≤ 86 + 4 * depth out := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have s : depth out ≤ 100 := by decide +kernel
  simp only [Q,price,Force.K,depth]
  omega

private theorem extra {ρ η : Fin 3 → Fin n}
    (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nl : Pf Γ (named w l) 512) (h : Force.Related Γ w p ρ η (2^249)) :
    Force.Related Γ w p (Fin.cases l ρ) (Fin.cases l η) (2^249) := by
  have ll : Pf Γ (eqAt w p l l) (2^249) := pad (ap (A.here.refl p l) vp) (by decide)
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pad nl (by decide)
    · exact h.first j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pad nl (by decide)
    · exact h.second j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ll
    · exact h.go j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ll
    · exact h.back j

theorem onMembers (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u₀ : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (inside : Inside Γ (targetSite α) L z (2^243))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) l) 512) (cl : FirstCheck Γ α l)
    (hr : Pf Γ (memAt (targetSite α) p R z) (311*T))
    (hx : Pf Γ (memAt (targetSite α) p x U) (21*T))
    (all : Pf Γ (tr (targetSite α) p (three R x k) bij) 512) :
    Pf Γ (tr (targetSite α) p (four l R x k) out) (313*T) := by
  let A := Listing.basis e
  refine pad (Decide.smallStable A.order vp (by decide +kernel)
    (Decide.belowI (d:=312*T) (by decide +kernel) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [four_map] at no
  refine pad (Foundation.witness (k:=312*T-160) (carryMem i hr) vq qp ?_) (by decide)
  intro k₁ Ξ g j s a vs sq act ra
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
  refine pad (Foundation.witness (k:=312*T-320) (carryMem ij hx)
    (pad vs (by decide)) sp ?_) (by decide)
  intro l₁ Θ h o t b vt ts child xb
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
  have names := Collection.relate C vt (pad (carry io nr) (by decide))
    (pad (carry io nx) (by decide)) (pad (carry io nk) (by decide))
    (pad old'.live (by decide)) (pad sm.live (by decide))
    (pad r (by decide)) (pad xb (by decide))
  have part := carryTr ij all
  rw [SetArithmetic.three_map] at part
  have step := Force.down D.order (by decide +kernel) (pad (carryValid ij vp) (by decide))
    (pad vs (by decide)) sp part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := Collection.advance C vs' vt ts step' (by decide +kernel)
  have arg := Collection.changeSlots C vt names (by decide +kernel) now
  have link := Foundation.chain D (carryValid ij (validAt e))
    (pad (carryValid ij vp) (by decide)) (pad vs (by decide)) sp (carryEdge ij pin)
  have link' := carryEdge o link
  have tp := Collection.nextEdge C vs' vt (carryValid io (validAt e)) ts link'
  have high := Upper.move hi io
  have ans := onNames jump (comp e io) u high vt (pad tp (by decide))
    ⟨pad old'.low (by decide),pad old'.live (by decide)⟩ sm
    (carry io nk) (Decide.carryCheck (f:=h ∘ g ∘ f) io ck) (carry io nl) (cl.map io)
    (pad arg (by decide))
  have rel := extra C vt (carry io nl) names.flip
  have back := rel.transfer (u:=out) C.order C.congruence le_rfl
    (pad vt (by decide)) (by decide +kernel)
  have actual := ap back ans
  have tq := Collection.nextEdge C vs' vt (pad vq' (by decide)) ts sq'
  have neg := carryTr (comp j o) no
  rw [four_map] at neg
  exact pad (Decide.contradict (by decide +kernel) vt tq neg actual) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardOrdinal
section




/-! # Testing a formula on the children of a checked set

A denial of the formula persists while a forced member is resolved
to a checked child. The formula at the child transfers through forced
equality, so the denial cannot hold.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site T tr checkAt named get ap pad carry comp carryValid)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Power.Recode.Common (Receipt)
open private basis from Hub.CodeSiteBuildRows
open private atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {a b x y z U p k B W M : Fin n} {P : HF.Formula 2} {α : Fin 19 → Fin n}

open private Line.Ground.depth_bound from Hub.ClassCost

attribute [local irreducible] tr memAt checkAt

private theorem resolve (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) 512) (ny : Pf Γ (named w y) 512)
    (nu : Pf Γ (named w U) 512) (eq : Pf Γ (eqAt w p x y) 512)
    (sz : depth P ≤ 100) (yes : Pf Γ (tr w p (two y U) P) d) :
    Pf Γ (tr w p (two x U) P) (max (32*T+5000) d + 1) := by
  have rel : Force.Related Γ w p (two x U) (two y U) (2^249) := by
    apply Force.Congruence.relate A.congruence (pad v (by decide))
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad nx (by decide)
      · exact pad nu (by decide)
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad ny (by decide)
      · exact pad nu (by decide)
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad eq (by decide)
      · exact pad (ap (A.here.refl p U) v) (by decide)
  have law := rel.flip.transfer A.order A.congruence le_rfl
    (pad v (by decide)) (sz.trans (by decide))
  exact pad (ap law yes) (by unfold T; omega)

private theorem stable (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sz : depth P ≤ 100) (h : Pf Γ (tr w p (two x U) (Force.N (Force.N P))) d) :
    Pf Γ (tr w p (two x U) P) (d+2*T) := by
  have i := Force.addContext Γ (tr w p (two x U) (Force.N (Force.N P)))
  have r := Force.stable (w:=w) (p:=p) (σ:=two x U) (A.map i).order
    (pad (carryValid i v) (by decide)) (sz.trans (by decide)) (get List.mem_cons_self)
  exact pad (r.inlineProof h) (by unfold T; omega)

private theorem read (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (v : Pf Γ (Force.valid w p) 512) (ny : Pf Γ (named w y) 512)
    (nx : Pf Γ (named w x) 512) (nu : Pf Γ (named w U) 512)
    (ck : Pf Γ (checkAt k a) 512) (act : Pf Γ (Atoms.EqLogic.active w p y k) 512)
    (eq : Pf Γ (eqAt w p x y) 512) (sz : depth P ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt (f y) b) 24 →
      Pf Δ (tr (w.map f) (f p) (two (f y) (f U)) P) d) :
    Pf Γ (tr w p (two x U) P) (max (32*T+5000) d + 3000) := by
  let D := checkAt k a :: Γ
  have e := Force.addContext Γ (checkAt k a)
  have h : Pf D (tr w p (two y U) P) (max 1360 d + 48) := by
    have room : price (tr w p (two y U) P) + 64 ≤ K := by
      have hh : depth (tr w p (two y U) P) ≤ 86+4*depth P := by
        unfold tr
        exact Line.Ground.depth_bound ..
      unfold price K
      omega
    refine HeadForcing.readCheck (z:=k) (B:=a) (y:=y) (p:=p) (w:=w) (E.map e)
      (get List.mem_cons_self) (Order.extra _ act) room ?_
    intro m Δ f i b mem checked
    have s := go (comp e i) b mem checked
    rw [tr,Line.Ground.renameTranslate,SetArithmetic.two_map]
    unfold tr at s
    exact s
  exact pad (resolve A v nx ny nu eq sz (h.inlineProof ck)) (by omega)

theorem onMember (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (nx : Pf Γ (named w x) 512)
    (nk : Pf Γ (named w k) 512) (nu : Pf Γ (named w U) 512)
    (ck : Pf Γ (checkAt k a) 512) (mx : Pf Γ (memAt w p x k) 512)
    (sz : depth P ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q b y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (named (w.map f) y) 512 →
      Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt y b) 24 →
      Pf Δ (tr (w.map f) q (two y (f U)) P) d) :
    Pf Γ (tr w p (two x U) P) (max (33*T) d + 8*T) := by
  refine pad (stable (d:=max (33*T) d+6*T) A v sz ?_) (by omega)
  unfold Force.N
  refine pad (Decide.belowI (a:=P.imp .bot) (b:=.bot) (d:=max (33*T) d+5*T)
    (by simp only [depth]; unfold Force.B; omega) ?_) (by unfold T; omega)
  intro l Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  unfold tr
  refine pad (Foundation.witness (k:=max (33*T) d+4*T+10000)
    (Foundation.carryMem i mx) vq qp ?_) (by unfold T; omega)
  intro r Θ g j s y vs sq act eq
  have h := comp i j
  have ny := C h s (g (f k)) y vs (carry h nk) act
  have a := Force.addContext Θ (named (w.map (g ∘ f)) y)
  have u := comp h a
  have actual : Pf (named (w.map (g ∘ f)) y :: Θ)
      (tr (w.map (g ∘ f)) s (two (g (f x)) (g (f U))) P) (max (32*T+5000) d + 3000) := by
    have ck' := Decide.carryCheck u ck
    have vs' := carryValid a vs
    refine read (P:=P) (p:=s) (y:=y) (d:=d) (A.map u) (E.map u) vs' (get List.mem_cons_self)
      (carry u nx) (carry u nu) ck'
      (Order.extra _ act) (Order.extra _ eq) sz ?_
    intro m Λ b t c mem check
    have ny' : Pf (named (w.map (g ∘ f)) y :: Θ) (named (w.map (g ∘ f)) y) 512 :=
      get List.mem_cons_self
    exact go (comp u t) (b s) c (b y) (carryValid (comp a t) vs) (carry t ny') mem check
  have denial := Force.carryTr j no
  rw [SetArithmetic.two_map] at denial
  have result := Force.mp (a:=P) (b:=.bot) (e:=max (33*T) d+4*T+5000)
    (by simp only [depth]; unfold Force.B; omega) denial (pad vs (by unfold T; omega))
    (pad sq (by unfold T; omega)) (pad (actual.inlineProof ny) (by unfold T Decide.H; omega))
  unfold tr at result
  exact pad result (by unfold T; omega)

/-! ## Ordinality of the check -/

open Superhuge (subset)
open Order.Compose (ordinalDown renOrd ordOfReg)
open Decide (carryCheck)
open Measure.Seed.Support (checkMember)

private theorem subsetAt (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nx : Pf Γ (named w x) 512) (nk : Pf Γ (named w k) 512)
    (cx : Pf Γ (checkAt x b) 24) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) (small : Pf Γ (.mem b a) 24) :
    Pf Γ (tr w p (two x k) (subset 0 1)) (42*T) := by
  unfold subset
  refine pad (Decide.forallI (d:=41*T+10) (by decide) ?_) (by decide)
  intro m Δ f i y ny
  refine Decide.belowI (d:=41*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have cx' := carryCheck u cx
  have ny' := carry j ny
  rw [show (HF.Formula.mem 0 (Fin.succ (1 : Fin 2)) : HF.Formula 3) =
    rename (two 0 2) (.mem 0 1) from rfl, Force.trRename,SetArithmetic.two_map]
  refine pad (onMember (d:=2*T) (P:=.mem 0 1) (x:=g y) (k:=g (f x)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq ny' (carry u nx)
    (carry u nk) (pad cx' (by decide)) h (by decide) ?_) (by decide)
  intro r Λ ψ j' t c z vt _ cb cz
  have all := comp u j'
  have B := D.map all
  have o := carry all ord
  rw [renOrd] at o
  have ca := Order.Compose.trans o (carry all small) cb
  have ck' := carryCheck all ck
  rw [atomicAt]
  have m₀ := checkMember (p:=t) (A.map all) B.basis.ords.ground.equality B.basis.pair B.zero
    B.basis.unique (pad vt (by decide)) ca cz ck'
  exact pad m₀ (by decide)

private theorem fromChildren (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nk : Pf Γ (named w k) 512) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) (U : Fin n) :
    Pf Γ (tr w p (two k U) (transitiveFormula 0)) (51*T) := by
  unfold transitiveFormula
  refine pad (Decide.forallI (d:=50*T+10) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=50*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have ck' := carryCheck u ck
  rw [show (HF.Formula.all (.imp (.mem 0 1) (.mem 0 (0 : Fin 2).succ.succ)) : HF.Formula 3) =
    rename (two 0 1) (subset 0 1) from rfl,Force.trRename,SetArithmetic.two_map]
  refine onMember (d:=42*T) (P:=subset 0 1) (x:=g x) (k:=g (f k)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq (carry j nx) (carry u nk)
    (carry u nk) ck' h (by decide) ?_
  intro r Λ ψ j' t b y _ ny ba cy
  have all := comp u j'
  have o := carry all ord
  rw [renOrd] at o
  have ck'' := carryCheck all ck
  exact subsetAt (p:=t) (D.map all) (A.map all) (C.map all) ny (carry all nk)
    cy ck'' o ba

private theorem allTransitive (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nk : Pf Γ (named w k) 512) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 256) :
    Pf Γ (tr w p (two k k) (.all (.imp (.mem 0 1) (transitiveFormula 0)))) (60*T) := by
  refine pad (Decide.forallI (d:=59*T+10) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=59*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have ck' := carryCheck u ck
  rw [show transitiveFormula (0 : Fin 3) =
    rename (two 0 1) (transitiveFormula 0) from rfl,Force.trRename,SetArithmetic.two_map]
  refine onMember (d:=51*T) (P:=transitiveFormula 0) (x:=g x) (k:=g (f k)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq (carry j nx) (carry u nk)
    (carry u nk) ck' h (by decide) ?_
  intro r Λ ψ j' t b y _ ny ba cy
  have all := comp u j'
  have o := carry all ord
  rw [renOrd] at o
  have ob := ordinalDown o ba
  exact fromChildren (p:=t) (k:=y) (a:=b) (D.map all) (A.map all) (C.map all)
    ny (pad cy (by decide)) (pad ob (by decide)) (ψ (g (f k)))

theorem paid (ps : List (HF.Formula 5)) :
    Power.Recode.Common.Paid (Funded.inputs ps) :=
  ⟨Funded.checkPaid,Funded.normalPaid,Funded.historyPaid,Funded.checkLowPaid⟩

variable {ρ : Fin 7 → Fin n} {ps : List (HF.Formula 5)}

theorem transitiveAt {r : Nat} (σ : Fin r → Fin n) (j : Fin r)
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α B W M)
    (nk : Pf Γ (named (targetSite α) (σ j)) 512)
    (ck : Pf Γ (checkAt (σ j) a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) :
    Pf Γ (tr (targetSite α) p σ (transitiveFormula j)) (51*T) := by
  rw [show transitiveFormula j = rename (two j j) (transitiveFormula 0) from rfl,
    Force.trRename,SetArithmetic.two_map]
  exact fromChildren (p:=p) (Power.Recode.Common.receipt (paid ps) e)
    (basis e) un.closure nk ck ord (σ j)

theorem ordinalAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (nk : Pf Γ (named (targetSite α) (ρ 1)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinalFormula 1)) (62*T) := by
  have D := Power.Recode.Common.receipt (paid ps) e
  have o := pad (ordOfReg un.data.low.reg) (show 48 ≤ 512 by decide)
  have t := fromChildren (p:=α 13) D (basis e) un.closure nk ck o (ρ 1)
  have s := allTransitive (p:=α 13) D (basis e) un.closure nk ck
    (pad (ordOfReg un.data.low.reg) (by decide))
  rw [show ordinalFormula (1 : Fin 7) = rename (two 1 1) (ordinalFormula 0) from rfl,
    Force.trRename,SetArithmetic.two_map]
  unfold ordinalFormula
  let q := Force.valid (targetSite α) (α 13)
  have i := Force.addContext Γ q
  have v : Pf (q :: Γ) q 512 := get List.mem_cons_self
  refine pad (Deriv.inlineProof (v:=q) (d:=61*T) ?_ (Measure.Pinned.validAt e)) (by decide)
  exact pad (Decide.both (d:=60*T) (w:=targetSite α) ((basis e).map i).order v
    (by decide) (by decide) (pad (Order.extra q t) (by decide)) (Order.extra q s)) (by decide)

/-! ## The set of numbers below the check -/

open Decide
open Measure.Seed.Support (checkMember)
open private FamilyName.members from Hub.CodeSiteRankOmegaRules
open private Line.rename_comp from Hub.ClassCost

def numbersBelow (k : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 k.succ) (.all (Superhuge.both (.mem 0 1) (number 0))))

private def row : HF.Formula 2 := andF (.mem 0 1) FamilyName.allMembers

private theorem atCheck (e : Force.extend α (expanded (target (site Ω))) Γ)
    (D : Receipt Γ) (u : Universe Γ α B W M)
    (ck : Pf Γ (checkAt k (α 6)) 512)
    (live : Inside Γ (targetSite α) (α 12) x (2^245))
    (cx : Pf Γ (checkAt x W) (2^245)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => k) (numbersBelow (0 : Fin 1))) (67*T) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have j := Force.addContext Γ (checkAt x W)
  have b := comp e j
  have h := comp (Select.headExtension (setupTheory Λ)) b
  have r₀ := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have r : FamilyRules (checkAt x W :: Γ) (targetSite α) x W :=
    ⟨(setupGround Λ).map h,r₀.map h,Order.extra _ u.data.nums,get List.mem_cons_self⟩
  have facts : Numericity.Facts (checkAt x W :: Γ) (targetSite α) := (setupNumbers r₀).map h
  change Pf Γ (tr _ _ _ (ex row)) _
  refine pad (Deriv.inlineProof (v:=checkAt x W) (d:=2^250+160000) ?_ cx) (by decide)
  refine pad (belowI (a:=.all (Force.N row)) (b:=.bot) (d:=2^250+151000)
    (by decide +kernel) ?_) (by decide)
  intro m Δ f i t vt _ no
  have A := (facts.map i).data
  have all := comp j i
  have l := live.map all
  have nums := FamilyName.members (facts.map i) (r.map i) l.live vt (f k)
  have F := D.map all
  have mem := checkMember A F.basis.ords.ground.equality F.basis.pair F.zero F.basis.unique
    (pad vt (by decide)) (carry all u.data.small) (carryCheck all cx) (carryCheck all ck)
  have y : Pf Δ (tr ((targetSite α).map f) t (env (f x) (f k)) row) (2^250+150000) := by
    unfold row
    refine pad (Decide.both (d:=2^250+120000) A.order vt (by decide +kernel)
      (by decide +kernel) ?_ nums) (by decide)
    rw [atomicAt]
    exact pad mem (by decide)
  have test := Force.allE (x:=f x) (u:=Force.N row) (by decide +kernel) no l.live
  have bad := Force.mp (a:=row) (b:=.bot) (e:=2^250+150000) (by decide +kernel)
    test (pad vt (by decide)) (pad (Force.self A.order (pad vt (by decide))) (by decide)) y
  unfold tr at bad ⊢
  exact pad bad (by decide)

theorem numbersAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α (ρ 0) W M) (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (numbersBelow 1)) (68*T) := by
  rw [show numbersBelow (1 : Fin 7) =
    rename (fun _ => 1) (numbersBelow (0 : Fin 1)) from rfl,Force.trRename]
  have s := lowTr (a:=numbersBelow (0 : Fin 1)) (targetSite α) (α 13)
    (ρ ∘ (fun _ => 1)) (by decide +kernel)
  have D := Power.Recode.Common.receipt (paid ps) e
  refine pad (withOmega (d:=67*T) Funded.numerals e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i C l wc
  rw [tr,Line.Ground.renameTranslate]
  have c := carryCheck i ck
  have h := atCheck (comp e i) (D.map i) (u.map i) c l wc
  unfold tr at h
  exact h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardOrdinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
section





/-! Force the graph bound from the three actual power laws at the pin.
The target graph and argument can be chosen after the head and the
chain of powers have been fixed. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis Listing.lower from Hub.CodeSiteBuildRows
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n} {w : Site n}
  {U W M L H p q r x y z a b R J k l : Fin n}

attribute [local irreducible] Force.tr memAt eqAt Force.checkAt

open Order.Compose (ordOfReg ordinalDown)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots)
open private Upper.positions from Hub.CodeSiteRankPowerComparison
open private Line.rename_comp from Hub.ClassCost

variable {t : Fin 6 → Fin n}

/-- The only extra action besides Collection is the forward bijection
test. Both the graph and the checked cardinal are in this very domain.
The chosen check of λ can be any representative. -/
def Bijection (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Collection.Domain Γ α W M A S → ∀ {p R x J k l},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem x S) T → Pf Γ (.mem k S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) x x) T →
    Pf Γ (named (targetSite α) k) 512 → Pf Γ (checkAt k (α 6)) 512 →
    Pf Γ (named (targetSite α) l) 512 → FirstCheck Γ α l →
    Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T) →
    Pf Γ (tr (targetSite α) p (three J x l) bij) (280*T)

private theorem checkIn {S : Fin n}
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (a : Collection.Domain Γ α W M L S)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512) :
    Pf Γ (.mem k S) (5*T) := by
  have ready : GroundRules.Ready Γ laws := fun r h =>
    BoundedName.receipt e (Funded.checkLowPaid r h) r List.mem_cons_self
  have low := Hierarchy.FirstHead.CheckLow.lowAt ready a.data.low.reg a.data.low.lev
  have b := (Order.Compose.Hit.mk low
    (Order.Compose.small (Hierarchy.FirstHead.CheckLow.lowDepth ..))).atSlot (α 6)
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have t := (b.ap a.rise).atSlot k
  rw [rename,Decide.renCheck] at t
  have ok : Inside Γ (targetSite α) L k (2*T) :=
    ⟨pad (t.ap ck).pf (by decide),pad nk (by decide)⟩
  exact pad (a.old ok) (by decide)

theorem ofAction (act : Collection.Action (Funded.inputs ps))
    (bj : Bijection (Funded.inputs ps)) : Lift (Funded.inputs ps) := by
  intro n Γ α e U W M u L H hi p R x k l vp pin old low nk ck nl cl yes go
  refine pad (Collection.withDomain (d:=307*T) e u hi ?_) (by decide)
  intro m Δ f i S a
  have e' := comp e i
  refine pad (a.withImage (d:=299*T) e' (old.map i) ?_) (by decide)
  intro j Θ g o J mem link live
  have z := comp i o
  have e'' := comp e z
  have u' := u.map z
  have a' := a.map o
  have sm := low.map z
  let P := HF.Formula.mem (g (f k)) (g S)
  have small := checkIn e'' a' (carry z nk) (Decide.carryCheck (f:=g ∘ f) z ck)
  have d := Force.addContext Θ P
  have y := comp z d
  refine pad ((go y J (pad (Order.extra P live) (by decide))
    (act.rows (comp e y) (u.map y) (a'.map d) (carryValid y vp)
      (carryEdge y pin) (Order.extra P mem) (Order.extra P link)) ?_).inlineProof small) (by decide)
  have h := carryTr y yes
  rw [SetArithmetic.three_map] at h
  exact bj (comp e y) (a'.map d) (carryValid y vp) (pad (carryEdge y pin) (by decide))
    (pad (Order.extra P mem) (by decide)) (Order.extra P (a'.small u' sm))
    (get List.mem_cons_self) (pad (Order.extra P link) (by decide)) (Order.extra P (Collection.fixed e'' sm))
    (carry y nk) (Decide.carryCheck (f:=id ∘ g ∘ f) y ck)
    (carry y nl) (cl.map y) h

theorem mapChain (c : Upper.Chain Γ α L t) (e : Force.extend f Γ Δ) :
    Upper.Chain Δ (f ∘ α) (f L) (f ∘ t) := by
  refine ⟨fun j => (c.inside j).map e,?_⟩
  intro i
  obtain ⟨J,tab,rows⟩ := c.link i
  exact ⟨f J,tab.map e,rows.map e⟩

private theorem above (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α U W M) : Pf Γ (.mem (α 8) (α 9)) 1000 := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have lt := (Upper.positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)).2.2.2
  exact pad (lt.inlineProof a) (by decide)

private def stack (t : Fin 6 → Fin n) (x k R : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases k (Fin.cases (t 0) (Fin.cases R (three (t 1) (t 2) (t 3)))))

theorem inThird
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (c : Upper.Chain Γ α L t)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nr : Pf Γ (named (targetSite α) R) 512) (nx : Pf Γ (named (targetSite α) x) 512)
    (nk : Pf Γ (named (targetSite α) k) 512) (ck : Pf Γ (checkAt k (α 6)) 512)
    (nl : Pf Γ (named (targetSite α) (t 0)) 512) (cl : Pf Γ (checkAt (t 0) (α 8)) 512)
    (mem : Pf Γ (memAt (targetSite α) p x k) (2*T))
    (h : Pf Γ (tr (targetSite α) p (three R x k) bij) 512) :
    Pf Γ (memAt (targetSite α) p R (t 3)) (311*T) := by
  let σ := stack t x k R
  have ren : ∀ j, Pf Γ (named (targetSite α) (σ j)) T := by
    have live : ∀ i, Pf Γ (named (targetSite α) (t i)) T := fun i =>
      pad (c.inside i).live (by decide)
    exact Fin.cases (pad nx (by decide)) (Fin.cases (pad nk (by decide))
      (Fin.cases (live 0) (Fin.cases (pad nr (by decide)) (Fin.cases (live 1)
        (Fin.cases (live 2) (Fin.cases (live 3) fun j => j.elim0))))))
  have ord : Pf Γ (Q5Bounds.Theory.ordinalFormula (α 9)) 48 := ordOfReg hi.data.low.reg
  let B := HF.Formula.mem (α 8) (α 9)
  have tl : Pf Γ (tr (targetSite α) p σ (Q5Bounds.Theory.transitiveFormula 2))
      (51*T+2000) := by
    have i := Force.addContext Γ B
    have short : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have ol := ordinalDown (Order.extra B ord) short
    have a := transitiveAt (p:=p) σ 2 (comp e i) (u.map i)
      (Order.extra B nl) (Order.extra B cl) (pad ol (by decide))
    exact pad (a.inlineProof (above e u)) (by decide)
  have tk := transitiveAt (p:=p) σ 1 e u nk ck (pad (ordOfReg u.data.low.reg) (by decide))
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  have kl := Measure.Seed.Support.cardEdgeAtHead σ e col (pad vp (by decide)) ck cl
  have D := Listing.basis e
  have pw (j : Fin 5) := Force.down D.order (by decide) (validAt e) (pad vp (by decide))
    pin (c.powerAt e j x)
  have goal : Pf Γ (tr (targetSite α) p σ (.mem 3 6)) (311*T) := by
    refine boundAt D u.closure (pad vp (by decide)) ren (pad tl (by decide))
      (pad tk (by decide)) (pad kl (by decide)) ?_ ?_ ?_ ?_ ?_
    · rw [Listing.atomicAt]
      exact pad mem (by decide)
    · rw [bijAt]
      exact pad h (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 0) (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 1) (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact pad (pw 2) (by decide)
  rw [Listing.atomicAt] at goal
  exact goal

/-- On any extension the earlier argument and the later graph come with
the requisite representatives. Only then is the signed action on the
graph used. No graph law for unbounded names is assumed. -/
theorem movesAt {ρ : Fin 7 → Fin n} (jump : Lift (Funded.inputs ps))
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (high : Universe Γ (Upper.index α L) H W M)
    (check : Pf Γ (checkAt (t 0) (α 8)) 0)
    (chain : Upper.Chain Γ α L t) (ns : Pf Γ (named (targetSite α) (t 0)) 512)
    (first : FirstCheck Γ α (ρ 2))
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (moves 1 2)) (318*T) := by
  unfold moves
  refine pad (Decide.forallI (d:=313*T+26) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=313*T+16) (by decide +kernel) ?_
  intro m₂ Δ₂ f₂ j q vq qp mem
  rw [Listing.atomicAt] at mem
  have ij := comp i j
  have old := smallMember (comp e ij) (un.map ij) (Decide.carryCheck (f:=f₂ ∘ f) ij ck) (carry ij (names 1)) vq mem
  refine Decide.forallI (d:=313*T+10) (by decide +kernel) ?_
  intro m₃ Δ₃ f₃ j₃ R nr
  refine Decide.belowI (d:=313*T) (by decide +kernel) ?_
  intro m₄ Δ₄ f₄ j₄ r vr rq law
  rw [bijAt] at law
  rw [outAt]
  have j' := comp j₃ j₄
  have i' := comp ij j'
  have origin := comp e i'
  have v := carryValid j' vq
  have D := Listing.basis origin
  have prior := Listing.lower D v vr rq (carryMem j' mem)
  have init := Listing.lower D v vr rq (carryMem j' old)
  have pin := Force.join D.order (validAt origin) (pad v (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad (carryEdge j' qp) (by decide))
  have a := un.map i'
  have b := Upper.move high i'
  have c := mapChain chain i'
  have total := inThird origin a b c vr pin (carry j₄ nr) (carry (comp j j') nx)
    (carry i' (names 1)) (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' ck) (carry i' ns)
    (pad (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' check) (by decide)) (pad prior (by decide)) law
  exact onMembers jump origin a b (c.inside 3) vr (pad pin (by decide))
    (carry j₄ nr) (carry (comp j j') nx) (carry i' (names 1)) (Decide.carryCheck (f:=(f₄ ∘ f₃) ∘ f₂ ∘ f) i' ck)
    (carry i' (names 2)) (first.map i') total
    (pad init (by decide)) law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
section



/-! # The checked ordinal lies inside the fifth power

Transitivity gives the first inclusion. Applying monotonicity of
the power operation four times gives the other four. The deduction
runs in one bundle on the six names supplied by the head. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T tr named get carry comp)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z k J u v a b : Fin n} {t : Fin 6 → Fin n}
attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (both subset)
open Q5Bounds.Theory (transitiveFormula)
open Measure (Pr take pad ap specialize)


namespace Nested
private def pw (u v : Fin n) := HF.Formula.all (both (.mem 0 v.succ) (subset 0 u.succ))

private theorem trans (l : Pr Γ (subset x u) d) (r : Pr Γ (subset u v) e) :
    Pr Γ (subset x v) (max d e + 12) := by
  let P := HF.Formula.mem 0 x.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have t : Pr Ξ P 0 := take List.mem_cons_self
  have u₀ : Pr Ξ (subset x.succ u.succ) d := Order.AtRank.extra P (l.subst Fin.succ)
  have v₀ : Pr Ξ (subset u.succ v.succ) e := Order.AtRank.extra P (r.subst Fin.succ)
  have h := ap (specialize v₀ 0 (of_decide_eq_true rfl))
    (ap (specialize u₀ 0 (of_decide_eq_true rfl)) t)
  exact h.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem first (t : Pr Γ (transitiveFormula u) 0) (p : Pr Γ (pw u v) 0) :
    Pr Γ (subset u v) 40 := by
  let P := HF.Formula.mem 0 u.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have h : Pr Ξ P 0 := take List.mem_cons_self
  have tr' : Pr Ξ (transitiveFormula u.succ) 0 := Order.AtRank.extra P (t.subst Fin.succ)
  have x : Pr Ξ (subset 0 u.succ) 3 := ap (specialize tr' 0 (of_decide_eq_true rfl)) h
  have c : Pr Ξ (pw u.succ v.succ) 0 := Order.AtRank.extra P (p.subst Fin.succ)
  have i : Pr Ξ (both (.mem 0 v.succ) (subset 0 u.succ)) 2 :=
    specialize c 0 (of_decide_eq_true rfl)
  exact (ap (i.right (of_decide_eq_true rfl)) x).impI.allI.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem step (p : Pr Γ (pw x u) 0) (q : Pr Γ (pw u v) 0)
    (sm : Pr Γ (subset x u) d) : Pr Γ (subset u v) (d+48) := by
  let P := HF.Formula.mem 0 u.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have px : Pr Ξ (pw x.succ u.succ) 0 := Order.AtRank.extra P (p.subst Fin.succ)
  have pu : Pr Ξ (pw u.succ v.succ) 0 := Order.AtRank.extra P (q.subst Fin.succ)
  have down : Pr Ξ (both (.mem 0 u.succ) (subset 0 x.succ)) 2 :=
    specialize px 0 (of_decide_eq_true rfl)
  have into : Pr Ξ (both (.mem 0 v.succ) (subset 0 u.succ)) 2 :=
    specialize pu 0 (of_decide_eq_true rfl)
  have b : Pr Ξ (subset x.succ u.succ) d := Order.AtRank.extra P (sm.subst Fin.succ)
  have a : Pr Ξ (subset 0 x.succ) 27 :=
    ap (down.left (of_decide_eq_true rfl)) (take (d:=0) List.mem_cons_self)
  exact (ap (into.right (of_decide_eq_true rfl)) (trans a b)).impI.allI.enlarge
    (of_decide_eq_true rfl) (by omega)

def chain : List (HF.Formula 6) :=
  [transitiveFormula 0, pw 0 1, pw 1 2, pw 2 3, pw 3 4, pw 4 5]

theorem prove : Pr chain (rename (two 0 5) (subset 0 1)) 320 := by
  have p0 : Pr chain (pw 0 1) 0 := take (.tail _ List.mem_cons_self)
  have p1 : Pr chain (pw 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have p2 : Pr chain (pw 2 3) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p3 : Pr chain (pw 3 4) 0 := take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p4 : Pr chain (pw 4 5) 0 := take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have a := first (take List.mem_cons_self) p0
  have b := step p0 p1 a
  have c := step p1 p2 b
  have d := step p2 p3 c
  have e := step p3 p4 d
  exact pad (trans (trans (trans (trans a b) c) d) e) (by decide)

theorem small : ∀ q ∈ chain, depth q ≤ 2^220 := by
  simp only [chain,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

end Nested

theorem Head.firstSubsetLast (h : Head ps Γ α W M L H t B k) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 0) (t 5)) (subset 0 1)) (52*T) := by
  have tl : Pf Γ (tr (targetSite α) (α 13) t (transitiveFormula 0)) (51*T+2000) := by
    let P := HF.Formula.mem (α 8) (α 9)
    have i := Force.addContext Γ P
    have o := Order.Compose.ordOfReg h.high.data.low.reg
    have l := Order.Compose.ordinalDown (Order.extra P o)
      (t:=α 8) (get (d:=0) List.mem_cons_self)
    have a := Checked.Card.transitiveAt (p:=α 13) t 0 (comp h.origin i) (h.un.map i)
      (Force.pad (Order.extra P h.right.live) (by decide))
      (Force.pad (Order.extra P h.cl) (by decide)) (Force.pad l (by decide))
    exact Force.pad (a.inlineProof (Checked.Card.above h.origin h.un)) (by decide)
  have power (i : Fin 5) :
      Pf Γ (tr (targetSite α) (α 13) t (Nested.pw i.castSucc i.succ)) (51*T+2000) := by
    rw [show Nested.pw i.castSucc i.succ = rename (three i.succ i.castSucc 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact Force.pad (h.chain.powerAt h.origin i (t 0)) (by decide)
  have b : Force.Bundle.Ready Γ (targetSite α) (α 13) t Nested.chain (51*T+2000) := by
    refine ⟨⟨fun q hq => ?_⟩, validAt h.origin,fun j => Force.pad (h.chain.inside j).live (by decide)⟩
    simp only [Nested.chain,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tl
    · exact power 0
    · exact power 1
    · exact power 2
    · exact power 3
    · exact power 4
  have a := b.force Nested.prove le_rfl Nested.small (Listing.basis h.origin).order (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at a
  exact Force.pad a (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFrame
section



/-! # The context of the thirteen tests

The initial assignment has placeholders for the measure and domain.
After selecting them the ordinal, cardinal and graph arguments still
use the two original checks. Transport the entire context whenever
opening a test at a fresh condition or argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Measure (down cut low first next)
open Measure.Seed (defines hit reflects enumerates regression transferRegression fiber slice)
open Measure.Seed.Support (test)
open Measure.Seed.Support.Pick (Selections assign afterHeight ordinals ordinalCuts)
open Superhuge (uncountableCardinal subset bijective)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)

/-- Until the two selections, use the old listing in the vacant slots. -/
def slots (B k l J s : Fin n) : Fin 7 → Fin n :=
  Fin.cases B (Fin.cases k (Fin.cases l (Fin.cases B (Fin.cases B (two J s)))))

theorem Head.names (a : Head ps Γ α W M L H t B k)
    (nj : Pf Γ (named (targetSite α) J) 512) (ns : Pf Γ (named (targetSite α) s) 512) :
    ∀ i, Pf Γ (named (targetSite α) (slots B k (t 0) J s i)) 512 := by
  have b := pad a.un.name (show 0 ≤ 512 by decide)
  exact Fin.cases b (Fin.cases (pad a.left.live (by decide))
    (Fin.cases (pad a.right.live (by decide)) (Fin.cases b (Fin.cases b
    (Fin.cases nj (Fin.cases ns (fun i => i.elim0)))))))

structure Frame (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n)
    (ρ : Fin 7 → Fin n) (j : Fin n) : Prop where
  head : Head ps Γ α W M L H t (ρ 0) (ρ 1)
  slot : t 0 = ρ 2
  trace : Pf Γ (named (targetSite α) (ρ 5)) 512
  seed : Pf Γ (named (targetSite α) (ρ 6)) 512
  restriction : Pf Γ (named (targetSite α) j) 512
  sel : Selections Γ (targetSite α) ρ (t 1) (t 2)
  ready : Bundle.Ready Γ (targetSite α) (α 13) ρ
    [domain 4 1 2,defines 3 4 5 6] (320*T+11840)
  card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T)
  lower : Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (320*T)
  height : Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T)

namespace Frame
variable (a : Frame ps Γ α W M L H t ρ j)
include a

theorem map (i : Force.extend f Γ Δ) :
    Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f ∘ ρ) (f j) :=
  ⟨a.head.map i,congrArg f a.slot,carry i a.trace,carry i a.seed,carry i a.restriction,
    a.sel.map i,a.ready.map i,Force.carryTr i a.card,Force.carryTr i a.lower,
    Force.carryTr i a.height⟩

theorem checks :
    Pf Γ (checkAt (ρ 1) (α 6)) 0 ∧ Pf Γ (checkAt (ρ 2) (α 8)) 0 :=
  ⟨a.head.ck,a.slot ▸ a.head.cl⟩

theorem edge : Pf Γ (tr (targetSite α) (α 13) ρ (.mem 1 2)) (T+1325) := by
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  exact Measure.Seed.Support.cardEdgeAtHead ρ a.head.origin col a.ready.live a.checks.1 a.checks.2

theorem cuts :
    Pf Γ (tr (targetSite α) (α 13) ρ (cut 0 1)) (320*T+11840) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (low 0 1)) (320*T+11840) := by
  obtain ⟨l,r⟩ := ordinalCuts (Listing.basis a.head.origin).order a.ready.live a.ready.names
    a.lower a.height (pad a.card (by decide)) (by decide)
  exact ⟨pad l (by decide),pad r (by decide)⟩

theorem powers :
    Pf Γ (tr (targetSite α) (α 13) (two (t 1) (ρ 2)) Measure.Seed.Support.Pick.covers)
      (51*T+1280) ∧
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (ρ 2)) Measure.Seed.Support.Pick.families)
      (51*T+1280) := by
  rw [← a.slot]
  exact a.head.chain.covering a.head.origin

theorem member (i : Fin 6) :
    Pf Γ (tr (targetSite α) (α 13) (two H (t i)) (.mem 1 0)) (320*T) :=
  a.head.chain.memberAt a.head.origin a.head.high i

theorem law (i : Fin 5) (b : Fin n) :
    Pf Γ (tr (targetSite α) (α 13) (three (t i.succ) (t i.castSucc) b) Power.claim) (51*T) :=
  a.head.chain.powerAt a.head.origin i b

end Frame

/-! The enumerating bijection also witnesses the order type when it preserves
and reflects membership. Its coverage provides half the regression test. -/
open Measure (Pr take)
open Superhuge (both orderType)
variable {p : Fin n} {w : Force.Site n}

def preserves (j : Fin n) : HF.Formula n :=
  .all (.all (.all (.all (.imp (entry j.succ.succ.succ.succ 3 1)
    (.imp (entry j.succ.succ.succ.succ 2 0) (both (.mem 3 2) (.mem 1 0)))))))

private def tests : List (HF.Formula 3) := [bijective 0 1 2,preserves 0]

private theorem iso : Pr tests (rename (two 2 1) (orderType 0 1)) 36 := by
  have bij : Pr tests (bijective 0 1 2) 0 := take List.mem_cons_self
  have ord : Pr tests (preserves 0) 0 := take (.tail _ List.mem_cons_self)
  exact Deriv.exI 0 (bij.andI ord (by decide +kernel)) (by decide +kernel)

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem orderTypeAt (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (named w (ρ i)) T)
    (live : Pf Γ (named w j) T)
    (bij : Pf Γ (tr w p (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) (320*T))
    (ord : Pf Γ (tr w p (fun _ => j) (preserves (0 : Fin 1))) (320*T)) :
    Pf Γ (tr w p (two (ρ 6) (ρ 2)) (orderType 0 1)) (320*T+720) := by
  let σ := three j (ρ 2) (ρ 6)
  have r : Bundle.Ready Γ w p σ tests (320*T) := by
    refine ⟨⟨fun q h => ?_⟩,vp,Fin.cases live (Fin.cases (names 2) (fun _ => names 6))⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact bij
    obtain rfl := List.mem_singleton.mp h
    rw [show preserves (0 : Fin 3) = rename (fun _ => 0) (preserves (0 : Fin 1)) from rfl,
      Force.trRename]
    exact ord
  have ans := r.force iso le_rfl small laws (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at ans
  exact ans

theorem graphRegression (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (named w (ρ i)) T)
    (cover : Pf Γ (tr w p ρ (Measure.Seed.covers 5 6 2)) (320*T+3980))
    (reg : Pf Γ (tr w p ρ (transferRegression 4 5 6 2)) (320*T+11360)) :
    Pf Γ (tr w p ρ (regression 4 5 6 2)) (320*T+11840) := by
  let inputs : List (HF.Formula 7) := [Measure.Seed.covers 5 6 2,transferRegression 4 5 6 2]
  have l : Pr inputs (Measure.Seed.covers 5 6 2) 0 := take List.mem_cons_self
  have r : Pr inputs (transferRegression 4 5 6 2) 0 := take (.tail _ List.mem_cons_self)
  have bound := Measure.Seed.regressionDepth (4 : Fin 7) 5 6 2
  have step := l.andI r (Measure.cost (bound.trans (by decide)))
  have ready : Bundle.Ready Γ w p ρ inputs (320*T+11360) := by
    refine ⟨⟨fun q h => ?_⟩,vp,names⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact pad cover (by decide)
    obtain rfl := List.mem_singleton.mp h
    exact reg
  have size : ∀ q ∈ inputs, depth q ≤ 2^220 := by
    rw [regression,GraphKit.depth_and] at bound
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    obtain rfl := List.mem_singleton.mp h
    omega
  exact ready.force step le_rfl size laws (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase
section



/-! # The seed of the restricted graph

First select the range on ℓ inside its image. Then select the rows
in the graph from ℓ to this very seed.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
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
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

def total (J l u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 l.succ)
    (ex (andF (.mem 0 u.succ.succ) (entry J.succ.succ 1 0))))

def injective (J : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (entry J.succ.succ.succ 2 0)
    (.imp (entry J.succ.succ.succ 1 0) (.eq 2 1)))))

def fromIndex (J l y : Fin n) :=
  ex (andF (.mem 0 l.succ) (entry J.succ 0 y.succ))

def row (l s z : Fin n) :=
  ex (ex (andF (.mem 1 l.succ.succ) (andF (.mem 0 s.succ.succ)
    (VonNeumannArithmetic.ordered 1 0 z.succ.succ))))

def imageQ : HF.Formula 5 := fromIndex 2 1 0
def restrictionQ : HF.Formula 5 := row 1 2 0
def filters := [imageQ, restrictionQ]

theorem small : ∀ q ∈ filters, depth q ≤ 210 := by
  simp only [filters,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

def imageLaw (s J l u : Fin n) : HF.Formula n :=
  .all (both (.mem 0 s.succ) (andF (.mem 0 u.succ) (fromIndex J.succ l.succ 0)))

def restrictionLaw (j J l s : Fin n) : HF.Formula n :=
  .all (both (.mem 0 j.succ) (andF (.mem 0 J.succ) (row l.succ s.succ 0)))

/-- Two adjacent trace rows ending at the order type of the seed.
Both arguments are retained only in this local extension. -/
def Points (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (J l u s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (named (targetSite (f ∘ α)) x) T →
    Pf Δ (named (targetSite (f ∘ α)) y) T →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two x (f l)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two y (f l)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two y (f u)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f l) (f u)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (three (f J) x y) (entry 0 1 2)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (three (f J) y (f l)) (entry 0 1 2)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f s) x) (Two.orderType 0 1)) (320*T)

structure Witness (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (J l u s j : Fin n) : Prop where
  points : Points Γ α J l u s
  seed : Pf Γ (named (targetSite α) s) 512
  restriction : Pf Γ (named (targetSite α) j) 512
  bij : Pf Γ (tr (targetSite α) (α 13) (three j l s) (bijective 0 1 2)) (320*T)
  sub : Pf Γ (tr (targetSite α) (α 13) (two j J) (subset 0 1)) (320*T)
  ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => j) (preserves (0 : Fin 1))) (320*T)
  bound : Pf Γ (tr (targetSite α) (α 13) (two s u) (subset 0 1)) (320*T)

attribute [local irreducible] tr

theorem Witness.map (a : Witness Γ α J l u s j) (i : Force.extend f Γ Δ) :
    Witness Δ (f ∘ α) (f J) (f l) (f u) (f s) (f j) := by
  have bij := Force.carryTr i a.bij
  have sub := Force.carryTr i a.sub
  have bound := Force.carryTr i a.bound
  rw [SetArithmetic.three_map] at bij
  rw [SetArithmetic.two_map] at sub bound
  exact ⟨fun k => a.points (comp i k),carry i a.seed,carry i a.restriction,bij,sub,Force.carryTr i a.ord,bound⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTotal
section




/-! Every forced element of the checked source ordinal has an image.
At the condition where a literal representative is available, transport
membership by the ground graph and use equality to restore the original
argument in the forced entry. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T tr named get carry comp)
open private Listing.basis from Hub.CodeSiteBuildRows

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z k J u v a b : Fin n} {t : Fin 6 → Fin n}
attribute [local irreducible] Force.tr Force.checkAt

open Force (pad carryValid carryEdge carryTr edge ap)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Union.botAt from Hub.CodeSiteRankPowerEntry
attribute [local irreducible] memAt eqAt

theorem Head.memberLast (h : Head ps Γ α W M L H t B k)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) T)
    (ha : Pf Γ (memAt (targetSite α) p a (t 0)) (2*T)) :
    Pf Γ (memAt (targetSite α) p a (t 5)) (53*T) := by
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 1) (.mem 0 (2 : Fin 3)))
    (by decide) h.firstSubsetLast na
  let σ : Fin 3 → Fin n := Fin.cases a (two (t 0) (t 5))
  have z : Pf Γ (tr (targetSite α) p σ (.mem 0 1)) (4*T) := by
    rw [Listing.atomicAt]
    exact pad ha (by decide)
  have o := Force.mp (a:=.mem 0 1) (b:=.mem 0 2) (by decide) r (pad vp (by decide)) pin z
  rw [Listing.atomicAt] at o
  exact pad o (by decide)

theorem Image.atImage (h : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (atom : Atomic Γ α S)
    (graph : GraphOn Γ α S (t 5) J) (link : Pf Γ (entry (α 5) (t 0) u) T)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nx : Pf Γ (named (targetSite α) x) 512)
    (na : Pf Γ (named (targetSite α) a) T)
    (sa : Pf Γ (.mem a S) 0) (ab : Pf Γ (entry (α 5) a b) 0)
    (nb : Pf Γ (named (targetSite α) b) 0)
    (xa : Pf Γ (eqAt (targetSite α) p x a) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p a (t 0)) 512) :
    Pf Γ (memAt (targetSite α) p b u) (270*T) ∧
    Pf Γ (tr (targetSite α) p (three J x b) (entry 0 1 2)) (301*T) := by
  have A := Listing.basis h.origin
  have va := Decide.childMember A vp act
  have m := atom.mem (Force.sameContext Γ) p a (t 0) b u (pad vp (by decide)) pin
    (pad sa (by decide)) (pad (dom.old h.right) (by decide)) (pad ab (by decide)) link
    (pad va (by decide))
  have row := graph.row (Force.sameContext Γ) p a b (pad vp (by decide)) pin
    (pad sa (by decide)) na (pad nb (by decide)) (pad ab (by decide))
    (pad (h.memberLast vp pin na (pad va (by decide))) (by decide))
  have r := Collection.relate A vp (pad graph.live (by decide)) (pad nx (by decide))
    (pad nb (by decide)) (pad graph.live (by decide)) na
    (pad (ap (A.here.refl p J) vp) (by decide)) (pad xa (by decide))
  have y := Collection.changeSlots (P:=entry 0 1 2) A vp r.flip (by decide +kernel) row
  exact ⟨m,pad y (by decide)⟩

theorem Image.forcedTotal (h : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (atom : Atomic Γ α S)
    (graph : GraphOn Γ α S (t 5) J) (link : Pf Γ (entry (α 5) (t 0) u) T)
    (_live : Pf Γ (named (targetSite α) u) T) :
    Pf Γ (tr (targetSite α) (α 13) (three J (t 0) u) (Image.total 0 1 2)) (319*T) := by
  unfold Image.total ex
  refine pad (Decide.forallI (d:=317*T+20) (by decide +kernel) ?_) (by decide)
  intro m₁ Γ₁ f₁ i x nx
  refine Decide.belowI (d:=317*T+10) (by decide +kernel) ?_
  intro m₂ Γ₂ f₂ j q vq qpin inL
  rw [Listing.atomicAt] at inL
  refine Decide.belowI (d:=317*T) (by decide +kernel) ?_
  intro m₃ Γ₃ f₃ l r vr rq no
  rw [Union.botAt]
  refine pad (Foundation.witness (k:=314*T) (carryMem l inL) vr rq ?_) (by decide)
  intro m₄ Γ₄ f₄ k' s a vs sr act xa
  let ij := comp i j
  let lk := comp l k'
  let e := comp ij lk
  have h₁ := h.map e
  have D := Listing.basis h₁.origin
  have sp := Collection.nextEdge D (carryValid k' vr) vs
    (pad (carryValid lk vq) (by decide)) sr (carryEdge k' rq)
  have pin := Foundation.chain D (validAt h₁.origin) (pad (carryValid lk vq) (by decide))
    (pad vs (by decide)) sp (carryEdge lk qpin)
  have old := h₁.right.child h₁.high.data act
  refine pad ((dom.map e).withImage (R:=a) (d:=304*T) h₁.origin
    ⟨pad old.low (by decide), pad old.live (by decide)⟩ ?_) (by decide)
  intro m₅ Γ₅ f₅ g b sa ab nb
  let w := comp e g
  let E := comp k' g
  have now := h.map w
  have st := carryValid g vs
  obtain ⟨mb,row⟩ := Image.atImage now (dom.map w) (atom.map w) (graph.map w) (carry w link) st
    (pad (carryEdge g pin) (by decide)) (carry (comp j (comp lk g)) nx)
    (pad (old.map g).live (by decide)) sa ab nb (carryEq g xa) (carryActive g act)
  refine pad (Decide.forbid (y:=b) (d:=302*T+9100) (by decide +kernel)
    (carryTr E no) (pad nb (by decide)) st (carryEdge g sr) ?_) (by decide)
  refine Decide.both (d:=302*T) (Listing.basis now.origin).order st
    (by decide) (by decide +kernel) ?_ ?_
  · rw [Listing.atomicAt]
    exact pad mb (by decide)
  · rw [entryAtSlots]
    exact pad row (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesGraph
section




/-! # Moving the checked cardinal and the graph in one comparison

The check test identifies the graph image of a specified check of κ with
the chosen check of λ. This supplies the third entry of the bijection tuple.
The other two entries are the actual image of the function graph and a
fixed name from the critical level. -/
set_option pp.maxSteps 1700
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge checkAt)
open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)

open GraphKit.Orders (edgeF)
open Order.Compose.Joint.Ordinals
open Measure.Pinned (sourceSite)
open Measure.Pinned.Signed (Tags payload belowImage)
open Source.Forcing.Realize (checkTest)
open Prepared.Bearing.HeadSite (graphSlots)
open Checked.Card (bij)
open private Line.rename_comp from Hub.ClassCost
open private runAt atThree atLinks
  from Hub.CodeSiteRankCollection
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M L S H x y k l z R J p : Fin n}

def Boxes (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M L S}, Domain Γ α W M L S → ∀ {d : Nat},
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Tags Δ (f (α 5)) H (10*T) → Pf Δ (.mem (f S) H) (10*T) → Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+2*T)

private theorem checkExact (k x : Fin n) :
    payload checkTest k x x x = checkAt k x := by
  rw [payload,checkTest,Line.rename_comp,SetArithmetic.three_map]
  rfl

attribute [local irreducible] Force.tr Force.checkAt

private theorem checkUnique {Λ : List (HF.Formula 1)}
    (e : Force.extend α (expanded (setupTheory Λ)) Γ) (E : Order.EqEnv Γ) :
    Decide.CheckUnique.Small Γ := by
  have c := (headClosed (setupTheory Λ)).map e
  have ax : closedAtInput Decide.CheckUnique.ax ∈ setupTheory Λ :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  exact fun {_ _ _} j => Decide.CheckUnique.derive E (c _ (setupExt Λ)) (c _ ax) j

private theorem agree (E : Order.EqEnv Γ) (uq : Decide.CheckUnique.Small Γ)
    (j : Pf Γ (entry x k y) 0)
    (a : Pf Γ (checkAt y z) (10*T+30+(122+2*2^16)))
    (b : Pf Γ (checkAt l z) 512) : Pf Γ (entry x k l) (12*T) := by
  let P := checkAt y z
  have i := Force.addContext Γ P
  have eq := uq i z y l (get List.mem_cons_self) (Order.extra P b)
  have c := (E.push P).substitute (m:=3) (entry 0 1 2) (by decide)
    (three x k y) (three x k l) (d:=2^244)
    (Fin.cases (pad ((E.push P).refl x) (by decide))
      (Fin.cases (pad ((E.push P).refl k) (by decide)) (Fin.cases eq fun i => i.elim0)))
  have out : Pf (P :: Γ) (entry x k l) (T+600) :=
    pad (ap c (Order.extra P j)) (by decide)
  exact pad (out.inlineProof a) (by decide)

private theorem checkAtBox {θ δ : Fin n} (e : Force.extend α (expanded (target (site Ω))) Γ)
    (t : Tags Γ (α 5) H (10*T)) (ls : Pf Γ (.mem S H) (10*T))
    (m : Pf Γ (.mem k S) T)
    (raw : Pf Γ (entry (α 5) θ δ) 192)
    (ck : Pf Γ (checkAt k θ) 512) (cl : Pf Γ (checkAt l δ) 512) :
    Pf Γ (entry (α 5) k l) (13*T) := by
  have mk := t.box.below ls (pad m (by decide))
  obtain ⟨Y,im⟩ := t.witness
  have img := belowImage (pad t.down (by decide)) (pad im (by decide)) mk
  let B := entry (α 5).succ k.succ 0
  have i := Order.added B Γ
  have j : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have first' : Pf _ (entry (α 5).succ θ.succ δ.succ) (10*T+30) := pad (carry i raw) (by decide)
  have start : Pf Γ (payload checkTest k θ θ θ) 512 := by
    rw [checkExact]; exact ck
  have inp := carry i start
  rw [Measure.Pinned.Signed.renPayload] at inp
  have yes := t.tableTests.2.2.2 i (d:=10*T+30) (x:=k.succ) (x':=0)
    (y:=θ.succ) (z:=θ.succ) (w:=θ.succ)
    (y':=δ.succ) (z':=δ.succ) (w':=δ.succ)
    (by decide) (carry i mk) (pad j (by decide)) first' first' first' (pad inp (by decide))
  rw [checkExact] at yes
  have E := t.box.eqs.map i
  have uq : Decide.CheckUnique.Small (B :: Γ.map (rename Fin.succ)) := fun {_ _ _} j => checkUnique (comp e i) E j
  have right := agree E (fun {_ _ _} j => uq j) j yes (Decide.carryCheck i cl)
  exact pad (img.exE (q:=entry (α 5) k l) right (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem Boxes.checkEdge {θ δ : Fin n} (b : Boxes Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (m : Pf Γ (.mem k S) T)
    (raw : Pf Γ (entry (α 5) θ δ) 192)
    (ck : Pf Γ (checkAt k θ) 512) (cl : Pf Γ (checkAt l δ) 512) :
    Pf Γ (entry (α 5) k l) (21*T) := by
  let P := (entry (α 5) k l).imp .bot
  have i := Force.addContext Γ P
  have bad : Pf (P :: Γ) .bot (max (13*T+1) (18*T)+2*T) := by
    refine b (comp e i) (a.map i) ?_
    intro m₁ Δ f j H t ls
    have h := comp i j
    have eq := checkAtBox (comp e h) t ls (carry h m) (carry h raw)
      (Decide.carryCheck (f:=f ∘ id) h ck) (Decide.carryCheck (f:=f ∘ id) h cl)
    exact ap (carry j (get (u:=P) (d:=0) List.mem_cons_self)) eq
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

def Images (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound ∨ u = bij) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)

def DownBij (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (targetSite α) p σ bij) (34*T) →
      Pf Γ (tr (sourceSite α D S) c σ bij) (242*T)

theorem Images.collection (h : Images Ω) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) {D} (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (σ τ : Fin 3 → Fin n) (u : HF.Formula 3) (ok : u = row ∨ u = Force.N bound)
    (live : ∀ i, Pf Γ (.mem (σ i) S) T) (links : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
      (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T) :=
  h e a desc σ τ u (ok.imp_right Or.inl) live links

private theorem forwardBij (paid : Payment Ω) (images : Images Ω) (down : DownBij Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (a : Domain Γ α W M L S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nr : Pf Γ (.mem R S) T) (nx : Pf Γ (.mem x S) T) (nk : Pf Γ (.mem k S) T)
    (jr : Pf Γ (entry (α 5) R J) T) (jx : Pf Γ (entry (α 5) x x) T)
    (jk : Pf Γ (entry (α 5) k l) T)
    (yes : Pf Γ (tr (targetSite α) p (three R x k) bij) (34*T)) :
    Pf Γ (tr (targetSite α) p (three J x l) bij) (250*T) := by
  refine pad (runAt (d:=242*T+74) e paid a vp pin (by decide +kernel) ?_) (by decide)
  intro m Δ f i D c desc q link
  have e' := comp e i
  have a' := a.map i
  have h := Force.carryTr i yes
  rw [SetArithmetic.three_map] at h ⊢
  have live : ∀ v, Pf Δ (.mem (three (f R) (f x) (f k) v) (f S)) T :=
    atThree (x:=f R) (y:=f x) (z:=f k) (Q:=fun t => Pf Δ (.mem t (f S)) T)
      (carry i nr) (carry i nx) (carry i nk)
  have links : ∀ v, Pf Δ (entry (f (α 5)) (three (f R) (f x) (f k) v)
      (three (f J) (f x) (f l) v)) T :=
    atLinks (x:=f R) (y:=f x) (z:=f k) (x':=f J) (y':=f x) (z':=f l)
      (carry i jr) (carry i jx) (carry i jk)
  have old := down e' a' desc q _ live h
  have sets := images e' a' desc _ _ bij (Or.inr (Or.inr rfl)) live links
  exact forwardOfImages (a:=bij) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=three (f R) (f x) (f k)) (τ:=three (f J) (f x) (f l))
    (k:=220*T) (h:=242*T) (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live link q.cut sets (by decide +kernel) (by decide) (by decide) (by decide) old

theorem Images.bijection (images : Images Ω) (paid : Payment Ω) (boxes : Boxes Ω)
    (down : DownBij Ω) : Checked.Card.Bijection Ω := by
  intro n Γ α e W M A S a p R x J k l vp pin r s t j fx _ ck _ cl yes
  obtain ⟨θ,raw,_,_,check⟩ := cl
  have arrow := boxes.checkEdge (θ:=α 6) (δ:=θ) e a t raw ck (pad check (by decide))
  let P := entry (α 5) k l
  have i := Force.addContext Γ P
  have b := forwardBij (R:=R) (x:=x) (k:=k) (J:=J) (l:=l) (p:=p)
    paid images down (comp e i) (a.map i) (Order.extra P vp) (Order.extra P pin)
    (Order.extra P r) (Order.extra P s) (Order.extra P t) (Order.extra P j)
    (Order.extra P fx) (get List.mem_cons_self) (Order.extra P yes)
  exact pad (b.inlineProof arrow) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesGraph
