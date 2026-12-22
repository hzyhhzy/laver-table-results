import Hub.CodeSiteMeasureGraphTwice
import Hub.CodeInitialExclusionTablesScope
import Hub.ForcingMeasureSimplify
import Hub.CodeSiteRankCollectionLogic
import Two.Theory
import Hub.ForcingMeasureMonotone
import Hub.ForcingSignedForward
import Hub.CodeSiteRankCollection
import Hub.CodeDecoderExchange
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirstEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRead
section



/-! # Reading a signed test at the linked pair of conditions

The first six entries are the condition, carrier, order, name domain,
equality table and membership table. The last three are the arguments of
the particular test. All nine entries are live and have graph images
before asking the evaluator to compute either truth set. -/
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

open private Line.rename_ex Line.rename_and
  from Hub.ClassCost
open private twoMore from Hub.ForcingBearingPin
open Measure.Pinned (evaluated readings truthAt readingsDepth atImages linked)
open Measure.Pinned.Signed (Room Scope computation args evaluatedFrom)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {E F : Site n} {H U V X Y Z W e p q : Fin n}
  {σ τ : Fin 3 → Fin n} {a : HF.Formula 3}

def Run : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {H U V e : Fin n},
    Scope Γ e H U V (10*T) →
    ∀ (E F : Site n) (X Y Z W p q : Fin n) (σ τ : Fin 3 → Fin n)
      (a : HF.Formula 3), depth a ≤ 100 →
    (∀ j, Pf Γ (.mem (args E X Y p σ j) U) (12*T)) →
    (∀ j, Pf Γ (entry e (args E X Y p σ j) (args F Z W q τ j)) (12*T)) →
    Pf Γ (computation E F U X Y V Z W e p q σ τ a) (14*T)

theorem evaluationMap (f : Fin n → Fin m) (E F : Site n) (e p q : Fin n)
    (σ τ : Fin 3 → Fin n) (a : HF.Formula 3) :
    rename f (evaluated E F e p q σ τ a) =
      evaluated (E.map f) (F.map f) (f e) (f p) (f q) (f ∘ σ) (f ∘ τ) a := by
  simp only [evaluated,Line.rename_ex,readings,Line.rename_and,truthAt,rename,
    tr,Line.Ground.renameTranslate,Decide.Graph.entryEq]
  rfl

theorem evaluationDepth (E F : Site n) (e p q : Fin n) (σ τ : Fin 3 → Fin n)
    (sa : depth a ≤ 100) : depth (evaluated E F e p q σ τ a) ≤ 520 := by
  rw [evaluated,GraphKit.depth_ex,GraphKit.depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (readingsDepth ..) _) _) (by omega)

abbrev linkedHeight := 11*T+30+(122+2*2^16)+747

theorem Run.evaluate (run : Run) (scope : Scope Γ e H U V (10*T))
    (sa : depth a ≤ 100)
    (vp : Pf Γ (Force.valid E p) (T+709)) (vq : Pf Γ (Force.valid F q) (T+709))
    (xy : Pf Γ (entry e p q) (T+709))
    (ns : ∀ i, Pf Γ (named E (σ i)) (T+709))
    (nt : ∀ i, Pf Γ (named F (τ i)) (T+709))
    (rel : ∀ i, Pf Γ (entry e (σ i) (τ i)) T)
    (old : Room Γ E U X Y linkedHeight)
    (new : Room Γ F V Z W linkedHeight)
    (hc : Pf Γ (.mem E.carrier U) (11*T))
    (ho : Pf Γ (.mem E.order U) (11*T))
    (hn : Pf Γ (.mem E.names U) (11*T))
    (hx : Pf Γ (.mem X U) (11*T))
    (hy : Pf Γ (.mem Y U) (11*T))
    (jc : Pf Γ (entry e E.carrier F.carrier) (11*T))
    (jo : Pf Γ (entry e E.order F.order) (11*T))
    (jn : Pf Γ (entry e E.names F.names) (11*T))
    (jx : Pf Γ (entry e X Z) (11*T))
    (jy : Pf Γ (entry e Y W) (11*T)) :
    Pf Γ (evaluated E F e p q σ τ a) (15*T) := by
  have box := scope.left.grow (show 10*T ≤ 11*T by decide)
  have live : ∀ i, Pf Γ (.mem (args E X Y p σ i) U) (12*T) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))))
    · exact pad (box.below hc (pad vp (by decide))) (by decide)
    · exact pad hc (by decide)
    · exact pad ho (by decide)
    · exact pad hn (by decide)
    · exact pad hx (by decide)
    · exact pad hy (by decide)
    · exact pad (box.below hn (pad (ns i) (by decide))) (by decide)
  have links : ∀ i, Pf Γ (entry e (args E X Y p σ i) (args F Z W q τ i)) (12*T) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))))
    · exact pad xy (by decide)
    · exact pad jc (by decide)
    · exact pad jo (by decide)
    · exact pad jn (by decide)
    · exact pad jx (by decide)
    · exact pad jy (by decide)
    · exact pad (rel i) (by decide)
  have eval := run scope E F X Y Z W p q σ τ a sa live links
  exact pad (evaluatedFrom (sa.trans (by decide)) (by decide) old new vp vq ns nt eval)
    (by unfold linkedHeight T; omega)

/-- Output of the common scope and the two table allocations. -/
def ReadyRooms (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ → ∀ {W M L S},
    Domain Γ α W M L S → ∀ {D}, Pf Γ (Order.describes edgeF D (α 9)) 0 →
    ∀ {d : Nat},
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ H U V X Y Z W, Scope Δ (f (α 5)) H U V (10*T) →
        Room Δ ((sourceSite α D S).map f) U X Y linkedHeight →
        Room Δ ((targetSite α).map f) V Z W linkedHeight →
        Pf Δ (.mem (f (α 3)) U) (11*T) → Pf Δ (.mem (f D) U) (11*T) →
        Pf Δ (.mem (f S) U) (11*T) → Pf Δ (.mem X U) (11*T) → Pf Δ (.mem Y U) (11*T) →
        Pf Δ (entry (f (α 5)) (f (α 3)) (f ((targetSite α).carrier))) (11*T) →
        Pf Δ (entry (f (α 5)) (f D) (f ((targetSite α).order))) (11*T) →
        Pf Δ (entry (f (α 5)) (f S) (f ((targetSite α).names))) (11*T) →
        Pf Δ (entry (f (α 5)) X Z) (11*T) → Pf Δ (entry (f (α 5)) Y W) (11*T) →
        Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+4*T)

variable {L M S D : Fin n}

private theorem obtainRead (run : Run) (rooms : ReadyRooms Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) (sa : depth a ≤ 100)
    (vp : Pf Γ (Force.valid (sourceSite α D S) p) (T+709))
    (vq : Pf Γ (Force.valid (targetSite α) q) (T+709))
    (xy : Pf Γ (entry (α 5) p q) (T+709))
    (ns : ∀ i, Pf Γ (.mem (σ i) S) T)
    (nt : ∀ i, Pf Γ (named (targetSite α) (τ i)) (T+709))
    (rel : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf Γ (evaluated (sourceSite α D S) (targetSite α) (α 5) p q σ τ a) (220*T) := by
  let P := evaluated (sourceSite α D S) (targetSite α) (α 5) p q σ τ a
  let Q := P.imp .bot
  have i := Force.addContext Γ Q
  have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have bad : Pf (Q :: Γ) .bot (max (15*T+1) (18*T)+4*T) := by
    refine rooms (comp e i) (g.map i) (D:=D) (Order.extra Q desc) (d:=15*T+1) ?_
    intro m Δ f j H U V X Y Z W scope old new hc ho hn hx hy jc jo jn jx jy
    have z := comp i j
    have sol := run.evaluate (E:=(sourceSite α D S).map f) (F:=(targetSite α).map f)
      (p:=f p) (q:=f q) (σ:=f ∘ σ) (τ:=f ∘ τ) scope sa (carryValid z vp) (carryValid z vq)
      (carry z xy) (fun k => pad (carry z (ns k)) (by decide)) (fun k => carry z (nt k))
      (fun k => carry z (rel k)) old new hc ho hn hx hy jc jo jn jx jy
    have dne := carry j no
    unfold Q P at dne
    rw [rename,evaluationMap] at dne
    exact ap dne sol
  apply bad.impI.classical.enlarge _ (by decide)
  have sm : depth P ≤ 520 := evaluationDepth _ _ _ _ _ _ _ sa
  simp only [Q,price,Force.K,depth]
  omega

theorem Run.images (run : Run) (rooms : ReadyRooms Ω) : Images Ω := by
  intro n Γ α e W M A S g D desc σ τ a kind live link
  have sa : depth a ≤ 100 := by
    rcases kind with rfl|rfl|rfl <;> decide +kernel
  let Ξ := linked Γ (sourceSite α D S) (α 5)
  have i : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have j := comp e i
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((Measure.Pinned.registryAt _).map j).member dy (Measure.Pinned.carrierImage j) vd
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  exact obtainRead (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) run rooms j
    (g.map i) dt sa (pad vd (by decide)) vy (pad dy (by decide))
    (fun k => carry i (live k))
    (fun k => carry i (Measure.Pinned.namedAt e (pad g.namesAt (by decide)) (link k) (live k)))
    (fun k => carry i (link k))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic
section




/-! # Equality and membership on literal trace rows

For the forward implication first move the two old names to the cut.
Use the positive signed computation there and return to the final order
on their graph images. For reflection use the signed computation of
the negation and then move the old names up from the cut. No image is
assigned to a name obtained only by forced equality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite sourceSite linked atImages)
open Prepared.Bearing.HeadSite (expanded)
open GraphKit.Orders (edgeF)
open Order.Compose.Joint.Ordinals
open private Line.rename_comp from Hub.ClassCost
open private twoMore from Hub.ForcingBearingPin

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U W M L D p q x y a b : Fin n}
  {σ τ : Fin 3 → Fin n} {P : HF.Formula 3}
attribute [local irreducible] Force.tr memAt eqAt

namespace Collection.Cross


open private runAt from Hub.CodeSiteRankCollection

theorem Run.readAt (run : Run) (rooms : ReadyRooms Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) (sa : depth P ≤ 100)
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf (linked Γ (sourceSite α D S) (α 5))
      (atImages (sourceSite α D S) (targetSite α) (α 5) σ τ P) (220*T) := by
  let Ξ := linked Γ (sourceSite α D S) (α 5)
  have i : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have j := comp e i
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((Measure.Pinned.registryAt _).map j).member dy (Measure.Pinned.carrierImage j) vd
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  exact obtainRead (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) run rooms j
    (g.map i) dt sa (pad vd (by decide)) vy (pad dy (by decide))
    (fun k => carry i (live k))
    (fun k => carry i (Measure.Pinned.namedAt e (pad g.namesAt (by decide)) (link k) (live k)))
    (fun k => carry i (link k))

theorem Run.send (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (down : Down P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p σ P) (80*T)) :
    Pf Γ (tr (targetSite α) p τ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=242*T+74+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine runAt (p:=p) (d:=242*T+74) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : State Δ (f ∘ α) D (f S) :=
    ⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩
  have old := down.take (sa.trans (by decide)) s q t (carryTr z yes)
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc (sa.trans (by decide))
    t (fun k => carry z (link k))
  exact forwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide) (by decide)
    (pad old (by unfold T at cost ⊢;omega))

theorem Run.reflectAt (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (up : Up P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p τ P) (80*T)) :
    Pf Γ (tr (targetSite α) p σ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=243*T+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine runAt (p:=p) (d:=243*T) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : State Δ (f ∘ α) D (f S) :=
    ⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩
  have sm : depth (Force.N P) ≤ 100 := by simp only [depth];omega
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc sm
    t (fun k => carry z (link k))
  have old := backwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide)
    (pad (carryTr z yes) (by decide))
  exact pad (up.take (sa.trans (by decide)) s q t old) (by unfold T at cost ⊢;omega)

end Collection.Cross

namespace SeedTests

open Collection (Domain Payment)
open Collection.Cross (Run ReadyRooms Names eqTr downMem downEq upMem upEq)
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

private theorem assigned (l : Pf Γ (.mem x S) T) (r : Pf Γ (.mem y S) T) :
    Names Γ S (three x y x) :=
  Collection.Cross.atThree (Q:=fun t => Pf Γ (.mem t S) T) (x:=x) (y:=y) (z:=x) l r l

private theorem linkedAt {e : Fin n} (l : Pf Γ (entry e x a) T) (r : Pf Γ (entry e y b) T) :
    ∀ i, Pf Γ (entry e (three x y x i) (three a b a i)) T :=
  Collection.Cross.atLinks (x:=x) (y:=y) (z:=x) (x':=a) (y':=b) (z':=a) l r l

theorem atomic (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S) :
    Atomic Γ α S := by
  constructor
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three x y x) (.eq 0 1)) (80*T) := by
      rw [eqTr]
      exact yes
    have out := run.send (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (downEq 0 1) (by decide) arg
    rw [eqTr] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three a b a) (.eq 0 1)) (80*T) := by
      rw [eqTr]
      exact yes
    have out := run.reflectAt (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (upEq 0 1) (by decide) arg
    rw [eqTr] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three x y x) (.mem 0 1)) (80*T) := by
      rw [Listing.atomicAt]
      exact yes
    have out := run.send (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (downMem 0 1) (by decide) arg
    rw [Listing.atomicAt] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three a b a) (.mem 0 1)) (80*T) := by
      rw [Listing.atomicAt]
      exact yes
    have out := run.reflectAt (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (upMem 0 1) (by decide) arg
    rw [Listing.atomicAt] at out
    exact out

end SeedTests

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirst
section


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

open private Collection.riseAt from Hub.CodeSiteRankCollection

open private shorten from Hub.ForcingMeasureSimplify
open private Checked.Card.above from Hub.CodeSiteMeasureGraphTwice

/-- Keep the two checked intermediate values together. The cardinality
argument needs only the first check; computing the trace uses both. -/
def Twin (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (L l : Fin n) : Prop :=
  ∃ θ τ b, Pf Γ (entry (α 5) (α 6) θ) 192 ∧ Pf Γ (entry (α 5) θ τ) 192 ∧
    Pf Γ (entry (α 5) τ (α 8)) 192 ∧ Pf Γ (.mem (α 6) θ) 950 ∧
    Pf Γ (.mem θ (α 8)) 1024 ∧ Pf Γ (.mem τ (α 8)) 1024 ∧
    Pf Γ (checkAt l θ) 0 ∧ Pf Γ (checkAt b τ) 0 ∧ Inside Γ (targetSite α) L b 0

theorem Twin.first {l} (t : Twin Γ α L l) : Checked.Card.FirstCheck Γ α l := by
  obtain ⟨θ,_,_,a,_,_,k,lt,_,v,_,_⟩ := t
  exact ⟨θ,a,k,lt,v⟩

theorem Twin.map {l} (t : Twin Γ α L l) (i : Force.extend f Γ Δ) :
    Twin Δ (f ∘ α) (f L) (f l) := by
  obtain ⟨θ,τ,b,a,q,z,k,lt,ut,v,r,h⟩ := t
  exact ⟨f θ,f τ,f b,carry i a,carry i q,carry i z,carry i k,carry i lt,carry i ut,
    Decide.carryCheck i v,Decide.carryCheck i r,h.map i⟩

private theorem Head.openChecked {θ : Fin n} (a : Head ps Γ α W M L H t B k)
    (lt : Pf Γ (.mem θ (α 8)) 1024)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, Pf Δ (checkAt l (f θ)) 0 →
        Inside Δ (targetSite (f ∘ α)) (f L) l 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^118) := by
  have o := Order.Compose.ordOfReg a.high.data.low.reg
  have hi := Order.Compose.trans o (Checked.Card.above a.origin a.un) lt
  let P := HF.Formula.mem θ (α 9)
  have j := Force.addContext Γ P
  have sm : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have r : Pf (P :: Γ) .bot (max d T + 6+2500) := by
    refine pad (Upper.withOrdinal (d:=max d T+6) (x:=θ) (a.map j).origin (a.map j).high.data
      Funded.checkPaid Funded.checkLowPaid sm ?_) (by omega)
    intro k Θ g u l ck low
    refine pad (shorten (d:=d) (α:=g ∘ α) low ?_) (by unfold T;omega)
    intro Ξ w live
    exact go (comp j (comp u w)) l (Decide.carryCheck w ck) live
  exact pad (r.inlineProof hi) (by omega)

theorem Head.firstCheck (a : Head ps Γ α W M L H t B k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, Twin Δ (f ∘ α) (f L) l →
        Inside Δ (targetSite (f ∘ α)) (f L) l 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^121) := by
  refine pad (Prepared.Bearing.withExpandedSaddle (d:=max d T + 2^120) a.origin ?_) (by omega)
  intro m Δ f i θ z y τ w saddle
  have b := a.map i
  obtain ⟨_,_,_,kl,lt,ut⟩ := Collection.placeFirst b.origin b.un saddle
  refine pad (b.openChecked (d:=max d T + 2^118) lt ?_) (by omega)
  intro l Θ g v x cx lx
  refine (b.map v).openChecked (d:=d) (carry v ut) ?_
  intro l' Ξ h j r cr lr
  have ij := comp v j
  exact go (comp i ij) (h x) ⟨h (g θ),h (g τ),r,carry ij saddle.low,
    carry ij saddle.via,carry ij saddle.high,carry ij kl,carry ij lt,carry ij ut,
    Decide.carryCheck j cx,cr,lr⟩ (lx.map j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionImages
section




/-! # Images of the selected domain and the checked ordinal

The domain is selected after the graph. Its image need only be available
densely. At a condition denying a hit, refine to the image witnesses,
transport the order type of the fixed seed there, and apply the transferred
domain equation. The resulting hit contradicts the original denial.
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
open Measure.Seed.Support.Pick (domainAt measureAt coverDomain)
open Force (carryValid carryTr carryEdge)
open Two (orderType)
open private Union.botAt from Hub.CodeSiteRankPowerEntry

/-- Recover the unpadded selection equations, leaving room for subsequent transport. -/
theorem Frame.domainLaw (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) ρ (domain 4 1 2)) (51*T+3680) :=
  domainAt (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.left a.sel.dom
    a.powers.1 (by decide)

theorem Frame.domainCover (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (ρ 4)) Measure.Seed.Support.Pick.covers)
      (51*T+4960) :=
  coverDomain (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.right a.domainLaw
    (pad a.powers.2 (by decide)) (by decide)

theorem Frame.measureLaw (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) ρ (defines 3 4 5 6)) (51*T+7360) :=
  measureAt (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.right a.sel.measure
    a.domainCover (by decide)

structure Images (Γ : List (HF.Formula n)) (w : Force.Site n) (p : Fin n)
    (ρ : Fin 7 → Fin n) (D' L' : Fin n) : Prop where
  liveD : Pf Γ (named w D') T
  liveL : Pf Γ (named w L') T
  image : Pf Γ (tr w p (three (ρ 5) (ρ 4) D') (entry 0 1 2)) (320*T+9000)
  middle : ∃ m, Pf Γ (named w m) T ∧
    Pf Γ (tr w p (three D' m L') (receives 0 1 2)) (320*T+9000) ∧
    Pf Γ (tr w p (two (ρ 6) m) (orderType 0 1)) (320*T+9000)
  sub : Pf Γ (tr w p (two (ρ 6) L') (subset 0 1)) (320*T+9000)

/-- Only the particular domain chosen by the first selection is tested.
The two image names and their common refinement can be local witnesses. -/
def DenseImages (Γ : List (HF.Formula n)) (w : Force.Site n)
    (p : Fin n) (ρ : Fin 7 → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.edge (w.map f) q (f p)) 512 →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ r D' L', Pf Ξ (Force.valid ((w.map f).map g) r) T →
      Pf Ξ (Force.edge ((w.map f).map g) r (g q)) T →
      Images Ξ ((w.map f).map g) r (g ∘ f ∘ ρ) D' L' → Pf Ξ .bot (320*T+11005)) →
    Pf Δ .bot (320*T+11830)

theorem Frame.domainHitAt (a : Frame ps Γ α W M L H t ρ j)
    (images : DenseImages Γ (targetSite α) (α 13) ρ) :
    Pf Γ (tr (targetSite α) (α 13) ρ (hit 5 6 4)) (320*T+11840) := by
  let P := HF.Formula.all ((andF (entry (6 : Fin 8) 5 0) (.mem 7 0)).imp .bot)
  change Pf Γ (tr _ _ ρ (P.imp .bot)) _
  refine Decide.belowI (a:=P) (b:=.bot) (d:=320*T+11830) (by unfold P; decide +kernel) ?_
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  refine images i q vq qp ?_
  intro l Ξ g b r D' L' vr rq data
  have u := comp i b
  have A := (Listing.basis a.head.origin).map u
  have v := carryValid u a.ready.live
  have qr := pad (carryValid b vq) (show 512 ≤ T by decide)
  have rp := Force.join A.order v qr vr rq (pad (carryEdge b qp) (by decide))
  obtain ⟨m,nm,law,ot⟩ := data.middle
  have nt := (a.ready.map u).names
  have yes := Inclusion.domainHit (ρ:=g ∘ f ∘ ρ) A.order vr nt data.liveD data.liveL
    nm data.image law data.sub ot (by decide)
  have denial := Force.down A.order (by unfold P; decide +kernel) qr vr
    (pad rq (by decide)) (carryTr b no)
  have self := Force.self A.order vr
  have fail := Force.mp (a:=P) (b:=.bot) (e:=320*T+11000) (by unfold P; decide +kernel)
    yes (pad vr (by decide)) (pad self (by decide)) (pad denial (by unfold P; decide +kernel))
  rw [Union.botAt] at fail
  exact fail

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionImages

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace
section






/-! # What the fixed trace must prove after the two selections

The only extra name needed for the range and order-type deductions is
the restriction j of J to λ. The same restriction is used for both.
Of the thirteen tests, enumeration and coverage follow from this range,
the domain hit uses the image equation at refinements, and reflection
uses the empty row. The remaining nine formulas and the transfer
conjunct of regression are listed without the derived tests.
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

def other : List (HF.Formula 7) :=
  [fiber 4 5 6 2, Measure.Seed.Support.test 1 3 4 5 6, uncountableCardinal 2, down 0, first 1 2, next 1 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem otherCount : other.length = 9 := by rfl

structure Tests (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) (j : Fin n) : Prop where
  bij : Pf Γ (tr (targetSite α) (α 13) (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) (320*T)
  sub : Pf Γ (tr (targetSite α) (α 13) (two j (ρ 5)) (subset 0 1)) (320*T)
  ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => j) (preserves (0 : Fin 1))) (320*T)
  fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T)
  zero : ZeroRows Γ α (ρ 5)
  images : DenseImages Γ (targetSite α) (α 13) ρ
  reg : Pf Γ (tr (targetSite α) (α 13) ρ (transferRegression 4 5 6 2)) (320*T+11360)
  others : Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840)

theorem Tests.map (a : Tests Γ α ρ j) (i : Force.extend f Γ Δ) :
    Tests Δ (f ∘ α) (f ∘ ρ) (f j) := by
  have b := Force.carryTr i a.bij
  have s := Force.carryTr i a.sub
  rw [SetArithmetic.three_map] at b
  rw [SetArithmetic.two_map] at s
  exact ⟨b,s,Force.carryTr i a.ord,Force.carryTr i a.fn,fun h => a.zero (comp i h),
    fun h => a.images (comp i h),Force.carryTr i a.reg,a.others.map i⟩

private theorem separate (q : HF.Formula 7) (h : q ∈ afterHeight) :
    q = regression 4 5 6 2 ∨ q = hit 5 6 4 ∨ q = reflects 4 5 6 ∨
      q = enumerates 5 6 2 ∨ q ∈ other := by
  simp only [afterHeight,Measure.Seed.normalTests,other,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at h ⊢
  tauto

theorem Tests.bundle (a : Tests Γ α ρ j) (c : Frame ps Γ α W M L H t ρ j) :
    Bundle Γ (targetSite α) (α 13) ρ afterHeight (320*T+11840) := by
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  have live := pad c.restriction (show 512 ≤ T by decide)
  obtain ⟨enum,cover⟩ := range laws c.ready.live c.ready.names live a.bij a.sub (by decide)
  refine ⟨fun q h => ?_⟩
  rcases separate q h with rfl | rfl | rfl | rfl | m
  · exact graphRegression laws c.ready.live c.ready.names cover a.reg
  · exact c.domainHitAt a.images
  · exact reflectsAt c.head.origin c.head.un c.ready.names a.fn a.zero
  · exact pad enum (by decide)
  exact a.others.lookup q m

/-- The graph allocator fixes three names before the two selections.
Its proof of the tests can use all the equations of those selections
and any retained ground data about the three names. -/
def Trace (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k},
    Head ps Γ α W M L H t B k →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J s j, Pf Δ (named (targetSite (f ∘ α)) J) (320*T) →
      Pf Δ (named (targetSite (f ∘ α)) s) (320*T) →
      Pf Δ (named (targetSite (f ∘ α)) j) (320*T) →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ Z D, Frame ps Ξ (g ∘ f ∘ α) (g (f W)) (g (f M)) (g (f L)) (g (f H))
          (g ∘ f ∘ t) (assign (g ∘ slots (f B) (f k) (f (t 0)) J s) Z D) (g j) →
        Tests Ξ (g ∘ f ∘ α) (assign (g ∘ slots (f B) (f k) (f (t 0)) J s) Z D) (g j)) →
      Pf Δ .bot (320*T+12010)) → Pf Γ .bot (320*T+2^241)

/-- This test only concerns the two checked arguments. -/
def Moves (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k},
    Head ps Γ α W M L H t B k →
    ∀ l, Checked.Card.FirstCheck Γ α l → Pf Γ (named (targetSite α) l) 512 →
    Pf Γ (tr (targetSite α) (α 13) (slots B k l B B) (Checked.moves 1 2)) (318*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame
section





/-! # The allocated trace and seed at the two selected sets

Keep the precise names chosen before the domain and the measure.
In the selected slots, ℓ is ρ 2, the trace is ρ 5, and the seed is ρ 6.
-/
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
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

structure TraceFrame (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n)
    (ρ : Fin 7 → Fin n) (j S u : Fin n) : Prop where
  frame : Frame ps Γ α W M L H t ρ j
  dom : Collection.Domain Γ α W M L S
  middle : ∃ m, Twin Γ α L m ∧ Inside Γ (targetSite α) L m 0
  atom : Atomic Γ α S
  graph : GraphOn Γ α S (t 5) (ρ 5)
  live : Pf Γ (named (targetSite α) u) 0
  link : Pf Γ (entry (α 5) (ρ 2) u) 0
  witness : Image.Witness Γ α (ρ 5) (ρ 2) u (ρ 6) j

theorem TraceFrame.map (a : TraceFrame ps Γ α W M L H t ρ j S u)
    (i : Force.extend f Γ Δ) :
    TraceFrame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f ∘ ρ) (f j) (f S) (f u) :=
  ⟨a.frame.map i,a.dom.map i,by
      obtain ⟨m,j,t⟩ := a.middle
      exact ⟨f m,j.map i,t.map i⟩,a.atom.map i,a.graph.map i,carry i a.live,
    carry i a.link,a.witness.map i⟩

theorem TraceFrame.function (a : TraceFrame ps Γ α W M L H t ρ j S u) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T) :=
  pad a.graph.fn (by decide)

theorem TraceFrame.zero (a : TraceFrame ps Γ α W M L H t ρ j S u) :
    ZeroRows Γ α (ρ 5) :=
  ZeroRows.ofFifth a.frame.head a.dom a.graph.row

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain
section





/-! # The inclusion needed at the seed

The reverse half of the domain equation suffices. This direction
requires upward preservation of the order type, so the witnessing
bijection may stay in the old name domain throughout the transfer.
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

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upGuard guardMem upMem downMem upAnd downAll downImp)

theorem upSubset (x y : Fin n) : Up (subset x y) (33*T) :=
  Up.raise (upGuard (guardMem x) (downMem 0 x.succ) (upMem 0 y.succ)
    (of_decide_eq_true rfl)) (by decide)

def OrderUp : Prop := Up (orderType (0 : Fin 4) 2) (150*T)

theorem downReceives (ord : OrderUp) : Down (receives (0 : Fin 3) 1 2) (151*T) :=
  Down.raise (Collection.Cross.downAll (downImp (upAnd (upSubset (0 : Fin 4) 3) ord
    (by decide +kernel)) (downMem 0 1) (by decide +kernel)) (by decide +kernel)) (by decide)

open Measure (Pr take specialize)

private theorem intoDomain : Pr [domain (0 : Fin 3) 1 2] (receives 0 1 2) 64 := by
  let Ξ := [domain (0 : Fin 3) 1 2].map (rename Fin.succ)
  have h : Pr Ξ (domain 1 2 3) 0 := take List.mem_cons_self
  have z : Pr Ξ (both (.mem 0 1) (andF (subset 0 3) (orderType 0 2))) 2 :=
    specialize h 0 (by decide +kernel)
  exact (z.right (by decide +kernel)).allI.enlarge (by decide +kernel) (by decide)

theorem Frame.receivesAt (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 4) (ρ 1) (ρ 2)) (receives 0 1 2)) (52*T) := by
  let σ := three (ρ 4) (ρ 1) (ρ 2)
  have h := c.domainLaw
  rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at h
  have r : Bundle.Ready Γ (targetSite α) (α 13) σ [domain 0 1 2] (51*T+3680) := by
    refine ⟨⟨fun q hq => ?_⟩,c.ready.live,?_⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact h
    · exact Fin.cases (c.ready.names 4) (Fin.cases (c.ready.names 1)
        (Fin.cases (c.ready.names 2) fun i => i.elim0))
  exact pad (r.force intoDomain le_rfl (by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    decide +kernel) (Listing.basis c.head.origin).order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueSend
section



/-! # Transport along three literal arrows

An old representative x of the selected domain has a literal image y.
The check of the smaller ordinal maps to the chosen check of the larger
one. The last arrow is exactly the one used to choose the seed.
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

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open private Collection.Cross.atThree Collection.Cross.atLinks
  from Hub.CodeSiteRankCollection

structure Transport (ps : List (HF.Formula 5)) : Prop where
  run : Run
  rooms : ReadyRooms (Funded.inputs ps)
  paid : Collection.Payment (Funded.inputs ps)
  boxes : Boxes (Funded.inputs ps)
  order : OrderUp

/-- The three edges on checked names. The two intermediate names are old
since both come from ordinal checks below the order type of the seed. -/
theorem TraceFrame.checkPair (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) :
    ∃ m b θ τ, Inside Γ (targetSite α) L m 0 ∧ Inside Γ (targetSite α) L b 0 ∧
      Pf Γ (.mem θ (α 8)) 1024 ∧ Pf Γ (.mem τ (α 8)) 1024 ∧
      Pf Γ (checkAt m θ) 0 ∧ Pf Γ (checkAt b τ) 0 ∧
      Pf Γ (.mem m S) T ∧ Pf Γ (.mem b S) T ∧
      Pf Γ (entry (α 5) (ρ 1) m) (21*T) ∧ Pf Γ (entry (α 5) m b) (21*T) ∧
      Pf Γ (entry (α 5) b (ρ 2)) (21*T) := by
  obtain ⟨m,r,v⟩ := c.middle
  obtain ⟨θ,τ,b,jl,jt,jr,_,lt,ut,cm,cb,w⟩ := r
  have ms := pad (c.dom.old v) (show 0+0+2^115 ≤ T by decide)
  have bs := pad (c.dom.old w) (show 0+0+2^115 ≤ T by decide)
  refine ⟨m,b,θ,τ,v,w,lt,ut,cm,cb,ms,bs,?_⟩
  have e := c.frame.head.origin
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  exact ⟨Boxes.checkEdge a.boxes e c.dom k jl (pad c.frame.checks.1 (by decide)) (pad cm (by decide)),
    Boxes.checkEdge a.boxes e c.dom ms jt (pad cm (by decide)) (pad cb (by decide)),
    Boxes.checkEdge a.boxes e c.dom bs jr (pad cb (by decide)) (pad c.frame.checks.2 (by decide))⟩

theorem TraceFrame.send {m : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (sx : Pf Γ (.mem x S) T) (xy : Pf Γ (entry (α 5) x y) T)
    (dx : Pf Γ (eqAt (targetSite α) p (ρ 4) x) 512)
    (arrow : Pf Γ (entry (α 5) (ρ 1) m) (21*T)) :
    Pf Γ (tr (targetSite α) p (three y m u) (receives 0 1 2)) (300*T) := by
  have e := c.frame.head.origin
  have A := Listing.basis e
  have ns := c.frame.ready.names
  have d := Force.down A.order (by decide +kernel) c.frame.ready.live
    (pad vp (by decide)) pin c.frame.receivesAt
  have r := Collection.relate A vp (ns 4) (ns 1) (ns 2) nx (ns 1)
    (pad dx (by decide)) (pad (Force.ap (A.here.refl p (ρ 1)) vp) (by decide))
  have law := Collection.changeSlots (P:=receives 0 1 2) A vp r (by decide +kernel) d
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have l := pad (c.dom.old c.frame.head.right) (show 0+0+2^115 ≤ T by decide)
  rw [c.frame.slot] at l
  let P := entry (α 5) (ρ 1) m
  have i := Force.addContext Γ P
  have live := Collection.Cross.atThree (Q:=fun z => Pf (P::Γ) (.mem z S) T)
    (x:=x) (y:=ρ 1) (z:=ρ 2) (pad (Order.extra P sx) (by decide))
    (Order.extra P k) (Order.extra P l)
  have links := Collection.Cross.atLinks (x:=x) (y:=ρ 1) (z:=ρ 2)
    (x':=y) (y':=m) (z':=u) (pad (Order.extra P xy) (by decide))
    (get List.mem_cons_self) (pad (Order.extra P c.link) (by decide))
  have sent := Run.send a.run (σ:=three x (ρ 1) (ρ 2)) (τ:=three y m u)
    (P:=receives 0 1 2) a.rooms a.paid (comp e i) (c.dom.map i)
    (pad (Order.extra P vp) (by decide)) (pad (Order.extra P pin) (by decide))
    live links (by decide +kernel) (downReceives a.order) (by decide)
    (pad (Order.extra P law) (by decide +kernel))
  exact pad (sent.inlineProof arrow) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueSend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedCuts
section


/-! # Opening the old name domain and its images at the seed height

The allocator continues at height 320*T. Cut the proofs of the named
hypotheses into the continuation so their heights contribute by max.
-/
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
open private levelExists riseAt from Hub.CodeSiteRankCollection
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {U W M H L S x p R J : Fin n}

theorem withDomainCut (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Domain Δ (f ∘ α) (f W) (f M) (f L) S → Pf Δ .bot d) :
    Pf Γ .bot (max d (2*T)+200) := by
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
  have out : Pf Ξ .bot (max (d+2) T+1) := by
    apply (entryC.cut (go a 0 t)).enlarge _ le_rfl
    simp only [price,GraphKit.depth_rename,depth,Force.K]
    decide +kernel
  have h : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) out h (of_decide_eq_true rfl)) (by unfold T;omega)

theorem Domain.withImageCut (h : Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) L R T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (.mem (f R) (f S)) 0 → Pf Δ (entry (f (α 5)) (f R) J) 0 →
        Pf Δ (named (targetSite (f ∘ α)) J) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (4*T)+200) := by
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
  have out : Pf Θ .bot (max (d+2) (T+709)+1) := by
    apply (l'.cut b).enlarge _ le_rfl
    simp only [price,A,named,depth,Force.K]
    decide +kernel
  have r := yes.exE (q:=.bot) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  apply ((h.old l).cut r).enlarge _ (by unfold T; omega)
  simp only [price,depth,Force.K]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedCuts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative
section




/-! # Choosing an old representative and its image

A witness to membership in the fifth power gives a literal child in
the old domain. Keep its equality to the original name and force the
graph entry at that original name, so both are available after the
next refinement.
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

structure Representative (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S J p a x b : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) x) T
  image : Pf Γ (named (targetSite α) b) T
  old : Pf Γ (.mem x S) T
  link : Pf Γ (entry (α 5) x b) T
  same : Pf Γ (eqAt (targetSite α) p a x) 512
  row : Pf Γ (tr (targetSite α) p (three J a b) (entry 0 1 2)) (301*T)

theorem Representative.map (z : Representative Γ α S J p a x b) (i : Force.extend f Γ Δ) :
    Representative Δ (f ∘ α) (f S) (f J) (f p) (f a) (f x) (f b) := by
  have row := carryTr i z.row
  rw [SetArithmetic.three_map] at row
  exact ⟨carry i z.live,carry i z.image,carry i z.old,carry i z.link,carryEq i z.same,row⟩

private theorem atChild (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nx : Pf Γ (named (targetSite α) x) T)
    (sx : Pf Γ (.mem x S) 0) (xb : Pf Γ (entry (α 5) x b) 0)
    (nb : Pf Γ (named (targetSite α) b) 0)
    (ax : Pf Γ (eqAt (targetSite α) p a x) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p x (t 5)) 512) :
    Representative Γ α S (ρ 5) p a x b := by
  have A := Listing.basis c.frame.head.origin
  have mem := Decide.childMember A vp act
  have row := c.graph.row (Force.sameContext Γ) p x b (pad vp (by decide)) pin
    (pad sx (by decide)) nx (pad nb (by decide)) (pad xb (by decide)) (pad mem (by decide))
  have r := Collection.relate A vp (pad c.graph.live (by decide)) (pad na (by decide))
    (pad nb (by decide)) (pad c.graph.live (by decide)) nx
    (pad (Force.ap (A.here.refl p (ρ 5)) vp) (by decide)) (pad ax (by decide))
  have moved := Collection.changeSlots (P:=entry 0 1 2) A vp r.flip (by decide +kernel) row
  exact ⟨nx,pad nb (by decide),pad sx (by decide),pad xb (by decide),ax,pad moved (by decide)⟩

theorem TraceFrame.withRepresentative (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) (2*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (mem : Pf Γ (memAt (targetSite α) q a (t 5)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x b, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) r (f q)) 512 →
      Representative Δ (f ∘ α) (f S) (f (ρ 5)) r (f a) x b → Pf Δ .bot d) :
    Pf Γ .bot (max d (60*T) + 400) := by
  have A := Listing.basis c.frame.head.origin
  have self := Force.self A.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=max d (60*T)+200) mem (pad vq (by decide)) self ?_)
    (by unfold T; omega)
  intro m Δ f i r x vr rq act ax
  let now := c.map i
  have old := (now.frame.head.chain.inside 5).child now.dom.data act
  have rp := Collection.nextEdge (Listing.basis now.frame.head.origin) (carryValid i vq) vr
    now.frame.ready.live rq (carryEdge i pin)
  refine pad (now.dom.withImageCut (R:=x) (d:=d) now.frame.head.origin
    ⟨pad old.low (by decide),pad old.live (by decide)⟩ ?_) (by unfold T; omega)
  intro l Ξ k e b sx xb nb
  let ie := comp i e
  have v := carryValid e vr
  exact go ie (k r) (k x) b v (carryEdge e rq)
    (atChild (c.map ie) v (pad (carryEdge e rp) (by decide)) (carry ie na)
      (pad (old.map e).live (by decide)) sx xb nb (carryEq e ax) (carryActive e act))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRank
section



/-! # The domain and graph fit in the fifth power of the ordinal

Work with the arguments A,D,g,ℓ,T₁,...,T₅. A is any subset of D.
All entries of a map g from A into ℓ have both coordinates in T₁.
Only the last clause of mapOn is needed to bound the graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Q5Bounds.Theory (transitiveFormula)
open Superhuge (both subset mapOn)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw Nested.first Nested.step
  from Hub.CodeSiteMeasureGraphTwice
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x u v z a l g r : Fin n}
namespace Fifth
open Measure (Pr take pad ap specialize)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Checked.Card.power Checked.Card.includeSub Checked.Card.pairIn
  from Hub.ForcingSignedForward

private theorem raise (h : Pr Γ (subset u v) d) (m : Pr Γ (.mem x u) e) :
    Pr Γ (.mem x v) (max d e+3) := by
  exact pad (ap (specialize h x (of_decide_eq_true rfl)) m) (by omega)

private theorem row (h : Env Γ) (l₁ : Pr Γ (Nested.pw u v) 0) (l₂ : Pr Γ (Nested.pw v r) 0)
    (ia : Pr Γ (subset a u) 27) (il : Pr Γ (subset l u) 40)
    (occ : Pr Γ (ex (ex (recordF z a l))) 80) : Pr Γ (.mem z r) 612 := by
  let body := recordF z a l
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} {b : Nat} (p : Pr Γ P b) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) b :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (Nested.pw u.succ.succ v.succ.succ) 0 := lift l₁
  have hi : Pr Θ (Nested.pw v.succ.succ r.succ.succ) 0 := lift l₂
  have ax : Pr Θ (subset a.succ.succ u.succ.succ) 27 := lift ia
  have ly : Pr Θ (subset l.succ.succ u.succ.succ) 40 := lift il
  have raw : Pr Θ (recordF z a l) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have left := raise ax (raw.left (of_decide_eq_true rfl))
  have right := raise ly (rest.left (of_decide_eq_true rfl))
  have result := Checked.Card.pairIn (u:=u.succ.succ) (v:=v.succ.succ) (t:=r.succ.succ)
    E lo hi (pad left (by decide)) (pad right (by decide)) (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ r.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact occ.exE (q:=.mem z r) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

def basic : List (HF.Formula 9) :=
  [subset 0 1, rename (two 5 1) covers, transitiveFormula 3,
   Nested.pw 3 4, Nested.pw 4 5, Nested.pw 5 6, Nested.pw 6 7, Nested.pw 7 8]

def more : List (HF.Formula 9) :=
  [mapOn 2 0 3, closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,
    closed 9 Order.eqMem]

theorem sizes : ∀ q ∈ basic, depth q ≤ 2^220 := by
  simp only [basic,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem allSizes : ∀ q ∈ basic ++ more, depth q ≤ 2^220 := by
  intro q h
  rcases List.mem_append.mp h with l|r
  · exact sizes q l
  have t : ∀ p ∈ more, depth p ≤ 2^220 := by
    simp only [more,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide +kernel
  exact t q r

private theorem inside : Pr basic (.mem 0 5) 3 := by
  have a : Pr basic (subset 0 1) 0 := take List.mem_cons_self
  have c : Pr basic (.all (.imp (subset 0 2) (.mem 0 6))) 0 := take (.tail _ List.mem_cons_self)
  exact ap (specialize c 0 (by decide +kernel)) a

private theorem start : Pr basic (subset 3 4) 40 :=
  Nested.first (take (List.get_mem basic (2 : Fin 8))) (take (List.get_mem basic (3 : Fin 8)))

private theorem nested :
    Pr basic (subset 5 6) 136 ∧ Pr basic (subset 6 7) 184 ∧ Pr basic (subset 7 8) 232 := by
  have p₁ : Pr basic (Nested.pw 3 4) 0 := take (List.get_mem basic (3 : Fin 8))
  have p₂ : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have p₃ : Pr basic (Nested.pw 5 6) 0 := take (List.get_mem basic (5 : Fin 8))
  have p₄ : Pr basic (Nested.pw 6 7) 0 := take (List.get_mem basic (6 : Fin 8))
  have p₅ : Pr basic (Nested.pw 7 8) 0 := take (List.get_mem basic (7 : Fin 8))
  have a := Nested.step p₁ p₂ start
  have b := Nested.step p₂ p₃ a
  have c := Nested.step p₃ p₄ b
  exact ⟨b,c,Nested.step p₄ p₅ c⟩

theorem boundSet : Pr basic (.mem 0 8) 235 := by
  obtain ⟨a,b,c⟩ := nested
  exact raise c (raise b (raise a inside))

private theorem low : Pr basic (subset 0 4) 27 := by
  have p : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have h : Pr basic (both (.mem 0 5) (subset 0 4)) 2 := specialize p 0 (by decide +kernel)
  exact ap (h.left (by decide +kernel)) inside

theorem boundMap : Pr (basic ++ more) (.mem 2 8) 700 := by
  let Θ := basic ++ more
  have E : Env Θ :=
    ⟨List.mem_append_right _ (List.get_mem more (1 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (2 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (3 : Fin 5)),
     List.mem_append_right _ (List.get_mem more (4 : Fin 5))⟩
  have lift {P : HF.Formula 9} {b : Nat} (h : Pr basic P b) : Pr Θ P b :=
    h.weaken fun _ m => List.mem_append_left _ m
  have fn : Pr Θ (mapOn 2 0 3) 0 := take (List.mem_append_right _ List.mem_cons_self)
  unfold mapOn at fn
  have rows : Pr Θ (.all (.imp (.mem 0 3) (ex (ex (recordF 0 1 4))))) 48 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let hit := HF.Formula.mem (0 : Fin 10) 3
  let Δ := hit :: Θ.map (rename Fin.succ)
  have next {P : HF.Formula 9} {b : Nat} (h : Pr basic P b) :
      Pr Δ (rename Fin.succ P) b := Order.AtRank.extra hit ((lift h).subst Fin.succ)
  have raw : Pr Δ (ex (ex (recordF 0 1 4))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have p₂ : Pr basic (Nested.pw 4 5) 0 := take (List.get_mem basic (4 : Fin 8))
  have p₃ : Pr basic (Nested.pw 5 6) 0 := take (List.get_mem basic (5 : Fin 8))
  have p₄ : Pr basic (Nested.pw 6 7) 0 := take (List.get_mem basic (6 : Fin 8))
  have part : Pr Δ (.mem 0 7) 612 :=
    row (u:=5) (v:=6) (r:=7) (a:=1) (l:=4) (z:=0)
      (E.next hit) (next p₂) (next p₃) (next low) (next start) raw
  have sub : Pr Θ (subset 2 6) 618 := part.impI.allI.enlarge (by decide) le_rfl
  have mem := Checked.Card.includeSub (u:=6) (v:=7) (lift p₄) sub
  exact pad (raise (lift nested.2.2) mem) (by decide)

end Fifth
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphMatch
section



/-! # Reading both coordinates of a forced graph row

The pairs may have different names. Rewrite the ordered-pair formula
across the equality of the names, then use the measure-rank decoding
lemma on the two presentations of the same pair.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad named)
open Atoms.EqLogic (eqAt)
open private Force.trRename from Hub.CodeSiteTagRank
open private closedAt from Hub.ForcingMeasureSimplify

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q x y a b t z : Fin n}

namespace PairMatch
private def tests : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl, closed 6 Order.eqSymm, closed 6 Order.eqTrans, closed 6 Order.eqMem,
    VonNeumannArithmetic.ordered 0 1 4,VonNeumannArithmetic.ordered 2 3 5,.eq 4 5]

private theorem small : ∀ P ∈ tests, depth P ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem agree (E : Env tests) :
    Order.AtRank.Agree Measure.R tests (three 0 1 4) (three 0 1 5) 5 := by
  have u := Measure.pad (Env.refl E 0) (by decide : 2 ≤ 5)
  have v := Measure.pad (Env.refl E 1) (by decide : 2 ≤ 5)
  have h : Pr tests (.eq 4 5) 0 := take (List.get_mem tests (6 : Fin 7))
  exact Fin.cases ⟨u,u⟩ (Fin.cases ⟨v,v⟩ (fun _ => ⟨Measure.pad h (by decide),Env.symm E h⟩))

private theorem decode : Pr tests (.eq 0 2) 900 ∧ Pr tests (.eq 1 3) 900 := by
  have E : Env tests :=
    ⟨List.get_mem tests (0 : Fin 7),List.get_mem tests (1 : Fin 7),
     List.get_mem tests (2 : Fin 7),List.get_mem tests (3 : Fin 7)⟩
  have changePair : Pr tests (.imp (VonNeumannArithmetic.ordered 0 1 4) (VonNeumannArithmetic.ordered 0 1 5)) 297 :=
    Order.AtRank.congr E (VonNeumannArithmetic.ordered (0 : Fin 3) 1 2) (by decide +kernel)
      (three 0 1 4) (three 0 1 5) (agree E) (by decide)
  have h := ap changePair (take (d:=0) (List.get_mem tests (4 : Fin 7)))
  obtain ⟨l,r⟩ := Env.injective (x:=0) (y:=1) (u:=2) (v:=3) (w:=5)
    (Env.push E (VonNeumannArithmetic.ordered 0 1 5)) List.mem_cons_self (.tail _ (List.get_mem tests (5 : Fin 7)))
  exact ⟨Measure.pad (l.inlineProof h) (by decide),Measure.pad (r.inlineProof h) (by decide)⟩

private theorem atom {k : Nat} (σ : Fin k → Fin n) (i j : Fin k) :
    tr w q σ (.eq i j) = eqAt w q (σ i) (σ j) := rfl

end PairMatch

attribute [local irreducible] Force.tr eqAt
open PairMatch

theorem matchPair (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w q) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (nt : Pf Γ (named w t) T) (nz : Pf Γ (named w z) T)
    (left : Pf Γ (tr w q (three x y t) (VonNeumannArithmetic.ordered 0 1 2)) (15*T))
    (right : Pf Γ (tr w q (three a b z) (VonNeumannArithmetic.ordered 0 1 2)) (15*T))
    (same : Pf Γ (eqAt w q t z) (15*T)) :
    Pf Γ (eqAt w q x a) (45*T) ∧ Pf Γ (eqAt w q y b) (45*T) := by
  let σ : Fin 6 → Fin n := Fin.cases x (Fin.cases y (Fin.cases a (three b t z)))
  have vp := pad v (show 512 ≤ T by decide)
  have env : Bundle.Ready Γ w q σ PairMatch.tests (15*T) := by
    refine ⟨⟨fun P m => ?_⟩,vp,Fin.cases nx (Fin.cases ny (Fin.cases na
      (Fin.cases nb (Fin.cases nt (fun _ => nz)))))⟩
    simp only [PairMatch.tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pad (closedAt (ForcedUnique.refl A vp)) (by decide)
    · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
    · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
    · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
    · rw [show VonNeumannArithmetic.ordered (0 : Fin 6) 1 4 = rename (three 0 1 4) (VonNeumannArithmetic.ordered 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show VonNeumannArithmetic.ordered (2 : Fin 6) 3 5 = rename (three 2 3 5) (VonNeumannArithmetic.ordered 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [PairMatch.atom]
      exact same
  have l := env.force PairMatch.decode.1 le_rfl PairMatch.small A.order (by decide)
  have r := env.force PairMatch.decode.2 le_rfl PairMatch.small A.order (by decide)
  rw [PairMatch.atom] at l r
  exact ⟨pad l (by decide),pad r (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionBounds
section




/-! # Forced rank bounds at the condition of the regression test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Q5Bounds.Theory (transitiveFormula)
open Superhuge (both subset mapOn)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw Nested.first Nested.step
  from Hub.CodeSiteMeasureGraphTwice
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x u v z a l g r : Fin n}
open Measure.Pinned (targetSite)
open Force (Pf T get pad comp named tr Bundle)
open Atoms.EqLogic (memAt)
open private Force.trRename from Hub.CodeSiteTagRank
open private Listing.basis from Hub.CodeSiteBuildRows
open private Checked.Card.above from Hub.CodeSiteMeasureGraphTwice
open private Listing.atomicAt from Hub.CodeSiteBuildRows
open private closedAt from Hub.ForcingMeasureSimplify
variable {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {W M L H q j D : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] tr memAt Force.checkAt

namespace Fifth

private def args (a D g : Fin n) (t : Fin 6 → Fin n) : Fin 9 → Fin n :=
  Fin.cases a (Fin.cases D (Fin.cases g t))

private theorem transitive (c : Frame ps Γ α W M L H t ρ j) (a g q : Fin n) :
    Pf Γ (tr (targetSite α) q (args a (ρ 4) g t) (transitiveFormula 3)) (52*T) := by
  let P := HF.Formula.mem (α 8) (α 9)
  have i := Force.addContext Γ P
  have o := Order.Compose.ordOfReg c.head.high.data.low.reg
  have l := Order.Compose.ordinalDown (Order.extra P o)
    (t:=α 8) (get (d:=0) List.mem_cons_self)
  have z := Checked.Card.transitiveAt (p:=q) (args a (ρ 4) g t) 3
    (comp c.head.origin i) (c.head.un.map i)
    (pad (Order.extra P c.head.right.live) (by decide))
    (pad (Order.extra P c.head.cl) (by decide)) (pad l (by decide))
  exact pad (z.inlineProof (Checked.Card.above c.head.origin c.head.un)) (by decide)

private theorem context (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T)) :
    Bundle.Ready Γ (targetSite α) q (args a (ρ 4) g t) basic (52*T) := by
  have rules : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  have v := pad vq (show 512 ≤ T by decide)
  have h := pad qp (show 512 ≤ T+5 by decide)
  let σ := args a (ρ 4) g t
  have power (i : Fin 5) :
      Pf Γ (tr (targetSite α) q σ
        (Nested.pw i.castSucc.succ.succ.succ i.succ.succ.succ.succ)) (52*T) := by
    rw [show Nested.pw i.castSucc.succ.succ.succ i.succ.succ.succ.succ =
      rename (three i.succ.succ.succ.succ i.castSucc.succ.succ.succ 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad (Force.down rules (by decide +kernel) c.ready.live v h (c.law i a))
      (by decide +kernel)
  refine ⟨⟨fun P hp => ?_⟩,v,Fin.cases (pad na (by decide)) (Fin.cases (c.ready.names 4)
    (Fin.cases (pad ng (by decide)) (fun k => pad (c.head.chain.inside k).live (by decide))))⟩
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show subset (0 : Fin 9) 1 = rename (two 0 1) (subset 0 1) from rfl,
      Force.trRename,SetArithmetic.two_map]
    exact pad sub (by decide)
  · rw [Force.trRename,SetArithmetic.two_map]
    exact pad (Force.down rules (by decide +kernel) c.ready.live v h c.domainCover)
      (by decide +kernel)
  · exact transitive c a g q
  · exact power 0
  · exact power 1
  · exact power 2
  · exact power 3
  · exact power 4

private theorem extra (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (3*T)) :
    Bundle Γ (targetSite α) q (args a (ρ 4) g t) more (52*T) := by
  have A := Listing.basis c.head.origin
  refine ⟨fun P i => ?_⟩
  simp only [more,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · rw [show mapOn (2 : Fin 9) 0 3 = rename (three 2 0 3) (mapOn 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    rw [← c.slot] at fn
    exact pad fn (by decide)
  · exact pad (closedAt (ForcedUnique.refl A (pad vq (by decide)))) (by decide)
  · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)

end Fifth

theorem Frame.subsetFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) q a (t 5)) (55*T) := by
  have b := Fifth.context c vq qp na na sub
  have r := b.force Fifth.boundSet le_rfl Fifth.sizes (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at r
  exact pad r (by decide)

theorem Frame.mapFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (3*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) q g (t 5)) (55*T) := by
  have b := Fifth.context c vq qp na ng sub
  have k : Bundle.Ready Γ (targetSite α) q (Fifth.args a (ρ 4) g t)
      (Fifth.basic ++ Fifth.more) (52*T) :=
    ⟨b.toBundle.append (Fifth.extra c vq fn),b.live,b.names⟩
  have r := k.force Fifth.boundMap le_rfl Fifth.allSizes (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at r
  exact pad r (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueRepresentative
section







/-! # Literal representatives of the selected domain

The domain is a subset of itself, hence belongs to the fifth power.
Refine to a literal active child and take its image under the ground
graph. Equality changes the argument in the trace entry and in the
domain law, while the ordinal image remains the one bounding the seed.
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

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

private theorem subsetSelf (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512) :
    Pf Γ (tr (targetSite α) q (two (ρ 4) (ρ 4)) (subset 0 1)) (3*T) := by
  let σ : Fin 1 → Fin n := fun _ => ρ 4
  have b : Bundle.Ready Γ (targetSite α) q σ [] (2*T) :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h)⟩,pad vq (by decide),fun _ => c.ready.names 4⟩
  have s : Measure.Pr [] (rename (two 0 0) (subset 0 1) : HF.Formula 1) 6 :=
    Measure.Seed.selfSub 0 []
  have a := b.force s le_rfl (by simp) (Listing.basis c.head.origin).order le_rfl
  rw [Force.trRename,SetArithmetic.two_map] at a
  exact pad a (by decide)

theorem Frame.domainFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512) :
    Pf Γ (memAt (targetSite α) q (ρ 4) (t 5)) (56*T) := by
  let P := named (targetSite α) (ρ 4)
  have i := Force.addContext Γ P
  have h := (c.map i).subsetFifth (a:=ρ 4) (Order.extra P vq) (Order.extra P qp)
    (get List.mem_cons_self) (Order.extra P (subsetSelf c vq))
  exact pad (h.inlineProof (c.ready.names 4)) (by decide)

open private Listing.atomicAt from Hub.CodeSiteBuildRows

private theorem TraceFrame.tracePair {m b θ : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (lt : Pf Γ (.mem θ (α 8)) 1024) (cm : Pf Γ (checkAt m θ) 0)
    (live : Inside Γ (targetSite α) L m 0) (ms : Pf Γ (.mem m S) T)
    (nb : Pf Γ (named (targetSite α) b) T) (arrow : Pf Γ (entry (α 5) m b) (21*T)) :
    Pf Γ (tr (targetSite α) (α 13) (two m (ρ 2)) (.mem 0 1)) (319*T) ∧
    Pf Γ (tr (targetSite α) (α 13) (two b u) (.mem 0 1)) (319*T) ∧
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 5) m b) (entry 0 1 2)) (319*T) := by
  have r := c.frame.head
  have e := r.origin
  have A := Listing.basis e
  have v := c.frame.ready.live
  have self := Force.self A.order v
  have n := pad live.live (show 0 ≤ T by decide)
  have old := pad (c.dom.old r.right) (show 0+0+2^115 ≤ T by decide)
  rw [c.frame.slot] at old
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  let σ := slots (ρ 0) m (ρ 2) j (ρ 6)
  have mem := Measure.Seed.Support.firstEdgeAtHead σ e col v lt cm c.frame.checks.2
  rw [Listing.atomicAt] at mem
  have mem' : Pf Γ (memAt (targetSite α) (α 13) m (t 0)) (2*T) := by
    rw [c.frame.slot]; exact pad mem (by decide)
  have fifth : Pf Γ (memAt (targetSite α) (α 13) m (t 5)) (54*T) := by
    let B := Force.valid (targetSite α) (α 13)
    have i := Force.addContext Γ B
    have yes := (r.map i).memberLast (p:=α 13) (a:=m) (get List.mem_cons_self)
      (pad (Order.extra B self) (by decide)) (Order.extra B n) (Order.extra B mem')
    exact pad (yes.inlineProof v) (by decide)
  let P := entry (α 5) m b
  have i := Force.addContext Γ P
  have l : Pf (P::Γ) P T := get List.mem_cons_self
  have row := c.graph.row i (α 13) m b (Order.extra P v)
    (pad (Order.extra P self) (by decide)) (Order.extra P ms) (Order.extra P n)
    (Order.extra P nb) l (pad (Order.extra P fifth) (by decide))
  have val := c.atom.mem i (α 13) m (ρ 2) b u (Order.extra P v)
    (pad (Order.extra P self) (by decide)) (Order.extra P ms) (Order.extra P old) l
    (pad (Order.extra P c.link) (by decide)) (pad (Order.extra P mem) (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [Listing.atomicAt]
    exact pad mem (by decide)
  · rw [Listing.atomicAt]
    exact pad (val.inlineProof arrow) (by decide)
  · have sz := lowTr (a:=entry (0 : Fin 3) 1 2) (targetSite (id ∘ α))
      (α 13) (three (id (ρ 5)) m b) (by decide +kernel)
    apply (arrow.cut row).enlarge _ (by decide)
    have h : depth (entry (α 5) m b) = 24 := rfl
    simp only [price,Force.K,depth]
    omega

theorem TraceFrame.pointed {m b θ τ : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (nm : Inside Γ (targetSite α) L m 0) (nb : Inside Γ (targetSite α) L b 0)
    (lt : Pf Γ (.mem θ (α 8)) 1024) (ut : Pf Γ (.mem τ (α 8)) 1024)
    (cm : Pf Γ (checkAt m θ) 0) (cb : Pf Γ (checkAt b τ) 0)
    (ms : Pf Γ (.mem m S) T) (bs : Pf Γ (.mem b S) T)
    (ab : Pf Γ (entry (α 5) m b) (21*T)) (bc : Pf Γ (entry (α 5) b (ρ 2)) (21*T)) :
    Pf Γ (tr (targetSite α) (α 13) (two (ρ 6) m) (Two.orderType 0 1)) (320*T+5) := by
  have x := pad nm.live (show 0 ≤ T by decide)
  have y := pad nb.live (show 0 ≤ T by decide)
  obtain ⟨il,yu,row₁⟩ := c.tracePair lt cm nm ms y ab
  obtain ⟨yl,lu,row₂⟩ := c.tracePair ut cb nb bs (c.frame.ready.names 2) bc
  exact pad (c.witness.points (Force.sameContext Γ) m b x y il yl yu lu row₁ row₂) (by decide)

theorem TraceFrame.denseImages (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) : DenseImages Γ (targetSite α) (α 13) ρ := by
  intro m Δ f i q vq qp go
  let P := named (targetSite (f ∘ α)) (f (ρ 4))
  have l := Force.addContext Δ P
  have z := c.map i
  have short : Pf (P::Δ) P 512 := get List.mem_cons_self
  have bad : Pf (P::Δ) .bot (320*T+11500) := by
    have pin := Order.extra P qp
    have v := Order.extra P vq
    refine pad ((z.map l).withRepresentative (a:=f (ρ 4)) (d:=320*T+11005)
      v (pad pin (by decide)) short (pad (Order.extra P (z.frame.domainFifth vq qp)) (by decide))
      ?_) (by decide)
    intro r Ξ g h p x y vp pq rep
    have e := comp l h
    have now := z.map e
    have A := Listing.basis now.frame.head.origin
    have vp' := pad vp (show 512 ≤ T by decide)
    have pq' := pad pq (show 512 ≤ T by decide)
    have live := now.frame.ready.live
    have link := Force.join A.order live (pad (carryValid e vq) (by decide))
      vp' pq' (pad (carryEdge e qp) (by decide))
    obtain ⟨m,b,θ,τ,nm,nb,lt,ut,cm,cb,ms,bs,km,ab,bc⟩ := now.checkPair a
    have law := now.send a vp link rep.live rep.old rep.link rep.same km
    have ot := Force.down A.order (by decide +kernel) live vp' link (now.pointed nm nb lt ut cm cb ms bs ab bc)
    have sub := Force.down A.order (by decide +kernel) live vp' link now.witness.bound
    exact go e p y (g (f u)) vp' pq' ⟨rep.image,pad now.live (by decide),
      pad rep.row (by decide),⟨m,pad nm.live (by decide),pad law (by decide),
        pad ot (by decide +kernel)⟩,pad sub (by decide +kernel)⟩
  apply ((z.frame.ready.names 4).cut bad).enlarge _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueRepresentative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionGuard
section


/-! # Opening all four regression hypotheses at one condition

Use one counterexample to the curried statement, so that downward
transport is only needed from the condition where all its hypotheses
hold to the refinement where the two image witnesses are read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

namespace Regression

-- The two fresh slots are g and A, followed by the original seven.
def bad : HF.Formula 9 :=
  andF (andF (subset 1 6) (mapOn 0 1 4)) (andF (regressiveAt 1 0)
    (andF (hit 7 8 1) (notF (seedValue 7 8 0))))

def claim : HF.Formula 9 :=
  .imp (subset 1 6) (.imp (mapOn 0 1 4)
    (.imp (regressiveAt 1 0) (.imp (hit 7 8 1) (seedValue 7 8 0))))

private theorem fromDenial : Pr [notF bad] claim 128 := by
  let Γ : List (HF.Formula 9) :=
    [notF (seedValue 7 8 0),hit 7 8 1,regressiveAt 1 0,mapOn 0 1 4,subset 1 6,notF bad]
  have n : Pr Γ (notF (seedValue 7 8 0)) 0 := take List.mem_cons_self
  have h : Pr Γ (hit 7 8 1) 0 := take (List.get_mem Γ (1 : Fin 6))
  have r : Pr Γ (regressiveAt 1 0) 0 := take (List.get_mem Γ (2 : Fin 6))
  have m : Pr Γ (mapOn 0 1 4) 0 := take (List.get_mem Γ (3 : Fin 6))
  have a : Pr Γ (subset 1 6) 0 := take (List.get_mem Γ (4 : Fin 6))
  have no : Pr Γ (notF bad) 0 := take (List.get_mem Γ (5 : Fin 6))
  have x := a.andI m (by decide +kernel)
  have y := r.andI (h.andI n (by decide +kernel)) (by decide +kernel)
  have fail := ap no (x.andI y (by decide +kernel))
  exact fail.impI.classical.impI.impI.impI.impI.enlarge (by decide +kernel) (by decide)

theorem fromDenialAt {σ : Fin 9 → Fin n}
    (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (live : ∀ i, Pf Γ (named w (σ i)) T)
    (denial : Pf Γ (tr w p σ (notF bad)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p σ claim) (h+2560) := by
  have env : Bundle.Ready Γ w p σ [notF bad] h :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact denial⟩,v,live⟩
  exact env.force fromDenial le_rfl
    (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws room

theorem parts {σ : Fin 9 → Fin n} (laws : Force.Laws Γ w)
    (v : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (named w (σ i)) T)
    (badAt : Pf Γ (tr w p σ bad) 512) :
    Pf Γ (tr w p (two (σ 1) (σ 6)) (subset 0 1)) (3*T) ∧
    Pf Γ (tr w p (three (σ 0) (σ 1) (σ 4)) (mapOn 0 1 2)) (3*T) ∧
    Pf Γ (tr w p (two (σ 1) (σ 0)) (regressiveAt 0 1)) (3*T) ∧
    Pf Γ (tr w p (three (σ 7) (σ 8) (σ 1)) (hit 0 1 2)) (3*T) ∧
    Pf Γ (tr w p (three (σ 7) (σ 8) (σ 0)) (notF (seedValue 0 1 2))) (3*T) := by
  have env : Bundle.Ready Γ w p σ [bad] (2*T) := by
    refine ⟨⟨fun _ i => ?_⟩,v,live⟩
    obtain rfl := List.mem_singleton.mp i
    exact pad badAt (by decide)
  have grab {u : HF.Formula 9} {d : Nat} (a : Pr [bad] u d) (small : d ≤ 72) :
      Pf Γ (tr w p σ u) (3*T) := by
    exact pad (env.force (Measure.pad a small) le_rfl
      (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws le_rfl) (by decide)
  have t : Pr [bad] bad 0 := take List.mem_cons_self
  unfold bad at t
  have l := t.left (by decide +kernel)
  have r := t.right (by decide +kernel)
  have z := r.right (by decide +kernel)
  have ad := grab (l.left (by decide +kernel)) (by decide)
  have gm := grab (l.right (by decide +kernel)) (by decide)
  have rg := grab (r.left (by decide +kernel)) (by decide)
  have yes := grab (z.left (by decide +kernel)) (by decide)
  have no := grab (z.right (by decide +kernel)) (by decide)
  rw [show subset (1 : Fin 9) 6 = rename (two 1 6) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at ad
  rw [show mapOn (0 : Fin 9) 1 4 = rename (three 0 1 4) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at gm
  rw [show regressiveAt (1 : Fin 9) 0 = rename (two 1 0) (regressiveAt 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at rg
  rw [show hit (7 : Fin 9) 8 1 = rename (three 7 8 1) (hit 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at yes
  rw [show notF (seedValue (7 : Fin 9) 8 0) =
    rename (three 7 8 0) (notF (seedValue 0 1 2)) from rfl,
    Force.trRename,SetArithmetic.three_map] at no
  exact ⟨ad,gm,rg,yes,no⟩

end Regression
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionGuard
