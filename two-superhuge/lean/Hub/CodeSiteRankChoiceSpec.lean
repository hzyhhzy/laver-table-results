import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeGroundReflection
import Hub.CodeSiteRankPowerEntry
import Hub.CodeSiteRankPairLive
import Hub.CodeJointMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSpec
section




/-! # A selector for one listed family

Only two local properties of the selector name are required. For each
active two-edge path in the family, a refinement activates a selected
point belonging to that row. At a single condition, two active points
of the selector belonging to that row must agree if members of the
family are disjoint there. Both clauses refer to the very same name.
The name is fixed before the disjointness or nonemptiness tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

namespace Transversal
variable {A B C X Y Z : Fin n}

def full : HF.Formula 2 := .all (.imp (.mem 0 2) (.imp (.mem 0 1) (Core.inside 2 (.mem 0 1))))
def dis : HF.Formula 2 := .all (.imp (.mem 0 2) (.imp (.mem 0 1)
  (.all (.imp (.mem 0 3) (.imp (.mem 0 2)
  (.all (.imp (.mem 0 4) (.imp (.mem 0 2) (.imp (.mem 0 1) (.eq 2 1))))))))))
def alone : HF.Formula 5 :=
  .all (.imp (.mem 0 5) (.imp (.mem 0 2) (.imp (.mem 0 3) (.eq 0 1))))
def point : HF.Formula 5 := andF (.mem 0 1) (andF (.mem 0 2) alone)
def meets : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.imp (.mem 0 2) (Core.inside 3 point)))

theorem form : closedAt WholenessProof.choiceFormula =
    .all (.imp (.mem 0 1) (.imp full (.imp dis (Core.inside 1 meets)))) := rfl

/-- This is the only use of the disjointness hypothesis. -/
def Separate (Γ : List (HF.Formula n)) (w : Site n) (L B p : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y z, Inside Δ (w.map f) (f L) x (2^243) → Inside Δ (w.map f) (f L) y (2^243) →
    Inside Δ (w.map f) (f L) z (2^243) →
    Pf Δ (memAt (w.map f) (f p) x (f B)) (2^247) → Pf Δ (memAt (w.map f) (f p) y (f B)) (2^247) →
    Pf Δ (memAt (w.map f) (f p) z x) (2^247) → Pf Δ (memAt (w.map f) (f p) z y) (2^247) →
    Pf Δ (eqAt (w.map f) (f p) x y) (2^248)

structure Picks (Γ : List (HF.Formula n)) (w : Site n) (L B C : Fin n) : Prop where
  hit : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x t, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^246) →
    Pf Δ (Atoms.EqLogic.active (w.map f) p t x) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l},
      Force.extend g Δ Ξ → ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
      Pf Ξ (Force.edge (w.map (g ∘ f)) q (g p)) 512 →
      Inside Ξ (w.map (g ∘ f)) (g (f L)) y (2^243) →
      Pf Ξ (memAt (w.map (g ∘ f)) q y (g x)) (2^246) →
      Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) q y (g (f C))) 512 →
      Pf Ξ .bot d) → Pf Δ .bot (d+2^249)
  compare : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y z, Pf Δ (Force.valid (w.map f) p) 512 → Separate Δ (w.map f) (f L) (f B) p →
      Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^247) →
      Pf Δ (memAt (w.map f) p y x) (2^247) → Pf Δ (Atoms.EqLogic.active (w.map f) p y (f C)) (2^247) →
      Pf Δ (memAt (w.map f) p z x) (2^247) → Pf Δ (Atoms.EqLogic.active (w.map f) p z (f C)) 512 →
      Pf Δ (eqAt (w.map f) p z y) (2^249)

theorem Picks.map (s : Picks Γ w L B C) (i : Force.extend f Γ Δ) :
    Picks Δ (w.map f) (f L) (f B) (f C) :=
  ⟨fun j => s.hit (comp i j),fun j => s.compare (comp i j)⟩

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ B,
    Inside Γ (targetSite α) (α 12) B (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ C,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) C (2^243) →
      Picks Δ (targetSite (f ∘ α)) (f (α 12)) (f B) C →
      Pf Δ .bot (2^251)) → Pf Γ .bot (2^251+2^250)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSpec

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceState
section


/-! # The hypotheses at a common condition

A and B need only be forced equal. All family assumptions about A descend
to any refinement. At the time we compare two selector entries, transport
the two memberships in B back to A, then specialize disjointness there.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

namespace Transversal
variable {A B C X Y Z : Fin n}

/-- Two consequences of the retained listing. -/
structure Access (Γ : List (HF.Formula n)) (w : Site n) (L U B : Fin n) : Prop where
  live : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) 512 → Inside Δ (w.map f) (f L) x (2^243) →
      Pf Δ (memAt (w.map f) p x (f U)) (2^247)
  child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) 512 → Inside Δ (w.map f) (f L) x (2^243)

theorem Access.map (a : Access Γ w L U B) (i : Force.extend f Γ Δ) :
    Access Δ (w.map f) (f L) (f U) (f B) :=
  ⟨fun j => a.live (comp i j),fun j => a.child (comp i j)⟩

theorem accessOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (a : Inside Γ (targetSite α) (α 12) B (57+2^120)) :
    Access Γ (targetSite α) (α 12) U B := by
  constructor
  · intro m Δ f i p x v k
    exact pad ((u.map i).force (comp e i) k v) (by decide)
  · intro m Δ f i p x j
    have k := (a.map i).child (u.map i).data j
    exact ⟨pad k.low (by decide),pad k.live (by decide)⟩

theorem lowerActive (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) 512)
    (h : Pf Γ (Atoms.EqLogic.active w p x y) d) :
    Pf Γ (Atoms.EqLogic.active w t x y) (d+2^240) := by
  have i := Force.addContext Γ (Atoms.EqLogic.active w p x y)
  have r := Force.active_down (x:=x) (y:=y) (o.map i) (carryValid i vp)
    (carryValid i vt) (pad (carryEdge i e) (by decide)) (get List.mem_cons_self)
  exact r.inlineProof h

structure State (Γ : List (HF.Formula n)) (w : Site n) (L U A B C p : Fin n) (d : Nat) : Prop where
  data : Foundation.Data Γ w
  ord : Force.Preorder Γ w
  live : Access Γ w L U B
  rows : Picks Γ w L B C
  vp : Pf Γ (Force.valid w p) 512
  eq : Pf Γ (eqAt w p A B) d
  ne : Pf Γ (tr w p (two A U) full) d
  sep : Pf Γ (tr w p (two A U) dis) d
  high : T ≤ d

theorem State.map (h : State Γ w L U A B C p d) (i : Force.extend f Γ Δ) :
    State Δ (w.map f) (f L) (f U) (f A) (f B) (f C) (f p) d := by
  have n := carryTr i h.ne
  have s := carryTr i h.sep
  rw [SetArithmetic.two_map] at n s
  exact ⟨h.data.map i,h.ord.map i,h.live.map i,h.rows.map i,carryValid i h.vp,
    carryEq i h.eq,n,s,h.high⟩

theorem State.next (h : State Γ w L U A B C p d) (i : Force.extend f Γ Δ)
    (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (e : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    State Δ (w.map f) (f L) (f U) (f A) (f B) (f C) t (d+1000) := by
  have u := h.map i
  have eq := u.data.lowerEq u.vp vt e u.eq
  have n := Force.down u.data.order (of_decide_eq_true rfl) (pad u.vp (by decide))
    (pad vt (by decide)) (pad e (by decide)) u.ne
  have s := Force.down u.data.order (of_decide_eq_true rfl) (pad u.vp (by decide))
    (pad vt (by decide)) (pad e (by decide)) u.sep
  have a := h.high
  have b : depth full ≤ 50 := by decide
  have c : depth dis ≤ 50 := by decide
  exact ⟨u.data,u.ord,u.live,u.rows,vt,pad eq (by unfold T at *; omega),
    pad n (by omega),pad s (by omega),by omega⟩

theorem opposite (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p x y) d) : Pf Γ (eqAt w p y x) (d+T) := by
  have i := Force.addContext Γ (eqAt w p x y)
  have s := (a.map i).symmetry (x:=x) (y:=y) (carryValid i v) (get List.mem_cons_self)
  exact s.inlineProof h

/-- Application at the current condition, for a membership antecedent. -/
theorem useAt {l h' : Nat} {σ : Fin l → Fin n} {P : HF.Formula l} {i j : Fin l}
    (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr w p σ (.imp (.mem i j) P)) d) (sm : depth P ≤ 1000)
    (b : Pf Γ (memAt w p (σ i) (σ j)) h') :
    Pf Γ (tr w p σ P) (max d (max (T+1) h')+5) := by
  have l := Force.self a.order (pad v (by decide))
  exact Force.mp (by simp only [depth]; unfold Force.B; omega) h
    (pad v (by unfold T; omega)) (pad l (by omega)) (pad b (by omega))

theorem State.separate (h : State Γ w L U A B C p d) (sm : d ≤ 2^246) :
    Separate Γ w L B p := by
  intro m Δ f i x y z nx ny nz xb yb zx zy
  have r := h.map i
  have eq := opposite r.data r.vp (pad r.eq sm)
  have xa := Decide.transport r.data r.vp (ap (r.data.here.refl _ x) r.vp) eq xb
  have ya := Decide.transport r.data r.vp (ap (r.data.here.refl _ y) r.vp) eq yb
  have g := pad r.sep sm
  unfold dis at g
  have x0 := Force.allE (of_decide_eq_true rfl) g nx.live
  have x1 := useAt r.data r.vp x0 (by decide) (h.live.live i _ _ r.vp nx)
  have x2 := useAt r.data r.vp x1 (by decide) xa
  have y0 := Force.allE (of_decide_eq_true rfl) x2 ny.live
  have y1 := useAt r.data r.vp y0 (by decide) (h.live.live i _ _ r.vp ny)
  have y2 := useAt r.data r.vp y1 (by decide) ya
  have z0 := Force.allE (of_decide_eq_true rfl) y2 nz.live
  have z1 := useAt r.data r.vp z0 (by decide) (h.live.live i _ _ r.vp nz)
  have z2 := useAt r.data r.vp z1 (by decide) zx
  have z3 := useAt r.data r.vp z2 (by decide) zy
  exact pad z3 (by decide)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceState

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceUnique
section


/-! # Uniqueness against an arbitrary forced member

The chosen point is active in the selector, while the competitor is
only forced to be a member. Open its membership on a refinement, use
the resulting active row for comparison, and return to the original
name by transitivity. Atomic regularity then gives forced equality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

namespace Transversal
variable {A B C X Y Z : Fin n}

variable {e : Nat}

structure Chosen (Γ : List (HF.Formula n)) (w : Site n) (L U A B C p x X y : Fin n) (d e : Nat) :
    Prop where
  ctx : State Γ w L U A B C p d
  act : Pf Γ (Atoms.EqLogic.active w p X B) e
  eq : Pf Γ (eqAt w p x X) e
  mem : Pf Γ (memAt w p y X) e
  pick : Pf Γ (Atoms.EqLogic.active w p y C) e
  high : T ≤ e

theorem Chosen.next (h : Chosen Γ w L U A B C p x X y d e)
    (i : Force.extend f Γ Δ) (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (l : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    Chosen Δ (w.map f) (f L) (f U) (f A) (f B) (f C) t (f x) (f X) (f y)
      (d+1000) (e+2^241) := by
  have k := h.ctx.next i t vt l
  have a := h.high
  have u := carryValid i h.ctx.vp
  exact ⟨k,pad (lowerActive k.ord u vt l (carryActive i h.act)) (by omega),
    pad (k.data.lowerEq u vt l (carryEq i h.eq)) (by unfold T at *;omega),
    pad (lower k.data u vt l (carryMem i h.mem)) (by unfold T at *;omega),
    pad (lowerActive k.ord u vt l (carryActive i h.pick)) (by omega),by omega⟩

theorem Chosen.equal (h : Chosen Γ w L U A B C p x X y d e)
    (sm : d ≤ 2^245+40000) (cap : e ≤ 2^246+2^245)
    (zx : Pf Γ (memAt w p z x) (T+4)) (zc : Pf Γ (memAt w p z C) 512) :
    Pf Γ (eqAt w p z y) (2^249+400) := by
  refine pad (Decide.regular (σ:=two z y) (d:=2^249+300) h.ctx.data h.ctx.vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [SetArithmetic.two_map] at no
  have h' := h.next i t vt tp
  have a := lower h'.ctx.data (carryValid i h.ctx.vp) vt tp (carryMem i zx)
  refine pad (Foundation.witness (k:=2^249+100) (carryMem i zc) vt tp ?_) (by decide)
  intro k Θ g j s r vs st rc zr
  have b := h'.next j s vs st
  have l := b.ctx
  have zX := lower l.data (carryValid j vt) vs st (carryMem j a)
  have rr := Decide.transport l.data vs zr b.eq zX
  have u := Force.sameContext Θ
  have ry : Pf Θ (eqAt ((w.map f).map g) s r (g (f y))) (2^249) :=
    l.rows.compare u s (g (f X)) (g (f y)) r vs (l.separate (by omega)) (pad b.act (by omega))
      (pad b.mem (by omega)) (pad b.pick (by omega)) (pad rr (by unfold T;omega)) rc
  have eq := ap (ap (ap (l.data.here.trans s (g (f z)) r (g (f y))) vs) zr) ry
  exact pad (denyEq vs st (carryNotEq (x:=f z) (y:=f y) j no) eq) (by decide)

theorem Chosen.alone (σ : Fin 5 → Fin n)
    (h : Chosen Γ w L U A B (σ 2) p (σ 1) X (σ 0) d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242) :
    Pf Γ (tr w p σ alone) (2^249+500) := by
  unfold Transversal.alone
  refine pad (forallI (d:=2^249+490) (by decide) ?_) (by decide)
  intro m Δ f i z _
  refine belowI (d:=2^249+480) (by decide) ?_
  intro l Ξ g j q vq qp _
  have b := h.next (comp i j) q vq qp
  refine belowI (d:=2^249+470) (by decide) ?_
  intro r Θ k a s vs sq zx
  rw [atomicAt] at zx
  have c := b.next a s vs sq
  refine belowI (d:=2^249+460) (by decide) ?_
  intro t Ω u e' v vv vs' zc
  rw [atomicAt] at zc
  have o := c.next e' v vv vs'
  have zz := lower o.ctx.data (carryValid e' vs) vv vs' (carryMem e' zx)
  exact pad (o.equal (z:=u (k (g z))) (by omega) (by omega)
    (pad zz (by unfold T;omega)) zc) (by decide)

def reject : HF.Formula 4 := .all (.imp (.mem 0 4) (N point))

theorem Chosen.result (σ : Fin 5 → Fin n)
    (h : Chosen Γ w L U A B (σ 2) p (σ 1) X (σ 0) d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242) :
    Pf Γ (tr w p σ point) (2^249+21000) := by
  have I := h.ctx.data
  have vp := h.ctx.vp
  have l := Decide.transport I vp (ap (I.here.refl p (σ 0)) vp) (opposite I vp h.eq) h.mem
  have r := childMember I vp h.pick
  have both := Decide.both (σ:=σ) (a:=.mem 0 2) (b:=Transversal.alone) (d:=2^249+500)
    I.order vp (by decide) (by decide) (pad r (by unfold T;omega)) (h.alone σ sm cap)
  exact pad (Decide.both (d:=max (2^249+500) T + 9100) (σ:=σ) (a:=.mem 0 1) (b:=andF (.mem 0 2) Transversal.alone)
    I.order vp (by decide) (by decide) (pad l (by unfold T;omega)) both) (by decide)

theorem Chosen.contradiction (σ : Fin 4 → Fin n)
    (h : Chosen Γ w L (σ 3) A B (σ 1) p (σ 0) X y d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242)
    (ny : Inside Γ w L y (2^243))
    (no : Pf Γ (tr w p σ reject) (2^246)) :
    Pf Γ .bot (2^249+22000) := by
  have m : Pf Γ (memAt w p y (σ 3)) (2^247) :=
    h.ctx.live.live (Force.sameContext Γ) p y h.ctx.vp ny
  unfold reject at no
  have t := Force.allE (of_decide_eq_true rfl) no ny.live
  have u := useAt h.ctx.data h.ctx.vp t (by decide) m
  have s := Force.self h.ctx.data.order (pad h.ctx.vp (by decide))
  have ans := h.result (Fin.cases y σ) sm cap
  exact pad (Force.mp (a:=point) (b:=.bot) (of_decide_eq_true rfl) u
    (pad h.ctx.vp (by decide)) (pad s (by decide)) ans) (by decide)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceMeet
section


/-! # Every family member has a selected point

A denial of the guarded existential would force the actual row X to
be empty. Any member can be read on a refinement as an active child,
where the hit property provides a selected point, contradicting the
denial by uniqueness. Thus the nonempty-members hypothesis rules out
the denial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

namespace Transversal
variable {A B C X Y Z : Fin n}

/-- A prospective member of the family (slot zero) has appeared as
the actual row X. The denial still uses that original slot. -/
structure Against (Γ : List (HF.Formula n)) (w : Site n) (L B p X : Fin n) (σ : Fin 4 → Fin n)
    (d e : Nat) : Prop where
  ctx : State Γ w L (σ 3) (σ 2) B (σ 1) p d
  act : Pf Γ (Atoms.EqLogic.active w p X B) e
  eq : Pf Γ (eqAt w p (σ 0) X) d
  no : Pf Γ (tr w p σ reject) d

variable {e : Nat} {σ : Fin 4 → Fin n}

theorem Against.next (h : Against Γ w L B p X σ d e)
    (i : Force.extend f Γ Δ) (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (tp : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    Against Δ (w.map f) (f L) (f B) t (f X) (f ∘ σ) (d+1000) (e+2^240) := by
  have u := h.ctx.next i t vt tp
  have v := carryValid i h.ctx.vp
  have r := Force.down u.data.order (of_decide_eq_true rfl) (pad v (by decide))
    (pad vt (by decide)) (pad tp (by decide)) (carryTr i h.no)
  have a := h.ctx.high
  have b : depth reject ≤ 50 := by decide
  exact ⟨u,lowerActive u.ord v vt tp (carryActive i h.act),
    pad (u.data.lowerEq v vt tp (carryEq i h.eq)) (by unfold T at *;omega),
    pad r (by omega)⟩

private theorem Against.hit (h : Against Γ w L B p X σ d e)
    (sm : d ≤ 2^245+24000) (cap : e ≤ T)
    (tx : Pf Γ (memAt w p t X) 512) : Pf Γ .bot (2^250+23000) := by
  have self := Force.self h.ctx.data.order (pad h.ctx.vp (by decide))
  refine pad (Foundation.witness (k:=2^250+22000) tx (pad h.ctx.vp (by decide)) self ?_) (by decide)
  intro m Δ f i q r vq qp rx _
  have b := h.next i q vq qp
  refine h.ctx.rows.hit i q (f X) r vq (pad b.act (by unfold T at cap;omega)) rx
    (d:=2^249+22000) ?_
  intro l Θ g j s y vs sq low mem act
  have a := b.next j s vs sq
  have pick : Chosen Θ ((w.map f).map g) (g (f L)) (g (f (σ 3))) (g (f (σ 2))) (g (f B))
      (g (f (σ 1))) s (g (f (σ 0))) (g (f X)) y (d+1000+1000) (2^246) :=
    ⟨a.ctx,pad a.act (by unfold T at cap;omega),pad a.eq (by omega),mem,pad act (by decide),by decide⟩
  exact pick.contradiction (g ∘ f ∘ σ) (by omega) (by decide) low (pad a.no (by omega))

def absent : HF.Formula 3 := .all (.imp (.mem 0 3) (N (.mem 0 1)))

private theorem Against.absent (h : Against Γ w L B p X σ d 512)
    (sm : d ≤ 2^245+20000) :
    Pf Γ (tr w p (three X (σ 2) (σ 3)) absent) (2^250+23100) := by
  unfold Transversal.absent
  refine pad (forallI (d:=2^250+23094) (by decide) ?_) (by decide)
  intro m Δ f i t _
  refine belowI (d:=2^250+23084) (by decide) ?_
  intro k Ξ g j q vq qp _
  have b := h.next (comp i j) q vq qp
  refine belowI (a:=.mem 0 1) (b:=.bot) (d:=2^250+23074) (by decide) ?_
  intro l Θ u e r vr rq tx
  rw [atomicAt] at tx
  exact pad ((b.next e r vr rq).hit (t:=u (g t)) (by omega) (by decide) tx) (by decide)

/-- The denial forces the literal member X to be empty. It is a member
of B, hence by equality also a member of A, contradicting fullness. -/
theorem Against.contradiction (h : Against Γ w L B p X σ d 512)
    (sm : d ≤ 2^245+20000) : Pf Γ .bot (2^250+23200) := by
  have a := h.ctx
  have i := Force.sameContext Γ
  have low : Inside Γ w L X (2^243) := a.live.child i p X h.act
  have live : Pf Γ (memAt w p X (σ 3)) (2^247) := a.live.live i p X a.vp low
  have xb := childMember a.data a.vp h.act
  have xa := Decide.transport a.data a.vp (ap (a.data.here.refl p X) a.vp)
    (opposite a.data a.vp (pad a.eq sm)) xb
  have ne := pad a.ne sm
  unfold full at ne
  have l := Force.allE (of_decide_eq_true rfl) ne low.live
  have t := useAt a.data a.vp l (by decide) live
  have ex := useAt a.data a.vp t (by decide) xa
  have no := h.absent sm
  have self := Force.self a.data.order (pad a.vp (by decide))
  exact pad (Force.mp (σ:=three X (σ 2) (σ 3)) (a:=Transversal.absent) (b:=.bot) (e:=2^250+23100)
    (of_decide_eq_true rfl) ex (pad a.vp (by decide)) (pad self (by decide)) no) (by decide)

/-- Open X ∈ B once and use that actual representative through the
whole existence argument, including the eventual uniqueness test. -/
theorem refute (h : State Γ w L (σ 3) (σ 2) B (σ 1) p d)
    (sm : d ≤ 2^245+15000)
    (xa : Pf Γ (memAt w p (σ 0) (σ 2)) (T+4))
    (no : Pf Γ (tr w p σ reject) 512) :
    Pf Γ .bot (2^250+23400) := by
  have xb := Decide.transport h.data h.vp (ap (h.data.here.refl p (σ 0)) h.vp)
    (pad h.eq sm) xa
  have self := Force.self h.data.order (pad h.vp (by decide))
  refine pad (Foundation.witness (k:=2^250+23200) xb (pad h.vp (by decide)) self ?_) (by decide)
  intro m Δ f i t X vt tp act eq
  have a := h.next i t vt tp
  have denial := Force.down a.data.order (of_decide_eq_true rfl)
    (pad (carryValid i h.vp) (by decide)) (pad vt (by decide)) (pad tp (by decide)) (carryTr i no)
  have high := h.high
  have small : depth reject ≤ 50 := by decide
  have b : Against Δ (w.map f) (f L) (f B) t X (f ∘ σ) (d+1000) 512 :=
    ⟨a,act,pad eq (by omega),pad denial (by unfold T at *;omega)⟩
  exact b.contradiction (by omega)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceMeet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoice
section


/-! # Choice at the named rank, from a selector on literal rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

namespace Transversal
variable {A B C X Y Z : Fin n}

private theorem State.meets (σ : Fin 3 → Fin n)
    (h : State Γ w L (σ 2) (σ 1) B (σ 0) p (2^245)) :
    Pf Γ (tr w p σ Transversal.meets) (2^250+23500) := by
  unfold Transversal.meets
  refine pad (forallI (d:=2^250+23494) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine belowI (d:=2^250+23484) (by decide) ?_
  intro l Θ g j t vt tp _
  have a := h.next (comp i j) t vt tp
  refine belowI (d:=2^250+23474) (by decide) ?_
  intro k Ξ u e s vs st xa
  rw [atomicAt] at xa
  have b := a.next e s vs st
  unfold Core.inside
  refine belowI (d:=2^250+23464) (by decide) ?_
  intro v Φ k' r q vq qs no
  let ρ := k' ∘ u ∘ g ∘ Fin.cases x (f ∘ σ)
  have c := b.next r q vq qs
  have m := lower c.data (carryValid r vs) vq qs (carryMem r xa)
  exact pad (refute (σ:=ρ) c (by decide) (pad m (by decide)) no) (by decide)

def forbid : HF.Formula 2 := .all (.imp (.mem 0 2) (N meets))

/-- Apply the denial of any transversal to this particular low name,
at the condition where the family representative is available. -/
private theorem useSelector (h : State Γ w L U A B C p (2^245))
    (no : Pf Γ (tr w t (two A U) forbid) 512) (link : Pf Γ (Force.edge w p t) 512)
    (live : Inside Γ w L C (2^243)) :
    Pf Γ .bot (2^251) := by
  have law := h.meets (Fin.cases C (two A U))
  unfold forbid at no
  have test := Force.allE (of_decide_eq_true rfl) no live.live
  have mem : Pf Γ (memAt w p C U) (2^247) := h.live.live (Force.sameContext Γ) p C h.vp live
  have reject := Force.mp (e:=2^247) (of_decide_eq_true rfl) test (pad h.vp (by decide))
    (pad link (by decide)) mem
  have self := Force.self h.data.order (pad h.vp (by decide))
  exact pad (Force.mp (a:=meets) (b:=.bot) (e:=2^250+23500) (of_decide_eq_true rfl)
    reject (pad h.vp (by decide)) (pad self (by decide)) law) (by decide)

private theorem step {t : Fin m} {P : HF.Formula 2} (I : Foundation.Data Δ (w.map f))
    (i : Force.extend f Γ Δ)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (tp : Pf Δ (Force.edge (w.map f) t (f p)) 512)
    (law : Pf Γ (tr w p (two A U) P) d) (size : depth P ≤ 50) :
    Pf Δ (tr (w.map f) t (two (f A) (f U)) P) (max d T+1000) := by
  have r := carryTr i law
  rw [SetArithmetic.two_map] at r
  exact pad (Force.down I.order (size.trans (by decide)) (pad (carryValid i vp) (by decide))
    (pad vt (by decide)) (pad tp (by decide)) r) (by omega)

private theorem botAt {k : Nat} (w : Site n) (p : Fin n) (σ : Fin k → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr eqAt memAt

/-- Open the guard only after an alleged denial. Its representative B
is a literal low family. No transfer of an entire quantified formula
along the equality of the two family names is needed. -/
private theorem selectLow (prod : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p A U) (2^245))
    (ne : Pf Γ (tr (targetSite α) p (two A U) full) (T+1000))
    (disj : Pf Γ (tr (targetSite α) p (two A U) dis) 512) :
    Pf Γ (tr (targetSite α) p (two A U) (Core.inside 1 meets)) (2^251+2^250+200) := by
  unfold Core.inside
  refine pad (belowI (d:=2^251+2^250+180) (by decide) ?_) (by decide)
  intro k Θ g j t vt tp no
  rw [botAt]
  rw [SetArithmetic.two_map] at no
  have a := basis (comp e j)
  have n := step a j v vt tp ne (by decide)
  have d := step a j v vt tp disj (by decide)
  refine pad (Foundation.witness (k:=2^251+2^250) (carryMem j m) vt tp ?_) (by decide)
  intro l Ξ f i s B vs st act eq
  have r := comp (comp e j) i
  have b := basis r
  have n' := step b i vt vs st n (by decide)
  have d' := step b i vt vs st d (by decide)
  rw [targetMap,targetMap] at eq act vs st n' d'
  have h := (u.map j).map i
  have low := h.read act
  refine prod r h B low ?_
  intro o Φ k w C live rows
  have ctx : State Φ (targetSite (k ∘ f ∘ g ∘ α)) (k (f (g (α 12)))) (k (f (g U)))
      (k (f (g A))) (k B) C (k s) (2^245) := by
    have ne' := carryTr w n'
    have ds := carryTr w d'
    have eq' := carryEq w eq
    rw [targetMap] at eq' ne' ds
    rw [SetArithmetic.two_map] at ne' ds
    exact ⟨b.map w,Union.preorderAt (comp r w),(accessOf r h low).map w,rows,
      carryValid w vs,pad eq' (by decide),pad ne' (by decide),pad ds (by decide),by decide⟩
  have deny := carryTr (comp i w) no
  rw [SetArithmetic.two_map,targetMap,targetMap] at deny
  exact useSelector ctx deny (carryEdge w st) live

private theorem forFamily (prod : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p A U) 512) :
    Pf Γ (tr (targetSite α) p (two A U) (.imp full (.imp dis (Core.inside 1 meets))))
      (2^251+2^250+220) := by
  refine belowI (d:=2^251+2^250+210) (by decide) ?_
  intro k Θ f i t vt tp ne
  rw [SetArithmetic.two_map] at ne ⊢
  have atT := lower ((basis e).map i) (carryValid i vp) vt tp (carryMem i m)
  refine belowI (d:=2^251+2^250+200) (by decide) ?_
  intro l Ξ g j r vr rt ds
  rw [SetArithmetic.two_map] at ds ⊢
  have b := ((basis e).map i).map j
  have atR := lower b (carryValid j vt) vr rt (carryMem j atT)
  exact selectLow prod (comp (comp e i) j) ((u.map i).map j) vr
    (pad atR (by decide)) (step b j vt vr rt ne (by decide)) ds

private theorem assignment (U : Fin 1 → Fin n) (x : Fin n) (g : Fin n → Fin m) :
    g ∘ Fin.cases x U = two (g x) (g (U 0)) :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

theorem choiceOf (prod : Produce Ω) : Test Ω (closedAt WholenessProof.choiceFormula) := by
  intro n Γ α e U W M u
  rw [form]
  refine pad (forallI (d:=2^251+2^250+230) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine belowI (d:=2^251+2^250+220) (by decide) ?_
  intro l Ξ g j p vp _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,assignment]
  exact forFamily (A:=g x) prod (comp (comp e i) j) ((u.map i).map j) vp hx

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecode
section



/-! # Entries and activations of the bounded Union name

Decode the observations at the actual ordered-pair row in the name,
aligning its two coordinates with those supplied by Separation.
Recover the two activations at the original condition under a single
existential before opening it in the caller's context. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit done)
open Force (Pf K Site named valid get ap pad carry comp edge)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {r u z c s v A Z x y t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Rows

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem cleanAt (h : Rows Γ w u A Z) (E : Order.EqEnv Γ)
    (o : Pf Γ (op z c r) 24) (l : Pf Γ (.mem r Z) 24) :
    Pf Γ (Decide.Family.entryClauses w.carrier w.names z c) 5120 := by
  refine h.useRow (d:=4096) l (of_decide_eq_true rfl) ?_
  intro m Δ f i x y s v k tag a b _ _
  exact Read.clean (w:=w.map f) (z:=f z) (c:=f c)
    (E.map i) k (carry i o) tag a b

theorem live (h : Rows Γ w u A Z) (eqs : Order.EqEnv Γ) : Live.Rows Γ w Z := by
  intro m Δ f i x y e
  have g := Hit.mk e ((Decide.Graph.entDepth ..).trans (by decide))
  have j := comp i (opening g)
  have q := (h.map j).cleanAt (r:=0) (z:=x.succ) (c:=y.succ) (eqs.map j)
    g.opened.left.pf g.opened.right.pf
  exact pad (g.elim (p:=Decide.Family.entryClauses (f w.carrier) (f w.names) x y)
    (e:=5120) (done q) (of_decide_eq_true rfl)) (by decide)

private theorem decode (h : Rows Γ w u A Z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t c) 24)
    (o : Pf Γ (op z c r) 24) (l : Pf Γ (.mem r Z) 24) :
    Pf Γ (Read.chain w t z u) (2^240+1088) := by
  have s₀ : price (Read.chain w t z u)+64 ≤ K := by
    have := Read.chainSize w t z u
    unfold price K; omega
  refine h.useRow (Q:=Read.chain w t z u) (d:=2^240+64) l s₀ ?_
  intro k Δ f i x y s v ord tag a _ left right
  rw [Read.chainMap]
  have k' : Pf Δ (Filter.mark (w.map f) (f t) (f c)) 24 := carry i m
  have o' : Pf Δ (op (f z) (f c) (f r)) 24 := carry i o
  exact Read.descend (r:=f r) (u:=f u) (v:=v) (x:=x) (y:=y) (z:=f z) (c:=f c)
    (s:=s) (t:=f t) (w:=w.map f) (E.map i) (O.map i) (Force.carryValid i vt)
    k' ord o' tag a left right

theorem path (h : Rows Γ w u A Z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t z Z) 512) :
    Pf Γ (Read.chain w t z u) (2^240+1184) := by
  have b := Hit.mk a (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have j := b.opened.left
  have k := comp (opening b) (opening j)
  have r := (h.map k).decode (c:=(0 : Fin (n+1)).succ) (z:=z.succ.succ) (r:=0)
    (E.map k) (O.map k) (Force.carryValid k vt) (carry (opening j) b.opened.right.pf)
    j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=Read.chain (w.map Fin.succ) t.succ z.succ u.succ)
    (e:=2^240+1088) (by rw [Read.chainMap]; exact done r) ((Read.chainSize ..).trans (by decide))
  refine b.elim (p:=Read.chain w t z u) (e:=2^240+1136) ?_
    ((Read.chainSize ..).trans (by decide))
  rw [Read.chainMap]
  exact done s

theorem expand (h : Rows Γ w u A Z) (eqs : Order.EqEnv Γ) (o : Force.Preorder Γ w) :
    Expand Γ w u Z := by
  intro m Δ f i t a vt ac d body
  have e := (h.map i).path (eqs.map i) (o.map i) vt ac
  have g := Hit.mk e ((Read.chainSize ..).trans (by decide))
  have l := body (opening g) 0 (pad g.opened.left.pf (by decide))
    (pad g.opened.right.pf (by decide))
  exact pad (g.elim (p:=.bot) (e:=d) (done l) (of_decide_eq_true rfl)) (by omega)

end Rows
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceRow
section



/-! # The selector's row at a fixed head

Unpack the three outer witnesses of the ground selector predicate.
The row test retains the index and the candidate member as quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

/-- The selected head and output occupy slots 0 and 1. Their
parameters are the family, scope, index bound and local order. -/
def criteria : HF.Formula 7 :=
  andF (.mem 0 5) <| andF (.mem 1 3) <| ex <| ex <|
  andF (.mem 1 6) <| andF (.mem 0 5) <|
  andF (rename (five 2 0 4 7 8) atomic.member) <|
  andF (hitF 7 8 6 2 1 3 0)
    (.all (.imp (.mem 0 2) (.imp (possibleF 8 9 7 6 3 1 0) .bot)))

def row (σ : Fin 5 → Fin n) (x t : Fin n) :=
  rename (Fin.cases t (Fin.cases x σ)) criteria

def parts (σ : Fin 5 → Fin n) (r c x t : Fin n) :=
  andF (VonNeumannArithmetic.ordered x c r) (andF (doubleton t t c) (row σ x t))

theorem rowMap (f : Fin n → Fin m) :
    rename f (row σ x t) = row (f ∘ σ) (f x) (f t) := by
  rw [row,Line.rename_comp,row]
  exact congrArg (fun g => rename g criteria)
    (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem partsMap (f : Fin n → Fin m) :
    rename f (parts σ r c x t) = parts (f ∘ σ) (f r) (f c) (f x) (f t) := by
  simp only [parts,Line.rename_and,rowMap]
  rfl

open Q5Bounds.Choice.SetForcing.Atomic (mapFive)

theorem hitMap {i j : Fin n} (f : Fin n → Fin m) :
    rename f (hitF C R S t i j X) = hitF (f C) (f R) (f S) (f t) (f i) (f j) (f X) := by
  simp only [hitF,Line.rename_and,Line.rename_ex,Line.rename_comp,mapFive]
  rfl

theorem possibleMap {i j : Fin n} (f : Fin n → Fin m) :
    rename f (possibleF C R S t i j X) =
      possibleF (f C) (f R) (f S) (f t) (f i) (f j) (f X) := by
  simp only [possibleF,Line.rename_and,Line.rename_ex,hitMap]
  rfl

theorem selectorShape : selectorF =
    ex (ex (ex (parts (fun i => i.succ.succ.succ.succ) 3 2 1 0))) := by
  simp only [selectorF,parts,row,criteria,Line.rename_and,Line.rename_ex,Line.rename_comp,
    mapFive,hitMap,possibleMap,rename]
  rfl

theorem openRow
    (h : Hit Γ (selection.atRow σ r) 51)
    (sm : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c x t, Pf Δ (VonNeumannArithmetic.ordered x c (f r)) 24 →
        Pf Δ (doubleton t t c) 48 → Hit Δ (row (f ∘ σ) x t) 48 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+240) := by
  unfold BoundedName.Test.atRow at h
  simp only [selection,selectorShape,Line.rename_ex,partsMap] at h
  refine pad (Union.single (d:=d+160) h (Order.room sm) ?_) (by omega)
  intro Δ i b s₁
  refine pad (Union.single (d:=d+100) b s₁ ?_) (by omega)
  intro Θ j c s₂
  refine pad (Union.single (d:=d) c s₂ ?_) (by omega)
  intro Ξ k u _
  simp only [Line.rename_comp]
  unfold parts at u
  exact go (comp (comp i j) k) 2 1 0 u.left.pf u.right.left.pf u.right.right

theorem rowFacts (a : Hit Γ (row σ x t) 48) :
    Pf Γ (.mem t (σ 3)) 72 ∧ Pf Γ (.mem x (σ 1)) 96 := by
  unfold row criteria at a
  rw [Line.rename_and,Line.rename_and] at a
  exact ⟨a.left.pf,a.right.left.pf⟩

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceLive
section


/-! # Live selector entries

Read the two explicit membership tests inside the selector row. The
small head's carrier embeds into the working carrier, and every output
in the scope is an admissible name. Ordered-pair injectivity identifies
these data with the entry the caller is inspecting. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

structure Support (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin 5 → Fin n) : Prop where
  cond : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (.mem t (f (σ 3))) 72 → Pf Δ (Force.valid (w.map f) t) (2^136)
  label : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (.mem x (f (σ 1))) 96 → Pf Δ (named (w.map f) x) (2^136)

theorem Support.map (s : Support Γ w σ) (i : Force.extend f Γ Δ) :
    Support Δ (w.map f) (f ∘ σ) :=
  ⟨fun j => s.cond (comp i j),fun j => s.label (comp i j)⟩

private theorem clean (E : Order.EqEnv Γ) (k : Pf Γ (VonNeumannArithmetic.ordered x c r) 24)
    (o : Pf Γ (VonNeumannArithmetic.ordered y z r) 24)
    (g : Pf Γ (doubleton t t c) 48) (v : Pf Γ (Force.valid w t) (2^136))
    (b : Pf Γ (named w x) (2^136)) :
    Pf Γ (Family.entryClauses w.carrier w.names y z) (2^138) := by
  let D := doubleton t t c
  let L := Force.valid w t
  let N := named w x
  let Δ := D :: L :: N :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have u := Union.Read.clean (w:=w) (s:=t) (E.map i) (carry i k) (carry i o)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
  refine pad (u.supplyAll le_rfl (e:=2^136) ?_) (by decide)
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad g (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact v
  rcases List.mem_cons.mp hp with rfl|hp
  · exact b
  exact get hp

theorem Support.legal (s : Support Γ w σ) (E : Order.EqEnv Γ)
    (a : BoundedName.Table Γ selection σ J C) :
    Live.Rows Γ w C := by
  apply a.live
  intro m Δ f i x c r obs h
  refine pad (openRow (d:=2^138) h (of_decide_eq_true rfl) ?_) (by decide)
  intro l Ξ g j z y t k tag p
  obtain ⟨u,b⟩ := rowFacts p
  have e := comp i j
  exact clean (w:=w.map (g ∘ f)) (y:=g x) (z:=g c)
    (E.map e) k (carry j obs) tag (s.cond e t u) (s.label e y b)

/-- Move a test to the output of the observed pair. -/
private theorem replace (E : Order.EqEnv Γ) (a : Pf Γ (.eq x y) 600)
    (h : Hit Γ (row σ x t) 48) : Hit Γ (row σ y t) 8192 := by
  have b := h.size
  unfold row at b
  rw [depth_rename] at b
  have law := E.substitute criteria (b.trans (by decide))
    (d:=600) (Fin.cases t (Fin.cases x σ)) (Fin.cases t (Fin.cases y σ))
    (Fin.cases (pad (E.refl t) (by decide))
      (Fin.cases a fun i => pad (E.refl (σ i)) (by decide)))
  exact ⟨pad (ap law h.pf) (by omega), by rw [row,depth_rename]; exact b⟩

private theorem below (E : Order.EqEnv Γ) (o : Pf Γ (Filter.mark w p z) 24)
    (h : Pf Γ (doubleton t t c) 48) (a : Pf Γ (.eq c z) 600) :
    Pf Γ (edge w p t) 4144 := by
  let P := doubleton t t c
  have l := Union.Read.below (w:=w) (s:=t) (y:=c) (E.push P)
    (Order.extra P o) (get List.mem_cons_self) (Order.extra P a)
  exact l.inlineProof h

/-- Recover the actual assigning head, its original ground test, and
the edge of the current working condition to that head. -/
theorem read (E : Order.EqEnv Γ)
    (a : BoundedName.Table Γ selection σ J C)
    (obs : Pf Γ (Atoms.EqLogic.active w p x C) 512)
    (sm : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (edge (w.map f) (f p) t) 4144 →
      Hit Δ (row (f ∘ σ) (f x) t) 8192 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+1000) := by
  refine pad (a.readActive (d:=d+240) obs sm ?_) (by omega)
  intro m Δ f i c r k ac _ h
  refine openRow h ((depth_rename ..).le.trans sm) ?_
  intro l Ξ g j z y t o tag b
  have e := comp i j
  have pairs := Union.Read.matchRow (E.map e) o
    (show Pf Ξ (VonNeumannArithmetic.ordered (g (f x)) (g c) (g r)) 24 from carry j k)
  rw [Line.rename_comp]
  exact go e t (below (w:=(w.map f).map g) (p:=g (f p)) (E.map e)
    (carry j ac) tag pairs.2) (replace (E.map e) pairs.1 b)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionCompress
section





/-! # Represent a chain by the row labelled by its common projection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open Atoms.EqLogic (carryActive activeDepth)
variable {θ J : Fin n}

theorem Rows.compress (rows : Rows Γ (targetSite α) u J z)
    (st : Stage Γ α u θ J) (h : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120)) :
    Compress Γ (targetSite α) u z := by
  intro m Δ f i t v a vt first second
  have D := (h.map i).data
  have y := (l.map i).child D first
  have live := (y.child D second).live
  have stage := st.map i
  have sz : depth (Atoms.EqLogic.active (targetSite (f ∘ α)) t a (f z)) ≤ 430 :=
    (activeDepth ..).trans (by decide)
  refine pad (project (d:=2^242) stage D.high vt first second sz ?_) (by decide)
  intro k Ξ g j s low guard vs ts left right
  have rz := (rows.map i).map j
  have small := (depth_rename g _).le.trans sz
  refine pad (makeRow (d:=2^241) (stage.map j) low guard small ?_) (by decide)
  intro k' Θ f' j' c r tag ordered mem
  have n := Foundation.carryName (comp j j') live
  have ok := (rz.map j').put (d:=2^225) mem (pad ordered (by decide))
    (pad tag (by decide)) (pad (carryValid j' vs) (by decide))
    (pad n (by decide)) (pad (carryActive j' left) (by decide))
    (pad (carryActive j' right) (by decide))
  have entry := Graph.entryIntro ordered ok
  have top := carryValid (comp j j') vt
  have low' := carryValid j' vs
  have le := carryEdge j' ts
  have res := Filter.activateAt top low' (pad le (by decide)) tag
    (pad entry (by decide : _ ≤ 2^240+2)) le_rfl
  exact pad res (by decide)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionCompress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceWrite
section



/-! # Inserting a selected point

At the common low stage, form the singleton label and ordered pair.
Write the full first-hit test for that point to the filtered table
and activate the new entry using the actual refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

variable {θ : Fin n}

theorem put (a : BoundedName.Table Γ selection σ J C)
    (lo : Pf Γ (.mem r J) 0) (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 0)
    (tag : Pf Γ (doubleton t t c) 0) (sel : Pf Γ (row σ x t) d) :
    Pf Γ (.mem r C) (d+300) := by
  have test : Goal Γ (selection.atRow σ r) (d+140) := by
    unfold BoundedName.Test.atRow
    simp only [selection,selectorShape,Line.rename_ex,partsMap]
    refine Goal.witness (d:=d+128) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+116) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+104) t ?_
    simp only [partsMap]
    exact ((done o).leftRight ((done tag).leftRight (done sel))).raise (by omega)
  have sm : depth (selection.atRow σ r) ≤ 430 := by
    rw [BoundedName.Test.atRow,depth_rename]
    exact selection.size.trans (by decide)
  exact pad (a.put lo (test sm)) (by omega)

theorem activate (st : Union.Stage Γ α B θ J) (a : BoundedName.Table Γ selection σ J C)
    (lx : Pf Γ (.mem x J) 0) (lt : Pf Γ (.mem t J) 0)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (l : Pf Γ (Force.edge (targetSite α) p t) (2^239))
    (sel : Pf Γ (row σ x t) d) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p x C) (max d (2^240)+2^222) := by
  have small := (Atoms.EqLogic.activeDepth (targetSite α) p x C).trans (by decide : 86 ≤ 430)
  refine pad (Union.makeRow (d:=max d (2^240)+500) st lx lt small ?_) (by omega)
  intro m Δ f i c r g o mem
  have s := carry i sel
  rw [rowMap] at s
  have b := Graph.entryIntro o (put (a.map i) mem o g s)
  have q := Filter.activateAt (d:=max d (2^240)+400) (carryValid i vp) (carryValid i vt)
    (carryEdge i l) g (pad b (by omega)) (by omega)
  exact pad q (by omega)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSetup
section




/-! # Building the selector name from the local order

The antecedent asks for a stage and two facts about ground rows.
Separate out the table at that stage. The selector used for the hit and
comparison clauses is this very table, read at its actual activation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Hub.CodeSiteRankPowerEntry
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

/-- Applying Separate can already cost 2^248. Keep room for the
subsequent projections and comparisons before paying for two lookups. -/
abbrev agreementHeight := 2^248 + 2^246

/-- The remaining conditions on a small head. They concern only the
five parameters and the ground test, before the selector is allocated. -/
structure Head (Γ : List (HF.Formula n)) (w : Site n) (L J B : Fin n)
    (σ : Fin 5 → Fin n) : Prop extends Support Γ w σ where
  dense : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x t, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^246) →
    Pf Δ (Atoms.EqLogic.active (w.map f) p t x) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l},
      Force.extend g Δ Ξ → ∀ q y r, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
      Pf Ξ (Force.edge (w.map (g ∘ f)) q (g p)) 512 →
      Inside Ξ (w.map (g ∘ f)) (g (f L)) y (2^243) →
      Pf Ξ (memAt (w.map (g ∘ f)) q y (g x)) (2^246) →
      Pf Ξ (.mem y (g (f J))) 0 → Pf Ξ (.mem r (g (f J))) 0 →
      Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) q r) (2^239) →
      Pf Ξ (row (g ∘ f ∘ σ) y r) (2^247) → Pf Ξ .bot d) → Pf Δ .bot (d+2^248)
  agree : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y z r s, Pf Δ (Force.valid (w.map f) p) 512 → Separate Δ (w.map f) (f L) (f B) p →
      Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^247) →
      Pf Δ (memAt (w.map f) p y x) (2^247) → Pf Δ (edge (w.map f) p r) 4144 →
      Hit Δ (row (f ∘ σ) y r) 8192 →
      Pf Δ (memAt (w.map f) p z x) (2^247) → Pf Δ (edge (w.map f) p s) 4144 →
      Hit Δ (row (f ∘ σ) z s) 8192 → Pf Δ (eqAt (w.map f) p z y) agreementHeight

theorem Head.map (a : Head Γ w L J B σ) (i : Force.extend f Γ Δ) :
    Head Δ (w.map f) (f L) (f J) (f B) (f ∘ σ) :=
  ⟨a.toSupport.map i,fun j => a.dense (comp i j),fun j => a.agree (comp i j)⟩

theorem Separate.map (a : Separate Γ w L B p) (i : Force.extend f Γ Δ) :
    Separate Δ (w.map f) (f L) (f B) (f p) := fun j => a (comp i j)

def Setup (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ B,
    Inside Γ (targetSite α) (α 12) B (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J S i P R, Union.Stage Δ (f ∘ α) (f B) θ J →
      Head Δ (targetSite (f ∘ α)) (f (α 12)) J (f B) (selectionSlots (f B) S i P R) →
      Pf Δ .bot (2^251+96)) → Pf Γ .bot (2^251+2^250)

attribute [local irreducible] row tr memAt eqAt Force.valid Force.edge Atoms.EqLogic.active

theorem Head.picks {θ : Fin n} (h : Head Γ (targetSite α) L J B σ)
    (a : Union.Stage Γ α B θ J) (E : Order.EqEnv Γ)
    (table : BoundedName.Table Γ selection σ J C) :
    Picks Γ (targetSite α) L B C := by
  constructor
  · intro m Δ f i p x t vp xb tx d go
    refine pad (h.dense i p x t vp xb tx (d:=2^247+2^222+d) ?_) (by omega)
    intro k Ξ g j q y r vq qp low yx ly lr vr qr source
    have b := comp i j
    have c := activate (a.map b) (table.map b) ly lr vq vr qr source
    let W := Atoms.EqLogic.active (targetSite ((g ∘ f) ∘ α)) q y (g (f C))
    have step := Force.addContext Ξ W
    have l : Force.extend g Δ (W :: Ξ) := fun _ e => .tail _ (j _ e)
    have result := go l q y (Order.extra W vq) (Order.extra W qp)
      (low.map step) (Order.extra W yx) (get List.mem_cons_self)
    exact result.inlineProof c
  · intro m Δ f i p x y z vp hsep xb yx yc zx zc
    let W := Atoms.EqLogic.active ((targetSite α).map f) p y (f C)
    have k := Force.addContext Δ W
    let Q := eqAt ((targetSite α).map f) p z y
    have sm : depth Q ≤ 430 := (Atoms.EqLogic.eqDepth ..).trans (by decide)
    have result : Pf (W::Δ) Q (agreementHeight+2000) := by
      have b := comp i k
      refine read (Q:=Q) (d:=agreementHeight+1000) (w:=(targetSite α).map f) (x:=y) (p:=p) (E.map b) (table.map b)
        (get List.mem_cons_self) sm ?_
      intro l Ξ g j r pr yc'
      have t := comp k j
      have e := comp i t
      have z' := carryActive t zc
      refine read (Q:=rename g Q) (d:=agreementHeight) (E.map e) ((table.map i).map t)
        z' ((depth_rename ..).le.trans sm) ?_
      intro o Φ u a s ps zc'
      have l := comp t a
      have r' : Hit Φ (row (u ∘ (g ∘ ((id ∘ f) ∘ σ))) (u (g y)) (u r)) 8192 :=
        ⟨by rw [←rowMap];exact carry a yc'.pf, by
          rw [←rowMap,depth_rename];exact yc'.size⟩
      unfold Q
      rw [Atoms.EqLogic.renEq,Atoms.EqLogic.renEq]
      exact (h.map i).agree l (u (g p)) (u (g x)) (u (g y)) (u (g z)) (u r) s
        (carryValid l vp) (Separate.map hsep l) (carryActive l xb)
        (carryMem l yx) (carryEdge a pr) r' (carryMem l zx) ps zc'
    exact pad (result.inlineProof yc) (by decide)

/-- The selector is the actual bounded table of first hits. -/
theorem Setup.produce (h : Setup Ω) (paid : closedAtInput selection.rule.sentence ∈ Ω) :
    Produce Ω := by
  intro n Γ α e U W M u B b go
  refine h e u B b ?_
  intro m Δ f i θ J S d P R stage head
  have E := (u.map i).data.low.ground.equality
  refine withSelection (comp e i) paid (u.map i) stage S d P R ?_ ?_
  · intro l Ξ g j C table
    rw [←selectionMap] at table
    exact (head.toSupport.map j).legal (E.map j) table
  · intro l Ξ g j C live table
    rw [←selectionMap] at table
    exact go (comp i j) C live ((head.map j).picks (stage.map j) (E.map j) table)

theorem Setup.choice (h : Setup Ω) (paid : closedAtInput selection.rule.sentence ∈ Ω) :
    Test Ω (closedAt WholenessProof.choiceFormula) :=
  choiceOf (h.produce paid)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup
section



/-! # The selector stage in the ambient order

Choose a coordinate above an entire family, then a regular height
above the coordinate. Restrict the domain of assignment values to
the low names without changing the order in either test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (regularF coordinateF)
open Order.Compose (Hit Goal done level meet ordOfReg trans renReg renCoord)
open Force (Pf get ap pad carry comp)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.above Union.offer Union.opening
  from Hub.CodeSiteRankUnionProjectionRow
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {κ L B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n}

/-- All the information needed before examining either possible hits
or selector rows. Both stages concern the same family B. -/
structure Window (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (B δ K σ c J S : Fin n) : Prop where
  family : Union.Stage Γ α B δ K
  stage : Union.Stage Γ α B c J
  coord : Pf Γ (coordinateF σ) 0
  lower : Pf Γ (.mem δ σ) 0
  upper : Pf Γ (.mem σ c) 0
  labels : Pf Γ (meet K (α 16) S) 0

theorem Window.map (a : Window Γ α B δ K σ c J S) (e : Force.extend f Γ Δ) :
    Window Δ (f ∘ α) (f B) (f δ) (f K) (f σ) (f c) (f J) (f S) := by
  have i := carry e a.coord
  rw [renCoord] at i
  exact ⟨a.family.map e,a.stage.map e,i,carry e a.lower,carry e a.upper,carry e a.labels⟩

theorem Window.support (a : Window Γ α B δ K σ c J S) :
    Support Γ (targetSite α) (selectionSlots B S σ (α 14) (α 15)) := by
  constructor
  · intro m Δ f e r h
    exact pad h (by decide)
  · intro m Δ f e y h
    have t := Hit.mk (a.map e).labels (of_decide_eq_true rfl)
    have u := (t.atSlot y).left.ap h
    exact pad u.right.pf (by decide)

private theorem withHeight (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Joint.Head.limitAt κ) 0) (hi : Pf Γ (.mem σ κ) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c J, CheckRank.Frame Δ c J → Pf Δ (.mem (f σ) c) 0 →
      Pf Δ (.mem c (f κ)) 24 → Pf Δ .bot d) : Pf Γ .bot (d+2000) := by
  have t := Union.above lim (pad hi (by decide))
  let P := Union.offer σ.succ 0 κ.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  let Q := regularF (0 : Fin (n+1))
  let R := HF.Formula.mem 0 κ.succ
  let Ls := HF.Formula.mem σ.succ 0
  let Θ := Ls :: R :: Q :: Ξ
  have i : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have k : Pf Θ R 24 := get (.tail _ List.mem_cons_self)
  have levelAt := ((a.map i).below k).existsLevel
  have j := Union.opening levelAt
  have r := carry j (get (Γ:=Θ) (u:=Q) (d:=24) (.tail _ (.tail _ List.mem_cons_self)))
  rw [renReg] at r
  have frame : CheckRank.Frame _ 1 0 :=
    ⟨a.ground.map (comp i j),r,pad levelAt.opened.pf (by decide)⟩
  have z := go (comp i j) 1 0 frame (carry j (get (u:=Ls) List.mem_cons_self)) (carry j k)
  have q := levelAt.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  have p := ((q.inlineProof (Order.extra R (Order.extra Q t.opened.left.pf))).inlineProof
    (Order.extra Q t.opened.right.left.pf)).inlineProof t.opened.right.right.pf
  exact pad (t.elim (p:=.bot) (done p) (of_decide_eq_true rfl)) (by omega)

private theorem atHeight (a : Universe Γ α U W M) (old : Union.Stage Γ α B δ K)
    (co : Pf Γ (coordinateF σ) 0) (lo : Pf Γ (.mem δ σ) 0)
    (fr : CheckRank.Frame Γ c J) (hi : Pf Γ (.mem σ c) 0) (below : Pf Γ (.mem c (α 6)) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Window Δ (f ∘ α) (f B) (f δ) (f K) (f σ) (f c) (f J) S → Pf Δ .bot d) :
    Pf Γ .bot (d+2^125) := by
  have k := trans (ordOfReg fr.reg) hi lo
  let P := HF.Formula.mem δ c
  have i := Force.addContext Γ P
  have t := Joint.Head.levelIn (fr.map i) (c:=δ) (get List.mem_cons_self) (old.low.map i)
  have inside := (Greatest.Permutation.Diagonal.down (fr.map i) t (Order.extra P old.inside)).inlineProof k
  have outer := trans (ordOfReg a.data.high.reg) a.data.rise below
  let R := HF.Formula.mem c (α 11)
  let Q := HF.Formula.mem B J
  let Θ := Q :: R :: Γ
  have j : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have u := old.map j
  have new : Union.Stage Θ α B c J :=
    ⟨fr.map j,carry j below,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
     u.live,u.order,u.pair,u.law,u.zero⟩
  have h := new.low.ground.intersect K (α 16)
  have l := Union.opening h
  have w := comp j l
  have x := carry w co
  rw [renCoord] at x
  have z := go w 0 ⟨old.map w,new.map l,x,carry w lo,carry w hi,h.opened.pf⟩
  have p := h.elim (p:=.bot) (done z) (of_decide_eq_true rfl)
  exact pad ((p.inlineProof (Order.extra R inside)).inlineProof outer) (by omega)

theorem withWindow (paid : closedAtInput coordinateRule.sentence ∈ Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M) (l : Inside Γ (targetSite α) (α 12) B (57+2^120))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ K σ c J S, Window Δ (f ∘ α) (f B) δ K σ c J S → Pf Δ .bot d) :
    Pf Γ .bot (d+2^243) := by
  have law := BoundedName.receipt e paid
  refine pad (Union.withStage e a l (d:=d+2^130) ?_) (by omega)
  intro m Δ f i δ K old
  refine pad (Union.withOrder (comp e i) old.low.ground.equality (d:=d+2^129) ?_) (by omega)
  intro Ξ j lim _
  have k := comp i j
  have b := a.map k
  refine pad (withCoordinate (law.map k) (ordOfReg b.data.low.reg) lim
    (carry j old.small) (d:=d+2^128) ?_) (by omega)
  intro v Θ g p σ lo hi co
  have z := carry p lim
  rw [Joint.Head.limitAt,Line.rename_comp] at z
  refine pad (withHeight (b.data.low.map p) z hi (d:=d+2^125) ?_) (by omega)
  intro r Φ u w c J frame up below
  have h := comp p w
  have x := carry w co
  rw [renCoord] at x
  have later := old.map (comp (f:=id) (g:=u ∘ g) j h)
  refine atHeight (b.map h) later x (carry w lo) frame up below ?_
  intro s Λ t y S window
  exact go (comp k (comp h y)) _ _ _ _ _ S window

/-- The two remaining proofs concern density and agreement in this
particular window. The live carrier and domain obligations are supplied
by the intersection used in its construction. -/
def WindowChecks (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ → ∀ {U W M}, Universe Γ α U W M →
    ∀ {B δ K σ c J S}, Window Γ α B δ K σ c J S →
    Support Γ (targetSite α) (selectionSlots B S σ (α 14) (α 15)) →
    Head Γ (targetSite α) (α 12) J B (selectionSlots B S σ (α 14) (α 15))

theorem WindowChecks.setup (checked : WindowChecks Ω)
    (paid : closedAtInput coordinateRule.sentence ∈ Ω) : Setup Ω := by
  intro n Γ α e U W M a B l go
  refine pad (withWindow paid e a l (d:=2^251+96) ?_) (by decide)
  intro m Δ f i δ K σ c J S h
  exact go i c J S σ (f (α 14)) (f (α 15)) h.stage
    (checked (comp e i) (a.map i) h h.support)

open Source.Forcing.Realize.Selector (possibleF indexF indexDepth)
variable {i X p C R D : Fin n}

private theorem actual (C R σ S p X i : Fin n) :
    possible.atRow (indexSlots X p S σ C R) i = possibleF C R σ S p X i := by
  rw [BoundedName.Test.atRow,show possible.code = indexF from rfl,indexF,possibleMap]
  rfl

/-- This is the last conjunct in the selector row. The condition here
is still the original cut, before the successful hit is compressed. -/
def firstAt (C R σ S p X i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ)
    (.imp (possibleF C.succ R.succ σ.succ S.succ p.succ X.succ 0) .bot))

theorem firstAtMap (f : Fin n → Fin m) :
    rename f (firstAt C R σ S p X i) = firstAt (f C) (f R) (f σ) (f S) (f p) (f X) (f i) := by
  simp only [firstAt,rename,possibleMap]
  rfl

private theorem firstOf (co : Pf Γ (coordinateF σ) 0)
    (t : BoundedName.Table Γ possible (indexSlots X p S σ C R) σ D)
    (hi : Pf Γ (.mem i σ) 51) (low : Pf Γ (earlier i D) 0) :
    Pf Γ (firstAt C R σ S p X i) 256 := by
  let P := possibleF C.succ R.succ σ.succ S.succ p.succ X.succ 0
  let Q := HF.Formula.mem 0 i.succ
  let Ξ := P :: Q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Ξ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have t' := t.map e
  rw [indexMap] at t'
  have u := ordOfReg (Order.Compose.regularAt co)
  have l : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have j := trans (s:=σ.succ) (t:=i.succ) (x:=0) (carry e u) (carry e hi) l
  have a : Pf Ξ (possible.atRow (indexSlots X.succ p.succ S.succ σ.succ C.succ R.succ) 0) 0 :=
    by rw [actual]; exact get List.mem_cons_self
  have b := t'.put j a
  have h := Hit.mk low (of_decide_eq_true rfl)
  have bad := ap (ap ((h.fresh.under Q).under P).pf l) b
  have s : depth P ≤ 160 := by
    unfold P
    rw [←actual,BoundedName.Test.atRow,depth_rename]
    exact indexDepth
  have r : Goal Γ (firstAt C R σ S p X i) 256 :=
    (done bad).imp.imp.all.raise (by decide)
  exact r (by change depth (HF.Formula.all (Q.imp (P.imp .bot))) ≤ 430
              simp only [depth,Q]; omega)

/-- A single initial hit anywhere below the index bound suffices.
The output includes the actual successful witnesses as an existential
and excludes every smaller possible index in the ambient order. -/
theorem withLeast (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (co : Pf Γ (coordinateF σ) 0)
    (small : Pf Γ (.mem i σ) h) (hit : Pf Γ (possibleF C R σ S p X i) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (.mem j (f σ)) 51 →
      Hit Δ (possibleF (f C) (f R) (f σ) (f S) (f p) (f X) j) 51 →
      Pf Δ (firstAt (f C) (f R) (f σ) (f S) (f p) (f X) j) 256 → Pf Δ .bot d) :
    Pf Γ .bot (max h d+160) := by
  have a := BoundedName.receipt e least
  refine pad (withPossible e paid X p S σ C R (d:=max h d+60) ?_) (by omega)
  intro m Δ f k D t
  have u := carry k hit
  rw [possibleMap,←actual] at u
  have r := t.put (carry k small) u
  refine pad (withFirst (a.map k) r (d:=d) ?_) (by omega)
  intro l Ξ g v j ok low
  have tab := t.map v
  rw [indexMap] at tab
  have q := ((tab.atRow j).left.ap ok)
  have b := q.right
  rw [actual] at b
  have c := carry (comp k v) co
  rw [renCoord] at c
  exact go (comp k v) j q.left.pf b (firstOf c tab q.left.pf low)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup
