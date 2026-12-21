import Hub.ForcingPinnedTest
import Hub.CodeUnionQuotient
import Hub.CodeGroundReflection
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite
import Hub.CodeSearchProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingBearingPin
section



/-! # Introducing and specializing the pin test inside a set proof -/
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

def test (B D W e q : Fin n) : HF.Formula n :=
  rename (Atomic.five B D W e q) pinnedF

theorem tiny (B D W e q : Fin n) : depth (test B D W e q) ≤ 430 :=
  (depth_rename ..).le.trans (pinnedDepth.trans (by decide))

theorem move (h : Pf Γ (test B D W e q) d) (i : Force.extend f Γ Δ) :
    Pf Δ (test (f B) (f D) (f W) (f e) (f q)) d := by
  have l := carry i h
  rw [test,Line.rename_comp,Atomic.mapFive] at l
  exact l

private theorem normal (B D W e q : Fin n) :
    test B D W e q =
      .all (.imp (.mem 0 B.succ) (.all (.imp (.mem 0 D.succ.succ)
        (.imp (entry W.succ.succ 0 q.succ.succ) (.imp (entry W.succ.succ 0 1)
          (.all (.imp (entry e.succ.succ.succ 2 0) (entry W.succ.succ.succ 1 0)))))))) :=
  rfl

/-- A pointwise proof under the five assumptions suffices. -/
theorem close (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p t y, HF.Formula.mem p (f B) ∈ Δ →
    HF.Formula.mem t (f D) ∈ Δ → entry (f W) t (f q) ∈ Δ →
    entry (f W) t p ∈ Δ → entry (f e) p y ∈ Δ → Pf Δ (entry (f W) t y) d) :
    Pf Γ (test B D W e q) (d+22) := by
  suffices a : Goal Γ (test B D W e q) (d+22) from a (tiny ..)
  rw [normal]
  apply Goal.all
  apply Goal.imp
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.all
  apply Goal.imp
  apply done
  apply body (f := Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ List.mem_cons_self
  · exact List.mem_cons_self
  · intro u hu
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (List.mem_map_of_mem (.tail _ (.tail _ (.tail _
      (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hu)))))))

theorem applyAt (h : Pf Γ (test B D W e q) d) (vp : Pf Γ (.mem p B) k)
    (vt : Pf Γ (.mem t D) k) (tq : Pf Γ (entry W t q) k)
    (tp : Pf Γ (entry W t p) k) (ep : Pf Γ (entry e p y) k) :
    Pf Γ (entry W t y) (max d k + 11) := by
  have a := Hit.mk h (tiny ..)
  rw [normal] at a
  have b : Hit Γ (.imp (.mem p B) (.all (.imp (.mem 0 D.succ)
        (.imp (entry W.succ 0 q.succ) (.imp (entry W.succ 0 p.succ)
          (.all (.imp (entry e.succ.succ p.succ.succ 0) (entry W.succ.succ 1 0)))))))) (d+2) :=
    a.atSlot p
  have x : Hit Γ (.imp (.mem t D) (.imp (entry W t q) (.imp (entry W t p)
      (.all (.imp (entry e.succ p.succ 0) (entry W.succ t.succ 0))))))
      (max (d+2) k + 1 + 2) := (b.ap vp).atSlot t
  have z := (((x.ap vt).ap tq).ap tp).atSlot y
  rw [rename,Order.renameEntry,Order.renameEntry] at z
  exact pad (z.ap ep).pf (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingBearingPin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBase
section



/-! # The pin step for a fixed forcing test

For a joint refinement t of the final condition q and an early condition
d, the pin gives t ≤ y for the graph image y of d. Persistence takes the
positive test from q to t in four steps. Modus ponens then contradicts
the transported negation at y. Validity of y is unnecessary here.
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

/-- Witness t gives both final-order edges. The early d is used directly. -/
def together (F : Site n) (t q d : Fin n) :=
  andF (valid F t) (andF (edge F t q) (edge F t d))

def joint (F : Site n) (q d : Fin n) :=
  ex (together (F.map Fin.succ) 0 q.succ d.succ)

/-- Lifting from an arbitrary refinement of the early projection c. -/
def Refine (Γ : List (HF.Formula n)) (E F : Site n) (q c : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d, Pf Δ (valid (E.map f) d) T → Pf Δ (edge (E.map f) d (f c)) T →
      Pf Δ (joint (F.map f) (f q) d) h

def image (e d : Fin n) := ex (entry e.succ d.succ 0)

def Total (Γ : List (HF.Formula n)) (E : Site n) (e : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d, Pf Δ (valid (E.map f) d) T → Pf Δ (image (f e) d) h

/-- The graph action on one specified formula. Reflection needs the
action on the whole forced negation, including all target refinements. -/
def Moves (Γ : List (HF.Formula n)) (E F : Site n) (e : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d y, Pf Δ (valid (E.map f) d) T → Pf Δ (entry (f e) d y) 0 →
      Pf Δ (tr (E.map f) d (f ∘ σ) a) 0 → Pf Δ (tr (F.map f) y (f ∘ τ) a) h

structure At (Γ : List (HF.Formula n)) (E F : Site n) (e p q : Fin n) : Prop where
  pin : Pf Γ (Pin.test E.carrier F.carrier F.order e p) T
  final : Laws Γ F
  vp : Pf Γ (valid F p) T
  vq : Pf Γ (valid F q) T
  qp : Pf Γ (edge F q p) T

theorem At.map (A : At Γ E F e p q) (i : Force.extend f Γ Δ) :
    At Δ (E.map f) (F.map f) (f e) (f p) (f q) :=
  ⟨Pin.move A.pin i, Force.Laws.map A.final i, carryValid i A.vp, carryValid i A.vq,
    carryEdge i A.qp⟩

theorem At.belowImage (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (b : Pf Γ (together F t q d) 0) (u : Pf Γ (entry e d y) 0) :
    Pf Γ (valid F t) T ∧ Pf Γ (edge F t q) T ∧ Pf Γ (edge F t y) (T+16) := by
  have vt := Force.pad (b.left (of_decide_eq_true rfl)) (show 24 ≤ T by decide)
  have z := b.right (of_decide_eq_true rfl)
  have tq := Force.pad (z.left (of_decide_eq_true rfl)) (show 48 ≤ T by decide)
  have td := z.right (of_decide_eq_true rfl)
  have tp := Force.join A.final A.vp A.vq vt tq A.qp
  have k := Pin.applyAt A.pin (Force.pad vd (show T ≤ T+5 by decide))
    (Force.pad vt (by decide)) tp (Force.pad td (by decide)) (Force.pad u (by decide))
  exact ⟨vt,tq,Force.pad k (by decide)⟩

theorem At.conflict (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (b : Pf Γ (together F t q d) 0) (u : Pf Γ (entry e d y) 0)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr F q τ a) h) (no : Pf Γ (tr F y τ (N a)) h) :
    Pf Γ .bot (h+9) := by
  obtain ⟨vt,tq,ty⟩ := A.belowImage vd b u
  have pos := Force.persistBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    A.final sm A.vq vt tq large yes
  have bound : depth (N a) ≤ B+4 := by
    simp only [depth,B]
    omega
  have h₁ : T+16 ≤ h+4 := by unfold T at *; omega
  have out := Force.mp bound no (Force.pad vt ((Nat.le_add_right T 16).trans h₁))
    (Force.pad ty h₁) pos
  exact Force.pad out (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBackward
section


/-! # Reverse transfer below the pin

Introduce a fresh early refinement assuming the forced negation. Two
existential eliminations open a joint lower bound and a graph image.
A contradiction at that lower bound proves forced double negation at
the projection, so regularity proves the original formula there.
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

theorem Moves.map (M : Moves Γ E F e σ τ a h) (i : Force.extend f Γ Δ) :
    Moves Δ (E.map f) (F.map f) (f e) (f ∘ σ) (f ∘ τ) a h := by
  intro l Λ g j d y vd ep u
  exact M (Force.comp i j) d y vd ep u

theorem At.impossible (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (meet : Pf Γ (joint F q d) h) (total : Pf Γ (image e d) h)
    (M : Moves Γ E F e σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (no : Pf Γ (tr E d σ (N a)) 0) (yes : Pf Γ (tr F q τ a) h) :
    Pf Γ .bot (h+105) := by
  let b := together (F.map Fin.succ) 0 q.succ d.succ
  let Δ := b :: Γ.map (rename Fin.succ)
  let z := entry e.succ.succ d.succ.succ 0
  let Θ := z :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have j : Force.extend Fin.succ Δ Θ := fun _ k => .tail _ (List.mem_map_of_mem k)
  have k := Force.comp i j
  have u : Pf Θ z 0 := Force.get List.mem_cons_self
  have t : Pf Θ (together (F.map (Fin.succ ∘ Fin.succ)) 1 q.succ.succ d.succ.succ) 0 :=
    Force.get (.tail _ (List.mem_map_of_mem (f:=rename Fin.succ)
      (show b ∈ Δ from List.mem_cons_self)))
  have v := carryValid k vd
  have neg := M k d.succ.succ 0 v u (carryTr k no)
  have bot := (A.map k).conflict v t u sm large (carryTr k yes) neg
  have y : Pf Δ (image e.succ d.succ) h := carry i total
  have out : Pf Δ .bot (h+57) :=
    Force.pad (y.exE (q:=.bot) bot (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
  exact Force.pad (meet.exE (q:=.bot) out (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (by omega)

/-- Signed reverse transport at an arbitrary projection. Only the
negative image law is required for this direction. -/
theorem At.backward (A : At Γ E F e p q) (early : Laws Γ E)
    (vc : Pf Γ (valid E c) T) (meet : Refine Γ E F q c h) (total : Total Γ E e h)
    (M : Moves Γ E F e σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h) (yes : Pf Γ (tr F q τ a) h) :
    Pf Γ (tr E c σ a) (h+119) := by
  have i := Force.intoBelow Γ E c σ (N a)
  have vd := Force.topValid Γ E c σ (N a)
  have dc := Force.topEdge Γ E c σ (N a)
  have bot := (A.map i).impossible vd (meet i 0 vd dc) (total i 0 vd)
    (Moves.map M i) sm large (Force.get List.mem_cons_self) (carryTr i yes)
  have cost : depth (N (N a)) ≤ B+4 := by simp only [depth,B]; omega
  have nn : Pf Γ (tr E c σ (N (N a))) (h+115) :=
    Force.impI cost (d:=h+105) bot
  exact Force.dneBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    early sm vc (large.trans (Nat.le_add_right h 115)) nn

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBackward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead
section




/-! # The last pin and the graph domain in the actual nineteen slots

Only an image of the early carrier is needed to supply an image of every
early condition. The common graph's downward clause survives the scope
extensions introducing the cut, a refinement and the linked names.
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

open Order.Compose (Hit)
open private Prepared.atLocation Prepared.bearingSize
  from Hub.CodeForceCongruence
open private Prepared.fiveFields from Hub.CodeEquationForward
open private Prepared.Bearing.matrixDepth
  from Hub.ForcingPinnedTest
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Hub.CodeEquationForward

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {R S : Fin n}

def sourceSite (α : Fin 19 → Fin n) (R S : Fin n) : Site n := ⟨α 3,R,S⟩
def targetSite (α : Fin 19 → Fin n) : Site n := ⟨α 14,α 15,α 16⟩

def downward (e : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry e.succ.succ 1 0)
    (.all (.imp (.mem 0 2) (image e.succ.succ.succ 0)))))

theorem totalOfCarrier {k : Nat} (down : Pf Γ (downward e) T)
    (im : Pf Γ (entry e E.carrier y) k) (cost : k+8 ≤ h) (large : 2*T ≤ h) :
    Total Γ E e h := by
  intro m Δ f i d vd
  have u : Pf Δ (downward (f e)) T := carry i down
  have v : Pf Δ (entry (f e) (f E.carrier) (f y)) k := carry i im
  have g := Hit.mk u (show depth (downward (f e)) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Δ ((entry (f e) (f E.carrier) (f y)).imp
      (.all (.imp (.mem 0 (f E.carrier).succ) (image (f e).succ 0)))) (T+4) :=
    (g.atSlot (f E.carrier)).atSlot (f y)
  have x : Hit Δ ((valid (E.map f) d).imp (image (f e) d)) (max (T+4) k+3) :=
    (b.ap v).atSlot d
  exact Force.pad (x.ap vd).pf (by unfold T at *; omega)

theorem downwardAt (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (downward 5) 192 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.right (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  have f := Order.Given.right (Order.Given.split e)
  have g := Order.Given.right (Order.Given.split f)
  exact Order.Given.pf (Order.Given.left (Order.Given.split g))

theorem siteAt (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) :
    Foundation.Data Γ (targetSite α) :=
  ((Prepared.atLocation (R:=HeadSite.R) info.data).map (HeadSite.localExtension Ω)).map i

theorem validAt (i : Force.extend α (HeadSite.expanded Ω) Γ) :
    Pf Γ (valid (targetSite α) (α 13)) T := by
  have t := Prepared.fiveFields (Γ:=Prepared.localAt Ω HeadSite.R)
    (Prepared.bearingSize HeadSite.small) (.tail _ List.mem_cons_self)
  exact carryValid i (carryValid (HeadSite.localExtension Ω) t.2.2.1)

/-- The pin is projected from the original matrix at precisely the slots
used by HeadSite.atHead. The earlier order and name set may be fresh. -/
theorem headAt (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω)
    (R S : Fin n) (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T) :
    At Γ (sourceSite α R S) (targetSite α) (α 5) (α 13) q := by
  have pin : Pf (HeadSite.expanded Ω) (Pin.test 3 14 15 5 13) T := (HeadSite.facts Ω).last
  exact ⟨Pin.move pin i,(siteAt i info).order,validAt i,vq,qp⟩

theorem backwardAt {k : Nat} (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (info : SiteInfo Ω) (R S : Fin n) (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (im : Pf Γ (entry (α 5) (α 3) y) k) (cost : k+8 ≤ h)
    (meet : Refine Γ (sourceSite α R S) (targetSite α) q c h)
    (M : Moves Γ (sourceSite α R S) (targetSite α) (α 5) σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) := by
  have down : Pf Γ (downward (α 5)) T :=
    Force.pad (carry i (downwardAt Ω)) (by decide)
  have all : Total Γ (sourceSite α R S) (α 5) h :=
    totalOfCarrier (E:=sourceSite α R S) down im cost large
  exact (headAt i info R S vq qp).backward early vc meet all M sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinForward
section


/-! # Forward transport from the image of a projection

Use a cut for the pin edge and another for validity of the image. Neither
proof must be squeezed into the height T for a direct use of persistence.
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
open private Line.Ground.depth_bound from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

def Preserves (Γ : List (HF.Formula n)) (E F : Site n) (e : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d y, Pf Δ (valid (E.map f) d) T → Pf Δ (entry (f e) d y) 0 →
      Pf Δ (valid (F.map f) y) h

private theorem costTr (sm : depth a ≤ 2^220) (F : Site n) (q : Fin n) (τ : Fin r → Fin n) :
    price (tr F q τ a) + 64 ≤ K := by
  have ht : depth (tr F q τ a) ≤ 86 + 4*depth a := Line.Ground.depth_bound ..
  unfold price K
  omega

private theorem extendId (b : HF.Formula n) (Γ : List (HF.Formula n)) :
    Force.extend id Γ (b :: Γ) := by
  intro u i
  rw [renameId]
  exact .tail _ i

theorem At.fromImage (A : At Γ E F e p q) (vc : Pf Γ (valid E c) T)
    (qc : Pf Γ (edge F q c) h) (u : Pf Γ (entry e c y) 0)
    (vy : Pf Γ (valid F y) h) (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr F y τ a) h) : Pf Γ (tr F q τ a) (h+14) := by
  have old : T ≤ h := (by decide : T ≤ 2*T).trans large
  have qy : Pf Γ (edge F q y) (h+11) :=
    Force.pad (Pin.applyAt A.pin (Force.pad vc old) (Force.pad A.vq old)
      (Force.pad A.qp old) qc (Force.pad u (Nat.zero_le h))) (by omega)
  let Δ := edge F q y :: Γ
  let Θ := valid F y :: Δ
  have j : Force.extend id Γ Θ :=
    Force.comp (extendId (edge F q y) Γ) (extendId (valid F y) Δ)
  have L : Laws Θ F := Force.Laws.map A.final j
  have v : Pf Θ (valid F y) T := Force.get List.mem_cons_self
  have r : Pf Θ (edge F q y) T := Force.get (.tail _ List.mem_cons_self)
  have step := Force.persistBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    L sm v (carryValid j A.vq) r large (carryTr j yes)
  have out : Pf Θ (tr F q τ a) (h+4) := step
  have vy' : Pf Δ (valid F y) h := vy.weaken (fun _ i => .tail _ i)
  have ht := costTr sm F q τ
  have hd : depth (edge F q y) = 24 := rfl
  exact (qy.cut (vy'.cut out)).enlarge
    (by simp only [price,depth,hd,valid,K] at ht ⊢; omega) (by omega)

/-- Choose the graph image locally, then discharge it and the source
test. The projection edge q ≤ c is in the final order. -/
theorem At.forward (A : At Γ E F e p q) (vc : Pf Γ (valid E c) T)
    (qc : Pf Γ (edge F q c) h) (total : Total Γ E e h)
    (ok : Preserves Γ E F e h) (M : Moves Γ E F e σ τ a h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h) (yes : Pf Γ (tr E c σ a) h) :
    Pf Γ (tr F q τ a) (h+65) := by
  let Δ := tr E c σ a :: Γ
  let Θ := entry e.succ c.succ 0 :: Δ.map (rename Fin.succ)
  have i : Force.extend id Γ Δ := extendId _ _
  have j : Force.extend Fin.succ Δ Θ := fun _ z => .tail _ (List.mem_map_of_mem z)
  have k : Force.extend Fin.succ Γ Θ := Force.comp i j
  have y : Pf Δ (image e c) h := total i c (carryValid i vc)
  have x : Pf Δ (tr E c σ a) 0 := Force.get List.mem_cons_self
  have u : Pf Θ (entry e.succ c.succ 0) 0 := Force.get List.mem_cons_self
  have v := carryValid k vc
  have b := M k c.succ 0 v u (carryTr j x)
  have t := (A.map k).fromImage v (carryEdge k qc) u (ok k c.succ 0 v u) sm large b
  have out : Pf Θ (rename Fin.succ (tr F q τ a)) (h+14) := by
    rw [tr,Line.Ground.renameTranslate]
    exact t
  have z := y.exE (q:=tr F q τ a) out (of_decide_eq_true rfl) (costTr sm F q τ)
  have left := costTr sm E c σ
  have right := costTr sm F q τ
  exact (yes.cut z).enlarge
    (by simp only [price,depth] at left right ⊢; omega) (by omega)

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

theorem forwardAt {k : Nat} (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (info : SiteInfo Ω) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (im : Pf Γ (entry (α 5) (α 3) y) k) (cost : k+8 ≤ h)
    (ok : Preserves Γ (sourceSite α R S) (targetSite α) (α 5) h)
    (M : Moves Γ (sourceSite α R S) (targetSite α) (α 5) σ τ a h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) := by
  have down : Pf Γ (downward (α 5)) T :=
    Force.pad (carry i (downwardAt Ω)) (by decide)
  have all : Total Γ (sourceSite α R S) (α 5) h :=
    totalOfCarrier (E:=sourceSite α R S) down im cost large
  exact (headAt i info R S vq qp).forward vc qc all ok M sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests
section


/-! # Specializing the pin inputs from the original scope

The signed transport and lifting inputs can each be proved once as a
formula in Γ. Their hypotheses are specialized after weakening, even
when the condition and its image are introduced by later binders.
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
open private Line.Ground.depth_bound from Hub.ClassCost

private def twoMore : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ

def action (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n)
    (a : HF.Formula r) : HF.Formula n :=
  .all (.all (.imp (valid (E.map twoMore) 1) (.imp (entry e.succ.succ 1 0)
    (.imp (tr (E.map twoMore) 1 (twoMore ∘ σ) a)
      (tr (F.map twoMore) 0 (twoMore ∘ τ) a)))))

def liftLaw (E F : Site n) (q c : Fin n) : HF.Formula n :=
  .all (.imp (valid (E.map Fin.succ) 0) (.imp (edge (E.map Fin.succ) 0 c.succ)
    (joint (F.map Fin.succ) q.succ 0)))

def carrierLaw (E F : Site n) (e : Fin n) : HF.Formula n :=
  .all (.all (.imp (valid (E.map twoMore) 1) (.imp (entry e.succ.succ 1 0)
    (valid (F.map twoMore) 0))))

theorem actionDepth (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n)
    (a : HF.Formula r) : depth (action E F e σ τ a) ≤ 91 + 4 * depth a := by
  have s : depth (tr (E.map twoMore) 1 (twoMore ∘ σ) a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound ..
  have t : depth (tr (F.map twoMore) 0 (twoMore ∘ τ) a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound ..
  have u : depth (entry e.succ.succ 1 0) = 24 := rfl
  simp only [action,depth,valid,u]
  omega

variable {k : Nat}

theorem Moves.ofAction (x : Pf Γ (action E F e σ τ a) k) (sm : depth a ≤ 2^220+1)
    (cost : k+7 ≤ h) (large : 2*T ≤ h) : Moves Γ E F e σ τ a h := by
  intro l Λ g i d y vd dy yes
  have small : price (action E F e σ τ a) ≤ K := by
    have t := actionDepth E F e σ τ a
    unfold price K
    omega
  have v := (carry i x).specialise d small
  have u := v.specialise y (by
    simp only [action,price,depth] at small ⊢
    omega)
  simp only [rename,tr,Line.Ground.renameTranslate] at u
  have law : Pf Λ ((valid (E.map g) d).imp ((entry (g e) d y).imp
      ((tr (E.map g) d (g ∘ σ) a).imp (tr (F.map g) y (g ∘ τ) a)))) (k+4) := u
  exact Force.pad (Force.ap (Force.ap (Force.ap law vd) dy) yes) (by unfold T at *; omega)

theorem Refine.ofLaw (x : Pf Γ (liftLaw E F q c) k)
    (cost : k+4 ≤ h) (large : 2*T ≤ h) : Refine Γ E F q c h := by
  intro l Λ g i d vd dc
  have u := (carry i x).specialise d (of_decide_eq_true rfl)
  have law : Pf Λ ((valid (E.map g) d).imp ((edge (E.map g) d (g c)).imp
      (joint (F.map g) (g q) d))) (k+2) := u
  exact Force.pad (Force.ap (Force.ap law vd) dc) (by unfold T at *; omega)

theorem Preserves.ofLaw (x : Pf Γ (carrierLaw E F e) k)
    (cost : k+6 ≤ h) (large : 2*T ≤ h) : Preserves Γ E F e h := by
  intro l Λ g i d y vd dy
  have u := ((carry i x).specialise d (of_decide_eq_true rfl)).specialise y
    (of_decide_eq_true rfl)
  have law : Pf Λ ((valid (E.map g) d).imp ((entry (g e) d y).imp
      (valid (F.map g) y))) (k+4) := u
  exact Force.pad (Force.ap (Force.ap law vd) dy) (by unfold T at *; omega)

/-- All non-site inputs are deductions before the negative condition is
introduced. The early carrier only needs some linked object y. -/
theorem backwardSaved {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
    (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) (R S : Fin n)
    (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (im : Pf Γ (entry (α 5) (α 3) y) k)
    (meet : Pf Γ (liftLaw (sourceSite α R S) (targetSite α) q c) k)
    (signed : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ (N a)) k)
    (sm : depth a ≤ 2^220) (cost : k+8 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) :=
  backwardAt i info R S early vq qp vc im cost (Refine.ofLaw meet (by omega) large)
    (Moves.ofAction signed (by simp only [depth]; omega) (by omega) large) sm large yes

/-- Forward transport uses the positive action and the carrier image
law. It does not need the projection lifting law. -/
theorem forwardSaved {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
    (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (im : Pf Γ (entry (α 5) (α 3) y) k)
    (ok : Pf Γ (carrierLaw (sourceSite α R S) (targetSite α) (α 5)) k)
    (pos : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (cost : k+8 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) :=
  forwardAt i info R S vq qp vc qc im cost (Preserves.ofLaw ok (by omega) large)
    (Moves.ofAction pos (by omega) (by omega) large) sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistry
section


/-! # Reading the graph clauses in the actual expanded context

For a component defined by a binary formula P(x,a), reflect its
existence at the early height a. This gives an x with an image y.
Moving P gives P(y,b) at the final height b. Uniqueness by
Extensionality identifies x and y with the sets already in the site.
Membership transfer now gives the carrier law of the forward pin step.
The same argument applies to the order and name set.

This uses actual clauses of Critical.graph. The action on a general
forced negation still requires constructing the corresponding relation
in the reflected enclosure. Membership transfer at the endpoints alone
does not handle the target universal quantifier.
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

open private Prepared.Bearing.matrixDepth
  from Hub.ForcingPinnedTest
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf Order.Given.size
  Order.Given.left Order.Given.right from Hub.CodeEquationForward

def registered (e : Fin n) (c : Clause) := rename (fun _ => e) c.law

structure Registry (Γ : List (HF.Formula n)) (e : Fin n) : Prop where
  read (c : Clause) : c ∈ tests.clauses → Pf Γ (registered e c) 552

theorem Registry.map (g : Registry Γ e) (i : Force.extend f Γ Δ) : Registry Δ (f e) := by
  constructor
  intro c hc
  have t := carry i (g.read c hc)
  rw [registered,Line.rename_comp] at t
  exact t

private theorem selectClause {cs : List Clause} {c : Clause} {l : Nat}
    (all : Pf Γ (rename (fun _ => e) (Clause.laws cs)) l)
    (sm : depth (Clause.laws cs) ≤ 710) (i : c ∈ cs) :
    Pf Γ (registered e c) (l+24*cs.length) := by
  induction cs generalizing l with
  | nil => exact False.elim (List.not_mem_nil i)
  | cons d ds ih =>
    have r := Order.Given.split (Order.Given.mk all ((depth_rename ..).le.trans sm))
    rw [Clause.laws,depth_and] at sm
    rcases List.mem_cons.mp i with rfl | h
    · exact Force.pad (Order.Given.pf (Order.Given.left r)) (by rw [List.length_cons]; omega)
    have k := ih (Order.Given.pf (Order.Given.right r)) (by omega) h
    exact Force.pad k (by rw [List.length_cons]; omega)

private theorem allLaws (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (rename (fun _ => 5) (Clause.laws tests.clauses)) 192 ∧
    depth (Clause.laws tests.clauses) ≤ 710 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.right (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  have f := Order.Given.right (Order.Given.split e)
  have g := Order.Given.right (Order.Given.split f)
  have t := Order.Given.right (Order.Given.split g)
  rw [Premise.atIndex,Line.rename_comp,
    show HeadSite.graphSlots ∘ (fun _ : Fin 1 => 0) = (fun _ => 5) from rfl] at t
  exact ⟨Order.Given.pf t,(depth_rename ..).ge.trans (Order.Given.size t)⟩

theorem registryAt (Ω : List (HF.Formula 1)) :
    Registry (HeadSite.expanded Ω) 5 := by
  obtain ⟨u,v⟩ := allLaws Ω
  constructor
  intro c i
  have t := selectClause (e:=5) u v i
  rw [tests.count] at t
  exact t

theorem lastArrow (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (entry 5 9 11) 144 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.left (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  exact Order.Given.pf (Order.Given.right (Order.Given.split e))

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo
section


/-! # The binary move clause and the one-parameter reflection clause

Instantiate the tuple binders in reverse order. For example the first
two slots of the move conclusion are filled by y and b after x and u
have supplied the corresponding source tuple.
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

open private Clause.keep Clause.slot Clause.moveLaw Clause.reflectLaw
  from Hub.LogicCost
open Force (get ap)

def binary (P : HF.Formula 2) (x u : Fin n) := rename (two x u) P

theorem renBinary (P : HF.Formula 2) (f : Fin n → Fin m) (x u : Fin n) :
    rename f (binary P x u) = binary P (f x) (f u) := by
  rw [binary,Line.rename_comp,SetArithmetic.two_map]
  rfl

def bothWays (P : HF.Formula 2) (x u y v : Fin n) :=
  andF ((binary P x u).imp (binary P y v)) ((binary P y v).imp (binary P x u))

def ready (P : HF.Formula 2) (e x u : Fin n) := andF (image e x) (binary P x u)

def emptyTail : HF.Formula n := .imp .bot .bot

theorem emptyProof (Γ : List (HF.Formula n)) : Pf Γ emptyTail 2 := by
  have t : Pf (HF.Formula.bot :: Γ) .bot 0 := get List.mem_cons_self
  exact t.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem moveExact (P : HF.Formula 2) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.imp (andF (entry 4 2 0) (andF (entry 4 3 1) emptyTail))
        (bothWays P 2 3 0 1))))) := by
  have a : Clause.keep (k:=3) 2 ∘ Clause.slot (k:=1) 2 = two (2 : Fin 5) 3 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have b : Clause.slot (k:=3) 2 = two (0 : Fin 5) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.moveLaw,a,b]
  rfl

private theorem reflectExact (P : HF.Formula 2) :
    Clause.law (.reflect P) =
      .all (.imp (andF (image 1 0) emptyTail)
        (.imp (ex (binary P 0 1)) (ex (ready P 2 0 1)))) := by
  have a : Fin.cases (0 : Fin 3) (Fin.succ ∘ Clause.slot (k:=1) 1) = two (0 : Fin 3) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.reflectLaw,a]
  rfl

private theorem capacity {w : HF.Formula n} (s : depth w ≤ 700) : price w ≤ K := by
  unfold K price
  omega

private theorem ent (e x y : Fin n) : depth (entry e x y) = 24 := rfl
private theorem roomMove (sm : depth P ≤ 470) :
    depth (Clause.law (.move P)) ≤ 520 :=
  (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*2)) 40)

theorem Registry.applyTwo (g : Registry Γ e) (m : Clause.move P ∈ tests.clauses)
    (sm : depth P ≤ 470) (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h) :
    Pf Γ (bothWays P x u y v) (max 560 (h+48)+1) := by
  have s := roomMove sm
  have a := g.read _ m
  rw [registered,moveExact] at a
  rw [moveExact] at s
  have b := a.specialise u (capacity (s.trans (by decide)))
  have c := b.specialise x (capacity (by simp only [depth] at s ⊢; omega))
  have d := c.specialise v (capacity (by simp only [depth] at s ⊢; omega))
  have t := d.specialise y (capacity (by simp only [depth] at s ⊢; omega))
  simp only [bothWays,Line.rename_and,rename,renBinary] at t
  have law : Pf Γ ((andF (entry e x y) (andF (entry e u v) emptyTail)).imp
      (bothWays P x u y v)) 560 := t
  have tail := uv.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have inp := xy.andI tail (of_decide_eq_true rfl)
  have endPf := Force.ap law inp
  exact Force.pad endPf (by omega)

theorem Registry.send (g : Registry Γ e) (m : Clause.move P ∈ tests.clauses)
    (sm : depth P ≤ 470) (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h)
    (hx : Pf Γ (binary P x u) h) : Pf Γ (binary P y v) (max 560 h + 74) := by
  have k := g.applyTwo m sm xy uv
  have p := k.left (capacity (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have endPf := Force.ap p hx
  exact Force.pad endPf (by omega)

theorem Registry.obtainSource (g : Registry Γ e) (m : Clause.reflect P ∈ tests.clauses)
    (sm : depth P ≤ 470) (uv : Pf Γ (entry e u v) h) (hx : Pf Γ (binary P x u) h) :
    Pf Γ (ex (ready P e.succ 0 u.succ)) (max 560 h+40) := by
  have s : depth (Clause.law (.reflect P)) ≤ 515 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*1)) 40)
  have a := g.read _ m
  rw [registered,reflectExact] at a
  rw [reflectExact] at s
  have b := a.specialise u (capacity (s.trans (by decide)))
  simp only [Line.rename_ex,Line.rename_and,ready,rename,renBinary] at b
  have law : Pf Γ ((andF (image e u) emptyTail).imp
      ((ex (binary P 0 u.succ)).imp (ex (ready P e.succ 0 u.succ)))) 554 := b
  have dom : Pf Γ (image e u) (h+12) :=
    Deriv.exI (p:=entry e.succ u.succ 0) v uv (of_decide_eq_true rfl)
  have old : Pf Γ (ex (binary P 0 u.succ)) (h+12) := by
    refine Deriv.exI x ?_ (capacity (by simp only [depth_ex,binary,depth_rename]; omega))
    rw [renBinary]
    exact hx
  have pre := dom.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have endPf := Force.ap (Force.ap law pre) old
  exact Force.pad endPf (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo
