import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeJointMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerFilter
section





/-! # The ground filter for the power name

At a fixed regular stage J, take the empty tags whose child is
live and whose activations are all activations in u. No candidate
for a subset of u occurs among the parameters of Separation. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Hub.CodeFamilyCleanValue
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def coverAt (w : Site n) (b u : Fin n) : HF.Formula n :=
  let W := (w.map Fin.succ).map Fin.succ
  .all (.all (.imp (Force.valid W 1) (.imp (Atoms.EqLogic.active W 1 0 b.succ.succ)
    (Atoms.EqLogic.active W 1 0 u.succ.succ))))

def test (w : Site n) (u r : Fin n) : HF.Formula n :=
  ex (andF (Graph.tag 0 r.succ) (andF (named (w.map Fin.succ) 0)
    (coverAt (w.map Fin.succ) 0 u.succ)))

def description (w : Site n) (u J z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 J.succ) (test (w.map Fin.succ) u.succ 0)))

theorem coverSize (w : Site n) (b u : Fin n) : depth (coverAt w b u) ≤ 90 := by
  have a := activeDepth ((w.map Fin.succ).map Fin.succ) 1 0 b.succ.succ
  have c := activeDepth ((w.map Fin.succ).map Fin.succ) 1 0 u.succ.succ
  simp only [coverAt,Force.valid,depth]; omega

theorem testSize (w : Site n) (u r : Fin n) : depth (test w u r) ≤ 110 := by
  have c := coverSize (w.map Fin.succ) 0 u.succ
  have a := CheckSeparation.tagHeight (0 : Fin (n+1)) r.succ
  simp only [test,depth_ex,depth_and,named,depth]; omega

theorem descriptionSize (w : Site n) (u J z : Fin n) : depth (description w u J z) ≤ 140 := by
  have b := testSize (w.map Fin.succ) u.succ 0
  simp only [description,iffF,depth_and,depth]; omega

theorem testMap (f : Fin n → Fin m) :
    rename f (test w u r) = test (w.map f) (f u) (f r) := rfl

theorem coverMap (f : Fin n → Fin m) :
    rename f (coverAt w b u) = coverAt (w.map f) (f b) (f u) := rfl

def filterTest := test (n:=5) ⟨2,3,4⟩ 1 0

def rule := GroundRules.Rule.separate (n:=4) filterTest (by decide)
  ((testSize ..).trans (by decide))

structure Filtered (Γ : List (HF.Formula n)) (w : Site n) (u J z : Fin n) : Prop where
  law : Pf Γ (description w u J z) 0

theorem Filtered.map (h : Filtered Γ w u J z) (i : Force.extend f Γ Δ) :
    Filtered Δ (w.map f) (f u) (f J) (f z) := ⟨carry i h.law⟩

def plan : BoundedName.Test 4 :=
  ⟨filterTest,by decide,(testSize ..).trans (by decide)⟩

def powerSlots (w : Site n) (u : Fin n) : Fin 4 → Fin n := Fin.cases u (three w.carrier w.order w.names)

theorem asFilter (w : Site n) (u : Fin n) (f : Fin n → Fin m) {J z : Fin m}
    (a : BoundedName.Table Δ plan (f ∘ powerSlots w u) J z) :
    Filtered Δ (w.map f) (f u) J z := by
  have t := a.law
  simp only [BoundedName.describe,BoundedName.Test.atRow,plan,filterTest,testMap] at t
  exact ⟨t⟩

theorem Filtered.table (h : Filtered Γ w u J z) :
    BoundedName.Table Γ plan (powerSlots w u) J z := by
  constructor
  simp only [BoundedName.describe,BoundedName.Test.atRow,plan,filterTest,testMap]
  exact h.law

theorem Filtered.atRow (h : Filtered Γ w u J z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r J) (test w u r))) 2 := by
  have v := h.table.atRow r
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at v
  exact v

theorem Filtered.selected (h : Filtered Γ w u J z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w u r) 51 :=
  ((h.atRow r).left.ap l).right

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem Filtered.live (h : Filtered Γ w u J z) (E : Order.EqEnv Γ) : Live.Rows Γ w z := by
  apply h.table.live
  intro m Δ f i y c r o selected
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at selected
  have g : Hit Δ (test (w.map f) (f u) r) 51 := selected
  unfold test at g
  have l := opening g
  have ord := carry l o
  rw [Graph.orderedEq] at ord
  have x := g.opened
  have t := Family.readTag (E.map (comp i l)) (f w.carrier).succ
    (pad x.right.left.pf (by decide)) x.left.pf ord
  exact pad (g.elim (p:=Family.entryClauses (f w.carrier) (f w.names) y c)
    (e:=720) (done t) (of_decide_eq_true rfl)) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodePair
section




/-! # Matching an observed ordered pair with the row selected by Separation
The fixed singleton is nonempty. It determines both the validity of
every label at that entry and the comparison needed for activation. -/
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

namespace Read

theorem matchRow (E : Order.EqEnv Γ)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24) :
    Pf Γ (.eq x z) 600 ∧ Pf Γ (.eq y c) 600 := by
  let B := op x y r
  let C := op z c r
  have u := ((E.push B).push C).injective (x:=x) (y:=y) (u:=z) (v:=c) (w:=r)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨pad ((u.1.inlineProof (Order.extra B o)).inlineProof k) (by decide),
    pad ((u.2.inlineProof (Order.extra B o)).inlineProof k) (by decide)⟩

theorem moveLabel (E : Order.EqEnv Γ)
    (h : Pf Γ (doubleton s s y) 24) (e : Pf Γ (.eq y c) 600) :
    Pf Γ (doubleton s s c) 1024 := by
  let P := doubleton (0 : Fin 2) 0 1
  have m := E.substitute P (by decide) (d:=600) (two s y) (two s c)
    (Fin.cases (pad (E.refl s) (by decide)) fun _ => e)
  have i : Pf Γ ((doubleton s s y).imp (doubleton s s c)) (600+69+12*depth P) := m
  exact pad (ap i h) (by decide)

theorem clean (E : Order.EqEnv Γ)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24)
    (h : Pf Γ (doubleton s s y) 24) (a : Pf Γ (Force.valid w s) 24)
    (b : Pf Γ (named w x) 24) :
    Pf Γ (Decide.Family.entryClauses w.carrier w.names z c) 4096 := by
  obtain ⟨i,j⟩ := matchRow E k o
  let P := doubleton s s c
  have f := Filter.labelValid (w:=w) (z:=c) (E.push P)
    (pad (Order.extra P a) (by decide)) (get List.mem_cons_self)
  have l := f.inlineProof (moveLabel E h j)
  have g := ap (E.mem i (E.refl w.names)) b
  exact pad (g.andI l (of_decide_eq_true rfl)) (by decide)

theorem below (E : Order.EqEnv Γ) (m : Pf Γ (Filter.mark w t c) 24)
    (h : Pf Γ (doubleton s s y) 24) (e : Pf Γ (.eq y c) 600) :
    Pf Γ (edge w t s) 4096 := by
  let P := doubleton s s c
  have l := Filter.link (r:=s) (E.push P) (Order.extra P m) (get List.mem_cons_self)
  exact pad (l.inlineProof (moveLabel E h e)) (by decide)

end Read
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodePair
