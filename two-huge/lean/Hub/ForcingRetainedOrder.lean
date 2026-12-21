import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePlan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingRetainedOrder
section


/-! # Order witnesses at every retained stage

The last two stages require five projections from the six-stage
conjunction, in addition to the projection from the matrix. Reading
the good-head condition and its order adds three more projections.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open private matrixDepth Bearing.project from Hub.ForcingPinnedTest
open private room from Hub.ForcingPinnedTest
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.left Given.right Given.split
  from Hub.CodeEquationForward

variable {n : Nat} {Γ : List (HF.Formula n)} {a : Fin 8 → Fin n}

private theorem retainedHead (h : Pf Γ (rename a matrix) 0)
    (x : Fin 8) (lo : 1 ≤ x.val) (hi : x.val ≤ 6) :
    Pf Γ (rename a (Premise.atIndex goodHead x)) 192 := by
  have t := Given.mk h
    ((depth_rename a matrix).le.trans (matrixDepth.trans (by decide)))
  have b := Given.split (Given.left (Given.split t))
  have c := Given.split (Given.right b)
  have d := Given.split (Given.right c)
  have e := Given.split (Given.right d)
  have f := Given.split (Given.right e)
  have cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pad (Bearing.project (Given.left b)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left c)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left d)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left e)).2.1 (by decide)
  · exact (Bearing.project (Given.left f)).2.1
  · exact (Bearing.project (Given.right f)).2.1

theorem orderAt (h : Pf Γ (rename a matrix) 0) (x : Fin 8)
    (lo : 1 ≤ x.val) (hi : x.val ≤ 6) :
    Pf Γ (ex (ex (rename (three 0 1 (a x).succ.succ) orderBody))) 256 := by
  let f := fun _ : Fin 1 => a x
  have v := retainedHead h x lo hi
  rw [Premise.atIndex,Line.rename_comp] at v
  have sm := (depth_rename f goodHead).le.trans Critical.goodHeadDepth
  change Pf Γ (rename f (andF Orders.limitStage (ex (ex orderBody)))) 192 at v
  change depth (rename f (andF Orders.limitStage (ex (ex orderBody)))) ≤ 550 at sm
  rw [Line.rename_and] at sm v
  have k := v.right ((Nat.le_add_right _ 64).trans (room sm (by decide)))
  rw [Line.rename_ex,Line.rename_ex] at k
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 (a x).succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [eq] at k
  exact pad k (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingRetainedOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingRetainedPairs
section



/-! # Opening the five pairs of order witnesses from the retained graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open private bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private room from Hub.ForcingPinnedTest
namespace Five
variable {n d : Nat} {Γ : List (HF.Formula n)} {a : Fin 8 → Fin n}
  {Ω : List (HF.Formula 1)}

def add (Γ : List (HF.Formula n)) (x : Fin n) :=
  rename (three 0 1 x.succ.succ) orderBody :: Γ.map (rename (shiftSlots n 2))

theorem into (Γ : List (HF.Formula n)) (x : Fin n) :
    Force.extend (shiftSlots n 2) Γ (add Γ x) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

private theorem push (h : Pf Γ (rename a matrix) 0) (x : Fin n) :
    Pf (add Γ x) (rename (shiftSlots n 2 ∘ a) matrix) 0 := by
  rw [← Line.rename_comp]
  exact carry (into Γ x) h

private theorem takePair {v : HF.Formula n}
    (h : Pf Γ (rename a matrix) 0) (x : Fin 8) (lo : 1 ≤ x.val) (hi : x.val ≤ 6)
    (size : price v + 64 ≤ K)
    (body : Pf (add Γ (a x)) (rename (shiftSlots n 2) v) d) :
    Pf Γ v (max 256 (d+96)+3) := by
  let u := rename (three 0 1 (a x).succ.succ) orderBody
  have sm : depth (telescope n 2 u) ≤ 556 := by
    rw [telescopeDepth,show depth u = depth orderBody from depth_rename _ _]
    exact Nat.add_le_add_right bounds.1 _
  exact openBlock (n:=n) (m:=2) (u:=u) (v:=v)
    (orderAt h x lo hi) body (room sm (by decide)) size

def atU (Ω : List (HF.Formula 1)) := add (retained Ω) 2
def atLambda (Ω : List (HF.Formula 1)) := add (atU Ω) 5
def atA (Ω : List (HF.Formula 1)) := add (atLambda Ω) 8
def atV (Ω : List (HF.Formula 1)) := add (atA Ω) 11

/-- The first ten slots are the pairs for b, v, a, λ and u, each in
carrier then relation order. The last nine are the original graph and input. -/
def context (Ω : List (HF.Formula 1)) := add (atV Ω) 14

theorem extension (Ω : List (HF.Formula 1)) :
    Force.extend (shiftSlots 9 10) (retained Ω) (context Ω) :=
  Force.comp (into (retained Ω) 2) (Force.comp (into (atU Ω) 5)
    (Force.comp (into (atLambda Ω) 8) (Force.comp (into (atA Ω) 11) (into (atV Ω) 14))))

private theorem roomMap {m : Nat} {v : HF.Formula m} (sm : price v + 64 ≤ K)
    (f : Fin m → Fin n) : price (rename f v) + 64 ≤ K := by
  rw [price,depth_rename]
  exact sm

/-- Each pair costs 96 for the two existential rules and 3 for the cut. -/
theorem eliminate {v : HF.Formula 9} (sm : price v + 64 ≤ K)
    (body : Pf (context Ω) (rename (shiftSlots 9 10) v) d) :
    Pf (retained Ω) v (max 256 d + 495) := by
  have h : Pf (retained Ω) (rename Fin.castSucc matrix) 0 := get List.mem_cons_self
  have j := push h 2
  have k := push j 5
  have l := push k 8
  have m := push l 11
  have b := takePair m 6 (by decide) (by decide) (roomMap sm (shiftSlots 9 8))
    (d:=d) (by rw [Line.rename_comp]; exact body)
  have c := takePair l 5 (by decide) (by decide) (roomMap sm (shiftSlots 9 6))
    (d:=max 256 (d+96)+3) (by rw [Line.rename_comp]; exact b)
  have e := takePair k 4 (by decide) (by decide) (roomMap sm (shiftSlots 9 4))
    (d:=max 256 d+198) (by rw [Line.rename_comp]; exact pad c (by omega))
  have f := takePair j 3 (by decide) (by decide) (roomMap sm (shiftSlots 9 2))
    (d:=max 256 d+297) (by rw [Line.rename_comp]; exact pad e (by omega))
  exact pad (takePair h 2 (by decide) (by decide) sm f) (by omega)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingRetainedPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingRetainedTables
section


/-! # Carrier, order and DC facts in any extension of the five-pair context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open private bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private Paid Paid.mk Paid.pf Paid.split from Hub.CodeEquationForward
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open Pin (P)
namespace Five
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n}

structure Table (Γ : List (HF.Formula n)) (p r x : Fin n) : Prop where
  carrier : Pf Γ (Pin.carrier p x) 48
  order : Pf Γ (Pin.relation r x) 48
  dc : Pf Γ (rename (three p r x) dcOrder) 48

private theorem table (x : Fin m) {g : Fin (m+2) → Fin n}
    (i : Force.extend g (add Δ x) Γ) :
    Table Γ (g 0) (g 1) (g x.succ.succ) := by
  have h : Pf Γ (rename g (rename (three 0 1 x.succ.succ) orderBody)) 0 :=
    get (i _ List.mem_cons_self)
  rw [Line.rename_comp,SetArithmetic.three_map] at h
  have sm := (depth_rename (three (g 0) (g 1) (g x.succ.succ)) orderBody).le.trans bounds.1
  simp only [orderBody,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at sm h
  have k := Paid.mk h
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 24).trans (by decide))
  obtain ⟨a,t⟩ := Paid.split k
  obtain ⟨b,c⟩ := Paid.split t
  exact ⟨pad (Paid.pf a) (by decide),Paid.pf b,Paid.pf c⟩

structure All (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) : Prop where
  u : Table Γ (f 8) (f 9) (f 12)
  middle : Table Γ (f 6) (f 7) (f 13)
  a : Table Γ (f 4) (f 5) (f 14)
  v : Table Γ (f 2) (f 3) (f 15)
  b : Table Γ (f 0) (f 1) (f 16)

theorem tables (i : Force.extend f (context Ω) Γ) : All Γ f := by
  have j := Force.comp (into (atV Ω) 14) i
  have k := Force.comp (into (atA Ω) 11) j
  have l := Force.comp (into (atLambda Ω) 8) k
  have m := Force.comp (into (atU Ω) 5) l
  exact ⟨table (Δ:=retained Ω) 2 m, table (Δ:=atU Ω) 5 l, table (Δ:=atLambda Ω) 8 k,
    table (Δ:=atA Ω) 11 j, table (Δ:=atV Ω) 14 i⟩

/-- The two mixed conditions d and q, name domain N and checked name z
complete the nineteen slots. The ten table variables come from the graph. -/
def slots (f : Fin 19 → Fin n) (d q N z : Fin n) (i : Fin 19) : Fin n :=
  match i.val with
  | 0 => f 8
  | 1 => f 2
  | 2 => f 3
  | 3 => f 4
  | 4 => d
  | 5 => f 10
  | 6 => f 11
  | 7 => f 12
  | 8 => f 13
  | 9 => f 14
  | 10 => f 15
  | 11 => f 16
  | 12 => f 17
  | 13 => q
  | 14 => f 0
  | 15 => f 1
  | 16 => N
  | 17 => z
  | _ => f 18

variable {d q N z : Fin n}
theorem graphSlots (f : Fin 19 → Fin n) (d q N z : Fin n) :
    Pin.graphFields (slots f d q N z) = f ∘ shiftSlots 9 10 ∘ Fin.castSucc := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))) i

theorem All.pins (h : All Γ f) : Pin.Tables Γ (slots f d q N z) :=
  ⟨pad h.u.carrier (by decide),pad h.v.carrier (by decide),pad h.v.order (by decide),
   pad h.a.carrier (by decide)⟩

theorem All.lastSets (h : All Γ f)
    (names : Pf Γ (rename (two N (f 16)) NameTests.nameSet) (P-48)) :
    Pf Γ (rename (Pin.fields (slots f d q N z)) terminal) P := by
  have a : Prepared.Part Γ (rename (Pin.fields (slots f d q N z)) terminal) (P-48) 48 := by
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    exact Prepared.both (Prepared.one (pad h.b.carrier (by decide)))
      (Prepared.both (Prepared.one (pad h.b.order (by decide))) (Prepared.one names))
  exact pad (a (by rw [price,depth_rename]; exact
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 terminalDepth) 24).trans (by decide))) (by decide)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingRetainedTables
