import Hub.CodeInitialExclusionDense
import Hub.CodeSiteRankPairReverse
import Q5Bounds.Choice.LongPaths
import Hub.CodeSitePowerCommonRead
import Hub.ForcingCrossStep
import Hub.CodeJointMember
import Hub.CodeSitePowerCommonRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPick
section




/-! # The bounded name for the path

At index i accept b when a path through the earlier indices admits
b as its next least-listed move. Use the same formula at every length.
The forced pair test in the filter allows any equivalent pair name.
The bounding set provides one concrete pair name for every required row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt)
open GraphKit (depth depth_and depth_ex depth_rename)
open DC.First
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Test Table)
open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)
open Q5Bounds.Choice.SetForcing
open private Paths.pathF Paths.pickF from Q5Bounds.Choice.LongPaths
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b z r c η Y B F S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

/-- Slots are the checked ordinal, its value, the range, the rule,
the listing graph and the checked length of the listing. -/
def nextF : HF.Formula 6 :=
  ex (andF (Paths.pathF 3 4 6 5 0 1) (Paths.pickF 3 4 6 5 0 2))

theorem nextDepth : depth nextF ≤ 76 := by decide +kernel

def slots (i b Y B F S : Fin n) : Fin 6 → Fin n :=
  Fin.cases i (Fin.cases b (Fin.cases Y (three B F S)))

def nextAt (w : Site n) (p i b Y B F S : Fin n) :=
  tr p w.carrier w.order (slots i b Y B F S) nextF

theorem slotsMap (f : Fin n → Fin m) :
    f ∘ slots i b Y B F S = slots (f i) (f b) (f Y) (f B) (f F) (f S) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))

theorem nextMap (f : Fin n → Fin m) :
    rename f (nextAt w p i b Y B F S) =
      nextAt (w.map f) (f p) (f i) (f b) (f Y) (f B) (f F) (f S) := by
  unfold nextAt tr
  rw [renameAtomic,slotsMap]
  rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPick

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionName
section



/-! # The bounded name for the path

At index i accept b when a path through the earlier indices admits
b as its next least-listed move. Use the same formula at every length.
The forced pair test in the filter allows any equivalent pair name.
The bounding set provides one concrete pair name for every required row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt)
open GraphKit (depth depth_and depth_ex depth_rename)
open DC.First
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Test Table)
open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)
open Q5Bounds.Choice.SetForcing
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b z r c η Y B F S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def fields (w : Site n) (η q Y B F S r z c p a i b : Fin n) :=
  andF (nextAt w p i b Y B F S)
    (andF (pairAt w p i b z)
      (andF (op z c r) (andF (doubleton p p c)
        (andF (Force.valid w p) (andF (edge w p q) (andF (.mem a η) (checkAt i a)))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w η q Y B F S r z c p a i b) =
      fields (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) (f z) (f c)
        (f p) (f a) (f i) (f b) := by
  simp only [fields,Line.rename_and,nextMap,pairAt,tr,renameAtomic,SetArithmetic.three_map,
    Decide.renCheck]
  rfl

def clause (w : Site n) (η q Y B F S r : Fin n) :=
  let j : Fin n → Fin (n+6) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (fields (w.map j) (j η) (j q) (j Y) (j B) (j F) (j S)
    (j r) 5 4 3 2 1 0))))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w η q Y B F S r) =
      clause (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

/-- Putting the most complex conjunct first keeps the entire filter
within the existing bound for privileged Separation tests. -/
def filter := clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0

private theorem fieldsSize (w : Site n) (η q Y B F S r z c p a i b : Fin n) :
    depth (fields w η q Y B F S r z c p a i b) ≤ 392 := by
  have go : depth (nextAt w p i b Y B F S) ≤ 390 :=
    (forceDepth nextF p w.carrier w.order (slots i b Y B F S)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 nextDepth) 86)
  have pr : depth (pairAt w p i b z) ≤ 162 :=
    (forceDepth (op 0 1 2) p w.carrier w.order (three i b z)).trans (by decide +kernel)
  have ch := Decide.CheckSeparation.checkHeight i a
  have sm : depth (andF (op z c r) (andF (doubleton p p c)
      (andF (Force.valid w p) (andF (edge w p q) (andF (.mem a η) (checkAt i a)))))) ≤ 100 :=
    by
      have h₁ : depth (op z c r) ≤ 19 := of_decide_eq_true rfl
      have h₂ : depth (doubleton p p c) ≤ 19 := of_decide_eq_true rfl
      have h₃ : depth (edge w p q) ≤ 24 := of_decide_eq_true rfl
      have h₄ : depth (Force.valid w p) = 0 := rfl
      have h₅ : depth (HF.Formula.mem a η) = 0 := rfl
      simp only [depth_and,h₅,h₄]; omega
  rw [fields,depth_and,depth_and]
  omega

private theorem packSize (P : HF.Formula 15) (sm : depth P ≤ 392) :
    depth (ex (ex (ex (ex (ex (ex P)))))) ≤ 410 := by
  simp only [depth_ex]
  omega

theorem filterSize : depth filter ≤ 410 := by
  unfold filter clause
  apply packSize
  exact fieldsSize ..

def test : Test 8 := ⟨filter, by decide, filterSize.trans (by decide)⟩

def params (w : Site n) (η q Y B F S : Fin n) : Fin 8 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases η (Fin.cases q
    (Fin.cases Y (three B F S)))))

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w η q Y B F S = params (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))))

theorem evalRow (w : Site n) (η q Y B F S r : Fin n) :
    test.atRow (params w η q Y B F S) r = clause w η q Y B F S r := by
  change rename _ (clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0) = _
  rw [clauseMap]
  rfl

abbrev Name (Γ : List (HF.Formula n)) (w : Site n) (η q Y B F S H T : Fin n) :=
  Table Γ test (params w η q Y B F S) H T

theorem carryName {H T : Fin n} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (h : Name Γ w η q Y B F S H T) (l : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f H) (f T) := by
  unfold Name
  rw [← paramsMap]
  exact h.map l

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionWrite
section


/-! # Inserting a legal row into the selected path name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth depth_rename)
open DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (pairAt link)
open Search.Reflection.Operation.Forward.Joint
open Hierarchy.FirstHead (renameAtomic)
open Order.Compose (Goal done)
open Atoms.EqLogic (active memAt)
open private Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b z r c η Y B F S H T : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

theorem put (h : Name Γ w η q Y B F S H T) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (.mem r T) (d+272) := by
  have row : Order.Compose.Goal Γ (fields w η q Y B F S r z c p a i b) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done low).leftRight ((done lt).leftRight (done chk)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w η q Y B F S r) (d+240) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=d+228) z ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+216) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+204) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+192) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+180) i ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+168) b ?_
    rw [fieldsMap]
    exact row
  rw [←evalRow] at ok
  exact pad (h.put (e:=d+240) l (ok ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

theorem activate (h : Name Γ w η q Y B F S H T) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) 0) (tag : Pf Γ (doubleton p p c) 0)
    (v : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d)
    (O : Force.Preorder Γ w) : Pf Γ (Atoms.EqLogic.active w p z T) (max d (2^240)+512) := by
  let D := max d (2^240)
  have small : d ≤ D := le_max_left ..
  have u := put (d:=D) h (pad l small) (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _))
    (pad v (by unfold D; omega)) (pad low small) (pad lt small) (pad chk small)
    (pad pr small) (pad go small)
  have x := Decide.Graph.entryIntro o u
  exact pad (Filter.activateAt v v (pad (ap (O.refl _) v) (by decide))
    tag x (by unfold D; omega)) (by unfold D; omega)

/-- Both slots of the tag are built at p, after seeing the chosen
index and value. The bound is the only input that predates them. -/
theorem write (h : Name Γ w η q Y B F S H T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (v : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) d)
    (lt : Pf Γ (.mem a η) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (nextAt w p i b Y B F S) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f z) c r) 0 →
        Pf Δ (.mem r (f H)) d) :
    Pf Γ (Link w p T i b) (max d (2^244)+1400) := by
  let C := doubleton p.succ p.succ 0
  let P := op z.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have j := Order.added C Γ
  have l := Order.added P Δ
  have g := comp j l
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry l (Force.get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := Force.get List.mem_cons_self
  have pr' := carryAt g pr
  rw [SetArithmetic.three_map] at pr'
  have go' := carry g go
  rw [nextMap] at go'
  have r := activate (carryName h g) (room g 1 0 c o) o c
    (carryValid g v) (carryEdge g low) (carry g lt) (Decide.carryCheck g chk) pr' go' (O.map g)
  have sz := (Atoms.EqLogic.activeDepth w p z T).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair j pair) z.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w p z T)) (e:=max d (2^240)+512)
    (by rw [Line.rename_comp]; exact r)
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have act := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active w p z T) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad (link A O v pr (Decide.childMember A v act)) (by unfold Force.T; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionAllocation
section


/-! # Choosing a single set of all legal path rows

The two supports are the literal children of the checked length and
of the value name Y. Bounding the children of Y directly avoids a
separate ground construction with the graph's double union.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open Force (Site Pf pad ap get carry comp checkAt)
open HeadForcing.Dependent.Transition (Ground withGround)
open Atoms.Equation (Unions bounded allBounded domainDepth boundsDepth openOne)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (withTable)
open Hierarchy.FirstHead (powerLaw)
open DecoderArithmetic.Values (closedMap)
open Decide.Graph (carryPair)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {t p q i a b η Y B F S H T : Fin n}

structure Allocated (Γ : List (HF.Formula n)) (w : Site n) (t η q Y B F S T : Fin n) : Prop where
  witnesses : ∃ I H, Pf Γ (Atoms.Equation.bounded w I t) 24 ∧ HeadForcing.Dependent.Transition.Ground Γ w I Y H ∧ Name Γ w η q Y B F S H T

theorem Allocated.map {f : Fin n → Fin m} (h : Allocated Γ w t η q Y B F S T)
    (j : Force.extend f Γ Δ) :
    Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) (f T) := by
  obtain ⟨I,H,s,g,r⟩ := h.witnesses
  exact ⟨f I,f H,carry j s,g.map j,carryName r j⟩

theorem allocate {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (w : Site n) (t η q Y B F S : Fin n)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ T, Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ .bot d) : Pf Γ .bot (max 626 d+1200) := by
  refine pad (openOne (q:=.bot) (e:=max 626 d+1056) (allBounded E pair un w t t)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j both
  have bound := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  have z : Pf Θ (ex (empty 0)) 512 := carry j zero
  refine pad (HeadForcing.Dependent.Transition.withGround (d:=d+96) (w.map Fin.succ) 0 Y.succ (E.map j)
    (carryPair j pair) (un.map j) (DecoderArithmetic.Values.closedMap j pwr) z ?_) (by omega)
  intro m Δ f k H g
  have c := comp j k
  let σ := f ∘ Fin.succ
  refine Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName.withTable (P:=test) (ready.map c) paid
    (params (w.map σ) (σ η) (σ q) (σ Y) (σ B) (σ F) (σ S)) H ?_
  intro l Ξ u r T tab
  rw [paramsMap] at tab
  exact body (comp c r) T ⟨u (f 0),u H,carry (comp k r) bound,g.map r,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionAllocation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDecode
section



/-! # Reading the checked index and legal move of an active row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_rename)
open Order.Compose (Hit)
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Union.single from Hub.CodeSiteRankPowerEntry
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q i a b η Y B F S r z c u H T t : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

theorem read (row : Hit Γ (test.atRow (params w η q Y B F S) r) 51)
    (sz : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b, Hit Δ (fields (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) z c p a i b) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+512) := by
  rw [evalRow] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+72) h₄ s₄ ?_) (by omega)
  intro _ u h₅ s₅
  refine pad (Union.single (d:=d) h₅ s₅ ?_) (by omega)
  intro Ξ e h _
  simp only [Line.rename_comp]
  have ok := comp i (comp j (comp k (comp l (comp u e))))
  exact go ok 5 4 3 2 1 0 h

theorem unpackLabel (E : Order.EqEnv Γ)
    (o : Pf Γ (op z c r) 72) (label : Pf Γ (doubleton p p c) 96)
    (obs : Pf Γ (op u t r) 24) (stamp : Pf Γ (Filter.mark w q t) 24) :
    Pf Γ (.eq z u) 800 ∧ Pf Γ (edge w q p) 4400 := by
  let Λ := op z c r :: doubleton p p c :: Γ
  have j : Force.extend id Γ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have m := Union.Read.matchRow (x:=z) (y:=c) (r:=r) (z:=u) (c:=t)
    (E.map j) (get List.mem_cons_self) (carry j obs)
  have lo := Union.Read.below (w:=w) (s:=p) (t:=q) (c:=t)
    (E.map j) (carry j stamp) (get (.tail _ List.mem_cons_self)) m.2
  exact ⟨pad ((m.1.inlineProof (Order.extra _ o)).inlineProof label) (by decide),
    pad ((lo.inlineProof (Order.extra _ o)).inlineProof label) (by decide)⟩

private theorem pairMap (f : Fin n → Fin m) : rename f (pairAt w p a b c) =
    pairAt (w.map f) (f p) (f a) (f b) (f c) := by
  unfold pairAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  rfl

private theorem replace (E : Order.EqEnv Γ) (e : Pf Γ (.eq z u) 800)
    (h : Pf Γ (pairAt w p i b z) 48) :
    Pf Γ (pairAt w p i b u) 5200 := by
  let P := pairAt (w.map Fin.succ) p.succ i.succ b.succ 0
  have small : depth P ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (op (0:Fin 3) 1 2)
      p.succ w.carrier.succ w.order.succ (three i.succ b.succ 0)).trans (by decide +kernel)
  let f : Fin (n+1) → Fin n := Fin.cases z id
  let g : Fin (n+1) → Fin n := Fin.cases u id
  have c : ∀ j, Pf Γ (.eq (f j) (g j)) 800 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have v := E.substitute P (small.trans (by decide)) f g c
  unfold P at v
  rw [pairMap,pairMap] at v
  have v' : Pf Γ ((pairAt w p i b z).imp (pairAt w p i b u)) (800+69+12*depth P) := v
  exact pad (ap v' h) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Every active child of the bounded name is forced to be a pair at a
checked index below the length, with the same move at the current condition. -/
theorem Allocated.inspect (tab : Allocated Γ w t η q Y B F S T)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vu : Pf Γ (Force.valid w u) 512)
    (obs : Pf Γ (Atoms.EqLogic.active w u z T) 512)
    (size : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a i b, Pf Δ (.mem a (f η)) 168 → Pf Δ (checkAt i a) 168 →
      Pf Δ (pairAt (w.map f) (f u) i b (f z)) (2^240) →
      Pf Δ (nextAt (w.map f) (f u) i b (f Y) (f B) (f F) (f S)) (2^240) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+1100) := by
  obtain ⟨_,_,_,_,h⟩ := tab.witnesses
  refine pad (h.readActive (d:=d+512) obs size ?_) (by omega)
  intro m Δ f l tag r o mark _ row
  rw [paramsMap] at row
  refine read (d:=d) row (Order.room ((depth_rename f Q).le.trans size)) ?_
  intro k Ξ g j z' c p a i b hit
  unfold fields at hit
  have e := comp l j
  have sub := hit.right.right
  obtain ⟨eq,lo⟩ := unpackLabel (w:=w.map (g ∘ f)) (q:=g (f u)) (E.map e)
    sub.left.pf sub.right.left.pf
    (show Pf Ξ (op (g (f z)) (g tag) (g r)) 24 from carry j o) (carry j mark)
  have vp := pad sub.right.right.left.pf (by decide : 120 ≤ 512)
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have o' := O.map e
  have act := carryValid e vu
  have pa := HeadForcing.Dependent.Transition.pairBelow o' vp act low
    (replace (E.map e) eq hit.right.left.pf)
  have mv := descend (a:=nextF) (σ:=slots i b (g (f Y)) (g (f B)) (g (f F)) (g (f S))) o'
    .arrow (nextDepth.trans (by decide)) vp act low hit.left.pf
  rw [Line.rename_comp]
  exact body e a i b sub.right.right.right.right.left.pf sub.right.right.right.right.right.pf
    (pad pa (by decide)) (pad mv (by have := nextDepth; omega))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
section



/-! # Reading the move predicate from a forced path entry

The stored row and the observation can use different representatives
for both coordinates. Decode the row and use injectivity before applying
formula congruence, at the condition where the two pairs agree.
-/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p u x y q i a b η Y B F S r z c H T t : Fin n}

theorem regularEx {P : HF.Formula (k+1)} {σ : Fin k → Fin n}
    (O : Force.Preorder Γ w) (small : depth (ex P) ≤ 140)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) 0 →
        (∀ {l} {Θ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Θ →
          ∀ r, Pf Θ (Force.valid (w.map (g ∘ f)) r) 512 →
            Pf Θ (edge (w.map (g ∘ f)) r (g v)) (2^239) →
            Pf Θ (tr r (g (f w.carrier)) (g (f w.order)) ((g ∘ f) ∘ σ) (ex P)) d →
            Pf Θ .bot (max d (2^240)+10)) → Pf Δ .bot e) :
    Pf Γ (tr p w.carrier w.order σ (ex P)) (e+10) := by
  let A := HF.Formula.all (.imp P .bot)
  change depth (.imp A .bot) ≤ 140 at small
  refine introAt (a:=A) (b:=.bot) p small ?_
  intro m Δ f j v vv low deny
  have vv' : Pf Δ (Force.valid (w.map f) v) 512 := pad vv (by decide)
  refine body j v vv' low ?_
  intro l Θ g h r vr rv yes
  have s : depth A ≤ 140 := by rw [depth] at small; omega
  have vv₁ := carryValid h vv'
  have no := descend (a:=A) (O.map (comp j h)) (.every .arrow) s
    vv₁ vr rv (carryAt h deny)
  have rr := ap ((O.map (comp j h)).refl r) vr
  exact pad (applyAt (a:=A) (b:=.bot) small yes vr rr no) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
private theorem reverseEq (A : Foundation.Data Γ w)
    (hp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (eqAt w p x y) d) :
    Pf Γ (eqAt w p y x) (d+Force.T) := by
  let l := Force.addContext Γ (eqAt w p x y)
  have rev := (A.map l).symmetry (x:=x) (y:=y) (carryValid l hp) (get List.mem_cons_self)
  exact rev.inlineProof h

theorem congrNext (A : Foundation.Data Γ w)
    (hp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (eqAt w p i x) (2^248+30000))
    (by' : Pf Γ (eqAt w p b y) (2^248+30000))
    (yes : Pf Γ (nextAt w p i b Y B F S) (2^241)) :
    Pf Γ (nextAt w p x y Y B F S) (2^248+2^246) := by
  let k := 2^248+2^245
  have self (v : Fin n) : Pf Γ (eqAt w p v v) k := pad (ap (A.here.refl p v) hp) (by decide)
  have revI := reverseEq A hp ix
  have revB := reverseEq A hp by'
  have same : EqualAt Γ w p (slots i b Y B F S) (slots x y Y B F S) k :=
    ⟨Fin.cases (pad ix (by decide)) (Fin.cases (pad by' (by decide))
        fun j => self (tail B F S Y j)),
     Fin.cases (pad revI (by decide)) (Fin.cases (pad revB (by decide))
        fun j => self (tail B F S Y j))⟩
  have law := same.transfer (a:=nextF) A hp (by decide) (nextDepth.trans (by decide))
  exact pad (ap law yes) (by have := nextDepth; unfold k; omega)

theorem Allocated.ofLink (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Link w p T x y) d) :
    Pf Γ (nextAt w p x y Y B F S) (max d (2^248+2^246)+6000) := by
  let k := 2^248+2^246
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sn := nextDepth.trans (by decide : 76 ≤ 140)
  refine pad (regularEx (σ:=slots x y Y B F S) (d:=k) (e:=max d k+5600) C.O sn ?_) (by unfold k; omega)
  intro m Δ f j v vv low take
  have e := C.map j
  have down := descend (a:=entry (0:Fin 3) 1 2) e.O .arrow sm (carryValid j vp)
    vv (pad low (by decide)) (carryAt j h)
  rw [SetArithmetic.three_map] at down
  refine pad (Short.openLink (e:=k+3800) e vv down ?_) (by unfold k; omega)
  intro l Ξ g u r z vr rv act pair
  have ju := comp j u
  refine pad ((tab.map ju).inspect (d:=k+2100) (Q:=.bot) (C.E.map ju) (C.O.map ju)
    vr act (of_decide_eq_true rfl) ?_) (by omega)
  intro a Λ l' v' _ i b _ _ o mv
  have all := comp ju v'
  have hpair := carry v' pair
  rw [Short.Inject.pairRename] at hpair
  have vr' := carryValid v' vr
  refine pad (Short.Inject.inject (e:=k+1000) (C.A.map all) (C.O.map all)
    vr' o hpair ?_) (by unfold k; omega)
  intro n' Θ j' z' r' live toR eqI eqB
  have back := comp (comp u v') z'
  have path := comp j back
  have vr₁ := carryValid z' vr'
  have mv₁ := carry z' mv
  rw [nextMap] at mv₁
  have low₁ := descend (a:=nextF) (C.O.map path) .arrow sn vr₁ live
    (pad toR (by decide)) mv₁
  have yes := congrNext (C.A.map path) live eqI eqB (pad low₁ (by omega))
  have liveV := carryValid back vv
  have edgeV := carryEdge (comp v' z') rv
  have edge₁ := chainJoin (C.O.map path) liveV vr₁ live toR edgeV
  refine pad (take back r' live (pad edge₁ (by decide)) ?_) (by unfold k; omega)
  rw [slotsMap]
  exact yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortRead
section


/-! # Decoding a comparison to an actual ground row -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- The rule at an active child only reads the ground list. Both
ordered-pair arguments are still unknown at its invocation. -/
def Read (Γ : List (HF.Formula n)) (w W : Site n) (F κ B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p c (f B)) 512 →
    ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ x y r, Pf Ξ (ordered x y r) 24 → Pf Ξ (checkAt (g c) r) 512 →
        Arc Ξ (w.map (g ∘ f)) (W.map (g ∘ f)) (g (f F)) (g (f κ)) (g p) x y (2^244) →
        Pf Ξ .bot e) → Pf Δ .bot (max e (2^248)+2^242)

structure Row (Γ : List (HF.Formula n)) (w W : Site n) (F κ p x y i j a b : Fin n) : Prop where
  ca : Pf Γ (checkAt a i) 512
  cb : Pf Γ (checkAt b j) 512
  left : Pf Γ (eqAt w p x a) (2^248+30000)
  right : Pf Γ (eqAt w p y b) (2^248+30000)
  laws : Arc Γ w W F κ p i j (2^244+12)

theorem Row.map (u : Row Γ w W F κ p x y i t a b) (j : Force.extend f Γ Δ) :
    Row Δ (w.map f) (W.map f) (f F) (f κ) (f p) (f x) (f y) (f i) (f t) (f a) (f b) :=
  ⟨carryCheck j u.ca,carryCheck j u.cb,carryEq j u.left,carryEq j u.right,u.laws.map j⟩

theorem Read.decode (u : Read Γ w W F κ B) (C : Rules Γ w) (route : Preserves Γ w W)
    (vp : Pf Γ (Force.valid w p) 512) (v : Pf Γ (Link w p B x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i j a b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Row Δ (w.map f) (W.map f) (f F) (f κ) q (f x) (f y) i j a b → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^243) := by
  let bnd := max e (2^248+100000)
  refine pad (openLink (e:=bnd+2^242+700) C vp v ?_) (by unfold bnd; omega)
  intro m Δ f k q c vq qp act pr
  refine pad (u (e:=bnd+650) k q c vq act ?_) (by unfold bnd; omega)
  intro l Ξ g j i t r ord check arc
  have kj := comp k j
  refine pad (withCheck (Q:=.bot) (d:=bnd+600) (C.checks.map kj) i
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o Θ h z a ca
  have kjz := comp kj z
  refine pad (withCheck (Q:=.bot) (d:=bnd+550) (C.checks.map kjz) (h t)
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o' Λ α z' b cb
  have all := comp kjz z'
  have both := comp z z'
  have jboth := comp j both
  have D := C.map all
  have v₁ := carryValid jboth vq
  have c₁ := carryCheck z' ca
  have c₂ := carryCheck both check
  have ord' : Pf Λ (ordered (α (h i)) (α (h t)) (α (h r))) 24 := carry both ord
  have yes := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v₁
    (pad c₁ (by decide)) (pad cb (by decide)) c₂ ord'
  have actual := carry jboth pr
  rw [Inject.pairRename] at actual
  refine pad (Inject.inject (e:=e) D.A D.O v₁ actual yes ?_) (by unfold bnd; omega)
  intro o'' Υ β z'' s vs sq left right
  have full := comp all z''
  have rest := comp jboth z''
  have O := C.O.map full
  have vq' := carryValid rest vq
  have pq := carryEdge rest qp
  have sp := chainJoin O (carryValid full vp) vq' vs sq pq
  have arc' := arc.map (comp both z'')
  have u' := arc'.down O (fun m => route (comp full m)) vq' vs (pad sq (by decide))
  have cc₁ := carryCheck z'' c₁
  have cc₂ := carryCheck z'' cb
  exact go full s (β (α (h i))) (β (α (h t))) (β (α a)) (β b)
    vs (pad sp (by decide)) ⟨pad cc₁ (by decide),pad cc₂ (by decide),left,right,u'⟩
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose
section


/-! # Composing two actual decoded comparisons

Only the two middle values have to agree in the ground order.
Equality of their checks follows at the refinement supplied by
the second comparison, even if they use different check graphs. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

open Search.Reflection
variable {j k o t' a' b' : Fin n}

private theorem wide {d} (u : Arc Γ w W F κ p x y d) (h : d ≤ 2^245) :
    Arc Γ w W F κ p x y (2^245) := by
  obtain ⟨i,ci,vi,pi⟩ := u.first
  obtain ⟨j,cj,vj,pj⟩ := u.second
  exact ⟨u.left,u.right,⟨i,ci,vi,pad pi h⟩,⟨j,cj,vj,pad pj h⟩,
    fun x r vr rx rp => pad (u.below x r vr rx rp) h⟩

private theorem recover (A : Foundation.Data Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a i) 512)
    (cb : Pf Γ (checkAt b j) 512) (ha : Pf Γ (eqAt w p y a) (2^248+30004))
    (hb : Pf Γ (eqAt w p y b) (2^248+30000)) :
    Pf Γ (.eq i j) (2^248+100000) := by
  have hy := Inject.flipEq A vp ha
  have eq := ap (ap (ap (A.here.trans p a y b) vp) hy) hb
  have ground := Same.toGround agrees (pad vp (by decide)) (pad ca (by decide)) (pad cb (by decide))
  exact pad (ap ground eq) (by decide)

private theorem transport (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) (2^248+30004)) (yb : Pf Γ (eqAt w p y b) (2^248+30000))
    (step : Pf Γ (Link w p B a b) (2^249)) : Pf Γ (Link w p B x y) (2^249+1) := by
  let d := 2^248+40000
  have refl := pad (ap (A.here.refl p B) vp) (show _ ≤ d by decide)
  have vars : EqualAt Γ w p (three B a b) (three B x y) d :=
    ⟨Fin.cases refl (Fin.cases (pad (Inject.flipEq A vp xa) (by decide))
      (Fin.cases (pad (Inject.flipEq A vp yb) (by decide)) fun i => i.elim0)),
    Fin.cases refl (Fin.cases (pad xa (by decide))
      (Fin.cases (pad yb (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (vars.transfer A vp (by decide) sm) step) (by decide +kernel)

theorem Row.connect (u : Row Γ w W F κ p x y i j a b)
    (v : Row Γ w W F κ q y z k l a' b') (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) :
    Pf Γ (Link w q B x z) (2^249+1) := by
  have eq := recover C.A agrees vq u.cb v.ca (C.A.lowerEq vp vq qp u.right) v.left
  have first := u.laws.down C.O route vp vq (pad qp (by decide))
  have test := (wide first (by decide)).join (wide v.laws (by decide)) C.E eq
  have hit : Posts Γ w q B i l := write (Force.sameContext Γ) q i l vq test
  exact transport C.A vq (C.A.lowerEq vp vq qp u.left) v.right (hit.link C vq u.ca v.cb)

private def reject : HF.Formula 3 :=
  .all ((andF (ordered 2 3 0) (.mem 0 1)).imp .bot)

private abbrev Denial (w : Site n) (p B x y : Fin n) :=
  tr p w.carrier w.order (three B x y) reject

private theorem downDenial (j : Force.extend f Γ Δ) {q : Fin m} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239)) (u : Pf Γ (Denial w p B x y) d) :
    Pf Δ (Denial (w.map f) q (f B) (f x) (f y)) (max d (2^239)+1500) := by
  have u' := carryAt j u
  rw [SetArithmetic.three_map] at u'
  have sz : depth reject ≤ 140 := by decide +kernel
  exact pad (descend (a:=reject) (O.map j) (.every .arrow) sz (carryValid j vp) vq qp u') (by omega)

theorem Read.map (u : Read Γ w W F κ B) (j : Force.extend f Γ Δ) :
    Read Δ (w.map f) (W.map f) (f F) (f κ) (f B) := fun k => u (comp j k)

theorem Preserves.map (u : Preserves Γ w W) (j : Force.extend f Γ Δ) :
    Preserves Δ (w.map f) (W.map f) := fun k => u (comp j k)

private theorem refute (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B)
    (read : Read Γ w W F κ B) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Link w p B x y) (2^249+3000))
    (l : Pf Γ (Link w p B y z) (2^249+3000))
    (no : Pf Γ (Denial w p B x z) 0) : Pf Γ .bot (2^249+2^245) := by
  refine pad (read.decode (e:=2^249+2^244) C route vp h ?_) (by decide)
  intro m Δ f j q i j' a b vq qp left
  have no' := downDenial j C.O vp vq qp no
  have right := belowLink (C.O.map j) (carryValid j vp) vq qp (carryLink j l)
  refine pad (Read.decode (e:=2^249+10) (read.map j) (C.map j) (route.map j) vq right ?_) (by decide)
  intro m' Ξ g t r k l u v vr rq second
  have jt := comp j t
  have neg := downDenial t (C.O.map j) vq vr rq no'
  have hv := carryValid t vq
  have lifted := left.map t
  have ag := sameMap jt agrees
  have yes := lifted.connect (B:=g (f B)) second (C.map jt) ag
    (route.map jt) (fun h => write (comp jt h)) hv vr rq
  change Pf Ξ (tr r (g (f w.carrier)) (g (f w.order)) (three (g (f B)) (g (f x)) (g (f z)))
    (reject.imp .bot)) _ at yes
  exact pad (applyAt (by decide +kernel) yes vr (ap ((C.O.map jt).refl r) vr) neg) (by decide)

theorem Read.composes (read : Read Γ w W F κ B) (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B) :
    Composes Γ w B (2^249) := by
  intro m Δ f j q x y z vq first second
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f B) x z) (reject.imp .bot)) _
  refine pad (d:=2^249+2^245+10) ?_ (by decide)
  apply introAt _ (by decide +kernel)
  intro m' Ξ g k r vr rq neg
  rw [SetArithmetic.three_map] at neg
  have jk := comp j k
  have hv := carryValid k vq
  have hr := pad vr (show 0 ≤ 512 by decide)
  have first' := carryLink k first
  have second' := carryLink k second
  have l := belowLink (C.O.map jk) hv hr (pad rq (by decide)) first'
  have h := belowLink (C.O.map jk) hv hr (pad rq (by decide)) second'
  exact refute (C.map jk) (sameMap jk agrees) (route.map jk) (fun h => write (comp jk h))
    (read.map jk) hr l h neg
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTable
section


/-! # The six-parameter comparison table for short histories

Only the early and late orders, the cone and the cutoff are sent
to Separation. The tag and the two projections are existential data.
The body of the comparison is a formula about the larger order. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def under (W : Site n) (p x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 W.carrier.succ) (.imp (entry W.order.succ 0 x.succ)
    (.imp (entry W.order.succ 0 p.succ) (entry W.order.succ 0 y.succ))))

def side (w : Site n) (F κ p x v : Fin n) : HF.Formula n :=
  andF (andF (.mem x F) (cutF x κ v)) (andF (Force.valid w v) (edge w p v))

def fields (w W : Site n) (F κ r c l p s x y u v : Fin n) : HF.Formula n :=
  andF (op x y s) (andF (andF (op c l r) (doubleton p p l))
    (andF (andF (Force.valid w p) (checkAt c s))
      (andF (side w F κ p x u) (andF (side w F κ p y v) (under W p x y)))))

def clause (w W : Site n) (F κ r : Fin n) : HF.Formula n :=
  let g : Fin n → Fin (n+8) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘
    Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (ex (ex
    (fields (w.map g) (W.map g) (g F) (g κ) (g r) 7 6 5 4 3 2 1 0))))))))

theorem underMap (f : Fin n → Fin m) :
    rename f (under W p x y) = under (W.map f) (f p) (f x) (f y) := rfl

theorem sideMap (f : Fin n → Fin m) :
    rename f (side w F κ p x v) = side (w.map f) (f F) (f κ) (f p) (f x) (f v) := by
  simp only [side,Line.rename_and,Order.Compose.renCut]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w W F κ r c l p s x y u v) = fields (w.map f) (W.map f)
      (f F) (f κ) (f r) (f c) (f l) (f p) (f s) (f x) (f y) (f u) (f v) := by
  simp only [fields,Line.rename_and,Decide.renCheck,sideMap,underMap]
  rfl

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w W F κ r) = clause (w.map f) (W.map f) (f F) (f κ) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

theorem underSize (W : Site n) (p x y : Fin n) : depth (under W p x y) ≤ 30 := by
  have ht (i : Fin n) : depth (entry W.order.succ 0 i.succ) = 24 := rfl
  simp only [under,depth,ht]
  decide

theorem sideSize (w : Site n) (F κ p x v : Fin n) : depth (side w F κ p x v) ≤ 80 := by
  have h : depth (cutF x κ v) ≤ 70 := GraphKit.Orders.dep_cut ..
  simp only [side,depth_and,Force.valid,depth,Atoms.EqLogic.edgeDepth]
  omega

theorem fieldsSize (w W : Site n) (F κ r c l p s x y u v : Fin n) :
    depth (fields w W F κ r c l p s x y u v) ≤ 110 := by
  have a := sideSize w F κ p x u
  have b := sideSize w F κ p y v
  have d := underSize W p x y
  have l' : depth (doubleton p p l) ≤ 30 := of_decide_eq_true rfl
  simp only [fields,depth_and,Force.valid,depth,Decide.CheckSeparation.checkHeight,
    Decide.CheckSeparation.orderedHeight]
  omega

theorem clauseSize (w W : Site n) (F κ r : Fin n) : depth (clause w W F κ r) ≤ 140 := by
  simp only [clause,depth_ex]
  have big {d : Nat} (h : d ≤ 110) : d+3+3+3+3+3+3+3+3 ≤ 140 := by omega
  exact big (fieldsSize ..)

def test : BoundedName.Test 6 :=
  ⟨clause (n:=7) ⟨3,4,3⟩ ⟨5,6,5⟩ 1 2 0,by decide,(clauseSize ..).trans (by decide)⟩

def args (w W : Site n) (F κ : Fin n) : Fin 6 → Fin n :=
  Fin.cases F (Fin.cases κ (Fin.cases w.carrier (three w.order W.carrier W.order)))

theorem atRow (w W : Site n) (F κ r : Fin n) :
    test.atRow (args w W F κ) r = clause w W F κ r := by
  unfold BoundedName.Test.atRow test
  dsimp only
  rw [clauseMap]
  rfl

theorem params (f : Fin n → Fin m) : f ∘ args w W F κ =
    args (w.map f) (W.map f) (f F) (f κ) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))))
local notation "heightBudget" => (2^248+1000000:Nat)

theorem universal (a : Arc Γ w W F κ p x y heightBudget) :
    Pf Γ (under W p x y) (heightBudget+10) := by
  let V := Force.valid (W.map Fin.succ) 0
  let X := edge (W.map Fin.succ) 0 x.succ
  let P := edge (W.map Fin.succ) 0 p.succ
  let Θ := P :: X :: V :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have u := a.below j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((done u).imp.imp.imp.all) ((underSize ..).trans (by decide))

private theorem sideAt (m : Pf Γ (.mem x F) 512) (c : Pf Γ (cutF x κ v) 512)
    (a : Pf Γ (Force.valid w v) 512) (e : Pf Γ (edge w p v) heightBudget) :
    Goal Γ (side w F κ p x v) (heightBudget+48) :=
  ((done m).leftRight (done c)).leftRight ((done a).leftRight (done e))

private theorem dataAt (h : Arc Γ w W F κ p x y heightBudget)
    (vs : Pf Γ (Force.valid w p) 512)
    (cx : Pf Γ (cutF x κ u) 512) (vu : Pf Γ (Force.valid w u) 512) (pu : Pf Γ (edge w p u) heightBudget)
    (cy : Pf Γ (cutF y κ v) 512) (vv : Pf Γ (Force.valid w v) 512) (pv : Pf Γ (edge w p v) heightBudget)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Goal Γ (fields w W F κ r c l p s x y u v) (heightBudget+192) := by
  have la := sideAt h.left cx vu pu
  have lb := sideAt h.right cy vv pv
  have g := la.leftRight (lb.leftRight (done (universal h)))
  exact ((done xy).leftRight (((done o).leftRight (done tag)).leftRight
    (((done vs).leftRight (done check)).leftRight g))).raise (by decide)

theorem includeRow (h : Arc Γ w W F κ p x y heightBudget)
    (vp : Pf Γ (Force.valid w p) 512)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Pf Γ (clause w W F κ r) (heightBudget+288) := by
  obtain ⟨u,cx,vu,pu⟩ := h.first
  obtain ⟨v,cy,vv,pv⟩ := h.second
  have ans : Goal Γ (clause w W F κ r) (heightBudget+288) := by
    unfold clause
    refine Goal.witness (d:=heightBudget+276) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+264) l ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+252) p ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+240) s ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+228) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+216) y ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+204) u ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+192) v ?_
    simp only [fieldsMap]
    exact dataAt h vp cx vu pu cy vv pv xy check tag o
  exact ans ((clauseSize ..).trans (by decide))

end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortFields
section




/-! # Inspecting an activated comparison row

The candidate in the separation test is exactly the pair in the
activation certificate. Pair injectivity identifies both the check
and the singleton label. The latter gives the actual edge to the tag.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Greatest.Permutation (pairInj changeFirst)

private theorem observations (a : Hit Γ (fields w W F κ r c l p s x y u v) 0) :
    Arc Γ w W F κ p x y (2^242) := by
  unfold fields at a
  have h := a.right.right.right
  have left := h.left
  have right := h.right.left
  have send := h.right.right
  unfold side at left right
  refine ⟨pad left.left.left.pf (by decide),pad right.left.left.pf (by decide),
    ⟨u,pad left.left.right.pf (by decide),pad left.right.left.pf (by decide),
      pad left.right.right.pf (by decide)⟩,
    ⟨v,pad right.left.right.pf (by decide),pad right.right.left.pf (by decide),
      pad right.right.right.pf (by decide)⟩,?_⟩
  intro m Δ f j t vt tx tp
  have test := send.map j
  rw [underMap] at test
  unfold under at test
  exact pad ((((test.atSlot t).ap vt).ap tx).ap tp).pf (by decide)

theorem identify (E : Order.EqEnv Γ)
    (pr : Pf Γ (op c l r) 72) (tag0 : Pf Γ (doubleton p p l) 72) (h : Pf Γ (checkAt c s) 96)
    (pair : Pf Γ (op b t r) 24) (mark : Pf Γ (Filter.mark w q t) 24) :
    Pf Γ (edge w q p) 20000 ∧ Pf Γ (checkAt b s) 14000 := by
  obtain ⟨name,label⟩ := pairInj E pr pair
  have tag : Pf Γ (doubleton p p t) 14000 := by
    have z := changeFirst (k:=1) E (doubleton 1 1 0) (of_decide_eq_true rfl)
      (fun _ => p) label (e:=72) tag0
    exact pad z (by decide)
  have v := Filter.link (w:=w) (q:=q) (r:=p) (z:=t)
    (E.push (doubleton p p t)) (Order.extra _ mark) (get List.mem_cons_self)
  have d : Pf Γ (rename (Fin.cases c (fun _ : Fin 1 => s)) (checkAt 0 1)) 96 := by
    rw [Decide.renCheck]
    exact h
  have z := changeFirst E (checkAt 0 1) ((Decide.checkDepth ..).trans (by decide))
    (fun _ : Fin 1 => s) name d
  rw [Decide.renCheck] at z
  exact ⟨pad (v.inlineProof tag) (by decide),pad z (by decide)⟩

theorem present (C : Rules Γ w) (route : Preserves Γ w W) (vq : Pf Γ (Force.valid w q) 512)
    (pair : Pf Γ (op b t r) 24) (mark : Pf Γ (Filter.mark w q t) 24)
    (a : Hit Γ (fields w W F κ r c l p s x y u v) 0) :
    Pf Γ (checkAt b s) 14000 ∧ Arc Γ w W F κ q x y (2^244) := by
  have arc := observations a
  unfold fields at a
  obtain ⟨h,check⟩ := identify C.E a.right.left.left.pf a.right.left.right.pf
    a.right.right.left.right.pf pair mark
  have full := arc.down C.O route (pad a.right.right.left.left.pf (by decide)) vq (pad h (by decide))
  obtain ⟨i,ci,vi,pi⟩ := full.first
  obtain ⟨j,cj,vj,pj⟩ := full.second
  exact ⟨check,full.left,full.right,⟨i,ci,vi,pad pi (by decide)⟩,
    ⟨j,cj,vj,pad pj (by decide)⟩,fun k r vr rx rp => pad (full.below k r vr rx rp) (by decide)⟩
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortFields

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortStore
section


/-! # Recording the comparison at its own projection -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

/-- The check of any pair from X×F is active in the check of the
product bound. This is precisely the child required by the tag space. -/
private theorem productMember (g : Normal.Bounds Γ w X F I V H L)
    (left : Pf Γ (.mem x X) 512) (right : Pf Γ (.mem y F) 512) (xy : Pf Γ (op x y s) 0) :
    Pf Γ (.mem s I) 1600 := by
  let Θ := HF.Formula.mem x X :: HF.Formula.mem y F :: Γ
  have k : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have ok := g.pairs k x y s (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (pad (Order.extra _ (Order.extra _ xy)) (by decide))
  exact pad ((ok.inlineProof (Order.extra _ left)).inlineProof right) (by decide)

theorem tagged (g : Normal.Bounds Γ w X F I V H L) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (left : Pf Γ (.mem x X) 512)
    (right : Pf Γ (.mem y F) 512) (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (.mem r H) (2^245) := by
  let M := HF.Formula.mem s I
  let P := Atoms.EqLogic.active w p c V
  have i := Force.addContext Γ M
  have j := Force.addContext Γ P
  have T := C.map i
  have tag : Pf (M :: Γ) P (2^244+1289) := Decide.Graph.realiseAt w p T.E T.pair T.zero T.uniq
    (pad (Order.extra _ g.checked) (by decide)) (get List.mem_cons_self)
    (pad (Order.extra _ ck) (by decide))
  have h := g.tags j c p l r (Order.extra P vp) (get List.mem_cons_self)
    (Order.extra P one) (Order.extra P pair)
  exact pad (h.inlineProof (tag.inlineProof (productMember g left right xy))) (by decide)

private theorem activate (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B)
    (vp : Pf Γ (Force.valid w p) 512) (h : Arc Γ w W F κ p x y (2^248+1000000))
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (Atoms.EqLogic.active w p c B) (2^248+2^246) := by
  have m := tagged g C vp h.left h.right xy ck one pair
  have ok := includeRow h vp xy ck one pair
  rw [←atRow] at ok
  have e := Decide.Graph.entryIntro pair (tbl.put m ok)
  exact pad (Filter.activateAt vp vp (pad (ap (C.O.refl p) vp) (by decide))
    one e (by decide)) (by decide)

theorem put (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B)
    (vp : Pf Γ (Force.valid w p) 512) (h : Arc Γ w W F κ p x y (2^248+1000000))
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0) :
    Pf Γ (Atoms.EqLogic.active w p c B) (2^248+2^247) := by
  have small := (Atoms.EqLogic.activeDepth w p c B).trans (by decide : _ ≤ 256)
  refine pad (Atoms.Equation.openOne (e:=2^248+2^246+48) (Atoms.Equation.makeSet C.pair p p)
    (of_decide_eq_true rfl) small ?_) (by decide)
  intro Δ j tag
  refine pad (Atoms.Equation.openOne (e:=2^248+2^246) (Order.makePairs (carryPair j C.pair) c.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ k o
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have xy' : Pf Θ (op x.succ.succ y.succ.succ s.succ.succ) 0 := carry jk xy
  have tag' : Pf Θ (doubleton p.succ.succ p.succ.succ 1) 0 := carry k tag
  rw [Line.rename_comp]
  have ck' := carryCheck jk ck
  exact activate (g.map jk) (C.map jk) tb (carryValid jk vp) (h.map jk)
    xy' ck' tag' o

theorem write (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B) : Write Γ w W F κ B := by
  intro m Δ f j p x y vp h l' Ξ i k s c xy ck
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have h' := h.map k
  have v := carryValid k vp
  exact put (g.map jk) (C.map jk) tb v h' xy ck
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortStore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortComparison
section



/-! # Separation supplies the comparison name and both of its operations -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Hub.CodeSiteRankPowerEntry

private theorem unpack (a : Hit Γ (clause w W F κ r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c l p s x y u v, Hit Δ (fields (w.map f) (W.map f) (f F) (f κ) (f r) c l p s x y u v) 0 →
      Pf Δ .bot e) : Pf Γ .bot (e+500) := by
  unfold clause at a
  refine pad (Union.single (d:=e+336) (Q:=.bot) a (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h s
  refine pad (Union.single (d:=e+288) h s ?_) (by omega)
  intro _ j h₁ s₁
  refine pad (Union.single (d:=e+240) h₁ s₁ ?_) (by omega)
  intro _ k h₂ s₂
  refine pad (Union.single (d:=e+192) h₂ s₂ ?_) (by omega)
  intro _ l h₃ s₃
  refine pad (Union.single (d:=e+144) h₃ s₃ ?_) (by omega)
  intro _ m h₄ s₄
  refine pad (Union.single (d:=e+96) h₄ s₄ ?_) (by omega)
  intro _ o h₅ s₅
  refine pad (Union.single (d:=e+48) h₅ s₅ ?_) (by omega)
  intro _ p h₆ s₆
  refine pad (Union.single (d:=e) h₆ s₆ ?_) (by omega)
  intro Ξ z d _
  exact go (comp i (comp j (comp k (comp l (comp m (comp o (comp p z))))))) 7 6 5 4 3 2 1 0 d

theorem read (C : Rules Γ w) (route : Preserves Γ w W)
    (tbl : Table Γ test (args w W F κ) H B) : Read Γ w W F κ B := by
  intro m Δ f j p b vp obs e go
  refine pad ((tbl.map j).readAt (d:=e+15000) (q:=.bot) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k t r pair mark _ h
  have jk := comp j k
  rw [←Function.comp_assoc,params,atRow] at h
  refine pad (unpack (e:=e+14000) h ?_) (by omega)
  intro o Θ α z c d q s x y u v row
  have all := comp jk z
  have kz := comp k z
  have pair' : Pf Θ (op (α (g b)) (α t) (α r)) 24 := carry z pair
  have mark' : Pf Θ (Filter.mark (w.map (α ∘ g ∘ f)) (α (g p)) (α t)) 24 := carry z mark
  have vp' := carryValid kz vp
  obtain ⟨ck,arc⟩ := present (C.map all) (route.map all) vp' pair' mark' row
  let P := checkAt (α (g b)) s
  have ext := Force.addContext Θ P
  unfold fields at row
  have yes := go (comp kz ext) x y s (Order.extra P row.left.pf) (get List.mem_cons_self)
    (arc.map ext)
  exact pad (yes.inlineProof ck) (by omega)

theorem withName {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (F κ : Fin n) (C : Rules Γ w)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (route : Preserves Γ w W)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ B,
      Read Δ (w.map f) (W.map f) (f F) (f κ) B → Write Δ (w.map f) (W.map f) (f F) (f κ) B →
      Pf Δ .bot d) : Pf Γ .bot (max 626 d + 672) := by
  refine pad (Normal.withBounds (d:=d+96) w F F C.E C.pair un pwr C.checks ?_) (by omega)
  intro m Δ f j I V H L b
  refine BoundedName.withTable (P:=test) (ready.map j) paid (args (w.map f) (W.map f) (f F) (f κ)) H ?_
  intro l Ξ g k B tbl
  rw [params] at tbl
  have jk := comp j k
  exact go jk B (read (C.map jk) (route.map jk) tbl) (write (b.map k) (C.map jk) tbl)
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMeet
section


/-! # Meeting one dense row over a ground lower bound -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Ground density gives a later y below z, its projection q, and
publication of the row at that projection. The input cutoff and
projection are those of the lower bound already obtained by mixing. -/
def Density (Γ : List (HF.Formula n)) (w W : Site n) (I F T κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x v z, Pf Δ (.mem x (f I)) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (cutF y (g (f κ)) q) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) y) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g z)) 512 →
          Pf Ξ (edge (W.map (g ∘ f)) y (g z)) (2^245) →
          Posts Ξ (w.map (g ∘ f)) q (g (f T)) (g x) y → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^243)

theorem Arc.ofStep (O : Force.Preorder Γ w) (P : Force.Preorder Γ W)
    (vq : Pf Γ (Force.valid w q) 512) (vv : Pf Γ (Force.valid w v) 512)
    (qv : Pf Γ (edge w q v) 512) (hy : Pf Γ (.mem y F) 512)
    (hz : Pf Γ (.mem z F) 512) (cy : Pf Γ (cutF y κ q) 512)
    (cz : Pf Γ (cutF z κ v) 512) (vy : Pf Γ (Force.valid W y) 512)
    (vz : Pf Γ (Force.valid W z) 512) (step : Pf Γ (edge W y z) (2^245)) :
    Arc Γ w W F κ q y z (2^248+1000000) := by
  refine ⟨hy,hz,⟨q,cy,vq,pad (ap (O.refl q) vq) (by decide)⟩,
    ⟨v,cz,vv,pad qv (by decide)⟩,?_⟩
  intro m Δ f k r vr ry _
  exact pad (chainJoin (P.map k) (carryValid k vz) (carryValid k vy) vr ry
    (carryEdge k step)) (by decide)

/-- Every dense row of the cone yields the two links requested by the
short-history argument. The actual check of y is shared by the links. -/
theorem Density.meets (u : Density Γ w W I F T κ) (C : Rules Γ w)
    (P : Force.Preorder Γ W) (write : Write Γ w W F κ B) : Meets Γ w I F B T κ (2^249) := by
  intro m Δ f j x a v z Z hx ca vv hz cv cZ e go
  refine pad (u (e:=max e (2^240)+48) j x v z hx vv hz cv ?_) (by omega)
  intro l Ξ g k q y vq qv hy cy vy vz step row
  have jk := comp j k
  have cut := carry k cv
  rw [Order.Compose.renCut] at cut
  have hv := carryValid k vv
  have A := C.map jk
  have arc := Arc.ofStep A.O (P.map jk) vq hv qv hy (carry k hz) cy cut vy vz step
  have post : Posts Ξ (w.map (g ∘ f)) q (g (f B)) y (g z) := write jk q y (g z) vq arc
  refine pad (withCheck (d:=e) (Q:=.bot) A.checks y (of_decide_eq_true rfl) ?_) (by omega)
  intro o Λ h r b cb
  have t := comp k r
  have D := A.map r
  have vq' := carryValid r vq
  have cb' := pad cb (show 0 ≤ 512 by decide)
  have p1 : Posts Λ ((w.map (g ∘ f)).map h) (h q) (h (g (f B))) (h y) (h (g z)) :=
    fun z => post (comp r z)
  have p2 : Posts Λ ((w.map (g ∘ f)).map h) (h q) (h (g (f T))) (h (g x)) (h y) :=
    fun z => row (comp r z)
  have cz := carryCheck t cZ
  have right := p1.link D vq' cb' cz
  have ca' := carryCheck t ca
  have left := p2.link D vq' (pad ca' (by decide)) cb'
  have hvq := carryEdge r qv
  exact go t (h q) (h y) b vq' hvq (carry r hy) cb' right left
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMeet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjected
section



/-! # The name for a ground relation with tags at the projections

The relation R is a ground set of ordered pairs from I × F. The
singleton tag on the check of ⟨x,y⟩ is precisely the cut of y at κ.
The descriptor uses only I, F, R, κ and the carrier of the early site. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Hub.CodeSiteBuildRows
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {W : Site n} {v u r x c l F : Fin n}

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def fields (w : Site n) (I F R κ r c l p s x y : Fin n) : HF.Formula n :=
  andF (op x y s) (andF (andF (op c l r) (doubleton p p l))
    (andF (andF (Force.valid w p) (checkAt c s)) (andF (andF (.mem x I) (.mem y F))
      (andF (cutF y κ p) (entry R x y)))))

def clause (w : Site n) (I F R κ r : Fin n) : HF.Formula n :=
  let g : Fin n → Fin (n+6) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex
    (fields (w.map g) (g I) (g F) (g R) (g κ) (g r) 5 4 3 2 1 0))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w I F R κ r c l p s x y) = fields (w.map f)
      (f I) (f F) (f R) (f κ) (f r) (f c) (f l) (f p) (f s) (f x) (f y) := by
  simp only [fields,Line.rename_and,Decide.renCheck,Order.Compose.renCut]
  rfl

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w I F R κ r) = clause (w.map f) (f I) (f F) (f R) (f κ) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

theorem fieldsSize (w : Site n) (I F R κ r c l p s x y : Fin n) :
    depth (fields w I F R κ r c l p s x y) ≤ 100 := by
  have h : depth (cutF y κ p) ≤ 70 := GraphKit.Orders.dep_cut ..
  have l' : depth (doubleton p p l) ≤ 30 := of_decide_eq_true rfl
  have ep : depth (entry R x y) = 24 := rfl
  simp only [fields,depth_and,Force.valid,depth,Decide.CheckSeparation.checkHeight,
    Decide.CheckSeparation.orderedHeight,ep]
  omega

theorem clauseSize (w : Site n) (I F R κ r : Fin n) : depth (clause w I F R κ r) ≤ 120 := by
  simp only [clause,depth_ex]
  have big {d : Nat} (h : d ≤ 100) : d+3+3+3+3+3+3 ≤ 120 := by omega
  exact big (fieldsSize ..)

def test : BoundedName.Test 5 :=
  ⟨clause (n:=6) ⟨5,5,5⟩ 1 2 3 4 0,by decide,(clauseSize ..).trans (by decide)⟩

def args (w : Site n) (I F R κ : Fin n) : Fin 5 → Fin n :=
  Fin.cases I (Fin.cases F (three R κ w.carrier))

theorem atRow (w : Site n) (I F R κ r : Fin n) :
    test.atRow (args w I F R κ) r = clause w I F R κ r := by
  unfold BoundedName.Test.atRow test
  dsimp only
  rw [clauseMap]
  rfl

theorem params (f : Fin n → Fin m) : f ∘ args w I F R κ =
    args (w.map f) (f I) (f F) (f R) (f κ) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun i => i.elim0)))))

structure Fact (Γ : List (HF.Formula n)) (w : Site n) (I F R κ p x y : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  ix : Pf Γ (.mem x I) 512
  member : Pf Γ (.mem y F) 512
  cut : Pf Γ (cutF y κ p) 512
  row : Pf Γ (entry R x y) 512

theorem Fact.map (u : Fact Γ w I F R κ p x y) (j : Force.extend f Γ Δ) :
    Fact Δ (w.map f) (f I) (f F) (f R) (f κ) (f p) (f x) (f y) := by
  have cut := carry j u.cut
  rw [Order.Compose.renCut] at cut
  exact ⟨carryValid j u.valid,carry j u.ix,carry j u.member,cut,carry j u.row⟩

theorem includeRow (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Pf Γ (clause w I F R κ r) 800 := by
  have ans : Goal Γ (clause w I F R κ r) 800 := by
    unfold clause
    refine Goal.witness (d:=788) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=776) l ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=764) p ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=752) s ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=740) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=728) y ?_
    simp only [fieldsMap]
    have last := ((done h.ix).leftRight (done h.member)).leftRight ((done h.cut).leftRight (done h.row))
    exact ((done xy).leftRight (((done o).leftRight (done tag)).leftRight
      (((done h.valid).leftRight (done check)).leftRight last))).raise (by decide)
  exact ans ((clauseSize ..).trans (by decide))

end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjected
