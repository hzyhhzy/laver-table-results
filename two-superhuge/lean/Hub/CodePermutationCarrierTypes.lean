import Hub.CodePermutationCarrierRow
import Hub.CodeComposeCut
import Hub.CodePermutationIndex
import Hub.CodeJointReverseRows
import Hub.ForcingJointLift
import Hub.CodeJointGraphCheck
import Hub.ForcingJointSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierTypes
section




/-! # Transport of all typed rows

Read a preimage using the backward covering law. Its type supplies a
coordinate and its two rank bounds. The index swap stays below the same
coordinate by the table bound. Only the recursive component needs a
rank-transport premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open private align matched openRows release from Hub.CodePermutationCarrierRow
open private readType from Hub.CodeComposeCut
open Order.Compose (hasType typed allTyped renIn renCoord renRow)
open GraphKit.Orders (dep_coord)
variable {p q w v a i τ j z t l r u : Fin n} {Q : HF.Formula n}

/-- Recursive rank transport only at a row's coordinate. -/
def KeepsLevel (Γ : List (HF.Formula n)) (F : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a z τ, Pf Δ (entry (f F) a z) 0 → Pf Δ (coordinateF τ) 48 →
      Pf Δ (inLevelF a τ) 96 → Pf Δ (inLevelF z τ) (28*Force.T)

theorem KeepsLevel.map (k : KeepsLevel Γ F) (e : Force.extend f Γ Δ) :
    KeepsLevel Δ (f F) := fun i => k (comp e i)

theorem hasDepth (v : Fin n) : depth (hasType v) ≤ 430 := by
  have c := dep_coord (3 : Fin (n+4))
  have l := dep_in 1 (3 : Fin (n+4))
  have r := dep_in 0 (3 : Fin (n+4))
  simp only [hasType,typed,depth_ex,depth_and,rowDepth,depth]
  omega

private theorem target (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (typed w τ i y a) 0)
    (row : Pf Γ (rowF v τ j y z) 0) (b : Pf Γ (swap S τ i j) 0)
    (edge : Pf Γ (entry F a z) 0) : Pf Γ (hasType v) (28*Force.T+144) := by
  have c := src.right.left.pf
  have ix := s.index (pad b (by decide)) (pad src.right.right.left.pf (by decide))
  have level := k (selfExtension Γ) a z τ edge c src.right.right.right.right.pf
  have fields := (done row).leftRight ((done c).leftRight ((done ix).leftRight
    ((done src.right.right.right.left.pf).leftRight (done level))))
  suffices h : Goal Γ (hasType v) (28*Force.T+144) from h (hasDepth v)
  unfold hasType
  apply Goal.witness τ
  rw [Line.rename_ex]
  apply Goal.witness j
  rw [Line.rename_ex,Line.rename_ex]
  apply Goal.witness y
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Goal.witness z
  simp only [typed,Line.rename_and,renRow,renIn,renCoord,rename]
  exact fields

private theorem renamedType (f : Fin n → Fin m) :
    rename f (typed w τ i y a) = typed (f w) (f τ) (f i) (f y) (f a) := by
  simp only [typed,Line.rename_and,renRow,renCoord,renIn,rename]

private theorem renamedHas (f : Fin n → Fin m) :
    rename f (hasType w) = hasType (f w) := by
  simp only [hasType,Line.rename_ex,renamedType]
  rfl

private theorem ofTyped (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (typed w τ i y a) 0)
    (mem : Pf Γ (.mem v p) 24) (r : Pf Γ (member .condition F S w v) 24) :
    Pf Γ (hasType v) (28*Force.T+600) := by
  have h := matched r src.left.pf
  refine pad (openRows (Q:=hasType v) h (by rw [rowMatchDepth]; decide)
    ((hasDepth ..).trans (by decide)) (e:=28*Force.T+164) ?_) (by decide)
  intro Δ c m
  have src' := src.map c
  rw [renamedType] at src'
  have a0 := align (s.eq.map c) src'.left.pf m
  rw [renamedHas]
  refine pad (release (p:=up6 p) (carry c mem) a0 ((hasDepth ..).trans (by decide))
    (d:=28*Force.T+144) ?_) (by decide)
  intro Ξ e _ row b edge
  have source := src'.map e
  rw [renamedType] at source
  exact target (k.map (comp c e)) (s.map (comp c e)) source row b edge

private theorem ofType (k : KeepsLevel Γ F) (s : Swaps Γ S)
    (src : Hit Γ (hasType w) 99) (mem : Pf Γ (.mem v p) 24)
    (r : Pf Γ (member .condition F S w v) 24) : Pf Γ (hasType v) (28*Force.T+891) := by
  apply readType (d:=28*Force.T+600) src (hasDepth v)
  intro m Δ f c τ i y a t
  rw [renamedHas]
  exact ofTyped (p:=f p) (k.map c) (s.map c) t (carry c mem) (carry c r)

theorem allTypes (k : KeepsLevel Γ F) (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F q p) 0) (src : Pf Γ (raw q) 72) :
    Goal Γ (allTyped p) (28*Force.T+1000) := by
  let P := HF.Formula.mem 0 p.succ
  have f := Order.added P Γ
  have u := (Hit.mk src ((depthRaw ..).trans (by decide))).shiftRaw f
  have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have cv := readCovers (s.eq.map f) (carryGraph f g)
      (x:=q.succ) (y:=p.succ) (pad (carry f e) (by decide))
  have y := backward (w:=0) cv (pad m (by decide))
  have h := Hit.mk y (by
    have c := depMember .condition F.succ.succ S.succ.succ 0 (Fin.succ (0 : Fin (n+1)))
    simp only [depth_ex,depth_and,depth]; omega)
  let A := andF (HF.Formula.mem 0 q.succ.succ) (member .condition F.succ.succ S.succ.succ 0 1)
  have l := Order.added A (P :: Γ.map (rename Fin.succ))
  have t := (u.shiftRaw l).typeAt (w:=0) h.opened.left.pf
  have i := comp f l
  have b := ofType (v:=1) (p:=p.succ.succ) (k.map i) (s.map i) t
    (pad (carry l m) (by decide)) h.opened.right.pf
  apply Goal.raise (d:=28*Force.T+945) _ (by decide)
  apply Goal.all
  apply Goal.imp
  refine h.elim (e:=28*Force.T+891) ?_
  rw [renamedHas]
  exact done b

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierTypes

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierSupport
section


/-! # Local support tests for the action on conditions

The first raw clause follows from the graph, the index table, and rank
transport along the recursive edge. For each of the remaining clauses
the original bound is supplied before asking for the new one.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open GraphKit.Orders (regularF)
open Order.Compose (indices ranks)
variable {p q : Fin n}

structure Bounds (Γ : List (HF.Formula n)) (F : Fin n) : Prop where
  ranksAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (regularF t) 0 →
      Hit Δ (ranks q t) 123 → Goal Δ (ranks p t) (29*Force.T)
  indicesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (coordinateF t) 0 →
      Hit Δ (indices q t) 123 → Goal Δ (indices p t) (29*Force.T)

theorem rawAt (k : KeepsLevel Γ F) (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (b : Bounds Γ F) (i : Force.extend f Γ Δ) (q p : Fin m)
    (e : Pf Δ (entry (f F) q p) 0) (src : Pf Δ (raw q) 72) : Pf Δ (raw p) (30*Force.T) := by
  have a := allTypes (k.map i) (s.map i) (carryGraph i g) e src
  have u := Hit.mk src ((depthRaw q).trans (by decide))
  have v := u.fields
  have l := Order.added (regularF 0) Δ
  have r := Order.added (coordinateF 0) Δ
  have h := b.ranksAt (comp i l) q.succ p.succ 0 (carry l e) (u.shiftRaw l).pf
    (get List.mem_cons_self) v.right.left.fresh.start
  have t := b.indicesAt (comp i r) q.succ p.succ 0 (carry r e) (u.shiftRaw r).pf
    (get List.mem_cons_self) v.right.right.fresh.start
  have j := a.leftRight (h.imp.all.leftRight t.imp.all)
  have sm := (depthRaw p).trans (show 300 ≤ 430 by decide)
  rw [Order.Compose.rawEq] at sm ⊢
  exact pad (j sm) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationMember
section



/-! # Single-valuedness and reversal of a matched condition member

A global graph law supplies its local version at an arbitrary member.
Iterating under one fresh membership hypothesis at a time costs thirty
steps per layer and gives the four levels required by the row comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K carry pad)
open GraphKit (depth)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)

variable {n : Nat} {Γ : List (HF.Formula n)} {F S x y z : Fin n}

private theorem functionalLayer (i : Nat) (u : i ≤ 4) (h : Pf Γ (functional F) 0)
    (x : Fin n) : Pf Γ (layer i F x) (2 + 30*i) := by
  induction i generalizing n with
  | zero => exact (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  | succ i ih =>
    have here : Pf Γ (uniqueAt F x) 2 :=
      (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
    have j := Order.added (.mem 0 x.succ) Γ
    have c := ih (F:=F.succ) (by omega) (carry j h) 0
    have old : Pf Γ (before i F x) (2 + 30*i + 6) := by
      apply c.impI.allI.enlarge _ le_rfl
      simp only [price,depth,depLayer,K]; omega
    have r : price (layer (i+1) F x) ≤ K := by
      rw [price,depLayer]; unfold K; omega
    rw [layer] at r ⊢
    exact pad (here.andI old r) (by omega)

private theorem reverseLayer (i : Nat) (u : i ≤ 4) (h : Pf Γ (Reverse.symmetric F) 0)
    (x : Fin n) : Pf Γ (Reverse.layer i F x) (2 + 30*i) := by
  induction i generalizing n with
  | zero => exact (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  | succ i ih =>
    have here : Pf Γ (Reverse.reverseAt F x) 2 :=
      (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
    have j := Order.added (.mem 0 x.succ) Γ
    have c := ih (F:=F.succ) (by omega) (carry j h) 0
    have old : Pf Γ (Reverse.before i F x) (2 + 30*i + 6) := by
      apply c.impI.allI.enlarge _ le_rfl
      simp only [price,depth,Reverse.depLayer,K]; omega
    have r : price (Reverse.layer (i+1) F x) ≤ K := by
      rw [price,Reverse.depLayer]; unfold K; omega
    rw [Reverse.layer] at r ⊢
    exact pad (here.andI old r) (by omega)

theorem same (E : EqEnv Γ) (ext : Ext Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (l : Pf Γ (member .condition F S x y) 24)
    (r : Pf Γ (member .condition F S x z) 24) : Pf Γ (.eq y z) (2^210) := by
  have h := functionalLayer 4 (by decide) func x
  exact pad (conditionDeterminate (G:=F) E ext s.determines (selfExtension Γ)
    x y z (pad h (by decide)) l r) (by decide)

theorem reverse (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (l : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (member .condition F S y x) (2^210) := by
  have h := reverseLayer 4 (by decide) back x
  exact pad (Reverse.conditionCase (G:=F) s (selfExtension Γ) x y
    (pad h (by decide)) l) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationMemberRank
section



/-! # A prescribed condition match stays at its input level

Use totality to find a match at the required level. Functionality of the
member relation identifies this witness with the prescribed output, so
equality substitution gives the same level for that output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K carry pad get)
open GraphKit (depth depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open SetArithmetic (rename)
open Order.Compose (renIn)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)
open Decide

variable {n : Nat} {Γ : List (HF.Formula n)} {F S b M x y ν : Fin n}

private theorem moveLevel (e : EqEnv Γ) (r : Pf Γ (.eq x y) (2^210))
    (i : Pf Γ (inLevelF x ν) 24) : Pf Γ (inLevelF y ν) (2^210+12200) := by
  have j : Pf Γ (rename (Fin.cases x (fun _ : Fin 1 => ν)) (inLevelF 0 1)) 24 := by
    rw [renIn]
    exact i
  have k := changeFirst e (inLevelF (0 : Fin 2) 1) ((dep_in ..).trans (by decide))
    (fun _ => ν) r j
  rw [renIn] at k
  exact k

private theorem rankOfImage (ext : Ext Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (h : Pf Γ (member .condition F S x y) 24)
    (im : Pf Γ (Total.image .condition F S ν x) (2^230+3)) :
    Pf Γ (inLevelF y ν) (2^240) := by
  have small := Total.imageSize .condition F S ν x
  rw [Total.image,depth_ex] at small
  refine pad (openAt im (Q:=inLevelF y ν) (by omega) ((dep_in ..).trans (by decide))
    (e:=2^210+12200) ?_) (by decide)
  intro Δ i pair
  have r := carry i h
  rw [renMember] at r
  have sm : price (andF (inLevelF 0 ν.succ) (member .condition F.succ S.succ x.succ 0))
      ≤ K := by unfold price K; omega
  have eq := same (F:=F.succ) (x:=x.succ) (y:=0) (s.eq.map i) (ext.map i) (s.map i)
    (carry i func) (pair.right sm) r
  rw [renIn]
  exact moveLevel (s.eq.map i) eq (pair.left sm)

theorem memberRank (a : CheckRank.Frame Γ b M) (ext : Ext Γ) (nb : Pf Γ (.mem ν b) 24)
    (p : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Total.Below Γ F ν)
    (func : Pf Γ (functional F) 0) (l : Pf Γ (inLevelF x ν) 48)
    (h : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (inLevelF y ν) (2^240) := by
  let i := plusHyp Γ (inLevelF x ν)
  have u := Total.condition (a.map i) (ν:=ν) (v:=x) (carry i nb) (Graph.carryPair i p)
    (s.map i) (Total.Below.map recF i) (get List.mem_cons_self)
  exact rankOfImage ext s func h (cite l ((dep_in ..).trans (by decide))
    ((Total.imageSize ..).trans (by decide)) u)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationMemberRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierLevels
section





/-! # Rank transport at an arbitrary ordinal

For a level strictly below the high stage, apply the registered lower-level
totality proof and identify its image by functionality. Otherwise use the
upper endpoint report and monotonicity. The input at the requested level
supplies its level witness, including when it lies above the stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (renIn ordOfReg inOfMem)
open Q5Bounds.Theory (ordinalFormula)
open private NameChild.existsLevel from Hub.CodeFamilyCheckFirst
variable {t p q w v ν : Fin n}

structure Data (Γ : List (HF.Formula n)) (b M F S : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  ord : Order.Compose.Joint.Ordinals.Inputs Γ
  ext : Ext Γ
  pairs : Order.pairLaw n ∈ Γ
  sw : Swaps Γ S
  desc : Pf Γ (graph .condition F M S) 0
  fn : Pf Γ (functional F) 0
  rev : Pf Γ (Reverse.symmetric F) 0
  levels : Pf Γ (Total.allLevels F b) 0

theorem Data.map (a : Data Γ b M F S) (i : Force.extend f Γ Δ) :
    Data Δ (f b) (f M) (f F) (f S) := by
  have u := carry i a.levels
  rw [Total.renAll] at u
  exact ⟨a.high.map i,a.ord.map i,a.ext.map i,Graph.carryPair i a.pairs,a.sw.map i,
    carryGraph i a.desc,carry i a.fn,carry i a.rev,u⟩

private theorem levelEq (E : EqEnv Γ) (e : Pf Γ (.eq t b) 0)
    (hi : Pf Γ (inLevelF y b) (2^130)) : Pf Γ (inLevelF y t) (2^130+12200) := by
  have j : Pf Γ (rename (Fin.cases b (fun _ : Fin 1 => y)) (inLevelF 1 0)) (2^130) := by
    rw [renIn]
    exact hi
  have u := changeFirst E (inLevelF (1 : Fin 2) 0) ((dep_in ..).trans (by decide))
    (fun _ => y) (E.symm e) j
  rw [renIn] at u
  exact u

theorem Data.byLevel (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 512)
    (src : Pf Γ (inLevelF x t) 96) (hi : Pf Γ (inLevelF y b) (2^130))
    (lo : Pf (.mem t b :: Γ) (inLevelF y t) (2^241)) :
    Pf Γ (inLevelF y t) (2^241+20) := by
  let C := orF (.mem b t) (.eq t b)
  have l : Hit Γ (orF (.mem t b) C) (2^110+54) :=
    ⟨a.ord.compare o (pad (ordOfReg a.high.reg) (by decide)),of_decide_eq_true rfl⟩
  have r : Hit (C :: Γ) (orF (.mem b t) (.eq t b)) 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have sm := (dep_in y t).trans (show 60 ≤ 430 by decide)
  let Z := HF.Formula.mem b t
  let U := HF.Formula.eq t b
  have v := Order.Compose.mono ((a.high.ground.push C).push Z)
    (extra Z (extra C o)) (NameChild.existsLevel (extra Z (extra C src)))
    (get (u:=Z) (d:=0) List.mem_cons_self) (extra Z (extra C hi))
  have z := levelEq ((a.sw.eq.push C).push U) (t:=t) (get List.mem_cons_self)
    (extra U (extra C hi))
  exact Graph.casesOr l sm lo (Graph.casesOr r sm v z)

theorem Data.endpoints (a : Data Γ b M F S) (e : Pf Γ (entry F x y) 0) :
    Pf Γ (inLevelF x b) 14000 ∧ Pf Γ (inLevelF y b) 14000 := by
  have v := Hit.mk (readEntry a.sw.eq a.desc (pad e (by decide)))
    ((reportSmall ..).trans (by decide))
  exact ⟨pad (inOfMem a.high.lev v.left.pf) (by decide),
    pad (inOfMem a.high.lev v.right.left.pf) (by decide)⟩

private theorem Data.low (a : Data Γ b M F S) (e : Pf Γ (entry F x y) 0)
    (tb : Pf Γ (.mem t b) 24) (src : Pf Γ (inLevelF x t) 96) :
    Pf Γ (inLevelF y t) (2^241) := by
  have r := Total.useAll a.levels (selfExtension Γ) t x (pad tb (by decide)) (pad src (by decide))
  have u := Hit.mk r ((Total.valueSize ..).trans (by decide))
  let P := andF (inLevelF 0 t.succ) (entry F.succ x.succ 0)
  have i := Order.added P Γ
  have fresh : Pf (P :: Γ.map (rename Fin.succ)) (uniqueAt F.succ x.succ) 2 :=
    ((carry i a.fn).allE x.succ).enlarge (of_decide_eq_true rfl) le_rfl
  have eq := uniqueUse (y:=0) (z:=y.succ) fresh u.opened.right.pf
    (pad (carry i e) (by decide))
  refine pad (u.elim (p:=inLevelF y t) (e:=6004) ?_ ((dep_in ..).trans (by decide))) (by decide)
  rw [renIn]
  let A := HF.Formula.eq y.succ 0
  have f := a.sw.eq.map i
  exact done (cite (f.symm eq) (of_decide_eq_true rfl) ((dep_in ..).trans (by decide))
    (CheckRank.move f (x:=y.succ) u.opened.left.pf))

theorem Data.keeps (a : Data Γ b M F S) : KeepsLevel Γ F := by
  intro m Δ f i x y t e c src
  have k := a.map i
  have o : Pf Δ (ordinalFormula t) 512 := by
    let P := coordinateF t
    have r : Pf (P :: Δ) P 0 := get List.mem_cons_self
    exact pad (cite c ((GraphKit.Orders.dep_coord ..).trans (by decide))
      (of_decide_eq_true rfl) (ordOfReg (Order.Compose.regularAt r))) (by decide)
  refine pad (k.byLevel o src (pad (k.endpoints e).2 (by decide)) ?_) (by decide)
  exact (k.map (plusHyp Δ (.mem t (f b)))).low (extra _ e)
    (get List.mem_cons_self) (extra _ src)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRanks
section


/-! # The rank support bound is unchanged

The covering law supplies an origin for an arbitrary image member. Reverse
the match to place its origin inside the test level. Apply the original
bound there and transport the result in the forward direction. Both
transports work at every ordinal, even above the high stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (renIn ordOfReg inOfMem)
open Q5Bounds.Theory (ordinalFormula)
variable {t p q w v ν : Fin n}

open Order.Compose (trans ordinalDown renOrd renRank ranks)
open GraphKit.Orders (regularF)
open Order.Compose.Rank (carryIn)

private theorem Data.below (a : Data Γ b M F S) (tb : Pf Γ (.mem t b) 24) :
    Total.Below Γ F t := by
  intro m Δ f i β x v l
  have h := trans (ordOfReg (a.high.map i).reg) (t:=f t) (carry i tb) v
  have k := carry i a.levels
  rw [Total.renAll] at k
  have j := (Hit.mk k ((Total.allSize ..).trans (by decide))).atSlot β
  rw [Total.renStepAt] at j
  exact pad (Total.useAt (j.ap h) l) (by decide)

theorem Data.memberAt (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 512)
    (hi : Pf Γ (inLevelF y b) (2^130)) (src : Pf Γ (inLevelF x t) 48)
    (m : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (inLevelF y t) (2^241+20) := by
  refine a.byLevel o (pad src (by decide)) hi ?_
  let A := HF.Formula.mem t b
  have k := a.map (plusHyp Γ A)
  have tb : Pf (A :: Γ) A 24 := get List.mem_cons_self
  exact pad (memberRank k.high k.ext tb k.pairs k.sw (k.below tb) k.fn
    (extra A src) (extra A m)) (by decide)

private theorem Data.rowBound (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 48)
    (nt : Pf Γ (.mem ν t) 24) (k : Hit Γ (Order.Compose.rank q t ν) 24)
    (e : Pf Γ (entry F q p) 0) (u : Pf Γ (.mem x q) 24) (v : Pf Γ (.mem y p) 0)
    (m : Pf Γ (member .condition F S x y) 24) (i : Pf Γ (inLevelF y t) 0) :
    Pf Γ (inLevelF y ν) (2^242) := by
  have endpoint := a.endpoints e
  have ho := ordOfReg a.high.reg
  have l := NameChild.down a.high.ground ho endpoint.1 u
  have r := NameChild.down a.high.ground ho endpoint.2 v
  have back := reverse a.sw a.rev m
  let A := member .condition F S y x
  have left := (a.map (plusHyp Γ A)).memberAt (pad (extra A o) (by decide))
    (pad (extra A l) (by decide)) (pad (extra A i) (by decide)) (get List.mem_cons_self)
  have old := cite back ((depMember ..).trans (by decide)) ((dep_in ..).trans (by decide)) left
  have spec := k.atSlot x
  simp only [rename,renIn] at spec
  have bound := ((spec.ap u).ap old).pf
  let B := inLevelF x ν
  have new := (a.map (plusHyp Γ B)).memberAt
    (pad (extra B (ordinalDown o nt)) (by decide)) (pad (extra B r) (by decide))
    (get List.mem_cons_self) (extra B m)
  exact pad (cite bound ((dep_in ..).trans (by decide)) ((dep_in ..).trans (by decide)) new)
    (by decide)

private theorem Data.point (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 48)
    (nt : Pf Γ (.mem ν t) 24) (k : Hit Γ (Order.Compose.rank q t ν) 24)
    (e : Pf Γ (entry F q p) 0) (v : Pf Γ (.mem y p) 0) (i : Pf Γ (inLevelF y t) 0) :
    Pf Γ (inLevelF y ν) (2^242+48) := by
  have h := backward (readCovers a.sw.eq a.desc (pad e (by decide))) (pad v (by decide))
  let A := andF (.mem 0 q.succ) (member .condition F.succ S.succ 0 y.succ)
  have u := Hit.mk h (by
    have t := depMember .condition F.succ S.succ 0 y.succ
    simp only [depth_ex,depth_and,depth]; omega)
  have j := Order.added A Γ
  have o' := carry j o
  rw [renOrd] at o'
  have k' := k.map j
  rw [renRank] at k'
  refine u.elim (e:=2^242) ?_ ((dep_in ..).trans (by decide))
  rw [renIn]
  exact done ((a.map j).rowBound (p:=p.succ) (x:=0) o' (carry j nt) k'
    (carry j e) u.opened.left.pf (carry j v) u.opened.right.pf (carryIn j i))

private theorem Data.support (a : Data Γ b M F S) (e : Pf Γ (entry F q p) 0)
    (o : Pf Γ (ordinalFormula t) 48) (nt : Pf Γ (.mem ν t) 24)
    (k : Hit Γ (Order.Compose.rank q t ν) 24) :
    Goal Γ (Order.Compose.rank p t ν) (2^242+56) := by
  let U := HF.Formula.mem 0 p.succ
  let V := inLevelF 0 t.succ
  let Δ := V :: U :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ z =>
    .tail _ (.tail _ (List.mem_map_of_mem z))
  have k' := k.map i
  rw [renRank] at k'
  have o' := carry i o
  rw [renOrd] at o'
  have z := (a.map i).point (p:=p.succ) (y:=0) o' (carry i nt) k' (carry i e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done z).imp.imp.all

theorem Data.ranksAt (a : Data Γ b M F S) (i : Force.extend f Γ Δ)
    (q p t : Fin m) (e : Pf Δ (entry (f F) q p) 0) (_ : Pf Δ (raw q) 72)
    (reg : Pf Δ (regularF t) 0) (k : Hit Δ (ranks q t) 123) :
    Goal Δ (ranks p t) (29*Force.T) := by
  let P := andF (.mem 0 t.succ) (Order.Compose.rank q.succ t.succ 0)
  have l := Order.added P Δ
  have o := carry l (ordOfReg (pad reg (by decide)))
  rw [renOrd] at o
  have z := (a.map (comp i l)).support (q:=q.succ) (p:=p.succ) (ν:=0)
    (carry l e) o k.opened.left.pf k.opened.right
  refine Goal.raise (k.elim (p:=ranks p t) (e:=2^242+92) ?_) (by decide)
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness (P:=andF (.mem 0 t.succ.succ) (Order.Compose.rank p.succ.succ t.succ.succ 0)) 0
  rw [Line.rename_and,renRank]
  exact (done k.opened.left.pf).leftRight z

theorem Data.bounds (a : Data Γ b M F S)
    (indicesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (coordinateF t) 0 →
      Hit Δ (Order.Compose.indices q t) 123 → Goal Δ (Order.Compose.indices p t) (29*Force.T)) :
    Bounds Γ F := ⟨a.ranksAt,indicesAt⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRanks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLocal
section





/-! # One high-level offset serves both graphs and the common refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation.Mapped (cleanAx)
open Greatest.Permutation.Mixed (Copies moves meetOfMoves)
open Greatest.Permutation.Carrier (Data)

def LocalTests (Γ : List (HF.Formula n)) (b c M p t S F H : Fin n) : Prop :=
  let Θ := scope Γ b F H
  Data Θ b M F S → Copies Θ b c p t ∧ RunAction Θ b F

theorem useLocal (d : FamilySite.Data Γ w W κ U b M)
    (o : Order.Frame Γ b w.carrier w.order) (pair : Order.pairLaw n ∈ Γ)
    (un : Atoms.Equation.Unions Γ) (ind : Order.closed n cleanAx ∈ Γ)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (info : Order.Compose.Joint.Ordinals.Inputs Γ) (ext : Ext Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (cut : LowTag.Cut Γ p c L r) (tr : Pf Γ (Force.edge w t r) 512)
    (fix : Pf Γ (fixes F L) (2^224)) (irr : Order.closed n noSelf ∈ Γ)
    (table : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (k : LocalTests Γ b c M p t S F H) : VerifyAt (allLevels F b :: Γ) w p t S F H := by
  refine verifyAction d o pair un ind a h ?_
  intro sw
  let Θ := scope Γ b F H
  let j := enterScope Γ b F H
  have fn : Pf Θ (functional F) 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have levels : Pf Θ (allLevels F b) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have rev : Pf Θ (symmetric F) 0 := get (.tail _ List.mem_cons_self)
  have high := (d.map j).high
  have ords := info.map j
  have exts := ext.map j
  have pairs := Graph.carryPair j pair
  have g := carryGraph j a
  have frame : Data Θ b M F S := ⟨high,ords,exts,pairs,sw,g,fn,rev,levels⟩
  obtain ⟨cp,run⟩ := k frame
  have tb : Pf Θ (defines S M b c p t) 0 := Order.extra _ (Order.extra _
    (Order.extra _ (Order.extra _ (Order.extra _ table))))
  have disp : Greatest.Permutation.Mixed.Moves Θ S b c p t := moves frame.high pairs (carry j e) tb cp
  exact ⟨run, meetOfMoves (W:=w) (DecoderArithmetic.Values.closedMap j law) high.reg ords (o.map j) pairs (un.map j)
    (Force.carryEdge j tr) (cut.map j) exts (carry j fix) fn tb (DecoderArithmetic.Values.closedMap j irr) disp g rev⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLocal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderPoint
section





/-! # Transferring a consistency test at one coordinate

Choose one inverse test witness in the old history. For each new
index j choose its partner i, retaining both orientations of the
swap. Two firings of the new left endpoint at j give two firings
of the old left endpoint at i, hence equal values. A firing of the
new right endpoint at j gives one at i for the old right endpoint.
The old comparison gives a firing on the old left endpoint. Move
this last firing forward with the reversed swap.

This argument uses the very same earlier history on both sides and
the same inverse index for all the values tested at j.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

/-- Comparison transport at the earlier stage, in the current history. -/
def Earlier (Γ : List (HF.Formula n)) (F g t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x' y y', Pf Δ (entry (f F) x x') 512 → Pf Δ (entry (f F) y y') 512 →
      Pf Δ (tripleF (f g) (f t) x y) 24 → Pf Δ (tripleF (f g) (f t) x' y') (26*T)

/-- The same chosen index is used for both endpoints of the comparison. -/
def Fire (Γ : List (HF.Formula n)) (F S g t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x' r r' i j u, Pf Δ (entry (f F) x x') 512 → Pf Δ (entry (f F) r r') 512 →
      Pf Δ (swap (f S) (f t) i j) (2^200) → Pf Δ (fires (f g) x (f t) r i u) 0 →
      Pf Δ (fires (f g) x' (f t) r' j u) (28*T)

theorem Fire.map (z : Fire Γ F S g t) (c : Force.extend f Γ Δ) :
    Fire Δ (f F) (f S) (f g) (f t) := by
  intro k Λ σ i
  exact z (comp c i)

def point (g x y t r i u : Fin n) :=
  andF ((fires g x t r i u).imp
    (.all ((fires g.succ x.succ t.succ r.succ i.succ 0).imp (.eq u.succ 0))))
    ((fires g y t r i u).imp (fires g x t r i u))

theorem pointSmall (g x y t r i u : Fin n) : depth (point g x y t r i u) ≤ 430 := by
  have h := dep_fire g x t r i u
  have k := dep_fire g y t r i u
  have l := dep_fire g.succ x.succ t.succ r.succ i.succ 0
  simp only [point,depth_and,depth]
  omega

private theorem pointAt (h : Pf Γ (consistentF g x y t r) 104) (i u : Fin n) :
    Hit Γ (point g x y t r i u) 108 := by
  have z := (Hit.mk h (Order.Compose.small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot u
  simp only [Line.rename_and,rename,renFire] at w
  exact w

theorem backEntry (h : Pf Γ (Reverse.symmetric F) 0) (e : Pf Γ (entry F x x') d)
    (s : d ≤ 500 := by decide) : Pf Γ (entry F x' x) 512 := by
  have sz : price (Reverse.symmetric F) ≤ K := by
    simp only [price,Reverse.symmetric,Reverse.reverseAt,depth,entryDepth]; decide
  have u : Pf Γ (Reverse.reverseAt F x) 2 :=
    (h.allE x).enlarge (max_le le_rfl sz) le_rfl
  exact pad (Reverse.reverseUse u e) (by omega)

private theorem liftPoint (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24)
    (h : Pf Γ (consistentF g x y t r) 104) (swapJI : Pf Γ (swap S t j i) 0)
    (u : Fin n) : Pf Γ (point g x' y' t r' j u) (28*T+48) := by
  have a := pointAt h i u
  have left := backEntry back l
  have right := backEntry back k
  have vr := backEntry back v
  have ij := s.reverse (τ:=t) (i:=j) (j:=i) (pad swapJI (by decide))
  have ji := pad swapJI (show 0 ≤ 2^200 by decide)
  let A := fires g x' t r' j u
  let B := fires g.succ x'.succ t.succ r'.succ j.succ 0
  let C := fires g y' t r' j u
  let D := fires g x t r i u
  have z := plusHyp Γ A
  have q := comp z (Order.added B (A :: Γ))
  have first := move z x' x r' r j i u (extra A left) (pad (extra A v) (by decide))
    (extra A ji) (get List.mem_cons_self)
  have second := move q x'.succ x.succ r'.succ r.succ j.succ i.succ 0
    (carry q left) (pad (carry q v) (by decide)) (carry q ji) (get List.mem_cons_self)
  have eq := ((((a.left.under A).ap first).fresh.under B).ap second)
  have old := move (plusHyp Γ C) y' y r' r j i u (extra C right)
    (pad (extra C v) (by decide)) (extra C ji) (get List.mem_cons_self)
  have src := (a.right.under C).ap old
  have target := move (comp (plusHyp Γ C) (plusHyp (C :: Γ) D)) x x' r r' i j u
    (pad (extra D (extra C l)) (by decide)) (extra D (extra C vr))
    (extra D (extra C ij)) (get List.mem_cons_self)
  have result := cite src.pf (src.size.trans (by decide))
    ((dep_fire ..).trans (by decide)) target
  exact pad (((done eq.pf).imp.all.imp.leftRight (done result).imp) (pointSmall ..))
    (by decide)

private theorem movePoint (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24)
    (h : Pf Γ (consistentF g x y t r) 104) (j u : Fin n) :
    Pf Γ (point g x' y' t r' j u) (28*T+96) := by
  refine openAt (Q:=point g x' y' t r' j u) (e:=28*T+48) (s.total t j)
    ((Switch.swapSmall ..).trans (by decide)) ((pointSmall ..).trans (by decide)) ?_
  intro Θ c i
  have old := carry c h
  rw [renCons] at old
  simp only [point,Line.rename_and,rename,renFire]
  exact liftPoint (F:=F.succ) (s.map c) (carry c back) (Fire.map move c)
    (x:=x.succ) (x':=x'.succ) (y:=y.succ) (y':=y'.succ) (r':=r'.succ) (r:=r.succ)
    (carry c l) (carry c k) (carry c v) old (j:=j.succ) (i:=0) i u.succ

theorem liftCons (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24) (h : Pf Γ (consistentF g x y t r) 104) :
    Pf Γ (consistentF g x' y' t r') (28*T+104) := by
  have c := comp (up Γ) (up _)
  have old := carry c h
  rw [renCons] at old
  have z := movePoint (F:=F.succ.succ) (s.map c) (carry c back) (Fire.map move c)
    (x:=x.succ.succ) (x':=x'.succ.succ) (y:=y.succ.succ) (y':=y'.succ.succ)
    (r':=r'.succ.succ) (r:=r.succ.succ) (carry c l) (carry c k) (carry c v) old 1 0
  exact (done z).all.all (Order.Compose.small (dep_con ..))
/-! # Firing the mapped row

A firing supplies an earlier comparison and a row. Open the match
of that row in the output. Its index agrees with the chosen swap by
functionality, and its guard is an image of the original guard. The
comparison at t therefore moves by the earlier-stage hypothesis.
-/

theorem Earlier.map (z : Earlier Γ F g t) (c : Force.extend f Γ Δ) :
    Earlier Δ (f F) (f g) (f t) := by
  intro k Λ σ i
  exact z (comp c i)

variable {w v : Fin n}

private theorem fireIntro (m : Pf Γ (.mem v x) 0) (h : Pf Γ (rowF v t i u a) 0)
    (r0 : Pf Γ (tripleF g t r a) (26*T)) : Pf Γ (fires g x t r i u) (26*T+36) := by
  have h₁ : Goal Γ (hasF x t i u a) 36 := by
    unfold hasF
    refine Goal.witness v (d:=24) ?_
    exact (done m).leftRight (done h)
  have w : Goal Γ (fires g x t r i u) (26*T+36) := by
    refine Goal.witness (P:=andF (hasF x.succ t.succ i.succ u.succ 0)
      (tripleF g.succ t.succ r.succ 0)) a (d:=26*T+24) ?_
    rw [Line.rename_and,Order.Compose.renHas,Order.Compose.renTriple]
    exact h₁.leftRight (done r0)
  exact w (Order.Compose.small (dep_fire ..))

private theorem adjusted (s : Swaps Γ S) (m : Pf Γ (.mem v x') 0)
    (h : Pf Γ (rowF v t w u a') 0)
    (j₀ : Pf Γ (swap S t i j) (2^200)) (w₀ : Pf Γ (swap S t i w) 0)
    (r0 : Pf Γ (tripleF g t r' a') (26*T)) : Pf Γ (fires g x' t r' j u) (26*T+12236) := by
  have eq : Pf Γ (.eq w j) (2^200+3) := by
    refine cite (Q:=.eq w j) (e:=2^200) j₀ (by rw [Switch.swapDepth]; decide) (of_decide_eq_true rfl) ?_
    exact (s.map (plusHyp Γ (swap S t i j))).unique (τ:=t) (i:=i) (j:=w) (k:=j)
      (pad (extra _ w₀) (by decide)) (get List.mem_cons_self)
  have k := fireIntro m h r0
  have z := changeFirst (e:=26*T+36) s.eq (fires (1 : Fin 6) 2 3 4 0 5)
    ((dep_fire ..).trans (by decide))
    (Fin.cases g (Fin.cases x' (SetArithmetic.three t r' u))) eq
  rw [renFire,renFire] at z
  exact z k

private theorem moveFiring (s : Swaps Γ S) (h : Pf Γ (graph .condition F M S) 0)
    (ih : Earlier Γ F g t) (l : Pf Γ (entry F x x') 512) (v : Pf Γ (entry F r r') 512)
    (sw : Pf Γ (swap S t i j) (2^200)) (p : Pf Γ (hasF x t i u a) 24)
    (o : Pf Γ (tripleF g t r a) 24) : Pf Γ (fires g x' t r' j u) (26*T+14000) := by
  have src := Hit.mk p (show depth (hasF x t i u a) ≤ 430 from by
    simp only [hasF,depth_ex,depth_and,depth,rowDepth]; decide)
  let A := andF (.mem 0 x.succ) (rowF 0 t.succ i.succ u.succ a.succ)
  have k := Order.added A Γ
  refine pad (src.elim (p:=fires g x' t r' j u) (e:=26*T+13236)
    ?_ (Order.Compose.small (dep_fire ..))) (by decide)
  rw [renFire]
  intro sz
  refine pad (byRow (Q:=fires g.succ x'.succ t.succ r'.succ j.succ u.succ) (s.eq.map k) (carryGraph k h) (q:=x.succ) (p:=x'.succ)
    (τ:=t.succ) (i:=i.succ) (y:=u.succ) (a:=a.succ) (w:=0)
    (carry k l) src.opened.left.pf src.opened.right.pf (sz.trans (by decide))
    (d:=26*T+12236) ?_) (by decide)
  intro m Δ f z y idx c my row swapI guard
  rw [renFire]
  have kz := comp k z
  have r1 := ih kz (f r.succ) (f r'.succ) (f a.succ) c (carry kz v)
    (pad guard (by decide)) (carry kz o)
  exact adjusted (s.map kz) my row (i:=f i.succ) (w:=idx) (j:=f j.succ) (carry kz sw) swapI r1

theorem fire (s : Swaps Γ S) (h : Pf Γ (graph .condition F M S) 0)
    (ih : Earlier Γ F g t) : Fire Γ F S g t := by
  intro m Δ f c x x' r r' i j u l v sw o
  let A := andF (hasF x.succ (f t).succ i.succ u.succ 0)
    (tripleF (f g).succ (f t).succ r.succ 0)
  have z := Order.added A Δ
  have k := comp c z
  have p := Hit.mk o (Order.Compose.small (dep_fire ..))
  refine pad (p.elim (p:=fires (f g) x' (f t) r' j u) (e:=26*T+14000)
    ?_ (Order.Compose.small (dep_fire ..))) (by decide)
  rw [renFire]
  exact done (moveFiring (s.map k) (carryGraph k h) (Earlier.map ih k)
    (x:=x.succ) (x':=x'.succ) (r:=r.succ) (r':=r'.succ)
    (i:=i.succ) (j:=j.succ) (u:=u.succ) (a:=0)
    (carry z l) (carry z v) (carry z sw) p.opened.left.pf p.opened.right.pf)

def pullTest (g F x t r' : Fin n) :=
  ex (andF (entry F.succ r'.succ 0) (test g.succ x.succ t.succ 0))

theorem pullSize (g F x t r' : Fin n) : depth (pullTest g F x t r') ≤ 90 := by
  have h := depthTest g.succ x.succ t.succ 0
  simp only [pullTest,depth_ex,depth_and,entryDepth]
  omega

theorem renPull (f : Fin n → Fin m) : rename f (pullTest g F x t r') =
    pullTest (f g) (f F) (f x) (f t) (f r') := by
  simp only [pullTest,Line.rename_ex,Line.rename_and,Decide.Graph.entryEq,renTest]
  rfl

theorem orderRecord (h : Pf Γ (Order.record g b x y) 0) :
    Hit Γ (andF (Order.history g b) (stepF g b x y)) 0 := by
  have u := Order.Compose.histDepth g b
  have v := dep_step g b x y
  exact ⟨h,by rw [depth_and]; omega⟩

theorem consistent (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (h : Pf Γ (graph .condition F M S) 0) (ih : Earlier Γ F g t)
    (orig : Pf Γ (Order.record g b x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (pullTest g F x t r') (29*T)) :
    Pf Γ (consistentF g x' y' t r') (30*T) := by
  let P := andF (entry F.succ r'.succ 0) (test g.succ x.succ t.succ 0)
  have z := Order.added P Γ
  have p : Hit Γ (ex P) (29*T) := ⟨r0,(pullSize ..).trans (by decide)⟩
  have st := Order.Compose.stepCarry z (orderRecord orig).right.pf
  have u := carry z ct
  rw [Order.Compose.renCoord] at u
  have prev := Order.Compose.evalAt st (carry z m) u p.opened.right.pf
  have b0 : Pf (P :: Γ.map (rename Fin.succ)) (Reverse.symmetric F.succ) 0 := carry z back
  have v := liftCons (s.map z) b0 (Fire.map (fire s h ih) z)
    (x:=x.succ) (x':=x'.succ) (y:=y.succ) (y':=y'.succ) (r':=r'.succ) (r:=0)
    (carry z l) (carry z k) p.opened.left.pf prev
  refine pad (p.elim (p:=consistentF g x' y' t r') (e:=28*T+104)
    ?_ (Order.Compose.small (dep_con ..))) (by decide)
  rw [renCons]
  exact done v

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderCut
section




/-! # A cut moves with its ambient condition

Suppose F maps p to q and a to c, where a cuts p at t. For a
member of c, go back to its match in a. This is a member of p in
Vt, so the original member Order.Compose.belongs to q by functionality of matches,
and to Vt by rank preservation. Conversely a member of q in Vt
matches a member of p. The reverse match puts that member in Vt,
so it Order.Compose.belongs to a. Matching forward through F(a,c) puts the
original member in c.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (inLevelF cutF dep_in dep_cut)
open Order.Compose (renBelongs)
open Decide.CheckRank (Frame)
variable {p q v w z : Fin n}

structure MatchData (Γ : List (HF.Formula n)) (F S b M t : Fin n) : Prop where
  high : Frame Γ b M
  ext : Ext Γ
  small : Pf Γ (.mem t b) 24
  pairs : Order.pairLaw n ∈ Γ
  sw : Swaps Γ S
  below : Total.Below Γ F t
  func : Pf Γ (functional F) 0
  back : Pf Γ (Reverse.symmetric F) 0
  law : Pf Γ (graph .condition F M S) 0

theorem MatchData.map (k : MatchData Γ F S b M t) (i : Force.extend f Γ Δ) :
    MatchData Δ (f F) (f S) (f b) (f M) (f t) :=
  ⟨k.high.map i,k.ext.map i,carry i k.small,Decide.Graph.carryPair i k.pairs,
    k.sw.map i,Total.Below.map k.below i,carry i k.func,carry i k.back,carryGraph i k.law⟩

namespace MatchData

private theorem imageMem (k : MatchData Γ F S b M t) (h : Pf Γ (entry F p q) 512)
    (m : Pf Γ (.mem w p) 512) (l : Pf Γ (member .condition F S w v) 24) :
    Pf Γ (.mem v q) (2^211) := by
  have z := forward (readCovers k.sw.eq k.law h) m
  have size : depth (andF (.mem 0 q.succ) (member .condition F.succ S.succ w.succ 0)) ≤ 430 := by
    have a := depMember .condition F.succ S.succ w.succ 0
    simp only [depth_and,depth]
    omega
  refine pad (openAt (Q:=.mem v q) (e:=2^210+20) z (size.trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i row
  have a := k.map i
  have r := Hit.mk row size
  have eql := same a.sw.eq a.ext a.sw a.func r.right.pf (z:=v.succ) (carry i l)
  exact pad (ap (a.sw.eq.mem eql (a.sw.eq.refl q.succ)) r.left.pf) (by decide)

private theorem bySource (k : MatchData Γ F S b M t) (h : Pf Γ (entry F p q) 512)
    (m : Pf Γ (.mem v q) 24) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (.mem w (f p)) 24 → Pf Δ (member .condition (f F) (f S) w (f v)) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 13275 d+48) := by
  have z := backward (readCovers k.sw.eq k.law h) (pad m (by decide))
  have size : depth (andF (.mem 0 p.succ) (member .condition F.succ S.succ 0 v.succ)) ≤ 430 := by
    have a := depMember .condition F.succ S.succ 0 v.succ
    simp only [depth_and,depth]
    omega
  refine openAt (Q:=Q) (e:=d) z (size.trans (by decide)) (sz.trans (by decide)) ?_
  intro Θ i row
  have r := Hit.mk row size
  exact body i 0 r.left.pf r.right.pf

private theorem bounds (k : MatchData Γ F S b M t)
    (h : Pf Γ (member .condition F S w v) 24) (l : Pf Γ (inLevelF w t) d) :
    Pf Γ (inLevelF v t) (max d (2^240)+3) := by
  refine cite (Q:=inLevelF v t) (e:=2^240) l ((dep_in ..).trans (by decide)) ((dep_in ..).trans (by decide)) ?_
  let A := inLevelF w t
  have z := k.map (plusHyp Γ A)
  exact memberRank z.high z.ext z.small z.pairs z.sw z.below z.func
    (get List.mem_cons_self) (extra A h)

private theorem prebound (k : MatchData Γ F S b M t)
    (h : Pf Γ (member .condition F S w v) 24) (l : Pf Γ (inLevelF v t) 24) :
    Pf Γ (inLevelF w t) (2^240+3) := by
  have a := reverse k.sw k.back h
  refine cite (Q:=inLevelF w t) (e:=2^240) a ((depMember ..).trans (by decide)) ((dep_in ..).trans (by decide)) ?_
  let A := member .condition F S v w
  have z := k.map (plusHyp Γ A)
  exact memberRank z.high z.ext z.small z.pairs z.sw z.below z.func
    (pad (extra A l) (by decide)) (get List.mem_cons_self)

private theorem belongsSize (v q t : Fin n) : depth (Order.Compose.belongs v q t) ≤ 430 := by
  have h := dep_in v t
  simp only [Order.Compose.belongs,depth_and,depth]
  omega

private theorem cutLeft (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (l : Hit Γ (cutF p t a) 24) (m : Pf Γ (.mem v u) 0) :
    Pf Γ (Order.Compose.belongs v q t) (2^240+75) := by
  refine k.bySource (Q:=Order.Compose.belongs v q t) (d:=2^240+27) ac (pad m (by decide)) (belongsSize ..) ?_
  intro i Δ f j w mem rel
  rw [renBelongs]
  have z := k.map j
  have e := (l.shiftCut j).was mem
  have r := z.imageMem (p:=f p) (q:=f q) (carry j pq) (pad e.left.pf (by decide)) rel
  have s := z.bounds rel e.right.pf
  exact (done r).leftRight (done s) (belongsSize ..)

private theorem cutRight (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (l : Hit Γ (cutF p t a) 24) (m : Pf Γ (Order.Compose.belongs v q t) 0) :
    Pf Γ (.mem v u) (2^240+79) := by
  have h := Hit.mk m (belongsSize ..)
  refine k.bySource (Q:=.mem v u) (d:=2^240+31) pq h.left.pf (of_decide_eq_true rfl) ?_
  intro i Δ f j w mem rel
  have z := k.map j
  have s := z.prebound rel (Order.Compose.Rank.carryIn j h.right.pf)
  have old := (l.shiftCut j).put (pad mem (show 24 ≤ 2^240+3 by decide)) s
  let A := HF.Formula.mem w (f a)
  have c := plusHyp Δ A
  refine cite (Q:=.mem (f v) (f u)) (e:=2^211) old (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  exact (z.map c).imageMem (p:=f a) (q:=f u) (w:=w) (v:=f v) (carry (comp j c) ac)
    (get List.mem_cons_self) (extra A rel)

theorem cut (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (src : Pf Γ (cutF p t a) 24) : Pf Γ (cutF q t u) (2^240+109) := by
  have l := Hit.mk src ((dep_cut ..).trans (by decide))
  let A := HF.Formula.mem 0 u.succ
  let B := Order.Compose.belongs 0 q.succ t.succ
  have i := Order.added A Γ
  have j := Order.added B Γ
  have left := (k.map i).cutLeft (p:=p.succ) (q:=q.succ) (a:=a.succ) (u:=u.succ)
    (carry i pq) (carry i ac) (l.shiftCut i) (v:=0) (get List.mem_cons_self)
  have right := (k.map j).cutRight (p:=p.succ) (q:=q.succ) (a:=a.succ) (u:=u.succ)
    (carry j pq) (carry j ac) (l.shiftCut j) (v:=0) (get List.mem_cons_self)
  exact ((done left).imp.leftRight (done right).imp).all ((dep_cut ..).trans (by decide))

end MatchData

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end

/-! # Pulling back one test through the same history

Open the given cut a' and the triple at t. The two endpoints of
that triple are already in Vt by the definition of the history.
Choose their two images using totality strictly below b. The image
of a' cuts the original condition by symmetry and the cut lemma.
The induction hypothesis moves the triple at t. Retain the inverse
condition as a witness common to every index and value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (inLevelF cutF dep_in dep_cut)
open Order.Compose (rows equation renRows renEquation renTriple renCut unpack)
open Decide.Graph (entryEq)

theorem rowAt (h : Pf Γ (Order.history g b) 24) (m : Pf Γ (.mem t b) 0)
    (x y : Fin n) : Hit Γ (Order.Compose.equation g t x y) 31 := by
  have z : Hit Γ (.all (.imp (.mem 0 b.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨h,(Order.Compose.histDepth g b).trans (by decide)⟩
  have w := z.atSlot t
  rw [rename,renRows] at w
  have q := (w.ap m).atSlot x
  rw [rename,renEquation] at q
  have l := q.atSlot y
  rw [renEquation] at l
  exact l

private theorem pairPull (k : MatchData Γ F S b M t) (ih : Earlier Γ F g t)
    (pq : Pf Γ (entry F x x') 0) (src : Pf Γ (cutF x' t a') 24)
    (rh : Pf Γ (entry F r' r) 24) (ah : Pf Γ (entry F a' a) 24)
    (firing : Pf Γ (tripleF g t r' a') 24) :
    Pf Γ (pullTest g F x t r') (26*T+72) := by
  have l := k.cut (backEntry k.back pq) (pad ah (by decide)) src
  have z := ih (selfExtension Γ) r' r a' a (pad rh (by decide)) (pad ah (by decide)) firing
  have v : Goal Γ (test g x t r) (26*T+36) := by
    unfold test
    refine Goal.witness a (d:=26*T+24) ?_
    rw [Line.rename_and,renCut,renTriple]
    exact (done l).leftRight (done z)
  have q : Goal Γ (pullTest g F x t r') (26*T+72) := by
    unfold pullTest
    refine Goal.witness r (d:=26*T+60) ?_
    rw [Line.rename_and,entryEq,renTest]
    exact (done rh).leftRight v
  exact q ((pullSize ..).trans (by decide))

variable {α : Fin n}

private theorem endpoints (k : MatchData Γ F S b M t) (all : Total.Below Γ F b)
    (ih : Earlier Γ F g t) (hist : Pf Γ (Order.history g α) 24)
    (m : Pf Γ (.mem t α) 0) (pq : Pf Γ (entry F x x') 0)
    (src : Pf Γ (cutF x' t a') 24) (firing : Pf Γ (tripleF g t r' a') 24) :
    Pf Γ (pullTest g F x t r') (26*T+168) := by
  have steps := unpack (((rowAt hist m r' a').left.ap firing).pf)
  have rv := all (selfExtension Γ) t r' (pad k.small (by decide)) (pad steps.left.pf (by decide))
  have av := all (selfExtension Γ) t a' (pad k.small (by decide)) (pad steps.right.left.pf (by decide))
  refine Total.byValue (Q:=pullTest g F x t r') (d:=26*T+120) rv
    ((pullSize ..).trans (by decide)) ?_
  intro k' Λ f i r _ rh
  rw [renPull]
  have h := carry i av
  rw [Total.renValue] at h
  refine Total.byValue (Q:=pullTest (f g) (f F) (f x) (f t) (f r')) (d:=26*T+72) h
    ((pullSize ..).trans (by decide)) ?_
  intro k'' Ξ σ j a _ ah
  rw [renPull]
  have z := comp i j
  have l := carry z src
  rw [renCut] at l
  exact pairPull (k.map z) (Earlier.map ih z) (x:=σ (f x)) (x':=σ (f x'))
    (r:=σ r) (r':=σ (f r')) (carry z pq) l (carry j rh) ah (carry z firing)

theorem pull (k : MatchData Γ F S b M t) (all : Total.Below Γ F b)
    (ih : Earlier Γ F g t) (hist : Pf Γ (Order.history g α) 24)
    (m : Pf Γ (.mem t α) 0) (pq : Pf Γ (entry F x x') 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (pullTest g F x t r') (28*T) := by
  let A := andF (cutF x'.succ t.succ 0) (tripleF g.succ t.succ r'.succ 0)
  have i := Order.added A Γ
  have z : Hit Γ (ex A) 0 := ⟨r0,(depthTest ..).trans (by decide)⟩
  have h := carry i hist
  rw [Order.renameHistory] at h
  refine pad (z.elim (p:=pullTest g F x t r') (e:=26*T+168)
    ?_ ((pullSize ..).trans (by decide))) (by decide)
  rw [renPull]
  exact done (endpoints (k.map i) (Total.Below.map all i) (Earlier.map ih i)
    h (carry i m) (x:=x.succ) (x':=x'.succ) (r':=r'.succ) (a':=0)
    (carry i pq) z.opened.left.pf z.opened.right.pf)

/-- The complete consistency field at one earlier coordinate. -/
theorem consistentBelow (h : Decide.CheckRank.Frame Γ b M) (ext : Ext Γ)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (back : Pf Γ (Reverse.symmetric F) 0)
    (law : Pf Γ (graph .condition F M S) 0) (all : Pf Γ (Total.allLevels F b) 0)
    (ih : Earlier Γ F g t) (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t α) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) (i : Pf Γ (.mem t b) 24) :
    Pf Γ (consistentF g x' y' t r') (30*T) := by
  let P := Total.previous F b b
  have j := plusHyp Γ P
  have p : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have prev : Total.Below (P :: Γ) F t := Total.usePrev (G:=F) (α:=b) p (h.map j).layer (h.map j) (extra P i) (extra P i)
  have z : MatchData (P :: Γ) F S b M t :=
    ⟨h.map j,ext.map j,extra P i,.tail _ pairs,s.map j,prev,extra P func,
      extra P back,extra P law⟩
  have out := pull z (Total.useAll (extra P all)) (Earlier.map ih j)
    (extra P (orderRecord orig).left.pf) (extra P m) (extra P l) (extra P r0)
  have v := consistent (r':=r') s back law ih orig l k m ct
  have u := pad (cite (Q:=pullTest g F x t r') (e:=28*T)
    (Total.topPrior all) ((Total.prevSize ..).trans (by decide))
    ((pullSize ..).trans (by decide)) out) (show 28*T+3 ≤ 29*T by decide)
  exact v u

theorem consistentAt (h : Decide.CheckRank.Frame Γ b M) (ext : Ext Γ)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (back : Pf Γ (Reverse.symmetric F) 0)
    (law : Pf Γ (graph .condition F M S) 0) (all : Pf Γ (Total.allLevels F b) 0)
    (ih : Earlier Γ F g t) (orig : Pf Γ (Order.record g b x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (consistentF g x' y' t r') (30*T) :=
  consistentBelow h ext pairs s func back law all ih orig l k m ct r0 (pad m (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRule
section



/-! # Comparison transport inside one history

Fix the complete history at b. Induct on the coordinate in that
history with the graph and b fixed. At an earlier coordinate α the
history equation converts a comparison into the explicit step.
Restrict the history to α and rebuild the step with the mapped
endpoints. Rank and rawness come from the action data. Each smaller
test uses the induction hypothesis at its own coordinate. Convert
the resulting step back through the same equation. Generalise over
histories and cut this universal assertion once before constructing
the action at b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (dep_coord inLevelF)
open Order.Compose (renTriple renCoord renRows renEquation renIn renCons)
open Decide.Graph (entryEq)
open Line.Ground (inductionF progressiveF beforeF)
variable {α : Fin n}

namespace MoveAt

def onFour (F g t x x' y y' : Fin n) :=
  (entry F x x').imp ((entry F y y').imp ((tripleF g t x y).imp (tripleF g t x' y')))

def atCoord (F g t : Fin n) :=
  HF.Formula.all (.all (.all (.all (onFour (up4 F) (up4 g) (up4 t) 3 2 1 0))))

def claim (F g b t : Fin n) := (HF.Formula.mem t b).imp ((coordinateF t).imp (atCoord F g t))

def prior (F g b α : Fin n) := HF.Formula.all ((HF.Formula.mem 0 α.succ).imp
    (claim F.succ g.succ b.succ 0))

def statement (F g b : Fin n) := HF.Formula.all (claim F.succ g.succ b.succ 0)

def global (F b : Fin n) := HF.Formula.all ((Order.history 0 b.succ).imp
  (statement F.succ 0 b.succ))

theorem renFour (f : Fin n → Fin m) : rename f (onFour F g t x x' y y') =
    onFour (f F) (f g) (f t) (f x) (f x') (f y) (f y') := by
  simp only [onFour,rename,renTriple,entryEq]

theorem renCoordAt (f : Fin n → Fin m) : rename f (atCoord F g t) =
    atCoord (f F) (f g) (f t) := by
  simp only [atCoord,rename,renFour]
  rfl

theorem renClaim (f : Fin n → Fin m) : rename f (claim F g b t) =
    claim (f F) (f g) (f b) (f t) := by
  simp only [claim,rename,renCoord,renCoordAt]

theorem renPrior (f : Fin n → Fin m) : rename f (prior F g b α) =
    prior (f F) (f g) (f b) (f α) := by
  simp only [prior,rename,renClaim]
  rfl

theorem renSt (f : Fin n → Fin m) : rename f (statement F g b) =
    statement (f F) (f g) (f b) := by
  simp only [statement,rename,renClaim]
  rfl

theorem coordSize (F g t : Fin n) : depth (atCoord F g t) ≤ 50 := by
  simp only [atCoord,depth,onFour,entryDepth,Switch.tripleDepth]; decide

theorem claimSize (F g b t : Fin n) : depth (claim F g b t) ≤ 350 := by
  have a := coordSize F g t
  have z := dep_coord t
  simp only [claim,depth]; omega

theorem priorSize (F g b α : Fin n) : depth (prior F g b α) ≤ 352 := by
  have z := claimSize F.succ g.succ b.succ 0
  simp only [prior,depth]; omega

theorem stSize (F g b : Fin n) : depth (statement F g b) ≤ 351 := by
  have z := claimSize F.succ g.succ b.succ 0
  simp only [statement,depth]; omega

theorem globalSize (F b : Fin n) : depth (global F b) ≤ 353 := by
  have z := stSize F.succ 0 b.succ
  have u := Order.Compose.histDepth 0 b.succ
  simp only [global,depth]; omega

def predicate : HF.Formula 4 := claim 1 2 3 0

theorem specialize (h : Hit Γ (atCoord F g t) d) (s : d ≤ 1000) :
    Earlier Γ F g t := by
  intro m Δ f i p q r u l k e
  have z := h.map i
  rw [renCoordAt] at z
  have h₁ := z.atSlot p
  simp only [rename,renFour] at h₁
  have h₂ := h₁.atSlot q
  simp only [rename,renFour] at h₂
  have h₃ := h₂.atSlot r
  simp only [rename,renFour] at h₃
  have h₄ := h₃.atSlot u
  rw [renFour] at h₄
  exact pad (((h₄.ap l).ap k).ap e).pf (by unfold T; omega)

end MoveAt

def comparisonRule : GroundRules.Rule :=
  GroundRules.Rule.induct MoveAt.predicate (by decide) ((MoveAt.claimSize ..).trans (by decide))

namespace MoveAt

theorem close (law : Order.closed n comparisonRule.sentence ∈ Γ)
    (h : Pf Γ (.all ((prior F.succ g.succ b.succ 0).imp
      (claim F.succ g.succ b.succ 0))) d) : Pf Γ (statement F g b) (max 6 d+1) := by
  have r := Foundation.reopenAt (p:=inductionF predicate) (SetArithmetic.three F g b)
    (by rw [Line.Ground.depth_induction]; have z : depth predicate ≤ 350 := claimSize ..; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at r
  exact ap r h

theorem smaller (p : Pf Γ (prior F g b α) 0) (m : Pf Γ (.mem t α) 0)
    (tb : Pf Γ (.mem t b) 24) (ct : Pf Γ (coordinateF t) 0) : Earlier Γ F g t := by
  have z := (Hit.mk p ((priorSize ..).trans (by decide))).atSlot t
  rw [rename,renClaim] at z
  intro m' Δ f i
  exact specialize (((z.ap m).ap tb).ap ct) (by decide) i

theorem instantiate (p : Pf Γ (global F b) 0)
    (hist : Pf Γ (Order.history g b) 24) (m : Pf Γ (.mem t b) 0)
    (ct : Pf Γ (coordinateF t) 0) : Earlier Γ F g t := by
  have z := (Hit.mk p ((globalSize ..).trans (by decide))).atSlot g
  rw [rename,Order.renameHistory,renSt] at z
  have x := (z.ap hist).atSlot t
  rw [renClaim] at x
  intro m' Δ f i
  exact specialize ((x.ap m).ap ct) (by decide) i

theorem mapBounds (a : Bounds Γ F) (j : Force.extend f Γ Δ) : Bounds Δ (f F) :=
  ⟨fun k => a.ranksAt (comp j k),fun k => a.indicesAt (comp j k)⟩

structure Stage (Γ : List (HF.Formula n)) (F S b M g α : Fin n) : Prop where
  root : Data Γ b M F S
  bounds : Bounds Γ F
  hist : Pf Γ (Order.history g b) 24
  prev : Pf Γ (prior F g b α) 0
  mem : Pf Γ (.mem α b) 0
  coord : Pf Γ (coordinateF α) 0

theorem Stage.map (s : Stage Γ F S b M g α) (j : Force.extend f Γ Δ) :
    Stage Δ (f F) (f S) (f b) (f M) (f g) (f α) := by
  have h := carry j s.hist
  have u := carry j s.prev
  have c := carry j s.coord
  rw [Order.renameHistory] at h
  rw [renPrior] at u
  rw [renCoord] at c
  exact ⟨s.root.map j,mapBounds s.bounds j,h,u,carry j s.mem,c⟩

theorem Stage.lower (s : Stage Γ F S b M g α) :
    Pf Γ (Order.history g α) 140 := by
  let P := HF.Formula.mem 0 α.succ
  have z : Hit Γ (.all (.imp (.mem 0 b.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨s.hist,(Order.Compose.histDepth g b).trans (by decide)⟩
  have j := Order.added P Γ
  have step := s.map j
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have t := Order.Compose.trans (Order.Compose.ordOfReg step.root.high.reg) step.mem w
  have u := (z.fresh.under P).ap t
  exact pad ((done u.pf).imp.all ((Order.Compose.histDepth g α).trans (by decide))) (by decide)

theorem Stage.atTest (s : Stage Γ F S b M g α)
    (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t α) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (consistentF g x' y' t r') (30*T+3) := by
  have v := Order.Compose.trans (Order.Compose.ordOfReg s.root.high.reg) s.mem m
  let P := HF.Formula.mem t b
  have j := plusHyp Γ P
  have e : Pf (P :: Γ) P 24 := get List.mem_cons_self
  have a := s.root.map j
  refine cite (Q:=consistentF g x' y' t r') (e:=30*T) v (of_decide_eq_true rfl)
    ((dep_con ..).trans (by decide)) ?_
  exact consistentBelow a.high a.ext a.pairs a.sw a.fn a.rev a.desc a.levels
    (smaller (extra P s.prev) (extra P m) e (extra P ct))
    (extra P orig) (extra P l) (extra P k) (extra P m) (extra P ct) (extra P r0) e

theorem Stage.transform (s : Stage Γ F S b M g α)
    (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0) :
    Pf Γ (stepF g α x' y') (30*T+90) := by
  have u := Order.Compose.unpack (orderRecord orig).right.pf
  have a := s.root
  have e := selfExtension Γ
  have c := pad s.coord (show 0 ≤ 48 by decide)
  have left := a.keeps e x x' α l c (pad u.left.pf (by decide))
  have right := a.keeps e y y' α k c (pad u.right.left.pf (by decide))
  let P := Order.Compose.raw x
  have raw := rawAt a.keeps a.sw a.desc s.bounds (plusHyp Γ P)
    x x' (extra P l) (get List.mem_cons_self)
  have w := cite u.right.right.left.pf ((Order.Compose.depthRaw ..).trans (by decide))
    ((Order.Compose.depthRaw ..).trans (by decide)) raw
  refine Order.Compose.build (d:=30*T+4) (pad left (by decide)) (pad right (by decide))
    (pad w (by decide)) ?_
  intro m Δ f j t r i ct test₀
  have o := carry j orig
  rw [Order.renameRecord] at o
  exact pad ((s.map j).atTest o (x':=f x') (y':=f y') (carry j l) (carry j k) i ct test₀)
    (by decide)

theorem Stage.turn (s : Stage Γ F S b M g α)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (e : Pf Γ (tripleF g α x y) 0) : Pf Γ (tripleF g α x' y') (30*T+94) := by
  have step := ((rowAt s.hist s.mem x y).left.ap e).pf
  have h := Order.Compose.histDepth g α
  have u := dep_step g α x y
  let P := Order.record g α x y
  have sz : depth P ≤ 430 := by unfold P; rw [Order.record,depth_and]; omega
  have rec0 : Pf Γ P 164 := (done s.lower).leftRight (done step) sz
  have w := (s.map (plusHyp Γ P)).transform (x:=x) (y:=y) (get List.mem_cons_self)
    (extra P l) (extra P k)
  have z := cite rec0 (sz.trans (by decide)) ((dep_step ..).trans (by decide)) w
  exact ((rowAt s.hist s.mem x' y').right.ap z).pf

theorem Stage.atAll (s : Stage Γ F S b M g α) :
    Pf Γ (atCoord F g α) (30*T+116) := by
  let v := up4 (n:=n)
  have i := comp (comp (up Γ) (up _)) (comp (up _) (up _))
  have l := comp i (Force.addContext _ (entry (v F) 3 2))
  have r := comp l (Force.addContext _ (entry (v F) 1 0))
  have z := comp r (Force.addContext _ (tripleF (v g) (v α) 3 1))
  have h := (s.map z).turn (x:=3) (x':=2) (y:=1) (y':=0)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done h).imp.imp.imp.all.all.all.all ((coordSize ..).trans (by decide))

theorem fixed (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (law : Order.closed n comparisonRule.sentence ∈ Γ)
    (h : Pf Γ (Order.history g b) 24) : Pf Γ (statement F g b) (30*T+127) := by
  let P := prior F.succ g.succ b.succ 0
  let R := HF.Formula.mem 0 b.succ
  let C := coordinateF (0 : Fin (n+1))
  have i := comp (Order.added P Γ) (Force.addContext _ R)
  have z := comp i (Force.addContext _ C)
  have hs := carry z h
  rw [Order.renameHistory] at hs
  have s : Stage (C :: R :: P :: Γ.map (rename Fin.succ)) F.succ S.succ b.succ M.succ g.succ 0 :=
    ⟨a.map z,mapBounds bounds z,hs,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  refine close (d:=30*T+126) law ?_
  have u := priorSize F.succ g.succ b.succ 0
  have v := claimSize F.succ g.succ b.succ 0
  exact (done s.atAll).imp.imp.imp.all (by
    change depth (.all ((prior F.succ g.succ b.succ 0).imp (claim F.succ g.succ b.succ 0))) ≤ 430
    simp only [depth]; omega)

private theorem mapClosed {u : HF.Formula 0} (i : Force.extend f Γ Δ)
    (h : Order.closed n u ∈ Γ) : Order.closed m u ∈ Δ := by
  have a := i _ h
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at a
  exact a

theorem prove (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (law : Order.closed n comparisonRule.sentence ∈ Γ) : Pf Γ (global F b) (30*T+133) := by
  have i := Order.added (Order.history 0 b.succ) Γ
  have p := fixed (a.map i) (mapBounds bounds i) (mapClosed i law) (g:=0) (get List.mem_cons_self)
  exact (done p).imp.all ((globalSize ..).trans (by decide))

theorem action (a : Data Γ b M F S) (bounds : Bounds Γ F)
    (h : Pf Γ (global F b) 0) : Action Γ b F := by
  refine ⟨rawAt a.keeps a.sw a.desc bounds,?_⟩
  intro m Δ f i g x x' y y' t r p l k tb ct o
  have u := a.map i
  have z := carry i h
  simp only [global,rename,Order.renameHistory,renSt] at z
  exact consistentAt u.high u.ext u.pairs u.sw u.fn u.rev u.desc u.levels
    (instantiate z (orderRecord p).left.pf tb ct) p l k tb ct o

end MoveAt

theorem Data.useAction (a : Data Γ b M F S)
    (law : Order.closed n comparisonRule.sentence ∈ Γ) (bounds : Bounds Γ F)
    (size : depth Q ≤ 1000) (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Action Δ b F → Pf Δ Q (35*T+307)) : Pf Γ Q (35*T+310) := by
  let P := MoveAt.global F b
  have i := plusHyp Γ P
  exact cite (Q:=Q) (e:=35*T+307) (MoveAt.prove a bounds law) ((MoveAt.globalSize ..).trans (by decide)) size
    (body i (MoveAt.action (a.map i) (MoveAt.mapBounds bounds i) (get List.mem_cons_self)))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRule

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierIndex
section


/-! # The index support uses only a bound on the index permutation

Given the old bound u, take r bounding all preimages of indices in u.
Reverse the condition edge and read the source row with the corresponding
swap. Its old index lies in u, so its image lies in r. No assumption about
the validity of the image condition enters this argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (up renIdx indices idx renCoord)
open Q5Bounds.Choice.SetForcing.Term (hasF)
variable {q p t i j u r a : Fin n}

/-- Preimage of the initial segment u lies in r. -/
def encloses (S t u r : Fin n) := HF.Formula.all (.all
  ((swap S.succ.succ t.succ.succ 1 0).imp ((HF.Formula.mem 0 u.succ.succ).imp
    (.mem 1 r.succ.succ))))

def limitAt (S t u : Fin n) :=
  ex (andF (.mem 0 t.succ) (encloses S.succ t.succ u.succ 0))

theorem encloseDepth (S t u r : Fin n) : depth (encloses S t u r) ≤ 60 := by
  simp only [encloses,depth,Switch.swapDepth]; decide

theorem limitDepth (S t u : Fin n) : depth (limitAt S t u) ≤ 70 := by
  have h := encloseDepth S.succ t.succ u.succ 0
  simp only [limitAt,depth_ex,depth_and,depth]; omega

def Limited (Γ : List (HF.Formula n)) (S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t u, Pf Δ (coordinateF t) 0 → Pf Δ (.mem u t) 24 →
    Pf Δ (limitAt (f S) t u) (2^236)

private theorem inBound (k : Hit Γ (idx q t u) 24) (m : Pf Γ (.mem x q) 0)
    (v : Pf Γ (rowF x t j y a) 0) : Pf Γ (.mem j u) 49 := by
  have has : Goal Γ (hasF q t j y a) 36 := by
    apply Goal.witness (P:=andF (.mem 0 q.succ) (rowF 0 t.succ j.succ y.succ a.succ)) x
    rw [Line.rename_and,Order.Compose.renRow]
    exact (done m).leftRight (done v)
  have b : Hit Γ ((hasF q t j y a).imp (.mem j u)) 30 :=
    (((k.atSlot j).atSlot y).atSlot a)
  exact pad (b.ap (has b.assume.size)).pf (by decide)

private theorem indexAtRow (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F p q) 512) (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24)
    (m : Pf Γ (.mem x p) 24) (row : Pf Γ (rowF x t i y a) 24) :
    Pf Γ (.mem i r) (2^150+1000) := by
  refine byRow (d:=64) (Q:=.mem i r) s.eq g e m row (of_decide_eq_true rfl) ?_
  intro l Δ f z v j b mv rv sw _
  have k' := k.map z
  rw [renIdx] at k'
  have m' := inBound k' mv rv
  have h' : Hit Δ (encloses (f S) (f t) (f u) (f r)) 24 := h.map z
  have atJ : Hit Δ ((swap (f S) (f t) (f i) j).imp
      ((HF.Formula.mem j (f u)).imp (.mem (f i) (f r)))) 28 := (h'.atSlot (f i)).atSlot j
  exact pad ((atJ.ap sw).ap m').pf (by decide)

private theorem indexAtHas (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F p q) 512) (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24)
    (v : Hit Γ (hasF p t i y a) 0) : Pf Γ (.mem i r) (2^150+1048) := by
  let P := andF (.mem 0 p.succ) (rowF 0 t.succ i.succ y.succ a.succ)
  have j := Order.added P Γ
  have k' := k.map j
  rw [renIdx] at k'
  have h' : Hit (P :: Γ.map (rename Fin.succ)) (encloses S.succ t.succ u.succ r.succ) 24 :=
    h.map j
  have z := indexAtRow (s.map j) (carryGraph j g) (p:=p.succ) (q:=q.succ) (x:=0) (i:=i.succ)
    (y:=y.succ) (a:=a.succ) (carry j e) k' h' v.opened.left.pf v.opened.right.pf
  exact v.elim (p:=.mem i r) (e:=2^150+1000) (done z) (of_decide_eq_true rfl)

private theorem Data.indexAt (a : Data Γ b M F S) (e : Pf Γ (entry F q p) 0)
    (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24) :
    Goal Γ (idx p t r) (2^150+1062) := by
  let P := hasF p.succ.succ.succ t.succ.succ.succ 2 1 0
  let Θ := Γ.map (rename Fin.succ)
  let Ξ := Θ.map (rename Fin.succ)
  have f := comp (comp (up Γ) (up Θ)) (Order.added P Ξ)
  have k' := k.map f
  rw [renIdx] at k'
  have h' : Hit (P :: Ξ.map (rename Fin.succ))
      (encloses S.succ.succ.succ t.succ.succ.succ u.succ.succ.succ r.succ.succ.succ) 24 := h.map f
  have back : Pf Γ (Reverse.reverseAt F q) 2 :=
    (a.rev.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  have edge := Reverse.reverseUse back e
  have w := indexAtHas (a.sw.map f) (carryGraph f a.desc)
    (p:=p.succ.succ.succ) (q:=q.succ.succ.succ) (i:=2) (y:=1) (a:=0) (pad (carry f edge) (by decide))
    k' h' ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  exact (done w).imp.all.all.all

theorem Data.indicesAt (a : Data Γ b M F S) (h : Limited Γ S) (i : Force.extend f Γ Δ)
    (q p t : Fin m) (e : Pf Δ (entry (f F) q p) 0) (_ : Pf Δ (raw q) 72)
    (c : Pf Δ (coordinateF t) 0) (k : Hit Δ (indices q t) 123) :
    Goal Δ (indices p t) (29*Force.T) := by
  let P := andF (.mem 0 t.succ) (idx q.succ t.succ 0)
  have l := Order.added P Δ
  have cc := carry l c
  rw [renCoord] at cc
  have d := h (comp i l) t.succ 0 cc k.opened.left.pf
  have b := Hit.mk d ((limitDepth ..).trans (by decide))
  let U := andF (.mem 0 t.succ.succ) (encloses (f S).succ.succ t.succ.succ 1 0)
  have j := Order.added U (P :: Δ.map (rename Fin.succ))
  have k' := k.opened.right.map j
  rw [renIdx] at k'
  have r := comp l j
  have z := (a.map (comp i r)).indexAt (p:=p.succ.succ) (q:=q.succ.succ) (r:=0)
    (carry r e) k' b.opened.right
  refine Goal.raise (k.elim (p:=indices p t) (e:=2^236+48) ?_) (by decide)
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  refine b.elim (e:=2^150+1098) ?_
  rw [Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness (P:=andF (.mem 0 t.succ.succ.succ) (idx p.succ.succ.succ t.succ.succ.succ 0)) 0
  rw [Line.rename_and,renIdx]
  exact (done b.opened.left.pf).leftRight z

theorem Data.boundsOfLimited (a : Data Γ b M F S) (h : Limited Γ S) : Bounds Γ F :=
  a.bounds (a.indicesAt h)

theorem Data.rawAt (a : Data Γ b M F S) (h : Limited Γ S)
    (i : Force.extend f Γ Δ) (q p : Fin m)
    (e : Pf Δ (entry (f F) q p) 0) (src : Pf Δ (raw q) 72) : Pf Δ (raw p) (30*Force.T) :=
  Carrier.rawAt a.keeps a.sw a.desc (a.boundsOfLimited h) i q p e src

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierBound
section



/-! # Enlarging the old index bound by the bound on moved indices

For an incident pair use the second bound. Otherwise the index is fixed
and the original bound suffices. The ordinal maximum works in both cases.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose.Joint.Ordinals (Inputs Rise chooseBound)
open private Order.Compose.Joint.Ordinals.Rise.index
  from Hub.ForcingJointSetup
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (renOrd ordOfReg regularAt)
open private renameId from Hub.CodeSetBlock
variable {t u v i j r : Fin n}

def movedBelow (S t v : Fin n) := HF.Formula.all (.all
  ((incident S.succ.succ t.succ.succ 1 0).imp (.mem 1 v.succ.succ)))

def boundedSupport (S t : Fin n) :=
  ex (andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0))

theorem movedDepth (S t v : Fin n) : depth (movedBelow S t v) ≤ 60 := by
  simp only [movedBelow,depth,Switch.incidentDepth]; decide

theorem boundedDepth (S t : Fin n) : depth (boundedSupport S t) ≤ 70 := by
  have l := movedDepth S.succ t.succ 0
  simp only [boundedSupport,depth_ex,depth_and,depth]; omega

private theorem chooseIndex (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (l : Rise Γ u r) (a : Rise Γ v r) (m : Hit Γ (movedBelow S t v) 24)
    (h : Pf Γ (swap S t i j) 0) (j0 : Pf Γ (.mem j u) 0) :
    Pf Γ (.mem i r) 202 := by
  let A := incident S t i j
  let B := Switch.fixed S t i j
  have b : Hit Γ (A.imp (.mem i v)) 28 := (m.atSlot i).atSlot j
  have n := (b.under A).ap (get (d:=0) List.mem_cons_self)
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have eq := z.left (Order.fits (Switch.fixSmall ..))
  have e := E.push B
  have y := ap (e.mem (e.symm eq) (e.refl u)) (extra B j0)
  exact Switch.split h (of_decide_eq_true rfl)
    (Order.Compose.Joint.Ordinals.Rise.index (a.map (plusHyp Γ A)) (E.push A) (extra A o) (pad n.pf (by decide)))
    (Order.Compose.Joint.Ordinals.Rise.index (l.map (plusHyp Γ B)) e (extra B o) (pad y (by decide)))

private theorem oldOrMoved (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (l : Rise Γ u r) (a : Rise Γ v r) (m : Hit Γ (movedBelow S t v) 24)
    (rt : Pf Γ (.mem r t) 24) : Pf Γ (limitAt S t u) (2^101) := by
  let P := swap S.succ.succ t.succ.succ 1 0
  let Q := HF.Formula.mem 0 u.succ.succ
  let Δ := Q :: P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have f : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    have i := comp (Order.Compose.up Γ) (Order.added P _)
    have w := comp i (plusHyp _ Q)
    exact w
  have oo := carry f o
  rw [renOrd] at oo
  have h := chooseIndex (S:=S.succ.succ) (t:=t.succ.succ) (i:=1) (j:=0)
    (E.map f) oo (l.map f) (a.map f) (m.map f)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k : Goal Γ (encloses S t u r) 214 := (done h).imp.imp.all.all
  have g : Goal Γ (limitAt S t u) 250 := by
    apply Goal.witness (P:=andF (.mem 0 t.succ) (encloses S.succ t.succ u.succ 0)) r
    exact (done rt).leftRight k
  exact pad (g ((limitDepth ..).trans (by decide))) (by decide)

theorem limitOfBound (o : Inputs Γ) (c : Pf Γ (coordinateF t) 0)
    (ut : Pf Γ (.mem u t) 24) (m : Pf Γ (boundedSupport S t) (2^234)) :
    Pf Γ (limitAt S t u) (2^236) := by
  have a := Hit.mk m ((boundedDepth ..).trans (by decide))
  let P := andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0)
  have i := Order.added P Γ
  have org := carry i (ordOfReg (regularAt c))
  rw [renOrd] at org
  refine pad (a.elim (p:=limitAt S t u) (e:=2^110+74) ?_ ((limitDepth ..).trans (by decide)))
    (by decide)
  intro sm
  refine chooseBound (u:=u.succ) (v:=0) (o.map i) org (carry i ut) a.opened.left.pf sm ?_
  intro Ξ j r l b rt ro
  have k : Force.extend id (P :: Γ.map (rename Fin.succ)) Ξ := by
    intro v h
    rw [renameId]
    exact j _ h
  exact oldOrMoved (S:=S.succ) (t:=t.succ) ((o.map i).ground.equality.map k)
    ro l b (a.opened.right.map k) rt

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierBound
