import Hub.ForcingJointLift
import Hub.ForcingRetainedSetup
import Hub.CodeSearchProject
import Hub.CodeFamilyCheckFirst
import Hub.ForcingMeasureRegistryMap
import Hub.ForcingBearingPin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup
section




/-! # Paid ordinary inductions in the actual open head scope -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared Prepared.Bearing
open Atoms.Equation (Closed)
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest
open private Pin.reg from Hub.ForcingMeasureRegistryMap

theorem ofSetup (Ω : List (HF.Formula 1))
    (k : Closed Γ (setupTheory (insert Ω))) : Inputs Γ := by
  have i := orderInputs (insert Ω)
  have eqs := i.equality
  exact ⟨⟨⟨k _ eqs.refl,k _ eqs.symm,k _ eqs.trans,k _ eqs.mem⟩,
    k _ i.meet,levelsOf (k _ i.levels)⟩,k _ (setupExt _),
    k _ (setupKept List.mem_cons_self),k _ (setupKept (.tail _ List.mem_cons_self))⟩

theorem headClosed (Ω : List (HF.Formula 1)) : Closed (HeadSite.expanded Ω) Ω := by
  have j₁ : Force.extend (shiftSlots 1 5) Ω (localAt Ω HeadSite.R) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ h)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt Ω HeadSite.R) (HeadSite.diagram Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j₃ : Force.extend (shiftSlots 14 5) (HeadSite.diagram Ω) (HeadSite.expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have c : Closed Ω Ω := fun _ h => h
  exact c.map (Force.comp j₁ (Force.comp j₂ j₃))

abbrev head (Ω : List (HF.Formula 1)) := HeadSite.expanded (setupTheory (insert Ω))

theorem atSetup (Ω : List (HF.Formula 1)) : Inputs (head Ω) :=
  ofSetup Ω (headClosed _)

theorem regulars {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 4)) 512 ∧ Pf Γ (regularF (j 6)) 512 ∧
      Pf Γ (.mem (j 4) (j 6)) 566 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₄ := Pin.reg (Given.left (Given.split k₄)) (by decide)
  have r₆ := Pin.reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have z : Pf Γ (.mem (j 4) (j 5)) 512 :=
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)
  have w : Pf Γ (.mem (j 5) (j 6)) 512 :=
    pad (Given.pf (Given.right (Given.split c₄))) (by decide)
  exact ⟨r₄,r₆,trans (HeadSite.PinBuild.ordinal r₆) w z⟩

theorem heights (Ω : List (HF.Formula 1)) :
    Pf (head Ω) (regularF 9) 896 ∧ Pf (head Ω) (regularF 11) 896 ∧
    Pf (head Ω) (.mem 9 11) 950 := by
  let P := rename HeadSite.graphSlots anchor
  have h : Pf (head Ω) P 384 := HeadSite.asAnchor (HeadSite.full _)
  have r := regulars (j:=HeadSite.graphSlots)
    (get (Γ:=P :: head Ω) (u:=P) (d:=0) List.mem_cons_self)
  exact ⟨r.1.inlineProof h,r.2.1.inlineProof h,r.2.2.inlineProof h⟩

theorem reverseAtHead (Ω : List (HF.Formula 1)) : Reverse (head Ω) 9 := by
  intro m Δ f j t ot m₀
  have r := carry j (heights Ω).1
  rw [renReg] at r
  have o := ordOfReg (t:=f 9) (Γ:=regularF (f 9) :: Δ) (get List.mem_cons_self)
  have g := ((atSetup Ω).map j).map (push Δ (regularF (f 9)))
  have u := g.atOrdinal (pad o (by decide))
  have a := u.right.right.atSlot t
  rw [rename,renOrd,rename,renIn] at a
  exact pad (ap (ap (a.pf.inlineProof r) ot) m₀) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointThrough
section


/-! # Discharging the two head heights and the final table premises in the expanded site -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared Prepared.Bearing
open GraphKit.Orders (cutF stepF)
open Measure.Pinned (joint)
open private Pin.stages from Hub.ForcingPinApplyBlock
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
variable {α : Fin 19 → Fin n} {g : Fin n}

def finalSite (α : Fin 19 → Fin n) : Force.Site n := ⟨α 14,α 15,α 16⟩
def tableAt (α : Fin 19 → Fin n) := rename (α ∘ shiftSlots 14 5) terminal

theorem frameOf (α : Fin 19 → Fin n) (last : Pf Γ (atHeight (α 11)) 0)
    (tab : Pf Γ (tableAt α) 0) : Frame Γ (α 11) (α 14) (α 15) := by
  have a := Given.mk tab ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  unfold tableAt at a
  have v := Given.split a
  have x := Given.pf (Given.left v)
  have y := Given.pf (Given.left (Given.split (Given.right v)))
  rw [Line.rename_comp,SetArithmetic.two_map] at x y
  exact ⟨pad last (by decide),pad x (by decide),pad y (by decide)⟩

theorem last (Ω : List (HF.Formula 1)) : Pf (head Ω) (atHeight 11) 528 := by
  let P := rename HeadSite.graphSlots anchor
  have h : Pf (head Ω) P 384 := HeadSite.asAnchor (HeadSite.full _)
  have q := Pin.stages (a:=HeadSite.graphSlots) ((atSetup Ω).ground.equality.push P)
    (get List.mem_cons_self)
  exact q.1.inlineProof h

theorem pairsAt (Ω : List (HF.Formula 1)) : pairLaw 19 ∈ head Ω :=
  headClosed (setupTheory (insert Ω)) _ (inputPairing _)

private theorem liftSupport (h : Support Γ b x y z) (i : Force.extend f Γ Δ) :
    Support Δ (f b) (f x) (f y) (f z) := by
  have r := carry i h.rawZ
  rw [renRaw] at r
  exact ⟨carry i h.left,carry i h.right,carry i h.split,r,Rank.carryIn i h.rankZ⟩

private structure SiteFacts (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) : Prop where
  reg : Pf Γ (regularF (α 9)) 896
  big : Pf Γ (regularF (α 11)) 896
  lt : Pf Γ (.mem (α 9) (α 11)) 950
  high : Pf Γ (atHeight (α 11)) 528
  tables : Pf Γ (tableAt α) Force.T
  ground : Ground Γ
  pair : pairLaw n ∈ Γ
  rev : Reverse Γ (α 9)

private theorem here (Ω : List (HF.Formula 1)) : SiteFacts (head Ω) id :=
  ⟨(heights Ω).1,(heights Ω).2.1,(heights Ω).2.2,last Ω,
    (HeadSite.facts (setupTheory (insert Ω))).finalOrder,
    (atSetup Ω).ground,pairsAt Ω,reverseAtHead Ω⟩

private theorem mapNamed {r : Nat} (p : HF.Formula r) (u : Fin r → Fin 19)
    (h : Pf Γ (rename (α ∘ u) p) d) (i : Force.extend f Γ Δ) :
    Pf Δ (rename ((f ∘ α) ∘ u) p) d := by
  have j := carry i h
  rw [Line.rename_comp] at j
  exact j

private theorem siteHigh (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    Pf Δ (atHeight ((f ∘ α) 11)) 528 :=
  mapNamed (α:=α) Link.lastHeight (fun _ => 11) h.high i

private theorem siteTables (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    Pf Δ (tableAt (f ∘ α)) Force.T :=
  mapNamed (α:=α) terminal (shiftSlots 14 5) h.tables i

private theorem mapClosed (p : HF.Formula 0) (h : closed n p ∈ Γ) (i : Force.extend f Γ Δ) :
    closed m p ∈ Δ := by
  have v := i _ h
  rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at v
  exact v

private theorem mapReverse (h : Reverse Γ a) (i : Force.extend f Γ Δ) : Reverse Δ (f a) := by
  intro l Λ g j
  have u := h (Force.comp i j)
  simp only [Function.comp_apply] at u
  exact u

private theorem SiteFacts.map (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    SiteFacts Δ (f ∘ α) :=
  ⟨mapNamed (α:=α) GraphKit.Orders.regular (fun _ => 9) h.reg i,
   mapNamed (α:=α) GraphKit.Orders.regular (fun _ => 11) h.big i,
   carry i h.lt,siteHigh h i,siteTables h i,h.ground.map i,
   mapClosed (PureZFCore.sentence .pairing) h.pair i,mapReverse (a:=α 9) h.rev i⟩

set_option maxHeartbeats 700000 in
private theorem fromFacts (h : SiteFacts Γ α)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) (u : Support Γ (α 11) x y z) :
    Pf Γ (joint (finalSite α) x y) (2^245) := by

  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := atHeight (α 11)
  let E := tableAt α
  let Ξ := E :: D :: C :: B :: A :: Γ
  have j : Force.extend id Γ Ξ := Force.comp (push _ A) (Force.comp (push _ B)
    (Force.comp (push _ C) (Force.comp (push _ D) (push _ E))))
  have f : Frame Ξ (α 11) (α 14) (α 15) :=
    frameOf α (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have p : pairLaw n ∈ Ξ := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h.pair))))
  have m : Reverse Ξ (α 9) := fun l => h.rev (Force.comp j l)
  have v : Pf Ξ A 24 := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have w : Pf Ξ B 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pf Ξ C 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Ξ (history g (α 11)) 0 := by
    have r := carry j hist
    rw [renameHistory] at r
    exact r
  have z₀ : Pf Ξ (joint (finalSite α) x y) (2^200+600) := Joint.atHead (finalSite α) f p (h.ground.map j) m v w t l
    (stepCarry j hi) (stepCarry j lo) ((Hit.mk cut (small (GraphKit.Orders.dep_cut ..))).shiftCut j).pf
    (liftSupport u j)

  have z₁ := z₀.inlineProof (extra D (extra C (extra B (extra A h.tables))))
  have z₂ := z₁.inlineProof (extra C (extra B (extra A h.high)))
  have z₃ := z₂.inlineProof (extra B (extra A h.lt))
  exact pad ((z₃.inlineProof (extra A h.big)).inlineProof h.reg) (by decide)

theorem jointAt (i : Force.extend α (head Ω) Γ)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) (u : Support Γ (α 11) x y z) :
    Pf Γ (joint (finalSite α) x y) (2^245) :=
  fromFacts ((here Ω).map i) hist hi lo cut u

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointThrough

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionBase
section



/-! # Membership of the union and comparison of two support bounds -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Atoms.Equation (joinIn join Unions joinIntro makeSet openOne)
open private Order.orLeft Order.orRight from Hub.CodeGroundUniversal

variable {P : Fin n}

private theorem outOfPair (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 48)
    (i : Pf Γ (.mem v P) 24) (j : Pf Γ (.mem w v) 24) :
    Pf Γ (orF (.mem w x) (.mem w y)) 121 := by
  have l : Pf (.eq v x :: Γ) (orF (.mem w x) (.mem w y)) 97 :=
    Order.orLeft ((E.push _).move (get List.mem_cons_self) (pad (extra _ j) (by decide)))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (.eq v y :: Γ) (orF (.mem w x) (.mem w y)) 97 :=
    Order.orRight ((E.push _).move (get List.mem_cons_self) (pad (extra _ j) (by decide)))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact orCases (doubletonOut h i) l r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem outOfJoin (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 48)
    (u : Pf Γ (join P z) 0) (m : Pf Γ (.mem w z) 0) :
    Pf Γ (orF (.mem w x) (.mem w y)) 169 := by
  have a : Pf Γ (andF ((HF.Formula.mem w z).imp (joinIn P w))
      ((joinIn P w).imp (.mem w z))) 2 :=
    (u.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  have k := ap (a.left (of_decide_eq_true rfl)) m
  refine openOne (e:=121) k (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i p
  exact outOfPair (v:=0) (x:=x.succ) (y:=y.succ) (w:=w.succ) (P:=P.succ)
    (E.map i) (carry i h) (p.left (of_decide_eq_true rfl)) (p.right (of_decide_eq_true rfl))

theorem coverJoin (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 0)
    (u : Pf Γ (join P z) 0) : Pf Γ (cover x y z) 175 := by
  have i := added (.mem 0 z.succ) Γ
  have b := outOfJoin (x:=x.succ) (y:=y.succ) (w:=0) (P:=P.succ) (z:=z.succ)
    (E.map i) (pad (carry i h) (by decide)) (carry i u) (get List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem subJoin (m : Pf Γ (.mem x P) 80) (u : Pf Γ (join P z) 0) :
    Pf Γ (sub x z) 123 := by
  have i := added (.mem 0 x.succ) Γ
  have b := joinIntro (x:=x.succ) (S:=P.succ) (z:=0) (T:=z.succ)
    (carry i u) (carry i m) (get (d:=0) List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem coverAt (h : Pf Γ (cover x y z) 256) (m : Pf Γ (.mem w z) 24) :
    Hit Γ (orF (.mem w x) (.mem w y)) 259 :=
  ((Hit.mk h (of_decide_eq_true rfl)).atSlot w).ap m

/-- The selected bound may already be the old bound, a larger ordinal,
or an equal ordinal given by a different variable. -/
inductive Rise (Γ : List (HF.Formula n)) (u : Fin n) : Fin n → Prop
  | same : Rise Γ u u
  | strict {v : Fin n} (h : Pf Γ (.mem u v) 0) : Rise Γ u v
  | equal {v : Fin n} (h : Pf Γ (.eq u v) 0) : Rise Γ u v

theorem Rise.map (h : Rise Γ u v) (i : Force.extend f Γ Δ) : Rise Δ (f u) (f v) := by
  cases h with
  | same => exact .same
  | strict h => exact .strict (carry i h)
  | equal h => exact .equal (carry i h)

theorem chooseBound {A : HF.Formula n} (k : Inputs Γ)
    (o : Pf Γ (ordinalFormula s) 48) (l : Pf Γ (.mem u s) 24)
    (r : Pf Γ (.mem v s) 24) (size : depth A ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula n)}, (∀ p ∈ Γ, p ∈ Ξ) → ∀ j, Rise Ξ u j →
      Rise Ξ v j → Pf Ξ (.mem j s) 24 → Pf Ξ (ordinalFormula j) 152 → Pf Ξ A (2^101)) :
    Pf Γ A (2^110+74) := by
  let C := orF (.mem v u) (.eq u v)
  have ou := ordinalDown o l
  have ov := ordinalDown o r
  have g : Hit Γ (orF (.mem u v) C) (2^110+54) :=
    ⟨k.compare (pad ou (by decide)) (pad ov (by decide)),of_decide_eq_true rfl⟩
  have h : Hit (C :: Γ) (orF (.mem v u) (.eq u v)) 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  refine Decide.Graph.casesOr (e:=2^101) (j:=2^101+20) g size ?_
    (Decide.Graph.casesOr (e:=2^101) (j:=2^101) h size ?_ ?_)
  · exact body (fun _ j => .tail _ j) v (.strict (get List.mem_cons_self)) .same
      (extra _ r) (extra _ ov)
  · exact body (fun _ j => .tail _ (.tail _ j)) u .same (.strict (get List.mem_cons_self))
      (extra _ (extra _ l)) (extra _ (extra _ ou))
  · exact body (fun _ j => .tail _ (.tail _ j)) v (.equal (get List.mem_cons_self)) .same
      (extra _ (extra _ r)) (extra _ (extra _ ov))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionRank
section


/-! # The rank clause of raw support for a binary union -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

private theorem existsBelow (h : Pf Γ (inLevelF w s) 0) (mem : Pf Γ (.mem v s) 24) :
    Hit Γ (ex (level v.succ 0)) 299 := by
  let p := HF.Formula.mem v s
  have lev := levelExists (t:=v) (pad (extra p h) (by decide)) (get List.mem_cons_self)
  have i := mem.cut lev.pf
  have q := lev.size
  refine ⟨i.enlarge ?_ le_rfl,q⟩
  simp only [price,K,depth]
  omega

private theorem Rise.levelAt (h : Rise Γ u v) (k : Ground Γ)
    (o : Pf Γ (ordinalFormula v) 152) (mem : Pf Γ (.mem v s) 24)
    (hi : Pf Γ (inLevelF w s) 0) (i : Pf Γ (inLevelF w u) 28) :
    Pf Γ (inLevelF w v) (2^100+1024) := by
  cases h with
  | same => exact pad i (by decide)
  | strict m => exact mono k o (existsBelow hi mem) m i
  | equal j =>
    have b : ∀ l, Pf Γ (.eq (two w u l) (two w v l)) 2 :=
      Fin.cases (k.equality.refl w) (Fin.cases (pad j (by decide)) (fun l => l.elim0))
    have r := dep_in (0 : Fin 2) 1
    have a := k.equality.substitute (inLevelF (0 : Fin 2) 1) (r.trans (by decide))
      (two w u) (two w v) b
    rw [renIn,renIn] at a
    exact pad (ap a i) (by omega)

private theorem raiseRow (h : Rise Γ u r) (k : Ground Γ)
    (o : Pf Γ (ordinalFormula r) 152) (mem : Pf Γ (.mem r s) 24)
    (hi : Pf Γ (inLevelF w s) 0) (a : Hit Γ (rank x s u) 24) :
    Pf (.mem w x :: Γ) (inLevelF w r) (2^100+1024) := by
  let p := HF.Formula.mem w x
  have j := (a.under p).atSlot w
  simp only [rename,renIn] at j
  have b := (j.ap (get (d:=0) List.mem_cons_self)).ap (extra p hi)
  exact (h.map (push _ p)).levelAt (k.push p) (extra p o) (extra p mem) (extra p hi) b.pf

private theorem rankJoin (k : Ground Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (rank x s u) 24) (j : Hit Γ (rank y s v) 24)
    (l : Rise Γ u r) (a : Rise Γ v r) (mem : Pf Γ (.mem r s) 24)
    (o : Pf Γ (ordinalFormula r) 152) : Goal Γ (ranks z s) (2^100+1088) := by
  let p := HF.Formula.mem 0 z.succ
  let q := inLevelF 0 s.succ
  let Ξ := q :: p :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ξ := fun _ f =>
    .tail _ (.tail _ (List.mem_map_of_mem f))
  have ox := carry i o
  rw [renOrd] at ox
  have hi : Pf Ξ q 0 := get List.mem_cons_self
  have m : Pf Ξ (.mem r.succ s.succ) 24 := carry i mem
  have h₁ := h.map i
  have h₂ := j.map i
  rw [renRank] at h₁ h₂
  have d : Pf Ξ (cover x.succ y.succ z.succ) 256 := carry i c₀
  have s₀ := coverAt (w:=0) d (get (.tail _ List.mem_cons_self))
  have e := Decide.Graph.casesOr s₀ (small (dep_in 0 r.succ))
    (raiseRow (l.map i) (k.map i) ox m hi h₁)
    (raiseRow (a.map i) (k.map i) ox m hi h₂)
  apply Goal.witness (P:=andF (.mem 0 s.succ) (rank z.succ s.succ 0)) r
  rw [Line.rename_and,renRank]
  exact (done mem).leftRight (done e).imp.imp.all

theorem combineRank (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (o : Pf Γ (ordinalFormula s) 48)
    (h : Hit Γ (ranks x s) 123) (j : Hit Γ (ranks y s) 123) :
    Goal Γ (ranks z s) (2^110+170) := by
  let P := andF (.mem 0 s.succ) (rank x.succ s.succ 0)
  let Q := andF (.mem 0 s.succ.succ) (rank y.succ.succ s.succ.succ 0)
  let i := added P Γ
  have q := j.map i
  rw [ranks,Line.rename_ex,Line.rename_and,renRank] at q
  let a := added Q (P :: Γ.map (rename Fin.succ))
  let b := Force.comp i a
  have l := h.opened.right.map a
  rw [renRank] at l
  have ox := carry b o
  rw [renOrd] at ox
  have d : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cover x.succ.succ y.succ.succ z.succ.succ) 256 := carry b c₀
  refine h.elim (e:=2^110+122) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  refine q.elim (e:=2^110+74) ?_
  rw [Line.rename_ex,Line.rename_and,renRank]
  intro size
  let G := (k.map b).ground
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  have E : Ground Ξ := ⟨G.equality.weaken w,w _ G.meet,G.levels.weaken w⟩
  exact pad (rankJoin E (d.weaken w) ⟨l.pf.weaken w,l.size⟩
    ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m ord size) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex
section


/-! # The index clause and rawness of the union -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Q5Bounds.Choice.SetForcing.Term (hasF rowF)
variable {i j : Fin n}

private theorem Rise.index (h : Rise Γ u v) (k : EqEnv Γ)
    (o : Pf Γ (ordinalFormula v) 152) (m : Pf Γ (.mem i u) 61) :
    Pf Γ (.mem i v) 182 := by
  cases h with
  | same => exact pad m (by decide)
  | strict t => exact trans o t m
  | equal t => exact pad (k.move t (pad m (by decide))) (by decide)

private theorem indexRow (h : Rise Γ u r) (k : EqEnv Γ)
    (o : Pf Γ (ordinalFormula r) 152) (b : Hit Γ ((hasF x s i t j).imp (.mem i u)) 30)
    (row : Pf Γ (rowF w s i t j) 24) : Pf (.mem w x :: Γ) (.mem i r) 182 := by
  let p := HF.Formula.mem w x
  have q : Goal (p :: Γ) (hasF x s i t j) 60 := by
    apply Goal.witness (P:=andF (.mem 0 x.succ) (rowF 0 s.succ i.succ t.succ j.succ)) w
    rw [Line.rename_and,renRow]
    exact (done (get (u:=p) (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).leftRight (done (extra p row))
  exact (h.map (push _ p)).index (k.push p) (extra p o) ((b.under p).ap (q b.assume.size)).pf

private theorem indexAt (k : EqEnv Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ ((hasF x s i t j).imp (.mem i u)) 30)
    (b : Hit Γ ((hasF y s i t j).imp (.mem i v)) 30)
    (l : Rise Γ u r) (a : Rise Γ v r) (o : Pf Γ (ordinalFormula r) 152)
    (w₀ : Hit Γ (hasF z s i t j) 0) : Pf Γ (.mem i r) 327 := by
  let P := andF (.mem 0 z.succ) (rowF 0 s.succ i.succ t.succ j.succ)
  have f := added P Γ
  have co : Pf (P :: Γ.map (rename Fin.succ)) (cover x.succ y.succ z.succ) 256 := carry f c₀
  have c := coverAt (w:=0) co w₀.opened.left.pf
  have ox := carry f o
  rw [renOrd] at ox
  have h₁ := h.map f
  have h₂ := b.map f
  rw [rename,renHas,rename] at h₁ h₂
  have d := Decide.Graph.casesOr c (R:=.mem i.succ r.succ) (of_decide_eq_true rfl)
    (indexRow (w:=0) (l.map f) (k.map f) ox h₁ w₀.opened.right.pf)
    (indexRow (w:=0) (a.map f) (k.map f) ox h₂ w₀.opened.right.pf)
  exact w₀.elim (p:=.mem i r) (e:=279) (done d) (of_decide_eq_true rfl)

private theorem indexJoin (k : Ground Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (idx x s u) 24) (j : Hit Γ (idx y s v) 24)
    (l : Rise Γ u r) (a : Rise Γ v r) (mem : Pf Γ (.mem r s) 24)
    (o : Pf Γ (ordinalFormula r) 152) : Goal Γ (indices z s) 377 := by
  let p := hasF z.succ.succ.succ s.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let Ξ := p :: Γ₂.map (rename Fin.succ)
  let f := Force.comp (Force.comp (up Γ) (up Γ₁)) (added p Γ₂)
  have ox := carry f o
  rw [renOrd] at ox
  have h₁ := h.fresh.fresh.fresh.under p
  have h₂ := j.fresh.fresh.fresh.under p
  have d : Pf Ξ (cover x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ) 256 := carry f c₀
  have e := indexAt (s:=s.succ.succ.succ) (i:=2) (t:=1) (j:=0)
    (u:=u.succ.succ.succ) (v:=v.succ.succ.succ) (k.equality.map f) d h₁ h₂
    (l.map f) (a.map f) ox ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  apply Goal.witness (P:=andF (.mem 0 s.succ) (idx z.succ s.succ 0)) r
  rw [Line.rename_and,renIdx]
  exact (done mem).leftRight (done e).imp.all.all.all

theorem combineIndex (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (o : Pf Γ (ordinalFormula s) 48)
    (h : Hit Γ (indices x s) 123) (j : Hit Γ (indices y s) 123) :
    Goal Γ (indices z s) (2^110+170) := by
  let P := andF (.mem 0 s.succ) (idx x.succ s.succ 0)
  let Q := andF (.mem 0 s.succ.succ) (idx y.succ.succ s.succ.succ 0)
  let i := added P Γ
  have q := j.map i
  rw [indices,Line.rename_ex,Line.rename_and,renIdx] at q
  let a := added Q (P :: Γ.map (rename Fin.succ))
  let b := Force.comp i a
  have l := h.opened.right.map a
  rw [renIdx] at l
  have ox := carry b o
  rw [renOrd] at ox
  have d : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cover x.succ.succ y.succ.succ z.succ.succ) 256 := carry b c₀
  refine h.elim (e:=2^110+122) ?_
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  refine q.elim (e:=2^110+74) ?_
  rw [Line.rename_ex,Line.rename_and,renIdx]
  intro size
  let G := (k.map b).ground
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  have E : Ground Ξ := ⟨G.equality.weaken w,w _ G.meet,G.levels.weaken w⟩
  exact pad (indexJoin E (d.weaken w) ⟨l.pf.weaken w,l.size⟩
    ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m ord size) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport
section


/-! # The union of the final and early conditions is a support -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

theorem rawJoin (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (raw x) 72) (j : Hit Γ (raw y) 72) : Pf Γ (raw z) (2^110+224) := by
  let p := HF.Formula.mem 0 z.succ
  let f := added p Γ
  have cv : Pf (p :: Γ.map (rename Fin.succ)) (cover x.succ y.succ z.succ) 256 := carry f c₀
  have s₀ := coverAt (w:=0) cv (get List.mem_cons_self)
  have h₁ := h.shiftRaw (Force.comp f (push _ (.mem 0 x.succ)))
  have h₂ := j.shiftRaw (Force.comp f (push _ (.mem 0 y.succ)))
  have size := small (depthRaw z)
  rw [rawEq,depth_and] at size
  have sz : depth (hasType (0 : Fin (n+1))) ≤ 430 := by
    simp only [allTyped,depth] at size
    omega
  have typed := Decide.Graph.casesOr s₀ sz
    (h₁.typeAt (w:=0) (get (d:=0) List.mem_cons_self)).pf
    (h₂.typeAt (w:=0) (get (d:=0) List.mem_cons_self)).pf
  have r := added (regularF 0) Γ
  have a := combineRank (s:=0) (x:=x.succ) (y:=y.succ) (z:=z.succ) (k.map r)
    (carry r c₀) (ordOfReg (get List.mem_cons_self))
    h.fields.right.left.fresh.start j.fields.right.left.fresh.start
  have b := added (coordinateF 0) Γ
  have c := combineIndex (s:=0) (x:=x.succ) (y:=y.succ) (z:=z.succ) (k.map b)
    (carry b c₀) (ordOfReg (regularAt (get List.mem_cons_self)))
    h.fields.right.right.fresh.start j.fields.right.right.fresh.start
  have v := (done typed).imp.all.leftRight (a.imp.all.leftRight c.imp.all)
  have sm := small (depthRaw z)
  rw [rawEq] at sm ⊢
  exact v sm

open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint)
variable {p : Fin n} {α : Fin 19 → Fin n}

private theorem everyRow (k : Ground Γ) (o : Pf Γ (ordinalFormula b) 48)
    (ix : Pf Γ (inLevelF x b) 24) (iy : Pf Γ (inLevelF y b) (2^100+1024))
    (cv : Pf Γ (cover x y z) 256) (m : Pf Γ (.mem w z) 0) :
    Pf Γ (inLevelF w b) (2^100+2244) := by
  let l := HF.Formula.mem w x
  let r := HF.Formula.mem w y
  exact Decide.Graph.casesOr (coverAt cv (pad m (by decide))) (small (dep_in ..))
    (Decide.NameChild.down (k.push l) (extra l o) (extra l ix) (get (d:=0) List.mem_cons_self))
    (Decide.NameChild.down (k.push r) (extra r o) (extra r iy) (get (d:=0) List.mem_cons_self))

private theorem allRows (k : Ground Γ) (o : Pf Γ (ordinalFormula b) 48)
    (ix : Pf Γ (inLevelF x b) 24) (iy : Pf Γ (inLevelF y b) (2^100+1024))
    (cv : Pf Γ (cover x y z) 256) (h : Hit Γ (rank z b u) 24) :
    Pf Γ (bounded z u) (2^100+2251) := by
  let p := HF.Formula.mem 0 z.succ
  have i := added p Γ
  have ord := carry i o
  rw [renOrd] at ord
  have a := everyRow (w:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i iy) (carry i cv) (get List.mem_cons_self)
  have b' := (h.fresh.under p).ap (get (d:=0) List.mem_cons_self)
  exact (done (b'.ap a).pf).imp.all (small (boundedDepth ..))

theorem inLevelJoin (k : Ground Γ) (reg : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (ix : Pf Γ (inLevelF x b) 24)
    (iy : Pf Γ (inLevelF y a) 24) (cv : Pf Γ (cover x y z) 256)
    (rawZ : Pf Γ (raw z) (2^110+224)) : Pf Γ (inLevelF z b) (2^110+579) := by
  have o := ordOfReg reg
  have lev := Decide.NameChild.existsLevel ix
  have hy := mono k o lev lt iy
  have ranks₀ := (Hit.mk rawZ (small (depthRaw z))).ranksAt reg
  let P := andF (.mem 0 b.succ) (rank z.succ b.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := allRows (u:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i hy) (carry i cv) ranks₀.opened.right
  have l := lowerOfBound ranks₀.opened.left.pf u
  have low : Pf Γ (lowerBound z b) (2^110+323) := by
    refine ranks₀.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact fromLower k o lev low

theorem unionSupport (k : Inputs Γ) (reg : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (lo : Pf Γ (stepF g a y c) 0) (both : Pf Γ (doubleton x y p) 0)
    (un : Pf Γ (join p z) 0) : Support Γ b x y z := by
  have E := k.ground.equality
  have cv := pad (coverJoin E both un) (show 175 ≤ 256 by decide)
  have h := unpack hi
  have l := unpack lo
  have uz := rawJoin k cv h.right.right.left l.right.right.left
  have j := inLevelJoin k.ground reg lt h.left.pf l.left.pf cv uz
  exact ⟨pad (subJoin (E.leftMem (pad both (by decide))) un) (by decide),
    pad (subJoin (E.rightMem (pad both (by decide))) un) (by decide),cv,
    pad uz (by decide),pad j (by decide)⟩

/-- Introduce both union witnesses under the open histories and close
them with a conclusion independent of their slots. -/
theorem jointByUnion (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 11)) 24) (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+96) := by
  have pair : pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  have un : Unions Γ := ((headClosed _).map i) _ (unionAtInput _)
  refine openOne (q:=joint (finalSite α) x y) (e:=2^245+48) (makeSet pair x y)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j h
  refine openOne (q:=joint (finalSite (Fin.succ ∘ α)) x.succ y.succ)
    (e:=2^245) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ l a
  have f₀ := Force.comp j l
  have k := Force.comp i f₀
  have r := carry f₀ reg
  have hs := carry f₀ hist
  rw [renReg] at r
  rw [renameHistory] at hs
  have s := stepCarry f₀ hi
  have t := stepCarry f₀ lo
  have u := unionSupport (p:=1) (z:=0) ((atSetup Ω).map k) r (carry f₀ lt)
    s t (carry l h) a
  have v := (Hit.mk cut (small (GraphKit.Orders.dep_cut ..))).shiftCut f₀
  exact jointAt k hs s t v.pf u

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
section


/-! # Reading a comparison at the earlier order without a terminal frame -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad comp)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
open Prepared Prepared.Bearing
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {a b c d R s z : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Order.spec from Hub.CodeSetOrderPairs
open private Order.readBody Order.elimR from Hub.CodeSetOrderPairs

theorem inputAt (i : Force.extend α (head Ω) Γ) :
    Order.Inputs (setupTheory (insert Ω)) Γ (α 18) := by
  let B := setupTheory (insert Ω)
  have j₁ : Force.extend (shiftSlots 1 5) B (localAt B HeadSite.R) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ h)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt B HeadSite.R) (HeadSite.diagram B) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j₃ : Force.extend (shiftSlots 14 5) (HeadSite.diagram B) (HeadSite.expanded B) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j := comp j₁ (comp j₂ (comp j₃ i))
  intro u h
  have eq : ((α ∘ shiftSlots 14 5) ∘ shiftSlots 6 8) ∘ shiftSlots 1 5 =
      (fun _ : Fin 1 => α 18) := funext (Fin.cases rfl fun k => k.elim0)
  have t := j u h
  rw [eq] at t
  exact t

theorem earlySteps (Ω : List (HF.Formula 1)) : Order.Steps (setupTheory (insert Ω)) :=
  Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (setupOrder (insert Ω))

private theorem readEntry (h : Order.Rules Ω) (i : Order.Inputs Ω Γ z)
    (v : Pf Γ (Order.describes edgeF R s) 0) (j : Pf Γ (entry R d c) 0) :
    Pf Γ (relationF s d c) (2^230+147) := by
  let P := andF (VonNeumannArithmetic.ordered d.succ c.succ 0) (.mem 0 R.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have t := carry (added P Γ) v
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at t
  have tab : Pf Δ (Order.describes edgeF R.succ s.succ) 128 := pad t (by decide)
  have u := (Order.spec tab 0 dep_edge).1
  rw [renameEdge] at u
  have g : Pf Δ P 0 := get List.mem_cons_self
  have f := g.left (of_decide_eq_true rfl)
  have e := ap u (g.right (of_decide_eq_true rfl))
  exact Order.elimR (p:=P) j (Order.readBody h (i.next P) f e) (of_decide_eq_true rfl)

theorem readEarly (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (Force.T+48))
    (dc : Pf Γ (entry R d c) Force.T) :
    Pf Γ (relationF (α 9) d c) (Force.T+49) := by
  let P := Order.describes edgeF R (α 9)
  let Q := entry R d c
  have l := ((inputAt i).push P).push Q
  have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
  have r := readEntry (s:=α 9) (R:=R) (d:=d) (c:=c) h l
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (desc.cut ((Order.extra P dc).cut r)).enlarge _ (by decide)
  have p : depth P ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have q : depth Q ≤ 40 := of_decide_eq_true rfl
  have k := dep_relation (α 9) d c
  simp only [P,Q,price,depth,K] at p q ⊢
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
section





/-! # Lifting a refinement of the early cut to a joint final condition -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared.Bearing.HeadSite
open Measure.Pinned (joint)
open Force (T)
open GraphKit.Orders (relationF dep_relation dep_step dep_cut)
variable {α : Fin 19 → Fin n} {j : Fin n}

private theorem shortCut {P Q : HF.Formula n} (h : Pf Γ P d) (b : Pf (P :: Γ) Q e)
    (p : depth P ≤ 430) (q : depth Q ≤ 430) (cap : d ≤ e) : Pf Γ Q (e+3) := by
  apply (h.cut b).enlarge _ (by omega)
  simp only [price,depth,K]
  omega

private theorem transfer (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 24) (early : Pf Γ (history j (α 9)) 24)
    (lo : Pf Γ (stepF j (α 9) y c) 24) :
    Pf Γ (stepF g (α 9) y c) (2^225+4) := by
  let σ : Fin 6 → Fin n := Fin.cases (α 9) (Fin.cases g (Fin.cases j
    (Fin.cases y (Fin.cases c (fun _ => α 18)))))
  have t := carry ((inputAt i).fill σ rfl) (earlySteps Ω).changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have h := PinBuild.historyCut (pad big (by decide)) lt hist
  exact ap (ap (ap (ap t smallReg) h) early) lo

private theorem twoRecords (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (high : Hit Γ (Order.record g (α 11) x x) 0)
    (low : Hit Γ (Order.record j (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+105) := by
  let A := history g (α 11)
  let B := stepF g (α 11) x x
  let C := stepF g (α 9) y c
  let Ξ := C :: B :: A :: Γ
  have j₀ : Force.extend id Γ Ξ :=
    Force.comp (push Γ A) (Force.comp (push _ B) (push _ C))
  have t := transfer i smallReg big lt high.left.pf low.left.pf low.right.pf
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have a := jointByUnion (x:=x) (y:=y) (g:=g) (c:=c) (Force.comp i j₀) (extra C (extra B (extra A big)))
    (carry j₀ lt) p q r (extra C (extra B (extra A cut)))
  have sm : depth (joint (finalSite α) x y) ≤ 430 := of_decide_eq_true rfl
  have b := shortCut (extra B (extra A t)) a (small (dep_step ..)) sm (by decide)
  have h := shortCut (extra A high.right.pf) b high.right.size sm (by decide)
  exact shortCut high.left.pf h high.left.size sm (by decide)

private theorem openRecords (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (high : Pf Γ (relationF (α 11) x x) (T+49))
    (low : Pf Γ (relationF (α 9) y c) (T+49))
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+201) := by
  let P := Order.witness (α 11) x x
  let Q := Order.witness (α 9).succ y.succ c.succ
  have h : Hit Γ (ex P) (T+49) := ⟨high,small (dep_relation ..)⟩
  have j₁ := added P Γ
  have j₂ := added Q (P :: Γ.map (rename Fin.succ))
  have l := carry j₁ low
  rw [renameRelation] at l
  have l₁ : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) (T+49) :=
    ⟨l,small (dep_relation ..)⟩
  have k := Force.comp j₁ j₂
  have reg := carry k smallReg
  have top := carry k big
  rw [renReg] at reg top
  have g₀ := h.opened.map j₂
  rw [show P = Order.record 0 (α 11).succ x.succ x.succ from rfl,renameRecord] at g₀
  have c₀ := (Hit.mk cut (small (dep_cut ..))).shiftCut k
  have z := twoRecords (g:=1) (j:=0) (x:=x.succ.succ) (y:=y.succ.succ) (c:=c.succ.succ)
    (Force.comp i k) reg top (carry k lt) g₀ l₁.opened c₀.pf
  have u := l₁.elim (p:=joint (finalSite (Fin.succ ∘ α)) x.succ y.succ)
    (e:=2^245+105) (done z) (of_decide_eq_true rfl)
  have w : Pf (P :: Γ.map (rename Fin.succ))
      (joint (finalSite (Fin.succ ∘ α)) x.succ y.succ) (2^245+153) :=
    pad u (by decide)
  have eq : rename Fin.succ (joint (finalSite α) x y) =
      joint (finalSite (Fin.succ ∘ α)) x.succ y.succ := by
    simp only [joint,Measure.Pinned.together,Line.rename_ex,Line.rename_and,Force.valid,
      Force.edge,renameEntry,rename]
    rfl
  refine pad (h.elim (p:=joint (finalSite α) x y) (e:=2^245+153)
    ?_ (of_decide_eq_true rfl)) (by decide)
  rw [eq]
  exact done w

theorem jointOfRelations (i : Force.extend α (head Ω) Γ)
    (high : Pf Γ (relationF (α 11) x x) (T+49))
    (low : Pf Γ (relationF (α 9) y c) (T+49))
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+210) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let Ξ := C :: B :: A :: Γ
  have j₀ : Force.extend id Γ Ξ :=
    Force.comp (push Γ A) (Force.comp (push _ B) (push _ C))
  have p : Pf Ξ A 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 24 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have v := openRecords (x:=x) (y:=y) (c:=c) (Force.comp i j₀) p q r
    (extra C (extra B (extra A high))) (extra C (extra B (extra A low)))
    (extra C (extra B (extra A cut)))
  have g := carry i (heights Ω).1
  have t := carry i (heights Ω).2.1
  rw [renReg] at g t
  have u := carry i (heights Ω).2.2
  have sm : depth (joint (finalSite α) x y) ≤ 430 := of_decide_eq_true rfl
  have z := shortCut (extra B (extra A u)) v (of_decide_eq_true rfl) sm (by decide)
  have h := shortCut (extra A t) z (small (regDepth ..)) sm (by decide)
  exact shortCut g h (small (regDepth ..)) sm (by decide)

open GraphKit.Orders (edgeF carrierF dep_set)
open Measure.Pinned (sourceSite targetSite liftLaw Refine)
variable {R S : Fin n}

private theorem readFinal (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T) :
    Pf Γ (relationF (α 11) x x) (T+49) := by
  let P := Order.describes carrierF (α 14) (α 11)
  let Q := HF.Formula.mem x (α 14)
  have a := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
  rw [Measure.Pinned.renBinary] at a
  have table : Pf Γ P (T+48) := a
  have valid : Pf Γ Q T := vq
  have law : Pf (Q :: P :: Γ) P 48 := get (.tail _ List.mem_cons_self)
  have h := ap (PinBuild.readCarrier (B:=α 14) (s:=α 11) law x).1
    (get (d:=0) List.mem_cons_self)
  apply (table.cut ((extra P valid).cut h)).enlarge _ (by decide)
  have p : depth P ≤ 430 :=
    (depth_rename ..).le.trans (dep_set _ ((dep_relation ..).trans (by decide)))
  have size := dep_relation (α 11) x x
  simp only [price,Q,depth,K]
  omega

theorem jointOfEdge (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (cut : Pf Γ (cutF x (α 9) c) 24) (dc : Pf Γ (entry R y c) T) :
    Pf Γ (joint (targetSite α) x y) (2^245+210) :=
  jointOfRelations i (readFinal i vq) (readEarly i desc dc) cut

/-- The hypothesis on the early carrier is part of the published lifting
law. The early edge itself supplies the row support needed by the proof. -/
theorem liftAt (i : Force.extend α (head Ω) Γ) (S : Fin n)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T) (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (liftLaw (sourceSite α R S) (targetSite α) x c) (2^245+218) := by
  let P := HF.Formula.mem 0 (α 3).succ
  let Q := entry R.succ 0 c.succ
  let Ξ := Q :: P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ := fun _ u =>
    .tail _ (.tail _ (List.mem_map_of_mem u))
  have t := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at t
  have u := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have r := jointOfEdge (x:=x.succ) (y:=0) (R:=R.succ) (c:=c.succ)
    (Force.comp i j) t (Force.carryValid j vq) u.pf (get List.mem_cons_self)
  exact (done r).imp.imp.all (of_decide_eq_true rfl)

theorem refineAt (i : Force.extend α (head Ω) Γ) (S : Fin n)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T) (cut : Pf Γ (cutF x (α 9) c) 24) :
    Refine Γ (sourceSite α R S) (targetSite α) x c (2^245+222) :=
  Refine.ofLaw (liftAt i S desc vq cut) le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
