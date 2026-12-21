import Hub.ForcingJointSub
import Hub.ForcingBearingPin
import Hub.CodeUnionQuotient
import Hub.CodeSetOrderPairs
import Hub.CodeFamilyCheckFirst
import Hub.CodeDecideChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointLift
section


/-! # Extending the diagonal to the final stage -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

theorem byStage {P : HF.Formula n} (size : depth P ≤ 430)
    (l : Pf (HF.Formula.mem t a :: Γ) P d) (r : Pf (Force.N (.mem t a) :: Γ) P e) :
    Pf Γ P (max 2 (max d e)+20) := by
  let A := Force.N (HF.Formula.mem t a)
  have b : Hit Γ (orF (.mem t a) A) 2 :=
    ⟨(done (get (d:=0) (u:=A) (Γ:=A :: Γ) List.mem_cons_self)).imp
      (of_decide_eq_true rfl),of_decide_eq_true rfl⟩
  exact Decide.Graph.casesOr b size l r

theorem Bounds.stage (k : Bounds Γ x y a) (v : Pf Γ (coordinateF t) 0)
    (p : Pf Γ (fires g y t r i u) 0) : Pf Γ (.mem t a) H := by
  let P := andF (hasF y.succ t.succ i.succ u.succ 0) (tripleF g.succ t.succ r.succ 0)
  let Q := andF (.mem 0 y.succ.succ) (rowF 0 t.succ.succ i.succ.succ u.succ.succ 1)
  have j := Force.comp (added P Γ) (added Q _)
  have h := Hit.mk p (small (dep_fire ..))
  have c := Force.carry j v
  rw [renCoord] at c
  have m := h.opened.left.opened
  have f := k.late j 0 t.succ.succ i.succ.succ u.succ.succ 1 c m.left.pf m.right.pf
  apply pad (d:=max 0 (max 24 (2^155)+48)+48) _ (by decide)
  refine h.elim (e:=max 24 (2^155)+48) ?_ (of_decide_eq_true rfl)
  exact h.opened.left.elim (p:=.mem t.succ a.succ) (e:=2^155) (done f)

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

/-- At a later coordinate the smaller set has no row, and hence
the uniqueness clause holds vacuously. -/
theorem Bounds.vacuous (k : Bounds Γ x y a) (v : Pf Γ (coordinateF t) 0)
    (no : Pf Γ (Force.N (.mem t a)) 0) (g r : Fin n) :
    Pf Γ (consistentF g y y t r) (H+128) := by
  let P := fires g.succ.succ y.succ.succ t.succ.succ r.succ.succ 1 0
  let U := (fires g.succ.succ.succ y.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0).imp
    (.eq 1 0)
  let A := HF.Formula.all U
  have j := Force.comp (Force.comp (up Γ) (up _)) (push _ P)
  have c := Force.carry j v
  rw [renCoord] at c
  have h := (k.map j).stage (g:=g.succ.succ) (r:=r.succ.succ) (i:=1) (u:=0)
    c (get List.mem_cons_self)
  have b : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) .bot (H+1) :=
    ap (Force.carry j no) h
  have smallA : depth A ≤ 128 := by
    have j := dep_fire g.succ.succ.succ y.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0
    simp only [A,U,depth]
    omega
  have z : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) A (H+11) := by
    apply (extra (Force.N A) b).impI.classical.enlarge _ le_rfl
    simp only [price,K,depth]
    omega
  exact pad (((done z).imp.leftRight (identity P)).all.all
    (small (dep_con g y y t r))) (by decide)

theorem Bounds.liftStep (k : Bounds Γ x y a) (h : Pf Γ (stepF g a y c) 0)
    (upper : Pf Γ (inLevelF y b) H) : Pf Γ (stepF g b y y) (2^200) := by
  apply pad (d:=H+256+86) _ (by decide)
  refine build (d:=H+256) (pad upper (by decide)) (pad upper (by decide))
    (pad (unpack h).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r _ coord act
  let P := HF.Formula.mem t (f a)
  let Q := Force.N P
  have l := consSelf (evalAt (t:=t) (extra P (stepCarry j h)) (get List.mem_cons_self)
    (extra P coord) (extra P act))
  have u := (k.map (Force.comp j (push Δ Q))).vacuous (extra Q coord)
    (get List.mem_cons_self) (f g) r
  exact pad (byStage (small (dep_con ..)) l u) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinJoint
section




/-! # One history suffices for the two joint refinement edges

The diagonal at the early condition d is essential. The final site's
order relation uses this second record as well as the step from t to d.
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

open GraphKit.Orders (stepF relationF carrierF dep_relation)
open private Order.recordFits from Hub.CodeEquationForward
open private Order.spec from Hub.CodeSetOrderPairs

variable {g b u v : Fin n}

private theorem readStep (hist : Pf Γ (Order.history g b) 0)
    (step : Pf Γ (stepF g b u v) (2^200+230)) :
    Pf Γ (relationF b u v) (2^200+266) :=
  Order.introduce (hist.andI step (Order.recordFits ..))

theorem jointOfSteps (F : Site n) (frame : Order.Frame Γ b F.carrier F.order)
    (pairs : Order.pairLaw n ∈ Γ) (hist : Pf Γ (Order.history g b) 0)
    (tq : Pf Γ (stepF g b t q) (2^200)) (td : Pf Γ (stepF g b t d) (2^200))
    (dd : Pf Γ (stepF g b d d) (2^200)) (qq : Pf Γ (stepF g b q q) 0) :
    Pf Γ (joint F q d) (2^200+600) := by
  have tt := readStep hist (Order.Compose.stepSelf tq)
  have left := frame.write pairs (readStep hist (Force.pad tq (by decide)))
    (readStep hist (Force.pad qq (by decide)))
  have right := frame.write pairs (readStep hist (Force.pad td (by decide)))
    (readStep hist (Force.pad dd (by decide)))
  have a := (Order.spec frame.carrier t
    (show depth carrierF ≤ 420 from (dep_relation 1 0 0).trans (by decide))).2
  rw [Order.renameCarrier] at a
  have vt := Force.ap a tt
  have links := left.andI right (of_decide_eq_true rfl)
  have both := vt.andI links (of_decide_eq_true rfl)
  refine Force.pad (Deriv.exI (p:=together (F.map Fin.succ) 0 q.succ d.succ)
    t (d:=2^200+570) ?_ (of_decide_eq_true rfl)) (by decide)
  exact both

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinJoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointProof
section



/-! # Joint refinement at two stages of a single history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Measure.Pinned (joint jointOfSteps)

/-- x is the upper condition, c its cut at a and y the earlier refinement.
The union z is only required to satisfy the ordinary row-set and support laws. -/
structure Merge (Γ : List (HF.Formula n)) (g a b x y c z : Fin n) : Prop where
  ground : Ground Γ
  hist : Pf Γ (history g b) 0
  high : Pf Γ (stepF g b x x) 0
  low : Pf Γ (stepF g a y c) 0
  restrict : Hit Γ (cutF x a c) 24
  limits : Bounds Γ x y a
  left : Pf Γ (sub x z) 256
  right : Pf Γ (sub y z) 256
  split : Pf Γ (cover x y z) 256
  rawZ : Pf Γ (raw z) (2^180)
  rankZ : Pf Γ (inLevelF z b) (2^180)
  rankY : Pf Γ (inLevelF y b) H

theorem Merge.map (h : Merge Γ g a b x y c z) (j : Force.extend f Γ Δ) :
    Merge Δ (f g) (f a) (f b) (f x) (f y) (f c) (f z) := by
  have m := Force.carry j h.hist
  have k := Force.carry j h.rawZ
  have l := Force.carry j h.rankZ
  have u := Force.carry j h.rankY
  rw [renameHistory] at m
  rw [renRaw] at k
  rw [renIn] at l u
  exact ⟨h.ground.map j,m,stepCarry j h.high,stepCarry j h.low,h.restrict.shiftCut j,
    h.limits.map j,Force.carry j h.left,Force.carry j h.right,Force.carry j h.split,k,l,u⟩

private theorem lowerCase (h : Merge Γ g a b x y c z)
    (lt : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g z t r) 0) (l : Pf Γ (.mem t a) 0) :
    Pf Γ (consistentF g z z t r) (2^170) := by
  have u := trigger h.ground h.hist (unpack h.high).left.pf lt v
    (unpack h.low).right.right.left h.right act
  have k := pad (e:=2^145) (evalAt h.low l v u) (by decide)
  have j : Sends Γ g t r z y (H+136) :=
    Sends.union h.split (h.limits.back h.restrict l k) (Sends.self y)
  exact pad (j.unique k) (by decide)

private theorem upperCase (h : Merge Γ g a b x y c z)
    (lt : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g z t r) 0) (l : Pf Γ (Force.N (.mem t a)) 0) :
    Pf Γ (consistentF g z z t r) (2^170) := by
  have u := trigger h.ground h.hist (unpack h.high).left.pf lt v
    (unpack h.high).right.right.left h.left act
  have k := evalAt h.high lt v u
  have j : Sends Γ g t r z x (H+136) :=
    Sends.union h.split (Sends.self x) (h.limits.absent v l g r)
  exact pad (j.unique k) (by decide)

theorem Merge.consistency (h : Merge Γ g a b x y c z) (lt : Pf Γ (.mem t b) 0)
    (v : Pf Γ (coordinateF t) 0) (act : Pf Γ (test g z t r) 0) :
    Pf Γ (consistentF g z z t r) (2^170+20) := by
  let P := HF.Formula.mem t a
  let Q := Force.N P
  have l : Merge (P :: Γ) g a b x y c z := h.map (push Γ P)
  have u : Merge (Q :: Γ) g a b x y c z := h.map (push Γ Q)
  have i := lowerCase l (extra P lt) (extra P v) (extra P act) (get List.mem_cons_self)
  have j := upperCase u (extra Q lt) (extra Q v) (extra Q act) (get List.mem_cons_self)
  exact pad (byStage (small (dep_con ..)) i j) (by decide)

theorem Merge.below (h : Merge Γ g a b x y c z) (inc : Pf Γ (sub w z) 256)
    (lev : Pf Γ (inLevelF w b) H) : Pf Γ (stepF g b z w) (2^200) := by
  apply pad (d:=2^180+86) _ (by decide)
  refine build (d:=2^180) h.rankZ (pad lev (by decide)) h.rawZ ?_
  intro m Δ f j t r i coord act
  have k := (h.map j).consistency i coord act
  exact pad (shrinkCons (z:=f w) (Force.carry j inc) k) (by decide)

/-- The same z witnesses both links in the final order. -/
theorem Merge.refine (h : Merge Γ g a b x y c z) (F : Force.Site n)
    (frame : Frame Γ b F.carrier F.order) (pair : pairLaw n ∈ Γ) :
    Pf Γ (joint F x y) (2^200+600) :=
  jointOfSteps F frame pair h.hist
    (h.below h.left (pad (unpack h.high).left.pf (by decide)))
    (h.below h.right h.rankY) (h.limits.liftStep h.low h.rankY) h.high

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointRank
section



/-! # Bounding an early row at a regular head, using the given level -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Rank
open Q5Bounds.Frontend.SetProof.Decide
open private renameId from Hub.CodeSetBlock
open private Rank.atLayers from Hub.CodeComposeCut
open private readType from Hub.CodeComposeCut
variable {L : Fin n}

private theorem roomAt {k : Nat} (h : CheckRank.Frame Γ t L) (steps : Rank.Steps Γ c s k)
    (i : Pf Γ (.mem s t) 24) (w : Fin n) (l : Nat)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m},
      Force.extend σ Γ Δ → CheckRank.Frame Δ (σ t) (σ L) → ∀ r, Rank.Steps Δ (σ c) r (k+l) →
      Pf Δ (.mem r (σ t)) 24 → Pf Δ (inLevelF (σ w) (σ t)) (2^120)) :
    Pf Γ (inLevelF w t) (2^120 + 48*l) := by
  induction l generalizing n k with
  | zero =>
    have idMap : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact run (σ:=id) (Δ:=Γ) idMap h s steps i
  | succ l ih =>
    let P := andF (.mem s.succ 0) (.mem 0 t.succ)
    have hit := h.limit i
    have f := added P Γ
    have top := h.map f
    have st := (steps.map f).next hit.opened.left.pf (top.below hit.opened.right.pf)
    apply pad (d:=max 99 (2^120 + 48*l)+48) _ (by omega)
    refine hit.elim (e:=2^120 + 48*l) ?_ (small (dep_in ..))
    rw [renIn]
    apply done
    apply ih (n:=n+1) (k:=k+1) (w:=w.succ) top st hit.opened.right.pf
    intro m Δ σ g t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact run (σ:=σ ∘ Fin.succ) (Δ:=Δ) (Force.comp f g) t' r b p

private theorem finishAt (h : Layer Γ t) (steps : Rank.Steps Γ c b 4) (i : Pf Γ (.mem b t) 24)
    (r : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (k : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  cases steps with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact Rank.atLayers d₁ d₂ d₃ d₄ h first i₁ i₂ i₃ i r l m k

private theorem regularRow (k : CheckRank.Frame Γ t L)
    (i : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (u : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^148) := by
  apply pad (d:=2^120+48*4) _ (by decide)
  apply roomAt k Rank.Steps.nil (pad i (by decide)) w 4
  intro m' Δ σ f top r steps j'
  have v : Hit Δ (ex (level (σ t).succ 0)) 600 := by
    have size : depth (ex (level (σ t).succ 0)) ≤ 430 := by
      have q := levelDepth (σ t).succ 0
      rw [depth_ex]
      omega
    refine ⟨?_,size⟩
    apply pad (d:=36) _ (by decide)
    refine Goal.witness (P:=level (σ t).succ 0) (σ L) ?_ size
    rw [renLevel]
    exact done top.lev
  have a₀ : Layer Δ (σ t) := ⟨top.ground,pad (ordOfReg top.reg) (by decide),v⟩
  exact finishAt a₀ steps j' (h.map f) (Force.carry f l) (carryIn f m) (carryIn f u)

private theorem typedRank (k : CheckRank.Frame Γ t L)
    (h : Hit Γ (typed w c j y a) 0) (m : Pf Γ (.mem c t) (2^80+11)) :
    Pf Γ (inLevelF w t) (2^148+15) := by
  let A := HF.Formula.mem c t
  let B := rowF w c j y a
  let C := HF.Formula.mem j c
  let D := inLevelF y c
  let E := inLevelF a c
  have f := ((((k.ground.push A).push B).push C).push D).push E
  have r := extra E (extra D (extra C (extra B (extra A k.reg))))
  have l := extra E (extra D (extra C (extra B (extra A k.lev))))
  have frame := CheckRank.Frame.mk f r l
  have q := regularRow (w:=w) (c:=c) (j:=j) (y:=y) (a:=a) frame
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),h.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (done q).imp.imp.imp.imp.imp
  have b := h.right.right

  have x := dep_in y c
  have s := dep_in a c
  have i := dep_in w t
  have u : depth B ≤ 64 := of_decide_eq_true rfl
  have v : depth E ≤ 60 := s
  have t₀ : depth D ≤ 60 := x
  have j := z (by simp only [A,C,depth]; omega)
  exact ap (ap (ap (ap (ap j m) h.left.pf) b.left.pf) b.right.left.pf) b.right.right.pf

theorem earlyRow (k : CheckRank.Frame Γ t L) (x₀ : Hit Γ (raw x) 72)
    (lt : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y b) 24) (i : Pf Γ (.mem w x) 24) :
    Pf Γ (inLevelF w t) (2^148+306) := by
  apply readType (d:=2^148+15) (x₀.typeAt i) (small (dep_in w t))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have eq := r.ground.equality
  have s := rowIndex (c:=f c) (i:=f j) (y:=f y) (a:=f b) eq (h.map ext) typed.left
  have z := ap (eq.mem s (eq.refl (f t))) (Force.carry ext lt)
  rw [renIn]
  exact typedRank r typed z

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds
section


/-! # The ordinal rank bound needed for a joint refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private readRow from Hub.CodeComposeCut
open private Decide.NameChild.first Decide.NameChild.existsLevel
  from Hub.CodeFamilyCheckFirst
open Q5Bounds.Theory (ordinalFormula)
variable {L : Fin n}

/-- Only the direction from membership in the level to membership in the head
is used. The level law already supplies the other direction. -/
def Reverse (Γ : List (HF.Formula n)) (a : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (ordinalFormula t) 48 → Pf Δ (inLevelF t (f a)) (2^145) →
      Pf Δ (.mem t (f a)) (2^155)

theorem rowStage (k : Ground Γ) (o : Pf Γ (ordinalFormula a) 48)
    (inY : Pf Γ (inLevelF y a) 24) (mem : Pf Γ (.mem w y) 24)
    (row : Pf Γ (rowF w t i u b) 24) : Pf Γ (inLevelF t a) (2^145) := by
  have wh := Decide.NameChild.down k o inY mem
  apply pad (d:=2^130+120) _ (by decide)
  apply readRow (d:=2^130) ⟨row,of_decide_eq_true rfl⟩ (small (dep_in ..))
  intro m Δ f ext l r left outer
  let P := ordered l r (f w)
  have h := k.map ext
  have j := Force.carry ext o
  rw [renOrd] at j
  have v := Rank.carryIn ext wh
  have q := Decide.NameChild.first (y:=l) (z:=f w) (a:=r)
    (h.push P) (extra P j) (extra P v)
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have r₀ := Decide.NameChild.first (y:=f t) (a:=f i) h j (q.inlineProof outer)
    ⟨left,of_decide_eq_true rfl⟩
  rw [renIn]
  exact pad r₀ (by decide)

theorem limits (k : Decide.CheckRank.Frame Γ a L) (rev : Reverse Γ a)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0) :
    Bounds Γ x y a := by
  constructor
  · intro m Δ f j w t i u v lt mem row
    exact pad (earlyRow (k.map j) (unpack (stepCarry j hi)).right.right.left
      lt (j:=i) (y:=u) (b:=v) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i u v coord mem row
    have h := k.map j
    exact rev j t (ordOfReg (regularAt coord)) (rowStage h.ground (ordOfReg h.reg)
      (unpack (stepCarry j lo)).left.pf mem row)

structure Support (Γ : List (HF.Formula n)) (b x y z : Fin n) : Prop where
  left : Pf Γ (sub x z) 256
  right : Pf Γ (sub y z) 256
  split : Pf Γ (cover x y z) 256
  rawZ : Pf Γ (raw z) (2^180)
  rankZ : Pf Γ (inLevelF z b) (2^180)

private theorem lowBound (k : Ground Γ) (reg : Pf Γ (regularF a) 24)
    (lev : Hit Γ (ex (level a.succ 0)) 84) (h : Hit Γ (raw x) 72)
    (lt : Pf Γ (.mem t a) 0) (wm : Pf Γ (.mem w x) 24) (row : Pf Γ (rowF w t i u b) 24) :
    Pf Γ (inLevelF w a) (2^155) := by
  let P := level a.succ 0
  have j := added P Γ
  have r := Force.carry j reg
  rw [renReg] at r
  have fr : Decide.CheckRank.Frame (P :: Γ.map (rename Fin.succ)) a.succ 0 :=
    ⟨k.map j,r,get List.mem_cons_self⟩
  have row₀ := Force.carry j row
  rw [renRow] at row₀
  have s := earlyRow fr (h.shiftRaw j) (Force.carry j lt) (j:=i.succ) (y:=u.succ)
    (w:=w.succ) (b:=b.succ) ⟨row₀,of_decide_eq_true rfl⟩ (Force.carry j wm)
  apply pad (d:=max 84 (2^148+306)+48) _ (by decide)
  refine lev.elim (e:=2^148+306) ?_ (small (dep_in ..))
  rw [renIn]
  exact done s

/-- Joint refinement from one history, with no coordinate assumption on a. -/
theorem mergeAtHead (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0)
    (cut : Pf Γ (cutF x a c) 24) (u : Support Γ b x y z) :
    Merge Γ g a b x y c z := by
  have inY := (unpack lo).left.pf
  have top := Decide.NameChild.existsLevel (unpack hi).left.pf
  have highY := mono k (ordOfReg big) top lt inY
  have lv := Decide.NameChild.existsLevel inY
  have lim : Bounds Γ x y a := by
    constructor
    · intro m Δ f j w t i u v lt mem row
      have a₀ := Force.carry j reg
      rw [renReg] at a₀
      exact lowBound (k.map j) a₀ (lv.shiftExists j) (unpack (stepCarry j hi)).right.right.left
        lt mem row
    · intro m Δ f j w t i u v coord mem row
      have a₀ := Force.carry j reg
      rw [renReg] at a₀
      exact rev j t (ordOfReg (regularAt coord)) (rowStage (k.map j) (ordOfReg a₀)
        (Rank.carryIn j inY) mem row)
  exact ⟨k,hist,hi,lo,⟨cut,small (dep_cut ..)⟩,lim,u.left,u.right,u.split,
     u.rawZ,u.rankZ,pad highY (by decide)⟩

theorem atHead (F : Force.Site n) (frame : Frame Γ b F.carrier F.order)
    (pair : pairLaw n ∈ Γ) (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0)
    (cut : Pf Γ (cutF x a c) 24) (u : Support Γ b x y z) :
    Pf Γ (Measure.Pinned.joint F x y) (2^200+600) := by
  exact (mergeAtHead k rev reg big lt hist hi lo cut u).refine F frame pair

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointOrdinal
section



/-! # Two inductions for ordinal comparison and the reverse rank bound

At x prove irreflexivity, comparison against all ordinals, and that
every ordinal in the computed level at x belongs to x. Comparison uses
an inner induction on the other ordinal. The rank conclusion uses
comparison and irreflexivity at a member of x, so all three assertions
fit the same outer induction. -/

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

def gap (x y : Fin n) : HF.Formula n :=
  (N (.mem x y)).imp ((N (.mem y x)).imp (.eq x y))

def against (x y : Fin n) := (ordinalFormula y).imp (gap x y)
def comparable (x : Fin n) := HF.Formula.all (against x.succ 0)
def precise (x : Fin n) :=
  HF.Formula.all ((ordinalFormula 0).imp ((inLevelF 0 x.succ).imp (.mem 0 x.succ)))

def claim (x : Fin n) :=
  (ordinalFormula x).imp (andF (N (.mem x x)) (andF (comparable x) (precise x)))

def priorX (x : Fin n) := HF.Formula.all ((HF.Formula.mem 0 x.succ).imp (claim 0))

def priorY (x y : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 y.succ).imp (against x.succ 0))

def inner : HF.Formula 2 := against 1 0
def outer : HF.Formula 1 := claim 0

theorem claimDepth (x : Fin n) : depth (claim x) ≤ 100 := by
  have h := dep_in 0 x.succ
  have i := ordDepth x
  have j := ordDepth (0 : Fin (n+1))
  simp only [claim,comparable,precise,against,gap,N,depth_and,depth]
  omega

theorem priorDepth (x : Fin n) : depth (priorX x) ≤ 104 := by
  have h := claimDepth (0 : Fin (n+1))
  simp only [priorX,depth]
  omega

theorem renAgainst (f : Fin n → Fin m) (x y : Fin n) :
    rename f (against x y) = against (f x) (f y) := rfl

theorem renClaim (f : Fin n → Fin m) (x : Fin n) :
    rename f (claim x) = claim (f x) := by
  simp only [claim,precise,comparable,N,rename,Line.rename_and,renOrd,renIn,renAgainst]
  rfl

theorem renPriorX (f : Fin n → Fin m) (x : Fin n) :
    rename f (priorX x) = priorX (f x) := by
  rw [priorX,rename,rename,renClaim]
  rfl

/-- The full list of extra inductions consumed below. -/
def insert (Ω : List (HF.Formula 1)) :=
  closedAtInput (close (inductionF outer)) :: closedAtInput (close (inductionF inner)) :: Ω

theorem background (h : Background Ω) : Background (insert Ω) :=
  (h.consClosed (Foundation.ordinary inner (by decide) (by decide)) le_rfl le_rfl).consClosed
    (Foundation.ordinary outer (by decide) ((claimDepth 0).trans (by decide))) le_rfl le_rfl

structure Inputs (Γ : List (HF.Formula n)) : Prop where
  ground : Ground Γ
  ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ
  left : closed n (close (inductionF outer)) ∈ Γ
  right : closed n (close (inductionF inner)) ∈ Γ

theorem Inputs.map (h : Inputs Γ) (j : Force.extend f Γ Δ) : Inputs Δ := by
  have c (u : HF.Formula 0) (i : closed n u ∈ Γ) : closed m u ∈ Δ := by
    have v := j _ i
    rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun t => t.elim0)] at v
    exact v
  exact ⟨h.ground.map j,c _ h.ext,c _ h.left,c _ h.right⟩

theorem priorAt (h : Pf Γ (priorX x) 0) (ox : Pf Γ (ordinalFormula x) 0)
    (u : Pf Γ (.mem y x) 24) :
    Hit Γ (andF (N (.mem y y)) (andF (comparable y) (precise y))) 129 := by
  have l := (Hit.mk h (small (priorDepth ..))).atSlot y
  rw [rename,renClaim] at l
  exact (l.ap u).ap (ordinalDown ox u)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointOrdinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointCompare
section


/-! # Comparing an ordinal with an arbitrary second ordinal by inner induction -/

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

private theorem flipGap (k : EqEnv Γ) (h : Pf Γ (gap x y) 112) :
    Pf Γ (gap y x) 123 := by
  let p := N (HF.Formula.mem y x)
  let q := N (HF.Formula.mem x y)
  have u : Pf (q :: p :: Γ) q 0 := get List.mem_cons_self
  have v : Pf (q :: p :: Γ) p 0 := get (.tail _ List.mem_cons_self)
  have t := ((k.push p).push q).symm (ap (ap (extra q (extra p h)) u) v)
  exact (done t).imp.imp (of_decide_eq_true rfl)

private theorem cross (k : EqEnv Γ) (o : Pf Γ (ordinalFormula x) 0)
    (no : Pf Γ (N (.mem y x)) 0) (v : Pf Γ (.mem z x) 0)
    (h : Pf Γ (gap z y) 200) : Pf Γ (.mem z y) 240 := by
  let p := HF.Formula.mem y z
  have u := trans (x:=y) (extra p o) (extra p v) (get (d:=0) List.mem_cons_self)
  have b : Pf Γ (N p) 33 := (done (ap (extra p no) u)).imp (of_decide_eq_true rfl)
  let q := N (HF.Formula.mem z y)
  have eq := ap (ap (extra q h) (get (d:=0) List.mem_cons_self)) (extra q b)
  have e := k.push q
  have hit := ap (e.mem eq (e.refl x)) (extra q v)
  exact (ap (extra q no) hit).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem intoRight (k : EqEnv Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (no : Pf Γ (N (.mem y x)) 0) : Pf Γ (sub x y) 246 := by
  let P := HF.Formula.mem 0 x.succ
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula x.succ) 0 := carry j o
  have z := priorAt h m (y:=0) (pad v (by decide))
  have t := z.right.left.atSlot y.succ
  rw [renAgainst] at t
  have cmp := t.ap (carry j oy)
  exact (done (cross (y:=y.succ) (k.map j) m (carry j no) v
    (pad cmp.pf (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem intoLeft (k : EqEnv Γ) (oy : Pf Γ (ordinalFormula y) 0)
    (old : Pf Γ (priorY x y) 0) (no : Pf Γ (N (.mem x y)) 0) :
    Pf Γ (sub y x) 246 := by
  let P := HF.Formula.mem 0 y.succ
  have j := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula y.succ) 0 := carry j oy
  have l := (Hit.mk old (of_decide_eq_true rfl)).fresh.start
  have t := l.ap (ordinalDown m v)
  have h := flipGap (x:=x.succ) (y:=0) (k.map j) (pad t.pf (by decide))
  exact (done (cross (y:=x.succ) (k.map j) m (carry j no) v
    (pad h (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem noDirection (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (ih : Pf Γ (priorY x y) 0) (left : Pf Γ (N (.mem x y)) 0)
    (right : Pf Γ (N (.mem y x)) 0) : Pf Γ (.eq x y) 277 := by
  have l := intoRight k.ground.equality o oy old right
  have r := intoLeft k.ground.equality oy ih left
  have e := Decide.CheckUnique.extAt (get (d:=0) k.ext) x y
  have a := (Hit.mk l (of_decide_eq_true rfl)).fresh
  have b := (Hit.mk r (of_decide_eq_true rfl)).fresh
  exact ap e (((done a.pf).leftRight (done b.pf)).all (of_decide_eq_true rfl))

private theorem compareAt (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (ih : Pf Γ (priorY x y) 0) :
    Goal Γ (against x y) 283 := by
  let A := ordinalFormula y
  let B := N (HF.Formula.mem x y)
  let C := N (HF.Formula.mem y x)
  let D := C :: B :: A :: Γ
  have u : Force.extend id Γ D := Force.comp (push _ A) (Force.comp (push _ B) (push _ C))
  have j : Pf D A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf D B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf D C 0 := get List.mem_cons_self
  have s := noDirection (k.map u) (extra C (extra B (extra A o))) j
    (extra C (extra B (extra A old))) (extra C (extra B (extra A ih))) l r
  exact (done s).imp.imp.imp

theorem innerAll (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Pf Γ (comparable x) 290 := by
  let P := priorY x.succ 0
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v := compareAt (y:=0) (k.map j) h (carry j o) (get List.mem_cons_self)
  have z : Pf Γ (.all ((priorY x.succ 0).imp (against x.succ 0))) 289 :=
    v.imp.all (of_decide_eq_true rfl)
  have e := reopenAt (p:=inductionF inner) (fun _ => x) (by decide) k.right
  simp only [inductionF,progressiveF,beforeF,inner,rename,renAgainst] at e
  exact ap e z

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse
section


/-! # An ordinal in a computed level belongs to its index -/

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

private theorem extractSub (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (lt : Pf Γ (.mem b x) 24) (u : Hit Γ (bounded y b) 24) : Pf Γ (sub y b) 200 := by
  let P := HF.Formula.mem 0 y.succ
  have j := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula y.succ) 0 := carry j oy
  have f := (priorAt ih o lt).right.right.fresh.under P
  have q := (f.ap (ordinalDown m v)).ap u.fresh.start.pf
  exact pad ((done q.pf).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem useBound (k : EqEnv Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (lt : Pf Γ (.mem b x) 24) (u : Hit Γ (bounded y b) 24) : Pf Γ (.mem y x) 260 := by
  have l := (Hit.mk (extractSub ih o oy lt u) (of_decide_eq_true rfl)).atSlot b
  have h := priorAt ih o lt
  have v := h.right.left.atSlot y
  rw [renAgainst] at v
  have nob : Pf Γ (N (.mem b y)) 206 :=
    (done (ap (extra _ h.left.pf) l.start.pf)).imp (of_decide_eq_true rfl)
  let A := N (HF.Formula.mem y x)
  let B := HF.Formula.mem y b
  have l' := trans (extra B o) (extra B lt) (x:=y) (get (d:=0) List.mem_cons_self)
  have b₀ : Pf Γ (B.imp (.mem y x)) 56 := (done l').imp (of_decide_eq_true rfl)
  have p : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have t := ap (extra B p) (ap (extra B (extra A b₀)) (get (d:=0) List.mem_cons_self))
  have z := ap (extra A ((v.ap oy).ap nob).pf) ((done t).imp (of_decide_eq_true rfl))
  have j := k.push A
  have hit := ap (j.mem z (j.refl x)) (extra A lt)
  exact (ap p hit).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem fromLevel (k : Ground Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (m : Pf Γ (inLevelF y x) 0) : Pf Γ (.mem y x) (2^100+180) := by
  let P := andF (.mem 0 x.succ) (bounded y.succ 0)
  have j := added P Γ
  have h := Hit.mk (lowerOfIn (k.uniformAt o) m) (small (lowerDepth ..))
  have a := carry j ih
  rw [renPriorX] at a
  have t := useBound (k.equality.map j) a (carry j o) (y:=y.succ) (b:=0) (carry j oy)
    h.opened.left.pf h.opened.right
  exact pad (h.elim (p:=.mem y x) (e:=260) (done t) (of_decide_eq_true rfl)) (by decide)

private theorem accurate (k : Ground Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (precise x) (2^100+188) := by
  let A := ordinalFormula (0 : Fin (n+1))
  let B := inLevelF 0 x.succ
  have j := Force.comp (added A Γ) (push _ B)
  have h := carry j ih
  rw [renPriorX] at h
  have a := fromLevel (k.map j) h (carry j o) (y:=0) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done a).imp.imp.all

private theorem noLoop (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (N (.mem x x)) 156 := by
  let P := HF.Formula.mem x x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := (priorAt (extra P ih) (extra P o) (pad u (by decide))).left
  exact (done (ap v.pf u)).imp

private theorem advance (k : Inputs Γ) (ih : Pf Γ (priorX x) 0) :
    Goal Γ (claim x) (2^100+256) := by
  let P := ordinalFormula x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have j := k.map (push Γ P)
  have m := extra P ih
  have r := (noLoop m u).leftRight ((done (innerAll j m u)).leftRight
    (accurate j.ground m u))
  exact r.imp.raise (by decide)

theorem allOrdinals (k : Inputs Γ) : Pf Γ (.all (claim 0)) (2^110) := by
  let P := priorX (0 : Fin (n+1))
  have v := advance (x:=0) (k.map (added P Γ)) (get List.mem_cons_self)
  have h := claimDepth (0 : Fin (n+1))
  have i := priorDepth (0 : Fin (n+1))
  have z : Pf Γ (.all ((priorX 0).imp (claim 0))) (2^100+262) :=
    v.imp.all (by simp only [P,depth]; omega)
  have a : Pf Γ (closed n (inductionF outer)) 0 := get k.left
  simp only [closed,inductionF,progressiveF,beforeF,outer,rename,renClaim] at a
  have b : Pf Γ ((HF.Formula.all ((priorX 0).imp (claim 0))).imp (.all (claim 0))) 0 := a
  exact pad (ap b z) (by decide)

theorem Inputs.atOrdinal (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Hit Γ (andF (N (.mem x x)) (andF (comparable x) (precise x))) (2^110+3) := by
  have h := claimDepth (0 : Fin (n+1))
  have u := (Hit.mk (allOrdinals k) (by rw [depth]; omega)).atSlot x
  rw [renClaim] at u
  exact u.ap o

theorem Inputs.compare (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (oy : Pf Γ (ordinalFormula y) 512) : Pf Γ (gap x y) (2^110+54) := by
  have h := (k.atOrdinal ox).right.left.atSlot y
  rw [renAgainst] at h
  exact (h.ap oy).pf

theorem Inputs.reverse (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Reverse Γ x := by
  intro m Δ f j t ot m₀
  have a := ((k.map j).atOrdinal (x:=f x) (carry j o)).right.right.atSlot t
  rw [rename,renOrd,rename,renIn] at a
  exact pad ((a.ap ot).ap m₀).pf (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse
