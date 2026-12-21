import Hub.CodeSiteWalkCuts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkSupport
section


/-! Support and the early cases of consistency in a single interval. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Hub.CodeSiteSeedImage
variable {X h u q : Fin n}

open PinBuild
open private Five.atHistory from Hub.ForcingCrossStep
open private Five.gaps from Hub.CodeSiteChooseFire
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}


open GraphKit.Orders (regularF relationF)
open private Five.inRank from Hub.CodeSiteChooseFire
open private rawFrom from Hub.CodeSiteChooseEmpty
open private belowAt from Hub.CodeSiteChooseTriggerTest
open private lateRow from Hub.CodeSiteChooseTriggerTest
variable {π : Fin 19 → Fin n} {x' : Fin n}
theorem Walk.support (z : Walk Γ π (f 10) g U V u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ) (k : Joint.Ordinals.Inputs Γ)
    (r : Ready Γ Collect.rules) :
    Hit Γ (raw q) (2^242) ∧ Pf Γ (inLevelF q (π 16)) (2^243) := by
  have d : SupportData Γ (π 4) (π 0) (π 14) (π 15) (π 16) :=
    ⟨k,z.data.src.carrier,z.data.dst.carrier,.inl z.data.gap⟩
  have old := PinBuild.rawOfMember z.data.target.left z.valid
  have w := rawFrom i d r z.next (pad old.pf (by decide))
  have a := z.chain.top
  exact ⟨w,pad (mixedRank k.ground a.regular a.layer z.next w.pf) (by decide)⟩

theorem Walk.oldStep (z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (stepF g (π 15) u u) (2^226) := by
  let P := relationF (π 15) u u
  have a := ap (PinBuild.readCarrier z.data.target.left u).1 z.valid
  have b := Five.atHistory (Force.comp scope (Joint.push Γ P))
    (pad (extra P z.chain.middle.regular) (by decide))
    (pad (extra P z.chain.middle.history) (by decide)) (x:=u) (y:=u)
    (get List.mem_cons_self)
  exact pad (b.inlineProof a) (by decide)


theorem Walk.belowHead (z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ (π 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) (later : Pf Γ (.mem (π 15) τ) 0) :
    Pf Γ (stepF g τ t u) (2^124) := by
  let P := andF (cutF q.succ τ.succ 0) (tripleF g.succ τ.succ t.succ 0)
  have j := added P Γ
  have w := z.map j
  have s : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  have c := carry j co
  rw [renCoord] at c
  have a := belowAt w.chain.top.ground w.chain.top.history (carry j lt) c
    (carry j later) (Five.inRank w.data.target.left w.valid)
    (headSub w.last) s.opened.left (t:=t.succ) s.opened.right.pf
  apply pad (d:=max 0 (2^121)+48) _ (by decide)
  refine s.elim (e:=2^121) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done a

theorem Walk.bounds (z : Walk Γ π e g U V u q)
    (laws : Joint.Ordinals.Inputs Γ) (hq : Hit Γ (raw q) 72)
    (old : Pf Γ (stepF g (π 15) u u) 0) : Joint.Bounds Γ q u (π 15) := by
  have k := z.chain.middle.frame
  constructor
  · intro m Δ f j w t i x v lt mem row
    exact pad (Joint.earlyRow (k.map j) (hq.shiftRaw j)
      lt (j:=i) (y:=x) (b:=v) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i x v coord mem row
    have a := k.map j
    exact laws.reverse (pad (ordOfReg k.reg) (by decide)) j t (ordOfReg (regularAt coord))
      (Joint.rowStage a.ground (ordOfReg a.reg) (unpack (stepCarry j old)).left.pf mem row)

/-- Both firings come from the earlier cut. The trigger needed to compare
them uses inclusion only and is independent of the later validity test. -/
theorem Walk.early (z : Walk Γ π e g U V u q)
    (b : Joint.Bounds Γ q u (π 15)) (old : Pf Γ (stepF g (π 15) u u) 0)
    (early : Pf Γ (.mem τ (π 15)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Pf Γ (fires g q τ t i x) 0) (r : Pf Γ (fires g q τ t i x') 0) :
    Pf Γ (.eq x x') (2^161) := by
  have a := z.chain.middle
  have hit := Joint.trigger a.ground a.history (unpack old).left.pf early co
    (unpack old).right.right.left (headSub z.last) test
  have c := evalAt old early co hit
  have move : Joint.Sends Γ g τ t q u Joint.H := b.back (g:=g) (r:=t) (c:=u) ⟨pad z.last (by decide),Order.Compose.small (dep_cut ..)⟩
    early (pad c (by decide))
  have k := ((Hit.mk c (Order.Compose.small (dep_con ..))).atSlot i).atSlot x
  exact pad (((k.left.ap (move.applyAt l)).atSlot x').ap (move.applyAt r)).pf (by decide)

theorem Walk.openActive (z : Walk Γ π e g U V u q)
    (bounds : Joint.Bounds Γ q u (π 15)) (lt : Pf Γ (.mem τ (π 16)) 0)
    (co : Pf Γ (coordinateF τ) 0) (late : Pf Γ (Force.N (.mem τ (π 15))) 0)
    (hit : Pf Γ (fires g q τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ p y,
      Active Δ (j g) (j (π 4)) (j (π 0)) (j (π 15)) (j e) (j τ) (j t) (j i) (j x) p y →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^155+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ j v w b hw row r
  have a := z.map v
  have c := carry v co
  rw [renCoord] at c
  have sm : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine lateRow a.chain.top.ground.equality a.next (bounds.map v) c (carry v late) hw row sm ?_
  intro m' Δ' j' v' p y a' k
  rw [Line.rename_comp]
  have l := Force.comp v v'
  exact use l p y (k.active ((z.map l).chain.top) (carry l lt) (carry v' r))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkLate
section


/-! Recovery at a firing coordinate inside an arbitrary interval. -/
noncomputable section
set_option maxHeartbeats 300000
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Hub.CodeSiteSeedImage
variable {X h u q : Fin n}

open PinBuild
open private Five.atHistory from Hub.ForcingCrossStep
open private Five.gaps from Hub.CodeSiteChooseFire
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}


variable {π : Fin 19 → Fin n} {x' p' y' : Fin n}

theorem Walk.testAt (Z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (π 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (win : Winning Γ g (π 4) (π 0) (f 10) (π 14) (π 16) (π 15) τ t y y' l z) :
    Pf Γ (Order.Compose.test g z τ t) (2^245) := by
  apply pad (d:=2^124+(2^120+86+(2^235+2^232))+2^223) _ (by decide)
  refine Z.data.bothCuts scope win.source win.image win.linked (Order.Compose.small (depthTest ..)) ?_
  intro m Δ j v p a hp ha pa left right
  rw [renTest]
  let M := stepF (j g) (j τ) (j t) (j u)
  let S := stepF (j g) (j τ) (j t) p
  let W := stepF (j g) (j τ) (j t) a
  have main := Z.belowHead scope lt co hit win.later
  have c := carry v co
  rw [renCoord] at c
  have sel := belowCut (laws.map v).ground c (stepCarry v win.below) left
  have e := Force.comp (Joint.push Δ M) (Joint.push (M :: Δ) S)
  have k := Force.comp v e
  have hist := historyCut (pad (Z.map k).chain.top.regular (by decide)) (carry k lt)
    (pad (Z.map k).chain.top.history (by decide))
  have step := Walk.recover (π:=j ∘ π) (f:=j ∘ f) (Z.map k) (Force.comp scope k) (laws.map k)
    hist (regularAt (extra S (extra M c))) (carry k win.later)
    (carry e hp) (carry e ha) (carry e pa)
    (t:=j t) (p:=p) (y:=a) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have w := Force.comp k (Joint.push _ W)
  have test := carry w hit
  rw [renTest] at test
  have p₀ := (Z.map w).prompt (laws.map w) (carry w win.source)
    (carry w win.image) (carry w win.linked) (extra W (extra S (extra M right)))
  have out := p₀.trigger (Force.comp scope w)
    (carry w lt) (extra W (extra S (extra M c))) test (stepCarry w win.below)
    (get List.mem_cons_self)
  exact ((out.inlineProof step).inlineProof (extra M sel)).inlineProof (stepCarry v main)

private theorem Walk.compare (a : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (π 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Active Γ g (π 4) (π 0) (π 15) (f 10) τ t i x p y)
    (r : Active Γ g (π 4) (π 0) (π 15) (f 10) τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140+2^232) := by
  refine withMeet scope a.chain.top a.data.src a.data.dst a.data.source.big a.data.gap a.data.high
    lt co l r (of_decide_eq_true rfl) ?_
  intro m Δ j e l₀ z win
  have u := carry e co
  have v := carry e hit
  rw [renCoord] at u
  rw [renTest] at v
  have w := Walk.testAt (π:=j ∘ π) (f:=j ∘ f) (a.map e) (Force.comp scope e) (laws.map e) (carry e lt) u v win
  have s : MeetTest Δ (j g) (j (π 16)) (j τ) (j t) (j y) (j y') z := ⟨win.left,win.right,w⟩
  exact s.same (carry e lt) u (l.map e) (r.map e)

theorem Walk.late (z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (bounds : Joint.Bounds Γ q u (π 15))
    (lt : Pf Γ (.mem τ (π 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (late : Pf Γ (Force.N (.mem τ (π 15))) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Pf Γ (fires g q τ t i x) 0) (r : Pf Γ (fires g q τ t i x') 0) :
    Pf Γ (.eq x x') (2^246) := by
  apply pad (d:=2^245+140+2^232+2^155+400+144+2^155+400+144) _ (by decide)
  refine z.openActive bounds lt co late l (of_decide_eq_true rfl) ?_
  intro m Δ j v p y a
  rw [rename]
  have d := carry v co
  rw [renCoord] at d
  refine (z.map v).openActive (bounds.map v) (carry v lt) d (carry v late)
    (i:=j i) (t:=j t) (x:=j x') (carry v r) (of_decide_eq_true rfl) ?_
  intro m' Δ' j' v' p' y' b
  have e := Force.comp v v'
  have c := carry e co
  have h := carry e hit
  rw [renCoord] at c
  rw [renTest] at h
  have ext := Force.comp scope e
  exact Walk.compare (π:=(j' ∘ j) ∘ π) (f:=(j' ∘ j) ∘ f) (z.map e) ext (laws.map e)
    (carry e lt) c h (a.map v') b


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkLate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkValid
section


/-! Combined firing and validity for a new mixed point. -/
noncomputable section
set_option maxHeartbeats 300000
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Hub.CodeSiteSeedImage
variable {X h u q : Fin n}

open PinBuild
open private Five.atHistory from Hub.ForcingCrossStep
open private Five.gaps from Hub.CodeSiteChooseFire
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}


variable {π : Fin 19 → Fin n} {x' p' y' : Fin n}
theorem Walk.meet (z : Walk Γ π (f 10) g U V u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (paid : Ready Γ Collect.rules)
    (lt : Pf Γ (.mem τ (π 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0) (j x x' : Fin n)
    (l : Pf Γ (fires g q τ t j x) 0) (r : Pf Γ (fires g q τ t j x') 0) :
    Pf Γ (.eq x x') (2^247+1088) := by
  let P := raw q
  let R := stepF g (π 15) u u
  let E := HF.Formula.mem τ (π 15)
  let L := Force.N E
  have e := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) R)
  have hq := (z.support i laws paid).1
  have old : Pf (R :: P :: Γ) R 0 := get List.mem_cons_self
  have b := (z.map e).bounds (laws.map e) ⟨get (.tail _ List.mem_cons_self),hq.size⟩ old
  have le := Joint.push (R :: P :: Γ) E
  have ri := Joint.push (R :: P :: Γ) L
  have early := (z.map (Force.comp e le)).early (b.map le) (extra E old)
    (τ:=τ) (t:=t) (i:=j) (x:=x) (x':=x') (get List.mem_cons_self)
    (extra E (extra R (extra P co))) (extra E (extra R (extra P hit)))
    (extra E (extra R (extra P l))) (extra E (extra R (extra P r)))
  have v := Force.comp e ri
  have ext := Force.comp i v
  have late := Walk.late (π:=π) (f:=f) (z.map v) ext (laws.map v) (b.map ri)
    (τ:=τ) (t:=t) (i:=j) (x:=x) (x':=x') (carry v lt)
    (extra L (extra R (extra P co))) (get List.mem_cons_self)
    (extra L (extra R (extra P hit))) (extra L (extra R (extra P l))) (extra L (extra R (extra P r)))
  have a := Joint.byStage (Γ:=R :: P :: Γ) (t:=τ) (a:=π 15)
    (P:=.eq x x') (of_decide_eq_true rfl) early late
  exact pad ((a.inlineProof (extra P (z.oldStep i))).inlineProof hq.pf) (by decide)

theorem Walk.consistent (z : Walk Γ π (f 10) g U V u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (ready : Ready Γ rules) (paid : Ready Γ Collect.rules)
    (lt : Pf Γ (.mem τ (π 16)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) : Pf Γ (consistentF g q q τ t) (2^248) := by
  let P := fires g.succ.succ q.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ q.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let v := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp (Force.comp v (Joint.push Θ P)) (added R (P :: Θ))
  have c := carry k coord
  have a := carry k test
  rw [renCoord] at c
  rw [renTest] at a
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  let σ : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  have r := Walk.meet (π:=σ ∘ π) (f:=σ ∘ f) (z.map k) (Force.comp scope k) (laws.map k) (paid.map k)
    (carry k lt) c a 2 1 0
    (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g q q τ t))) (by decide)


theorem Walk.live (z : Walk Γ π (f 10) g U V u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (l : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules) :
    Pf Γ (.mem q (π 0)) (2^249+37) := by
  have step : Pf Γ (stepF g (π 16) q q) (2^249) := by
    obtain ⟨r,rank⟩ := z.support i l c
    apply pad (d:=2^248+86) _ (by decide)
    refine Order.Compose.build (d:=2^248) (pad rank (by decide))
      (pad rank (by decide)) (pad r.pf (by decide)) ?_
    intro m Δ j v τ t lt coord test
    exact Walk.consistent (π:=j ∘ π) (f:=j ∘ f) (z.map v) (Force.comp i v) (l.map v) (a.map v) (c.map v)
      lt coord test
  exact z.chain.top.valid z.data.dst.carrier step

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkValid
