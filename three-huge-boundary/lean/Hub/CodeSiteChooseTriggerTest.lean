import Hub.CodeSiteChooseEmpty
import Hub.ForcingCrossStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest
section



/-! # Both forms of the trigger, using one comparison theorem

At the full height take both own cuts. At a proper coordinate use the
actual cut in the test and produce the image cut as a witness. -/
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
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

open private introduceTest from Hub.CodeUnionQuotient
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

attribute [local irreducible] stepF regularF cutF inLevelF ordinalFormula
private theorem Prompt.inTest (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ δ) 0)
    (test : Pf Γ (Order.Compose.test g M τ t) 0)
    (sel : Pf Γ (stepF g τ t p) 0) (base : Pf Γ (stepF g τ t b) 0)
    (sl : Pf Γ (cutF y τ Y) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^231) := by
  let P := andF (cutF M.succ τ.succ 0) (tripleF g.succ τ.succ t.succ 0)
  let A := cutF M.succ τ.succ 0
  let R := stepF g.succ τ.succ t.succ 0
  let u := added P Γ
  have j : Force.extend Fin.succ Γ (R :: A :: P :: Γ.map (rename Fin.succ)) :=
    Force.comp u (Force.comp (Joint.push _ A) (Joint.push _ R))
  have v : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  have z' := z.map j
  have h := ((Joint.historyRow (z.top.map u).history (carry u lt) t.succ 0).left.ap
    v.opened.right.pf).pf
  have a : Response (R :: A :: P :: Γ.map (rename Fin.succ)) g.succ s.succ B.succ
      D.succ η.succ δ.succ X.succ V.succ M.succ H.succ e.succ p.succ y.succ b.succ τ.succ
      T.succ t.succ 0 :=
    ⟨z',K.map j,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      stepCarry j sel,stepCarry j base,by
        intro m Δ f l x hx
        exact pad (Order.Compose.trans (ordOfReg (z'.top.map l).frame.reg)
          (carry (Force.comp j l) lt) hx) (by decide)⟩
  have cut := carry j sl
  rw [renCut] at cut
  have r := a.below (Force.comp scope j) cut
  have hit := ((Joint.historyRow z'.top.history (carry j lt) t.succ Y.succ).right.ap r).pf
  have b' := introduceTest (g:=g.succ) (t:=τ.succ) (r:=t.succ) (y:=y.succ) (b:=Y.succ) cut hit
  have c := (b'.inlineProof (extra A h)).inlineProof v.opened.left.pf
  apply pad (d:=max 0 (24+(max 31 24+1+(max 31 (2^230)+1+36))) + 48) _ (by decide)
  refine v.elim (p:=Order.Compose.test g y τ t) ?_ (Order.Compose.small (depthTest ..))
  rw [renTest]
  exact done c

theorem Prompt.trigger (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g M τ t) 0)
    (sel : Pf Γ (stepF g τ t p) 0) (base : Pf Γ (stepF g τ t b) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) := by
  let A := inLevelF y δ
  let P := cutF y.succ τ.succ 0
  have h := (Order.Compose.cut (x:=y) (s:=δ) (z.top.ground.push A)
    (get List.mem_cons_self) (extra A lt) (extra A co) y).inlineProof (Five.inRank z.data.target z.hy)
  have v : Hit Γ (ex P) (203+2^144) :=
    ⟨h,by rw [depth_ex]; unfold P; have d := dep_cut y.succ τ.succ 0; omega⟩
  apply pad (d:=2^231+48+4000) _ (by decide)
  refine z.top.lower (η:=τ) (d:=2^231+48) (pad (regularAt co) (by decide))
    (pad lt (by decide)) (Order.Compose.small (depthTest ..)) ?_
  intro m Δ f l T K lt'
  have w := v.map l
  simp only [P,Line.rename_ex,renCut] at w
  let r := added (cutF (f y).succ (f τ).succ 0) Δ
  let j := Force.comp l r
  have a := carry j test
  rw [renTest] at a
  have u := (z.map j).inTest (Force.comp scope j) (K.map r) (carry r lt')
    a (stepCarry j sel) (stepCarry j base) w.opened.pf
  refine w.elim (p:=rename f (Order.Compose.test g y τ t)) (e:=2^231) ?_
    ((depth_rename ..).le.trans (Order.Compose.small (depthTest ..)))
  rw [Line.rename_comp,renTest]
  exact done u

attribute [local irreducible] coordinateF Order.Compose.test entry
theorem First.trigger (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 15)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g u τ t) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) (low : Pf Γ (stepF g τ t r) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) :=
  (z.prompt scope laws hp hy edge cut).trigger scope lt co test sel low

theorem First.triggerStep (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (main : Pf Γ (stepF g (f 15) t u) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g (f 15) t p) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) (low : Pf Γ (stepF g (f 15) t r) 0) :
    Pf Γ (stepF g (f 15) t y) (2^232) :=
  (z.prompt scope laws hp hy edge cut).triggerStep scope main sel low

theorem Second.trigger (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0)
    (hp : Pf Γ (.mem p (f 4)) 0) (hy : Pf Γ (.mem y (f 0)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) (low : Pf Γ (stepF g τ t r) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) :=
  (z.prompt scope laws hp hy edge cut).trigger scope lt co test sel low

theorem Second.triggerStep (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (main : Pf Γ (stepF g (f 16) t q) 0)
    (hp : Pf Γ (.mem p (f 4)) 0) (hy : Pf Γ (.mem y (f 0)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g (f 16) t p) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) (low : Pf Γ (stepF g (f 16) t r) 0) :
    Pf Γ (stepF g (f 16) t y) (2^232) :=
  (z.prompt scope laws hp hy edge cut).triggerStep scope main sel low

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondHead
section



/-! # The retained valid head of the second mix -/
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

open GraphKit.Orders (relationF dep_step)
open private Five.atHistory from Hub.ForcingCrossStep
open private Five.inRank Five.fixedLow from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem Second.oldStep (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (stepF g (f 15) u u) (2^226) := by
  let P := relationF (f 15) u u
  have a := ap (PinBuild.readCarrier (tables scope).v.carrier u).1 z.valid
  have b := Five.atHistory (Force.comp scope (Joint.push Γ P))
    (pad (extra P z.chain.middle.regular) (by decide))
    (pad (extra P z.chain.middle.history) (by decide)) (x:=u) (y:=u)
    (get List.mem_cons_self)
  exact pad (b.inlineProof a) (by decide)

theorem headSub (cut : Pf Γ (cutF q η u) 0) : Pf Γ (sub u q) 256 := by
  have a := (Hit.mk cut (Order.Compose.small (dep_cut ..))).fresh.left.start.left
  exact pad ((done a.pf).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem belowAt (k : Ground Γ) (hist : Pf Γ (Order.history g δ) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem η τ) 0) (nu : Pf Γ (inLevelF u η) 203)
    (sub₀ : Pf Γ (sub u q) 256) (cut : Hit Γ (cutF q τ a) 24)
    (r : Pf Γ (tripleF g τ t a) 24) : Pf Γ (stepF g τ t u) (2^121) := by
  have s : Pf Γ (stepF g τ t a) 64 := pad ((Joint.historyRow hist lt t a).left.ap r).pf
    (by decide)
  have o := ordOfReg (regularAt co)
  have rank := Order.Compose.mono k o (Decide.NameChild.existsLevel (unpack s).left.pf) later nu
  have c := Five.fixedLow k (pad o (by decide)) rank
  let R := cutF u τ u
  have l := Joint.cutSub (extra R sub₀)
    (a:=u) ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩ (cut.under R)
  have v := Joint.shrink (extra R s) l (pad (extra R rank) (by decide))
  exact pad (v.inlineProof c) (by decide)

/-- At a later coordinate the earlier cut of q is its own restriction.
Only the test on q and the validity of u are needed. -/
theorem Second.belowHead (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) (later : Pf Γ (.mem (f 15) τ) 0) :
    Pf Γ (stepF g τ t u) (2^124) := by
  let P := andF (cutF q.succ τ.succ 0) (tripleF g.succ τ.succ t.succ 0)
  have j := added P Γ
  have w := z.map j
  have s : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  have c := carry j co
  rw [renCoord] at c
  have a := belowAt w.chain.top.ground w.chain.top.history (carry j lt) c
    (carry j later) (Five.inRank (tables (Force.comp scope j)).v.carrier w.valid)
    (headSub w.last) s.opened.left (t:=t.succ) s.opened.right.pf
  apply pad (d:=max 0 (2^121)+48) _ (by decide)
  refine s.elim (e:=2^121) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done a

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondOld
section


/-! # Earlier tests of a mix need only the old condition -/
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

variable {x' : Fin n}

theorem Second.bounds (z : Second Γ f g X U V h u q)
    (laws : Joint.Ordinals.Inputs Γ) (hq : Hit Γ (raw q) 72)
    (old : Pf Γ (stepF g (f 15) u u) 0) : Joint.Bounds Γ q u (f 15) := by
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
theorem Second.early (z : Second Γ f g X U V h u q)
    (b : Joint.Bounds Γ q u (f 15)) (old : Pf Γ (stepF g (f 15) u u) 0)
    (early : Pf Γ (.mem τ (f 15)) 0) (co : Pf Γ (coordinateF τ) 0)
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

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondOld

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate
section


/-! # Outside the old head every firing comes from a fresh row -/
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

private theorem lateRow (E : EqEnv Γ) (h : Pf Γ (spec M V H B D η e) 0)
    (lim : Joint.Bounds Γ M H η) (co : Pf Γ (coordinateF τ) 0)
    (notEarly : Pf Γ (Force.N (.mem τ η)) 0)
    (w₀ : Pf Γ (.mem w M) 24) (r : Pf Γ (rowF w τ i x b) 24)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y a, Guard Δ (j B) (j D) (j η) (j e) (j w) p y (j τ) (j i) (j x) a (j b) 12500 →
        Pf Δ (rename j Q) d) : Pf Γ Q (d+2^155+400) := by
  let P := fresh B D η e w
  let R := HF.Formula.mem w H
  have no : Pf (R :: Γ) .bot (2^155+1) :=
    ap (extra R notEarly) (lim.late (Joint.push Γ R) w τ i x b
      (extra R co) (get List.mem_cons_self) (extra R r))
  have new : Pf (P :: Γ) Q (d+339) := by
    refine withFresh (B:=B) (D:=D) (η:=η) (e:=e) (w:=w)
      (get List.mem_cons_self) sz ?_
    intro m Δ f v p y τ' i' x' a b' data
    have j := Force.comp (Joint.push Γ P) v
    exact use j p y a (data.atTrigger (E.map j) (carry j r))
  have u : Hit Γ (orF (.mem w H) P) (max 26 24+25) := read h w₀
  exact pad (Graph.casesOr u sz (Greatest.Permutation.Switch.fromFalse no sz) new)
    (by omega)

theorem Second.openActive (z : Second Γ f g X U V h u q)
    (bounds : Joint.Bounds Γ q u (f 15)) (lt : Pf Γ (.mem τ (f 16)) 0)
    (co : Pf Γ (coordinateF τ) 0) (late : Pf Γ (Force.N (.mem τ (f 15))) 0)
    (hit : Pf Γ (fires g q τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ p y,
      Active Δ (j g) (j (f 4)) (j (f 0)) (j (f 15)) (j (f 10)) (j τ) (j t) (j i) (j x) p y →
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
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondMatch
section



/-! # Compare the two contributing images in the final mix -/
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

open private Prepared.Bearing.matrixDepth from Hub.ForcingPinnedTest
open private Given Given.mk Given.split Given.pf Given.size Given.left Given.right
  from Hub.CodeEquationForward
open private Five.gaps from Hub.CodeSiteChooseFire
variable {x' p' y' : Fin n}

private theorem lastArrow (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (entry (f 10) (f 14) (f 16)) 512 := by
  have a := Given.mk (graphFacts scope).2
    ((depth_rename (graphMap f) Prepared.Bearing.matrix).le.trans
      (Prepared.Bearing.matrixDepth.trans (by decide)))
  have c := Given.right (Given.split (Given.right (Given.split a)))
  have r := Given.left (Given.split c)
  exact pad (Given.pf (Given.right (Given.split (Given.right (Given.split r))))) (by decide)

/-- The remaining local test need not know how the two selected firings arose. -/
def LastTest (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ → Joint.Ordinals.Inputs Γ →
    ∀ g X U V h u q, Second Γ f g X U V h u q → ∀ τ t,
    Pf Γ (.mem τ (f 16)) 0 → Pf Γ (coordinateF τ) 0 →
    Pf Γ (Order.Compose.test g q τ t) 0 →
    ∀ y y' l z,
    Winning Γ g (f 4) (f 0) (f 10) (f 14) (f 16) (f 15) τ t y y' l z →
    Pf Γ (Order.Compose.test g z τ t) (2^245)

private theorem Second.compare (a : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (test : LastTest Ω)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Active Γ g (f 4) (f 0) (f 15) (f 10) τ t i x p y)
    (r : Active Γ g (f 4) (f 0) (f 15) (f 10) τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140+2^232) := by
  have m := tables scope
  have c := (PinBuild.threeCuts laws.ground (graphFacts scope).1 m).1
  have sm := (Five.gaps (j:=graphMap f) (graphFacts scope).1).2
  refine withMeet scope a.chain.top m.a m.b c.big (pad sm (by decide)) (lastArrow scope)
    lt co l r (of_decide_eq_true rfl) ?_
  intro m Δ j e l₀ z win
  have u := carry e co
  have v := carry e hit
  rw [renCoord] at u
  rw [renTest] at v
  have w := test (Force.comp scope e) (laws.map e) _ _ _ _ _ _ _ (a.map e)
    _ _ (carry e lt) u v _ _ _ _ win
  have s : MeetTest Δ (j g) (j (f 16)) (j τ) (j t) (j y) (j y') z := ⟨win.left,win.right,w⟩
  exact s.same (carry e lt) u (l.map e) (r.map e)

theorem Second.late (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (test : LastTest Ω)
    (bounds : Joint.Bounds Γ q u (f 15))
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (late : Pf Γ (Force.N (.mem τ (f 15))) 0)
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
  exact (z.map e).compare (Force.comp scope e) (laws.map e) test
    (carry e lt) c h (a.map v') b

theorem meetsSecondOfLastTest (test : LastTest Ω) : MeetsSecond Ω := by
  intro n Γ f i laws ready paid g X U V h u q z τ t lt co hit j x x' l r
  let P := raw q
  let R := stepF g (f 15) u u
  let E := HF.Formula.mem τ (f 15)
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
  have late := (z.map v).late (Force.comp i v) (laws.map v) test (b.map ri)
    (τ:=τ) (t:=t) (i:=j) (x:=x) (x':=x') (carry v lt)
    (extra L (extra R (extra P co))) (get List.mem_cons_self)
    (extra L (extra R (extra P hit))) (extra L (extra R (extra P l))) (extra L (extra R (extra P r)))
  have a := Joint.byStage (Γ:=R :: P :: Γ) (t:=τ) (a:=f 15)
    (P:=.eq x x') (of_decide_eq_true rfl) early late
  exact pad ((a.inlineProof (extra P (z.oldStep i))).inlineProof hq.pf) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetFixed
section


/-! The earlier cutoff of a common selector is fixed by the graph.
It is simultaneously the cutoff of the image and a set of rows
below which the current test still lies. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Hub.CodeSiteChooseFire
open private Five.Arrows.fixed Five.fixes
  from Hub.CodeSiteChooseFire
open private Five.moveCut from Hub.CodeSiteChooseFire

private theorem stable (E : Pf Γ (Five.fixes e H) 512)
    (m : Pf Γ (.mem a H) (2^100+64)) : Pf Γ (entry e a a) (2^100+65) := by
  have z : Hit Γ (Five.fixes e H) 512 := ⟨E,of_decide_eq_true rfl⟩
  have b : Hit Γ ((HF.Formula.mem a H).imp (entry e a a)) 514 := z.atSlot a
  exact (b.ap m).pf

private theorem cutOfFixed (E : Registry Γ e) (stage : Pf Γ (entry e s η) 512)
    (ea : Pf Γ (entry e a a) (2^100+65)) (lz : Pf Γ (entry e l z) 0)
    (cut : Pf Γ (cutF l s a) 0) : Pf Γ (cutF z η a) (2^101) := by
  let A := entry e a a
  have j := Joint.push Γ A
  have p := Five.moveCut (e:=e) (t:=s) (u:=η) (p:=l) (y:=z) (a:=a) (c:=a)
    (E.map j) (extra A stage) (extra A lz) (get List.mem_cons_self) (extra A cut)
  exact pad (p.inlineProof ea) (by decide)


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerEntry
section



/-! # From order-table entries to a mixed comparison and back

Membership of the image is recovered using the diagonal entry of the
source order. Consequently the final trigger has exactly its advertised
seven premises, with no extra side condition on the image. -/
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
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Hub.CodeSiteChooseFire
open private Five.currentPair from Hub.CodeSiteChooseFire

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

open private Five.atHistory from Hub.ForcingCrossStep
open private Order.recordFits from Hub.CodeEquationForward
open GraphKit.Orders (relationF)
variable {S R : Fin n}

private theorem inTarget (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (hp : Pf Γ (.mem p B) 0) (edge : Pf Γ (entry (f 10) p y) 0) :
    Pf Γ (.mem y D) (2^161) := by
  have u := ap (readCarrier src.carrier p).1 hp
  have v := Five.writeOrder scope src.order u u
  have w := transportOrder scope src dst sd edge (pad edge (by decide)) (pad v (by decide))
  let P := entry S y y
  have h := Five.liveRight (x:=y) (y:=y) (w:=S) (((groundAt Ω).map scope).equality.push P)
    (extra P dst.carrier) (extra P dst.order) (get List.mem_cons_self)
  exact pad (h.inlineProof w) (by decide)

private theorem readEdge (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (m : Pf Γ (entry S t y) 0) : Pf Γ (stepF g δ t y) (2^231) := by
  let P := relationF δ t y
  have i := Joint.push Γ P
  have h := Five.atHistory (x:=t) (y:=y) (Force.comp scope i)
    (pad (extra P top.regular) (by decide)) (pad (extra P top.history) (by decide))
    (get List.mem_cons_self)
  exact pad (h.inlineProof (Five.readOrder scope dst.order m)) (by decide)

private theorem writeEdge (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (hy : Pf Γ (.mem y D) (2^161)) (step : Pf Γ (stepF g δ t y) (2^234)) :
    Pf Γ (entry S t y) (2^235) := by
  have v := Order.introduce (top.history.andI step (Order.recordFits g δ t y))
  have q := ap (readCarrier dst.carrier y).1 hy
  exact pad (Five.writeOrder scope dst.order v (pad q (by decide))) (by decide)

private theorem atTrigger (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (hp : Pf Γ (.mem p B) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (tm : Pf Γ (entry S t M) 0) (tp : Pf Γ (entry S t p) 0) (tb : Pf Γ (entry S t b) 0)
    (ask : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem y D) 0 →
      Pf Δ (stepF g δ t M) 0 → Pf Δ (stepF g δ t p) 0 → Pf Δ (stepF g δ t b) 0 →
      Pf Δ (stepF g δ t y) (2^232)) : Pf Γ (entry S t y) (2^235) := by
  let A := HF.Formula.mem y D
  let H := stepF g δ t M
  let J := stepF g δ t p
  let L := stepF g δ t b
  let i := Force.comp (Joint.push Γ A)
    (Force.comp (Joint.push _ H) (Force.comp (Joint.push _ J) (Joint.push _ L)))
  have h := ask i (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have hy := inTarget scope src dst sd hp edge
  have a := h.inlineProof (extra J (extra H (extra A (readEdge scope top dst tb))))
  have c := a.inlineProof (extra H (extra A (readEdge scope top dst tp)))
  have j := (c.inlineProof (extra A (readEdge scope top dst tm))).inlineProof hy
  exact writeEdge scope top dst hy (pad j (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkStamp
section






/-! An internal master statement at a single common history. All its quantifiers are first-order. -/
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


open GraphKit.Orders (regularF limitStage)
variable {s A : Fin n} {π : Fin 19 → Fin n}

def promiseF (B D e g s q : Fin n) : HF.Formula n :=
  .all (.all (.all
    (.imp (.mem 2 B.succ.succ.succ) <|
     .imp (.mem 1 D.succ.succ.succ) <|
     .imp (entry e.succ.succ.succ 2 1) <|
     .imp (stepF g.succ.succ.succ s.succ.succ.succ 0 q.succ.succ.succ) <|
     .imp (stepF g.succ.succ.succ s.succ.succ.succ 0 2)
       (stepF g.succ.succ.succ s.succ.succ.succ 0 1))))

theorem promiseSize (B D e g s q : Fin n) : depth (promiseF B D e g s q) ≤ 430 := by
  have x : depth (entry e.succ.succ.succ 2 1) = 24 := rfl
  have a := dep_step g.succ.succ.succ s.succ.succ.succ 0 q.succ.succ.succ
  have b := dep_step g.succ.succ.succ s.succ.succ.succ 0 2
  have c := dep_step g.succ.succ.succ s.succ.succ.succ 0 1
  simp only [promiseF,depth]
  omega

theorem promiseMap (f : Fin n → Fin m) (B D e g s q : Fin n) :
    rename f (promiseF B D e g s q) =
    promiseF (f B) (f D) (f e) (f g) (f s) (f q) := by
  simp only [promiseF,rename,Order.renameEntry,renameStep]
  rfl

theorem promiseClose (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
    Force.extend j Γ Δ → ∀ p y t, Pf Δ (.mem p (j B)) 0 → Pf Δ (.mem y (j D)) 0 →
    Pf Δ (entry (j e) p y) 0 → Pf Δ (stepF (j g) (j s) t (j q)) 0 →
    Pf Δ (stepF (j g) (j s) t p) 0 → Pf Δ (stepF (j g) (j s) t y) d) :
    Pf Γ (promiseF B D e g s q) (d+22) := by
  suffices v : Goal Γ (promiseF B D e g s q) (d+22) from v (promiseSize ..)
  unfold promiseF
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply body (j:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p r
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem r)))))))

theorem promiseApply (pr : Pf Γ (promiseF B D e g s q) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0)
    (edge : Pf Γ (entry e p y) 0) (main : Pf Γ (stepF g s t q) 0)
    (sel : Pf Γ (stepF g s t p) 0) : Pf Γ (stepF g s t y) 11 := by
  have a := (Hit.mk pr (promiseSize ..))
  unfold promiseF at a
  have b := a.atSlot p
  simp only [rename,Order.renameEntry,renameStep] at b
  have c := b.atSlot y
  simp only [rename,Order.renameEntry,renameStep] at c
  have r := c.atSlot t
  simp only [rename,Order.renameEntry,renameStep] at r
  exact (((((r.ap hp).ap hy).ap edge).ap main).ap sel).pf

/-- The local labelling π has the old stencil for just one square.
Its addresses are independent of the ambient graph positions in f. -/
structure Interval (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (e : Fin n) : Prop where
  source : CutData Γ (π 8) (π 4) (π 12) (π 14)
  target : CutData Γ (π 2) (π 0) (π 15) (π 16)
  src : Five.Table Γ (π 4) (π 5) (π 14)
  dst : Five.Table Γ (π 0) (π 1) (π 16)
  low : Pf Γ (entry e (π 12) (π 15)) 512
  sourceCuts : Pin.Cuts Γ (π 12)
  targetCuts : Pin.Cuts Γ (π 15)
  high : Pf Γ (entry e (π 14) (π 16)) 512
  gap : Pf Γ (.mem (π 14) (π 15)) 566
  less : Pf Γ (.mem (π 12) (π 15)) 566
  limit : Pf Γ (rename (fun _ => π 15) limitStage) 512

private theorem carriedCut {j : Fin n → Fin m} {l : Fin n} (a : Pin.Cuts Γ l)
    (i : Force.extend j Γ Δ) : Pin.Cuts Δ (j l) := by
  intro k Ξ p h x
  exact a (Force.comp i h) x

private theorem carriedLevel {j : Fin n → Fin m} {l : Fin n} {P : HF.Formula 1}
    (a : Pf Γ (rename (fun _ => l) P) 512) (i : Force.extend j Γ Δ) :
    Pf Δ (rename (fun _ => j l) P) 512 := by
  have y := carry i a
  rw [Line.rename_comp] at y
  exact y

private theorem carriedEdge {j : Fin n → Fin m} {l r : Fin n} (a : Pf Γ (entry e l r) 512)
    (i : Force.extend j Γ Δ) : Pf Δ (entry (j e) (j l) (j r)) 512 := by
  have lo := carry i a
  rw [Order.renameEntry] at lo
  exact lo

set_option maxHeartbeats 250000 in
theorem Interval.map {j : Fin n → Fin m} (z : Interval Γ π e)
    (i : Force.extend j Γ Δ) : Interval Δ (j ∘ π) (j e) := by
  have l := carriedLevel (P:=limitStage) (l:=π 15) z.limit i
  have a := moveTable i z.src
  have b := moveTable i z.dst
  have lo := carriedEdge z.low i
  have hi := carriedEdge z.high i
  have u := z.source.map i
  have v := z.target.map i
  have si : Pin.Cuts Δ (j (π 12)) := carriedCut (l:=π 12) z.sourceCuts i
  have ti : Pin.Cuts Δ (j (π 15)) := carriedCut (l:=π 15) z.targetCuts i
  have ga := carry i z.gap
  have le := carry i z.less
  constructor
  · exact u
  · exact v
  · exact a
  · exact b
  · exact lo
  · exact si
  · exact ti
  · exact hi
  · exact ga
  · exact le
  · exact l

structure PairStage (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (g U V : Fin n) : Prop where
  middle : Stage Γ g (π 15) U
  top : Stage Γ g (π 16) V
  last : Pf Γ (.mem (π 15) (π 16)) 0

theorem PairStage.map {j : Fin n → Fin m} (z : PairStage Γ π g U V)
    (i : Force.extend j Γ Δ) : PairStage Δ (j ∘ π) (j g) (j U) (j V) :=
  ⟨z.middle.map i,z.top.map i,carry i z.last⟩

structure Walk (Γ : List (HF.Formula n)) (π : Fin 19 → Fin n) (e g U V u q : Fin n) : Prop where
  data : Interval Γ π e
  chain : PairStage Γ π g U V
  valid : Pf Γ (.mem u (π 2)) 0
  old : Pf Γ (promiseF (π 8) (π 2) e g (π 15) u) 0
  next : Pf Γ (Mixing.spec q V u (π 4) (π 0) (π 15) e) 0
  last : Pf Γ (cutF q (π 15) u) 0

theorem Walk.map {j : Fin n → Fin m} (z : Walk Γ π e g U V u q)
    (i : Force.extend j Γ Δ) :
    Walk Δ (j ∘ π) (j e) (j g) (j U) (j V) (j u) (j q) := by
  have a := carry i z.old
  have b := carry i z.next
  have c := carry i z.last
  rw [promiseMap] at a
  rw [specMap] at b
  rw [renCut] at c
  exact ⟨z.data.map i,z.chain.map i,carry i z.valid,a,b,c⟩


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkStamp
