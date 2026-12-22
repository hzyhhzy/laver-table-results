import Hub.CodeSiteWalkSupport
import Q5Bounds.Q5.Lower.Frontend.ForcingSaddle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkBase
section


/-! A vacant first master and conversion from a retained promise to a universal pin. -/
noncomputable section
set_option maxHeartbeats 350000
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
open private Pin.acts from Hub.ForcingMeasureRegistryMap
open private Five.inRank from Hub.CodeSiteChooseFire
open private impossible from Hub.CodeSiteChooseEmpty
open private readEdge writeEdge inTarget from Hub.CodeSiteChooseTriggerTest
variable {π : Fin 19 → Fin n} {A s S R : Fin n}

private theorem substituteStep (E : EqEnv Γ) (h : Pf Γ (.eq p y) (2^101))
    (sel : Pf Γ (stepF g τ t p) 0) : Pf Γ (stepF g τ t y) (2^103) := by
  let P : HF.Formula 4 := stepF 0 1 2 3
  have sm : depth P ≤ 430 := Order.Compose.small (dep_step ..)
  let src : Fin 4 → Fin n := Fin.cases g (three τ t p)
  let dst : Fin 4 → Fin n := Fin.cases g (three τ t y)
  have r : ∀ i, Pf Γ (.eq (src i) (dst i)) (2^101) :=
    Fin.cases (pad (E.refl g) (by decide))
      (Fin.cases (pad (E.refl τ) (by decide))
        (Fin.cases (pad (E.refl t) (by decide)) (fun _ => h)))
  have z := E.substitute P (sm.trans (by decide)) src dst r
  dsimp only [P] at z
  rw [renameStep,renameStep] at z
  exact pad (ap z sel) (by dsimp only [P] at sm; omega)

private theorem bottomFixed (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Pf Γ (Pin.carrier A (f 11)) 48)
    (hp : Pf Γ (.mem p A) 0) (edge : Pf Γ (entry (f 10) p y) 0) :
    Pf Γ (.eq p y) (2^101) := by
  have h := (graphFacts i).1
  obtain ⟨fixed,func⟩ := Pin.fixed (a:=graphMap f) h
  obtain ⟨reg,level⟩ := PinBuild.firstData (j:=graphMap f) h
  have k := (groundAt Ω).map i
  have u := k.uniformAt (PinBuild.ordinal reg)
  have m := memOfIn (x:=p) u level (Five.inRank a hp)
  let P := HF.Formula.mem p (f 17)
  have j := Pin.acts (e:=f 10) (A:=f 17) (p:=p) (y:=y) (extra P fixed)
    (extra P func) (get List.mem_cons_self) (extra P edge)
  exact pad (j.inlineProof m) (by decide)

theorem bottomPromise (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Pf Γ (Pin.carrier A (f 11)) 48) (D g τ u : Fin n) :
    Pf Γ (promiseF A D (f 10) g τ u) (2^103+22) := by
  refine promiseClose ?_
  intro m Δ j v p y t hp _ edge _ sel
  have e := Force.comp i v
  have via := carryCarrier v a
  exact substituteStep ((groundAt Ω).map e).equality
    (bottomFixed e via hp edge) sel

private theorem noFires (v : Pf Γ (empty H) 0) (hit : Pf Γ (fires g H τ t i x) 0)
    (sz : depth Q ≤ 430) : Pf Γ Q (25+10+144) := by
  refine openFiring hit sz ?_
  intro m Δ j r w b hw _ _
  have a : Hit Δ (.all (Force.N (.mem 0 (j H).succ))) 0 :=
    ⟨carry r v,of_decide_eq_true rfl⟩
  exact impossible ((a.atSlot w).ap hw).pf ((depth_rename ..).le.trans sz)

private theorem vacantCons (v : Pf Γ (empty H) 0) (g τ t : Fin n) :
    Pf Γ (consistentF g H H τ t) (2^248) := by
  let P := fires g.succ.succ H.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ H.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let u := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp (Force.comp u (Joint.push Θ P)) (added R (P :: Θ))
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := noFires (H:=H.succ.succ.succ) (g:=g.succ.succ.succ) (τ:=τ.succ.succ.succ)
    (t:=t.succ.succ.succ) (i:=2) (x:=0) (Q:=.eq 1 0) (carry k v)
    (get List.mem_cons_self) (of_decide_eq_true rfl)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g H H τ t))) (by decide)

theorem vacantValid (z : Stage Γ g τ U)
    (a : Pf Γ (Pin.carrier D τ) 48) (v : Pf Γ (empty H) 0) :
    Pf Γ (.mem H D) (2^249+37) := by
  refine z.valid a ?_
  have b := z.vacantRank v
  apply pad (d:=2^248+86) _ (by decide)
  refine Order.Compose.build (d:=2^248) (pad b (by decide))
    (pad b (by decide)) (pad (emptyRaw v) (by decide)) ?_
  intro m Δ j k ρ t _ _ _
  exact vacantCons (H:=j H) (carry k v) (j g) ρ t

theorem exposePromise (i : Force.extend f (context (setupTheory Ω)) Γ)
    (z : Stage Γ g τ U) (src : Five.Table Γ B R s) (dst : Five.Table Γ D S τ)
    (sd : Pf Γ (entry (f 10) s τ) 512)
    (pr : Pf Γ (promiseF B D (f 10) g τ q) 0) :
    Pf Γ (Pin.test B D S (f 10) q) (2^235+22) := by
  refine Pin.close ?_
  intro m Δ j v p t y hp _ tm tp edge
  have e := Force.comp i v
  have st := z.map v
  have table := moveTable v dst
  have hy := inTarget e (moveTable v src) table (carry v sd) (get hp) (get edge)
  let A := HF.Formula.mem y (j D)
  let H := stepF (j g) (j τ) t (j q)
  let J := stepF (j g) (j τ) t p
  let k := Force.comp (Joint.push Δ A) (Force.comp (Joint.push _ H) (Joint.push _ J))
  have w := carry v pr
  rw [promiseMap] at w
  have r := promiseApply (p:=p) (y:=y) (t:=t) (extra J (extra H (extra A w)))
    (carry k (get hp)) (get (.tail _ (.tail _ List.mem_cons_self))) (carry k (get edge))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a := r.inlineProof (extra H (extra A (readEdge e st table (get tp))))
  have b := (a.inlineProof (extra A (readEdge e st table (get tm)))).inlineProof hy
  exact writeEdge e st table hy (pad b (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkOrder
section



/-! Open the four additional carrier-order pairs locally. The route has no extra free parameters. -/
noncomputable section
set_option maxHeartbeats 350000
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


open Source.Forcing Source.Forcing.Realize
open GraphKit.Orders (regularF limitStage)
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private Five.table from Hub.ForcingRetainedOrder
open private HeadSite.bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private renameId from Hub.CodeSetBlock
variable {s : Fin n}

def orderAtF (s : Fin n) := ex (ex (rename (three 0 1 s.succ.succ) orderBody))

private theorem stagePieces (h : Pf Γ (stageAt s) 192) :
    Pf Γ (rename (fun _ => s) limitStage) 512 ∧ Pf Γ (orderAtF s) 512 := by
  let f : Fin 1 → Fin n := fun _ => s
  have v : Given Γ (rename f dcStage) 192 := Given.mk h
    ((depth_rename ..).le.trans (Critical.stageDepth.trans (by decide)))
  have g := Given.left (Given.split (Given.right (Given.split v)))
  change Given Γ (rename f (andF limitStage (ex (ex orderBody)))) _ at g
  have p := Given.pf (Given.left (Given.split g))
  have q := Given.pf (Given.right (Given.split g))
  rw [Line.rename_ex,Line.rename_ex] at q
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 s.succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [eq] at q
  exact ⟨pad p (by decide),pad q (by decide)⟩

private theorem moveOrder {j : Fin n → Fin m} (v : Force.extend j Γ Δ)
    (h : Pf Γ (orderAtF s) 512) : Pf Δ (orderAtF (j s)) 512 := by
  have w := carry v h
  simp only [orderAtF,Line.rename_ex,Line.rename_comp,SetArithmetic.three_map] at w
  exact w

private theorem withOrder (t : Pf Γ (orderAtF s) 512) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ A R, Five.Table Δ A R (j s) → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+1024) := by
  let u := rename (three 0 1 s.succ.succ) orderBody
  have sm : depth (telescope n 2 u) ≤ 556 := by
    rw [telescopeDepth,show depth u = depth orderBody from depth_rename _ _]
    exact Nat.add_le_add_right HeadSite.bounds.1 _
  have idExt : Force.extend id (Five.add Γ s) (Five.add Γ s) := by
    intro p i
    rw [renameId]
    exact i
  have a := body (Five.into Γ s) 0 1 (Five.table (Δ:=Γ) s idExt)
  exact pad (openBlock (n:=n) (m:=2) (u:=u) (v:=Q) t a
    (by rw [price]; unfold Force.K; omega) (by rw [price]; unfold Force.K; omega)) (by omega)

theorem withAux (i : Force.extend f (context (setupTheory Ω)) Γ)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l z y t w, Saddle Δ (graphMap (j ∘ f)) l z y t w → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2048) := by
  let P := Force.N Q
  have j := Joint.push Γ P
  have t := (graphFacts (Force.comp i j)).2
  have no : Pf (P :: Γ) .bot (max d 0 + 1 + 1024) := by
    refine withSaddle (j:=graphMap f) (d:=max d 0 + 1) (pad t (by decide)) ?_
    intro m Δ k w l z y τ b h
    have v := body (Force.comp j w) l z y τ b h
    have q := carry w (get (u:=P) (d:=0) List.mem_cons_self)
    change Pf Δ ((rename k Q).imp .bot) 0 at q
    exact pad (ap q v) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Force.K,P,depth]
  omega

def extSlots (l z y A R B S C T D W t w E U G V : Fin n) (k : Fin 17) : Fin n :=
  match k.val with
  | 0 => l | 1 => z | 2 => y | 3 => A | 4 => R | 5 => B | 6 => S
  | 7 => C | 8 => T | 9 => D | 10 => W
  | 11 => t | 12 => w | 13 => E | 14 => U | 15 => G | _ => V

structure Aux (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (a : Fin 17 → Fin n) : Prop where
  saddle : Saddle Γ (graphMap f) (a 0) (a 1) (a 2) (a 11) (a 12)
  bottom : Five.Table Γ (a 3) (a 4) (f 11)
  next : Five.Table Γ (a 5) (a 6) (a 1)
  lambda : Five.Table Γ (a 7) (a 8) (a 0)
  image : Five.Table Γ (a 9) (a 10) (a 2)
  tau : Five.Table Γ (a 13) (a 14) (a 11)
  side : Five.Table Γ (a 15) (a 16) (a 12)

variable {a₀ : Fin 17 → Fin n}
theorem Aux.map {j : Fin n → Fin m} (z : Aux Γ f a₀)
    (i : Force.extend j Γ Δ) : Aux Δ (j ∘ f) (j ∘ a₀) :=
  ⟨z.saddle.map i,moveTable (j:=j) i z.bottom,moveTable (j:=j) i z.next,moveTable (j:=j) i z.lambda,
    moveTable (j:=j) i z.image,moveTable (j:=j) i z.tau,moveTable (j:=j) i z.side⟩

theorem withAuxTables (i : Force.extend f (context (setupTheory Ω)) Γ)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ a₀, Aux Δ (j ∘ f) a₀ → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+8192) := by
  refine withAux (d:=d+6144) i sz ?_
  intro m Δ j v l z y τ ρ s
  have t := orderAt (a:=graphMap (j ∘ f)) (graphFacts (Force.comp i v)).2 1 (by decide) (by decide)
  have tiny : depth (rename j Q) ≤ 430 := (depth_rename ..).le.trans sz
  refine withOrder (d:=d+5120) (s:=j (f 11)) (pad t (by decide)) tiny ?_
  intro m₁ Δ₁ j₁ v₁ A R k
  refine withOrder (d:=d+4096) (stagePieces (s.map v₁).zs).2
    ((depth_rename ..).le.trans tiny) ?_
  intro m₂ Δ₂ j₂ v₂ B S b
  have vv := Force.comp v₁ v₂
  refine withOrder (d:=d+3072) (stagePieces (s.map vv).ls).2
    ((depth_rename ..).le.trans ((depth_rename ..).le.trans tiny)) ?_
  intro m₃ Δ₃ j₃ v₃ C T c
  have vs := Force.comp vv v₃
  refine withOrder (d:=d+2048) (stagePieces (s.map vs).ys).2 ?_ ?_
  · rw [depth_rename,depth_rename,depth_rename]; exact tiny
  intro m₄ Δ₄ j₄ v₄ D W d'
  have vt := Force.comp vs v₄
  refine withOrder (d:=d+1024) (stagePieces (s.map vt).ts).2 ?_ ?_
  · simp only [depth_rename]; exact sz
  intro m₅ Δ₅ j₅ v₅ E U e'
  have vw := Force.comp vt v₅
  refine withOrder (d:=d) (stagePieces (s.map vw).ws).2 ?_ ?_
  · simp only [depth_rename]; exact sz
  intro m₆ Δ₆ j₆ v₆ F V f'
  have q := Force.comp v₅ v₆
  have r := Force.comp v₄ q
  have u := Force.comp v₃ r
  have w := Force.comp v₂ u
  have e := Force.comp v₁ w
  simp only [Line.rename_comp]
  have ext := Force.comp v e
  let J := j₆ ∘ j₅ ∘ j₄ ∘ j₃ ∘ j₂ ∘ j₁
  have h₂ := moveTable u b
  have h₃ := moveTable r c
  have h₄ := moveTable q d'
  have h₅ := moveTable v₆ e'
  exact body ext
    (extSlots (J l) (J z) (J y)
      (j₆ (j₅ (j₄ (j₃ (j₂ A))))) (j₆ (j₅ (j₄ (j₃ (j₂ R)))))
      (j₆ (j₅ (j₄ (j₃ B)))) (j₆ (j₅ (j₄ (j₃ S)))) (j₆ (j₅ (j₄ C))) (j₆ (j₅ (j₄ T)))
      (j₆ (j₅ D)) (j₆ (j₅ W)) (J τ) (J ρ) (j₆ E) (j₆ U) F V)
    ⟨s.map e,moveTable w k,h₂,h₃,h₄,h₅,f'⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkOrder
