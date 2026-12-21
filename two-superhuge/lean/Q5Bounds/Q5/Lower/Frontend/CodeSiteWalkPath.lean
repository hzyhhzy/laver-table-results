import Hub.CodeSiteWalkBase



/-! Small and public stages on a common history. No comparison between Y and u is needed. -/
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
variable {a₀ : Fin 11 → Fin n} {r₀ : Fin 6 → Fin n}
open private stagePieces from Hub.CodeSiteWalkBase
open private limits from Hub.CodeSiteChooseEmpty
open private Five.arrows Five.Arrows Five.Arrows.second from Hub.CodeSiteChooseFire
open private lastArrow from Hub.CodeSiteChooseTriggerTest

def segment (A B R C D S lo hi m t : Fin n) (k : Fin 19) : Fin n :=
  match k.val with
  | 0 => D | 1 => S | 2 => C | 4 => B | 5 => R | 8 => A
  | 12 => lo | 14 => hi | 15 => m | _ => t

def leg₁ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 3) (a 5) (a 6) (a 7) (a 9) (a 10) (f 11) (a 1) (a 0) (a 2)

def leg₂ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 5) (a 7) (a 8) (a 9) (f 6) (f 7) (a 1) (a 0) (a 2) (f 13)

def leg₃ (f : Fin 19 → Fin n) (a : Fin 11 → Fin n) :=
  segment (a 7) (f 8) (f 9) (f 6) (f 2) (f 3) (a 0) (f 12) (f 13) (f 15)

def leg₄ (f : Fin 19 → Fin n) :=
  segment (f 8) (f 4) (f 5) (f 2) (f 0) (f 1) (f 12) (f 14) (f 15) (f 16)

structure Path (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (a : Fin 11 → Fin n)
    (r : Fin 6 → Fin n) : Prop where
  aux : Aux Γ f a
  high : Chain Γ f (r 0) (r 3) (r 4) (r 5)
  l : Stage Γ (r 0) (a 0) (r 1)
  y : Stage Γ (r 0) (a 2) (r 2)
  ly : Pf Γ (.mem (a 0) (a 2)) 0
  yt : Pf Γ (.mem (a 2) (f 13)) 0

theorem Path.map {j : Fin n → Fin m} (z : Path Γ f a₀ r₀)
    (v : Force.extend j Γ Δ) : Path Δ (j ∘ f) (j ∘ a₀) (j ∘ r₀) :=
  ⟨z.aux.map v,z.high.map v,z.l.map v,z.y.map v,carry v z.ly,carry v z.yt⟩

def rankSlots (g A B C D E : Fin n) : Fin 6 → Fin n :=
  Fin.cases g (Fin.cases A (Fin.cases B (three C D E)))

theorem withPath (i : Force.extend f (context (setupTheory Ω)) Γ)
    (r : Ready Γ rules) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ a₀ r₀, Path Δ (j ∘ f) a₀ r₀ → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^229) := by
  apply pad (d:=d+4000+4000+2^228+6144) _ (by omega)
  refine withAuxTables (d:=d+4000+4000+2^228) i sz ?_
  intro m Δ j v a₀ p
  have tiny : depth (rename j Q) ≤ 430 := (depth_rename ..).le.trans sz
  refine withChain (d:=d+4000+4000) (Force.comp i v) (r.map v) tiny ?_
  intro l Θ k w g X U V H
  have c := p.map w
  refine H.head.lower (d:=d+4000) (stageRegular c.saddle.ys)
    (pad c.saddle.yt (by decide)) ((depth_rename ..).le.trans tiny) ?_
  intro y Ξ h z Y pos yt
  have b := c.map z
  refine pos.lower (d:=d) (stageRegular b.saddle.ls)
    (pad b.saddle.ly (by decide)) ((depth_rename ..).le.trans ((depth_rename ..).le.trans tiny)) ?_
  intro t Λ q u L ls ly
  have e := Force.comp z u
  simp only [Line.rename_comp]
  have ext := Force.comp v (Force.comp w e)
  exact body ext (q ∘ h ∘ k ∘ a₀)
    (rankSlots (q (h g)) L (q Y) (q (h X)) (q (h U)) (q (h V)))
    ⟨b.map u,H.map e,ls,pos.map u,ly,carry u yt⟩

theorem Path.first (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₁ f a₀) (f 10) ∧ PairStage Γ (leg₁ f a₀) (r₀ 0) (r₀ 1) (r₀ 2) := by
  have k := z.l.ground
  have t := z.aux
  have b := t.saddle
  have h := (graphFacts i).1
  have r := PinBuild.firstData (j:=graphMap f) h
  have s := stageRegular b.zs
  have u := stageRegular b.ls
  have v := stageRegular b.ys
  have a := Order.Compose.trans (ordOfReg z.l.frame.reg) b.zl b.kz
  have l : Pin.Cuts Γ (a₀ 0) := Pin.ofRegular k u v (pad b.ly (by decide))
  exact ⟨⟨⟨k,r.1,s,pad b.kz (by decide),t.bottom.carrier,t.next.carrier⟩,
    ⟨k,u,v,pad z.ly (by decide),t.lambda.carrier,t.image.carrier⟩,
    t.next,t.image,pad b.low (by decide),(Pin.four (a:=graphMap f) k h).1,l,
    pad b.center (by decide),pad b.zl (by decide),pad a (by decide),(stagePieces b.ls).1⟩,
    z.l,z.y,z.ly⟩

theorem Path.second (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₂ f a₀) (f 10) ∧ PairStage Γ (leg₂ f a₀) (r₀ 0) (r₀ 2) (r₀ 3) := by
  have k := z.l.ground
  have t := z.aux
  have b := t.saddle
  have m := (tables i).middle
  have s := stageRegular b.zs
  have u := stageRegular b.ls
  have v := stageRegular b.ys
  have a := Order.Compose.trans (ordOfReg z.y.frame.reg) b.ly b.zl
  have hi := pad z.high.head.regular (show 0 ≤ 512 by decide)
  have l : Pin.Cuts Γ (a₀ 1) := Pin.ofRegular k s u (pad b.zl (by decide))
  have w : Pin.Cuts Γ (a₀ 2) := Pin.ofRegular k v hi (pad b.yt (by decide))
  exact ⟨⟨⟨k,s,u,pad b.zl (by decide),t.next.carrier,t.lambda.carrier⟩,
    ⟨k,v,hi,pad z.yt (by decide),t.image.carrier,m.carrier⟩,t.lambda,m,
    pad b.center (by decide),l,w,pad b.high (by decide),pad b.ly (by decide),
    pad a (by decide),(stagePieces b.ys).1⟩,z.y,z.high.head,z.yt⟩

attribute [local irreducible] GraphKit.Orders.limitStage anchor matrix Pin.carrier

theorem Path.third (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₃ f a₀) (f 10) ∧ PairStage Γ (leg₃ f a₀) (r₀ 0) (r₀ 3) (r₀ 4) := by
  have k := z.l.ground
  have b := z.aux.saddle
  have t := tables i
  have h := (graphFacts i).1
  have g := (graphFacts i).2
  have c := PinBuild.threeCuts (j:=f) k h t
  have u := stageRegular b.ls
  have a := Order.Compose.trans (ordOfReg z.high.head.frame.reg) z.yt z.ly
  have l : Pin.Cuts Γ (a₀ 0) := Pin.ofRegular k u c.1.reg (pad b.lu (by decide))
  have w : Pin.Cuts Γ (f 13) := (Pin.four (a:=graphMap f) k h).2.2.1
  have M := (limits (j:=graphMap f) h).1
  have K := Five.Arrows.second (Five.arrows (j:=graphMap f) g)
  have x := (Five.gaps (j:=graphMap f) h).1
  refine ⟨?_,⟨z.high.head,z.high.middle,z.high.first⟩⟩
  constructor
  · exact ⟨k,u,c.1.reg,pad b.lu (by decide),z.aux.lambda.carrier,t.u.carrier⟩
  · exact c.2.1
  · exact t.u
  · exact t.v
  · exact pad b.high (by decide)
  · exact l
  · exact w
  · exact K
  · exact pad x (by decide)
  · exact pad a (by decide)
  · exact M

theorem Path.fourth (z : Path Γ f a₀ r₀)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Interval Γ (leg₄ f) (f 10) ∧ PairStage Γ (leg₄ f) (r₀ 0) (r₀ 4) (r₀ 5) := by
  have k := z.l.ground
  have t := tables i
  have h := (graphFacts i).1
  have g := (graphFacts i).2
  have c := PinBuild.threeCuts (j:=f) k h t
  have a := Order.Compose.trans (ordOfReg z.high.middle.frame.reg) z.high.first
    (Five.gaps (j:=graphMap f) h).1
  have toks := Pin.four (a:=graphMap f) k h
  have sc : Pin.Cuts Γ (f 12) := toks.2.1
  have tc : Pin.Cuts Γ (f 15) := toks.2.2.2
  have M := (limits (j:=graphMap f) h).2
  have K := Five.Arrows.second (Five.arrows (j:=graphMap f) g)
  have x := (Five.gaps (j:=graphMap f) h).2
  refine ⟨?_,⟨z.high.middle,z.high.top,z.high.last⟩⟩
  constructor
  · exact c.1
  · exact c.2.2
  · exact t.a
  · exact t.b
  · exact K
  · exact sc
  · exact tc
  · exact lastArrow i
  · exact pad x (by decide)
  · exact pad a (by decide)
  · exact M

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
