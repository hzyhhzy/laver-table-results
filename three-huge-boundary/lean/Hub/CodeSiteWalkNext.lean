import Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkPath

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkNext
section


/-! A full mixed successor, with its master statement made available locally for the next successor. -/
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


open private Five.inRank from Hub.CodeSiteChooseFire
variable {a₀ : Fin 17 → Fin n} {r₀ : Fin 8 → Fin n} {π : Fin 19 → Fin n}

theorem advance (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Interval Γ π (f 10) ∧ PairStage Γ π g U V)
    (live : Pf Γ (.mem u (π 2)) 0)
    (pr : Pf Γ (promiseF (π 8) (π 2) (f 10) g (π 15) u) 0)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ q, Pf Δ (.mem q (j (π 0))) 0 →
      Pf Δ (promiseF (j (π 4)) (j (π 0)) (j (f 10)) (j g) (j (π 16)) q) 0 →
      Pf Δ (cutF q (j (π 15)) (j u)) 0 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^250) := by
  have r := Five.inRank z.1.target.left live
  apply pad (d:=2^249+37+(2^238+22+d)+2^158) _ (by omega)
  refine z.2.middle.mix (d:=2^249+37+(2^238+22+d)) z.2.top k a z.2.last (pad r (by decide))
    (π 4) (π 0) (f 10) sz ?_
  intro m Δ j v q spec cut
  have old := carry v pr
  rw [promiseMap] at old
  have w : Walk Δ (j ∘ π) (j (f 10)) (j g) (j U) (j V) (j u) q :=
    ⟨z.1.map v,z.2.map v,carry v live,old,spec,cut⟩
  let A := HF.Formula.mem q (j (π 0))
  let B := promiseF (j (π 4)) (j (π 0)) (j (f 10)) (j g) (j (π 16)) q
  have e := Force.comp i v
  have active := Walk.live (π:=j ∘ π) (f:=j ∘ f) w e (k.map v) (a.map v) (c.map v)
  have fresh := Walk.fresh (π:=j ∘ π) (f:=j ∘ f) w e (k.map v)
  have s := Force.comp (Joint.push Δ A) (Joint.push _ B)
  have h := use (Force.comp v s) q (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra B (extra A cut))
  exact (h.inlineProof (extra A fresh)).inlineProof active

theorem firstMaster (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Ready Γ rules) (z : Path Γ f a₀ r₀) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ u, Pf Δ (.mem u (j (a₀ 7))) 0 →
      Pf Δ (promiseF (j (a₀ 3)) (j (a₀ 7)) (j (f 10)) (j (r₀ 0)) (j (a₀ 0)) u) 0 →
      Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^250) := by
  let P := empty (0 : Fin (n+1))
  let l := added P Γ
  have v : Hit Γ (ex P) 0 := ⟨vacant a,of_decide_eq_true rfl⟩
  let Δ := P :: Γ.map (rename Fin.succ)
  have q := z.map l
  have c := vacantValid q.l q.aux.lambda.carrier (H:=0) v.opened.pf
  have p := bottomPromise (Force.comp i l) q.aux.bottom.carrier
    (a₀ 7).succ (r₀ 0).succ (a₀ 0).succ 0
  let A := HF.Formula.mem 0 (a₀ 7).succ
  let B := promiseF (a₀ 3).succ (a₀ 7).succ (f 10).succ (r₀ 0).succ (a₀ 0).succ 0
  have s := Force.comp (Joint.push Δ A) (Joint.push _ B)
  have h := use (Force.comp l s) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (h.inlineProof (extra A p)).inlineProof c
  exact pad (v.elim (p:=Q) (done t) sz) (by omega)

theorem concludeAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (z : Path Γ f a₀ r₀)
    (old : Pf Γ (promiseF (f 8) (f 2) (f 10) (r₀ 0) (f 15) u) 0)
    (live : Pf Γ (.mem q (f 0)) 0)
    (pr : Pf Γ (promiseF (f 4) (f 0) (f 10) (r₀ 0) (f 16) q) 0)
    (cut : Pf Γ (cutF q (f 15) u) 0) : Pf Γ (target f) (2^239) := by
  have a := tables i
  have w := (z.fourth i).1
  have l := exposePromise i z.high.middle a.u a.v w.low old
  have r := exposePromise i z.high.top a.a a.b w.high pr
  have p : Pf Γ (rename (slots f u q) Four) (2^235+94) := by
    have sm : depth (rename (slots f u q) Four) ≤ 430 :=
      (depth_rename ..).le.trans (fourDepth.trans (by decide))
    suffices t : Goal Γ (rename (slots f u q) Four) (2^235+94) from t sm
    simp only [Four,Pin.test,Line.rename_and,rename,renCut,Line.rename_comp,Q5Bounds.Choice.SetForcing.Atomic.mapFive]
    have t := (done live).leftRight ((done cut).leftRight ((done l).leftRight (done r)))
    exact t
  have j := closeBlock (r:=19) (m:=2) (u:=Four) (f:=slots f u q)
    p (fits (by rw [telescopeDepth]; have h := fourDepth; omega))
  have e : slots f u q ∘ shiftSlots 19 2 = f := funext fun _ => rfl
  rw [e] at j
  exact pad j (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkFinish
section


/-! Four applications of one transfer law produce the two desired pins in the concrete choice context. -/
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


variable {a₀ : Fin 17 → Fin n} {r₀ : Fin 8 → Fin n}
open private renameId from Hub.CodeSetBlock

private theorem phase4 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (f 2)) 0)
    (pr : Pf Γ (promiseF (f 8) (f 2) (f 10) (r₀ 0) (f 15) u) 0) :
    Pf Γ (target f) (2^239+1*2^250) := by
  refine advance (d:=2^239) i k a c (z.fourth i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]

  have prev := carry v pr
  rw [promiseMap] at prev
  exact concludeAt (Force.comp i v) (z.map v) prev good promise cut

private theorem phase3 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (f 6)) 0)
    (pr : Pf Γ (promiseF (a₀ 13) (f 6) (f 10) (r₀ 0) (f 13) u) 0) :
    Pf Γ (target f) (2^239+2*2^250) := by
  refine advance (d:=2^239+1*2^250) i k a c (z.third i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase4 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phaseUpper (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 15)) 0)
    (pr : Pf Γ (promiseF (a₀ 9) (a₀ 15) (f 10) (r₀ 0) (a₀ 12) u) 0) :
    Pf Γ (target f) (2^239+3*2^250) := by
  refine advance (d:=2^239+2*2^250) i k a c (z.upper i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase3 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phaseMid (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 13)) 0)
    (pr : Pf Γ (promiseF (a₀ 7) (a₀ 13) (f 10) (r₀ 0) (a₀ 11) u) 0) :
    Pf Γ (target f) (2^239+4*2^250) := by
  refine advance (d:=2^239+3*2^250) i k a c (z.mid) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phaseUpper (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phase2 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 9)) 0)
    (pr : Pf Γ (promiseF (a₀ 5) (a₀ 9) (f 10) (r₀ 0) (a₀ 2) u) 0) :
    Pf Γ (target f) (2^239+5*2^250) := by
  refine advance (d:=2^239+4*2^250) i k a c (z.second i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phaseMid (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

private theorem phase1 (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules)
    (z : Path Γ f a₀ r₀) (live : Pf Γ (.mem u (a₀ 7)) 0)
    (pr : Pf Γ (promiseF (a₀ 3) (a₀ 7) (f 10) (r₀ 0) (a₀ 0) u) 0) :
    Pf Γ (target f) (2^239+6*2^250) := by
  refine advance (d:=2^239+5*2^250) i k a c (z.first i) live pr (targetDepth f) ?_
  intro m Δ j v q good promise cut
  rw [target,Line.rename_comp]
  exact phase2 (Force.comp i v) (k.map v) (a.map v) (c.map v) (z.map v) good promise

theorem buildAll (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Joint.Ordinals.Inputs Γ) (a : Ready Γ rules) (c : Ready Γ Collect.rules) :
    Pf Γ (target f) (2^253-3307) := by
  apply pad (d:=2^239+6*2^250+2^250+2^229) _ (by decide)
  refine withPath (d:=2^239+6*2^250+2^250) i a (targetDepth f) ?_
  intro m Δ j v a₀ r₀ z
  rw [target,Line.rename_comp]
  refine firstMaster (d:=2^239+6*2^250) (Force.comp i v) (a.map v) z
    (targetDepth (j ∘ f)) ?_
  intro m' Δ' j' v' u live pr
  rw [Line.rename_comp]
  have l := Force.comp v v'
  have ext := Force.comp i l
  exact phase1 ext (k.map l) (a.map l) (c.map l) (z.map v') live pr

open Search.Reflection.Operation.Forward.Joint
open private registeredClosed ordinalRule from Hub.CodeSiteSeedImage

private theorem retained {p : HF.Formula 1} (h : p ∈ Ω) :
    p ∈ Five.initial (Lookup.seedSelected [] Ω) := by
  apply keptInitial
  exact List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))

attribute [local irreducible] context setupTheory Four

/-- In the actual selected site, the local obligations for the six
concrete mixtures suffice. No condition or history is given externally. -/
theorem assemble (paid : ∀ r ∈ rules ++ Collect.rules, closedAtInput r.sentence ∈ Ω) :
    Pf (context (Lookup.target (Lookup.seedSelected [] Ω))) (telescope 19 2 Four)
      (2^253-3307) := by
  let Ξ := Five.initial (Lookup.seedSelected [] Ω)
  let Δ := context (setupTheory Ξ)
  have i : Force.extend id Δ Δ := fun p h => by rw [renameId]; exact h
  have left := ordinalRule (r:=GroundRules.left) Ω (.tail _ List.mem_cons_self)
  have right := ordinalRule (r:=GroundRules.right) Ω (.tail _ (.tail _ List.mem_cons_self))
  have k : Order.Compose.Joint.Ordinals.Inputs Δ :=
    ⟨groundAt Ξ,registeredClosed i (setupExt _),
     registeredClosed i (setupKept left),registeredClosed i (setupKept right)⟩
  have a : Ready Δ rules :=
    fun r hr => registeredClosed i (setupKept (retained (paid r (List.mem_append_left _ hr))))
  have c : Ready Δ Collect.rules :=
    fun r hr => registeredClosed i (setupKept (retained (paid r (List.mem_append_right _ hr))))
  have h := buildAll (Ω:=Ξ) i k a c
  rw [target,renameId] at h
  exact pad h (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWalkFinish
