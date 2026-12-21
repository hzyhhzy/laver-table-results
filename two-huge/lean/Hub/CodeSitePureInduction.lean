import Hub.CodeSitePowerShortCandidate
import Hub.CodeSetExtractInput
import Hub.ForcingHierarchyGuard
import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureInduction
section




/-! # One ground induction with four closed equality hypotheses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Foundation (reopen rule renRule)
open Foundation.Chain (onNames box twice nameProof)
open Q5Bounds.Frontend.SetProof.Order (closed eqRefl eqSymm eqTrans eqMem EqEnv)
open Line.Ground (inductionF depth_induction)

namespace Regularity

private def w₀ : Site 5 := ⟨0,1,2⟩
private def σ₀ : Fin 2 → Fin 5 := two 3 4
private theorem bound : depth Core.avoids ≤ Foundation.F := by decide
private def φ := box (box (onNames w₀ σ₀ Core.avoids))

private theorem small : depth φ ≤ 2^251 := by
  apply twice
  exact (Foundation.claimDepth ((w₀.map Fin.succ).map Fin.succ) (Fin.succ (0 : Fin 6)) 0
    (Fin.succ ∘ Fin.succ ∘ σ₀) bound).trans (by decide)

def registration := GroundRules.Rule.induct φ (by decide) small

private def facts := [registration.sentence,eqRefl,eqSymm,eqTrans,eqMem]
private def fixed := facts.map (closed 5)

private theorem seed : Pf fixed (rule w₀ σ₀ Core.avoids) Foundation.D := by
  have eqs : EqEnv fixed := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals apply List.mem_map_of_mem
    · exact .tail _ List.mem_cons_self
    · exact .tail _ (.tail _ List.mem_cons_self)
    · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
    · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have h : closed 5 registration.sentence ∈ fixed := List.mem_map_of_mem List.mem_cons_self
  apply nameProof eqs bound
  refine reopen (p:=inductionF φ) ?_ (by decide) ?_
  · rw [depth_induction]
    exact (Nat.add_le_add_right small 5).trans (by decide)
  · have r := List.mem_map_of_mem (f:=rename Fin.succ) h
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext (fun j => j.elim0)] at r
    exact r

private def slots (s : Site n) (σ : Fin 2 → Fin n) : Fin 5 → Fin n :=
  Fin.cases s.carrier (Fin.cases s.order (Fin.cases s.names σ))

private theorem good (w : Site n) (σ : Fin 2 → Fin n) : slots w σ ∘ σ₀ = σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => k.elim0) j
    rfl

theorem instanceAt (eqs : EqEnv Γ) (reg : closed n registration.sentence ∈ Γ)
    (w : Site n) (σ : Fin 2 → Fin n) :
    Pf Γ (rule w σ Core.avoids) Foundation.D := by
  have s := seed.subst (slots w σ)
  rw [renRule,good] at s
  apply s.weaken
  intro u i
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,z,rfl⟩ := List.mem_map.mp h
  rw [closed,Line.rename_comp,show slots w σ ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0
    from funext (fun j => j.elim0)]
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact reg
  · exact eqs.r
  · exact eqs.s
  · exact eqs.t
  · exact eqs.m

end Regularity

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePureRegular
section




/-! # Force the ambient law at the actual site and specialise it to the chosen rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open private basis from Hub.CodeSiteBuildRows
open Prepared.Bearing.HeadSite.Five (keptInitial)
open Order.Compose.Joint.Ordinals (headClosed)
open Regularity (registration instanceAt)

attribute [local irreducible] Force.tr

theorem ambientInduction (paid : closedAtInput registration.sentence ∈ Ω) :
    Ambient Ω Core.ambientInd := by
  intro n Γ α e U W M u
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  have reg : Order.closed n registration.sentence ∈ Γ :=
    c _ (setupKept (keptInitial (retained (.tail _ (.tail _ paid)))))
  unfold Core.ambientInd
  refine Decide.forallI (d:=Foundation.D+30) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  have reg' : Order.closed m registration.sentence ∈ Δ := by
    have r := i _ reg
    rw [Order.closed, Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun j => j.elim0)] at r
    exact r
  exact Foundation.forceInduction ((basis e).map i) (of_decide_eq_true rfl)
    (instanceAt ((u.map i).data.low.ground.equality) reg' _ _) _

theorem foundation (paid : closedAtInput registration.sentence ∈ Ω) :
    Test Ω (closedAt (PureZFCore.sentence .foundation)) :=
  Core.liftAmbient Core.foundation (by decide +kernel) (ambientInduction paid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePureRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLaws
section



/-! # Two ambient inductions at the actual forcing site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Line.Ground (inductionF depth_induction)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open Force (Pf Site tr)
open GraphKit (depth)
open Foundation.Chain (onNames box twice nameProof)
open private Line.rename_comp from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {u : HF.Formula 3} {p : Fin n}

private def w₀ : Site 5 := ⟨0,1,2⟩
private def σ₀ : Fin 2 → Fin 5 := two 3 4
private def φ (u : HF.Formula 3) := box (box (onNames w₀ σ₀ u))

private theorem small (s : depth u ≤ Foundation.F) : depth (φ u) ≤ 2^251 := by
  apply twice
  exact (Foundation.claimDepth ((w₀.map Fin.succ).map Fin.succ) (Fin.succ (0 : Fin 6)) 0
    (Fin.succ ∘ Fin.succ ∘ σ₀) s).trans (by decide)

def registration (u : HF.Formula 3) (s : depth u ≤ Foundation.F) :=
  GroundRules.Rule.induct (φ u) (by decide) (small s)

private def facts (s : depth u ≤ Foundation.F) :=
  [(registration u s).sentence,Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem]
private def fixed (s : depth u ≤ Foundation.F) := (facts s).map (closed 5)

private theorem seed (s : depth u ≤ Foundation.F) :
    Pf (fixed s) (Foundation.rule w₀ σ₀ u) Foundation.D := by
  have eqs : EqEnv (fixed s) :=
    ⟨List.get_mem (fixed s) (1 : Fin 5),List.get_mem (fixed s) (2 : Fin 5),
     List.get_mem (fixed s) (3 : Fin 5),List.get_mem (fixed s) (4 : Fin 5)⟩
  have h : closed 5 (registration u s).sentence ∈ fixed s := List.get_mem (fixed s) (0 : Fin 5)
  apply nameProof eqs s
  refine Foundation.reopen (p:=inductionF (φ u)) ?_ (by decide) ?_
  · rw [depth_induction]
    exact (Nat.add_le_add_right (small s) 5).trans (by decide)
  · have r := List.mem_map_of_mem (f:=rename Fin.succ) h
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext (fun j => j.elim0)] at r
    exact r

private def slots (s : Site n) (σ : Fin 2 → Fin n) : Fin 5 → Fin n :=
  Fin.cases s.carrier (Fin.cases s.order (Fin.cases s.names σ))

private theorem good (w : Site n) (σ : Fin 2 → Fin n) : slots w σ ∘ σ₀ = σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => k.elim0) j
    rfl

private theorem atNames (s : depth u ≤ Foundation.F) (eqs : EqEnv Γ)
    (reg : closed n (registration u s).sentence ∈ Γ) (w : Site n) (σ : Fin 2 → Fin n) :
    Pf Γ (Foundation.rule w σ u) Foundation.D := by
  have a := (seed s).subst (slots w σ)
  rw [Foundation.renRule,good] at a
  apply a.weaken
  intro v i
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,z,rfl⟩ := List.mem_map.mp h
  rw [closed,Line.rename_comp,show slots w σ ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0
    from funext (fun j => j.elim0)]
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact reg
  · exact eqs.r
  · exact eqs.s
  · exact eqs.t
  · exact eqs.m

def rules := [registration outer (by decide), registration inner (by decide)]

attribute [local irreducible] Force.tr

theorem outerAt (A : Foundation.Data Γ w) (eqs : EqEnv Γ) (r : GroundRules.Ready Γ rules)
    (ρ : Fin 7 → Fin n) (p : Fin n) :
    Pf Γ (tr w p ρ (rename (two 0 1) (inductionF outer))) (Foundation.D + 30) := by
  rw [Force.trRename]
  exact Foundation.forceInduction A (by decide)
    (atNames (u:=outer) (by decide) eqs (r _ List.mem_cons_self) _ _) _

theorem innerAt (A : Foundation.Data Γ w) (eqs : EqEnv Γ) (r : GroundRules.Ready Γ rules)
    (ρ : Fin 7 → Fin n) (p : Fin n) :
    Pf Γ (tr w p ρ (closed 7 reverseLaw)) (Foundation.D + 42) := by
  rw [closed,Force.trRename]
  unfold reverseLaw
  refine Decide.forallI (d:=Foundation.D+36) (by decide) ?_
  intro m Δ f i y _
  refine Decide.forallI (d:=Foundation.D+30) (by decide) ?_
  intro l Λ g j x _
  have k := Force.comp i j
  exact Foundation.forceInduction ((A.map i).map j) (by decide)
    (atNames (u:=inner) (by decide) (eqs.map k) (r.map k _ (.tail _ List.mem_cons_self)) _ _) _

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLaws
