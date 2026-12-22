import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble

/-! The ambient reading of the existential middle vertex. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (entry threeStep)
open SetArithmetic (three)
open Force (K Pf get)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {d n : Nat}
  {x y z u v b : Idx F}

def J2 (b x y : Idx F) : Form F :=
  ambient (threeStep 0 1 2) (three (nm b) (nm x) (nm y))

theorem readStep (σ : Fin n → Idx F) (i j k : Fin n) :
    ambient (threeStep i j k) (nm ∘ σ) = J2 (σ i) (σ j) (σ k) := by
  have q : threeStep i j k = SetArithmetic.rename (three i j k) (threeStep 0 1 2) :=
    (Assemble.Gap.stepRename (three i j k) 0 1 2).symm
  rw [q,Local.ambientRename]
  exact congrArg (ambient (threeStep 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

theorem rStep (ρ : VariableRenaming F G) (b x y : Idx F) :
    (J2 b x y).renameFree ρ = J2 (ρ b) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (J2 b x y)).symm ?_
  change inst (ambient (threeStep 0 1 2) (three (nm b) (nm x) (nm y)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (threeStep 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rankStep (b x y : Idx F) : formulaRank (J2 b x y) ≤ 200 :=
  (ambientCost _ _).trans (of_decide_eq_true rfl)

theorem keepStep {P : Form (.raw :: F)} (i : D Γ (J2 b x y) d) :
    D (P :: liftHyps .raw Γ) (J2 (up b) (up x) (up y)) (d+2) := by
  have k := (i.lift .raw).weaken P
  rw [Compose.weaken,rStep] at k
  exact k

theorem putStep (hb : H Γ b d) (hx : H Γ x d) (hy : H Γ y d) (hu : H Γ u d) (hz : H Γ z d)
    (a : D Γ (J b x y) d) (t : D Γ (J b y u) d) (c : D Γ (J b u z) d) :
    D Γ (J2 b x z) (d+72) := by
  let M : List (HF.Formula 5) := [entry 0 1 2,entry 0 2 3,entry 0 3 4]
  let σ : Fin 5 → Idx F := Fin.cases b (Fin.cases x (three y u z))
  have e : Pf M (threeStep 0 1 4) 72 :=
    Assemble.Gap.introStep (y:=2) (u:=3) (d:=0) (h:=0) (k:=0) (get (.head _))
      (get (.tail _ (.head _))) (get (.tail _ (.tail _ (.head _))))
  have s : S Γ σ M d := by
    have h : ∀ i, H Γ (σ i) d :=
      Fin.cases hb (Fin.cases hx (Fin.cases hy (Fin.cases hu (Fin.cases hz fun i => i.elim0))))
    refine ⟨h,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [M,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [readEntry]; exact a
    · rw [readEntry]; exact t
    · rw [readEntry]; exact c
  have r := e.transport le_rfl s
  rw [Line.read_ambient,readStep] at r
  exact r.enlarge le_rfl (by omega)


open Assemble.Gap (canopy axis incCut)

def JC (b x y : Idx F) : Form F :=
  ambient (canopy 0 1 2) (three (nm b) (nm x) (nm y))

theorem readCanopy (σ : Fin n → Idx F) (i j k : Fin n) :
    ambient (canopy i j k) (nm ∘ σ) = JC (σ i) (σ j) (σ k) := by
  have q : canopy i j k = SetArithmetic.rename (three i j k) (canopy 0 1 2) :=
    by rfl
  rw [q,Local.ambientRename]
  exact congrArg (ambient (canopy 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

theorem rCanopy (ρ : VariableRenaming F G) (b x y : Idx F) :
    (JC b x y).renameFree ρ = JC (ρ b) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (JC b x y)).symm ?_
  change inst (ambient (canopy 0 1 2) (three (nm b) (nm x) (nm y)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (canopy 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rankCanopy (b x y : Idx F) : formulaRank (JC b x y) ≤ 200 :=
  (ambientCost _ _).trans (of_decide_eq_true rfl)

theorem keepCanopy {P : Form (.raw :: F)} (i : D Γ (JC b x y) d) :
    D (P :: liftHyps .raw Γ) (JC (up b) (up x) (up y)) (d+2) := by
  have k := (i.lift .raw).weaken P
  rw [Compose.weaken,rCanopy] at k
  exact k

def axisLaw (F : Ctx) : Form F := ambient (axis 0) (Fin.elim0 : Fin 0 → Raw F)

theorem readAxis (σ : Fin n → Idx F) :
    ambient (axis n) (nm ∘ σ) = axisLaw F := by
  rw [show axis n = SetArithmetic.rename (Fin.elim0 : Fin 0 → Fin n) (axis 0) from rfl,
    Local.ambientRename]
  exact congrArg (ambient (axis 0)) (funext fun i => i.elim0)

theorem rankAxis (F : Ctx) : formulaRank (axisLaw F) ≤ 3000 :=
  (ambientCost _ _).trans (of_decide_eq_true rfl)

theorem putCanopy (hb : H Γ b d) (hx : H Γ x d) (hu : H Γ u d) (hz : H Γ z d)
    (a : D Γ (J b x u) d)
    (c : D Γ (ambient (incCut 0 1) (SetArithmetic.two (nm z) (nm u))) d) :
    D Γ (JC b x z) (d+72) := by
  let M : List (HF.Formula 4) := [entry 0 1 2,incCut 3 2]
  let σ : Fin 4 → Idx F := Fin.cases b (three x u z)
  have e : Pf M (canopy 0 1 3) 36 := by
    unfold canopy
    refine Deriv.exI (d:=24) 2 ?_ (of_decide_eq_true rfl)
    have y : Pf M (entry 0 1 2) 0 := get (.head _)
    have w : Pf M (incCut 3 2) 0 := get (.tail _ (.head _))
    exact y.andI w (of_decide_eq_true rfl)
  have s : S Γ σ M d := by
    have h : ∀ i, H Γ (σ i) d :=
      Fin.cases hb (Fin.cases hx (Fin.cases hu (Fin.cases hz fun i => i.elim0)))
    refine ⟨h,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [M,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [readEntry]; exact a
    · rw [show incCut (3 : Fin 4) 2 = SetArithmetic.rename (SetArithmetic.two 3 2) (incCut 0 1) from rfl,
        Local.ambientRename,SetArithmetic.two_map]
      exact c
  have r := e.transport le_rfl s
  rw [Line.read_ambient,readCanopy] at r
  exact r.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
