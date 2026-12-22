import Hub.ForcingJointGuardedRowRank
import Hub.ForcingMeasureRegistryMap
import Hub.ForcingJointSetup
import Hub.CodeSiteChooseRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectVacant
section




/-! # Common bounds in the two vacuous cases

A selector can contribute at θ only when η lies below θ. Both support
predicates are also automatic if a computation of Vθ is unavailable.
A typed use of an index already exhibits a member of that level.
-/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open PinBuild
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem functionAt (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (functional (f 10)) 168 :=
  (Pin.fixed (a:=Five.graphMap f) (Five.graphFacts i).1).2

namespace Collect
variable {index : Bool}

def missing (θ : Fin n) := Force.N (ex (level θ.succ 0))

theorem renMissing (u : Fin n → Fin m) (θ : Fin n) :
    rename u (missing θ) = missing (u θ) := by
  simp only [missing,Force.N,rename,Line.rename_ex,renLevel]
  rfl

private theorem fail (h : Pf Γ .bot d) : Goal Γ Q (d+10) := by
  intro s
  apply (extra (Force.N Q) h).impI.classical.enlarge _ le_rfl
  simp only [price,depth,Force.K]; omega

theorem excluded {P : HF.Formula n} {l t : Nat}
    (sz : depth P ≤ 200) (small : depth Q ≤ 430)
    (a : Pf (P :: Γ) Q l) (b : Pf ((Force.N P) :: Γ) Q t) :
    Pf Γ Q (max (max l t) 2+20) := by
  have z : depth (orF P (Force.N P)) ≤ 430 := by
    change depth ((Force.N P).imp (Force.N P)) ≤ 430
    simp only [depth]; omega
  have r : Hit Γ (orF P (Force.N P)) 2 :=
    ⟨(done (get (u:=Force.N P) (d:=0) List.mem_cons_self)).imp z,z⟩
  exact pad (Decide.Graph.casesOr r small a b) (by omega)

private theorem noRank (h : Pf Γ (missing θ) 0) (y β : Fin n) :
    Pf Γ (rank y θ β) 128 := by
  let M := HF.Formula.mem 0 y.succ
  let P := inLevelF 0 θ.succ
  let u := Force.comp (added M Γ) (Joint.push _ P)
  have no := carry u h
  rw [renMissing] at no
  have mem : Pf (P :: M :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have bad := ap no (Decide.NameChild.existsLevel (x:=0) (t:=θ.succ) mem).pf
  exact pad ((fail (Q:=inLevelF 0 β.succ) bad).imp.imp.all
    (Order.Compose.small (supportSize false y θ β))) (by decide)

private theorem noUse (no : Pf Γ (missing θ) 0) (E : EqEnv Γ)
    (h : Hit Γ (raw y) 72) (q : Pf Γ (hasF y θ i x a) 0) :
    Pf Γ .bot 22000 := by
  have t := typeAtHas E h q
  exact pad (ap no (Decide.NameChild.existsLevel t.right.right.left.pf).pf) (by decide)

private theorem noIndex (no : Pf Γ (missing θ) 0) (E : EqEnv Γ)
    (h : Hit Γ (raw y) 72) (β : Fin n) : Pf Γ (idx y θ β) 23000 := by
  let P := hasF y.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have z := carry u no
  rw [renMissing] at z
  have bad := noUse (i:=2) (x:=1) (a:=0) z (E.map u) (h.shiftRaw u) (get List.mem_cons_self)
  exact pad ((fail (Q:=.mem 2 β.succ.succ.succ) bad).imp.all.all.all
    (Order.Compose.small (supportSize true y θ β))) (by decide)

theorem noLevel (k : SupportData Γ B D s η δ) (no : Pf Γ (missing θ) 0) :
    Covers Γ index B D η e θ β := by
  intro m Δ g u p y _ _ hy _
  have z := carry u no
  rw [renMissing] at z
  refine ⟨?_,Order.Compose.small (supportSize ..)⟩
  cases index
  · exact pad (noRank z y (g β)) (by decide)
  · let P := HF.Formula.mem y (g D)
    let R := raw y
    have old := rawOfMember (p:=y) (extra P (k.map u).target) (get List.mem_cons_self)
    have v := noIndex (y:=y) (extra R z) ((k.map u).laws.ground.equality.push R)
      ⟨get List.mem_cons_self,old.size⟩ (g β)
    exact pad (v.inlineProof (old.pf.inlineProof hy)) (by decide)

theorem noEarly (no : Pf Γ (Force.N (.mem η θ)) 0) :
    Covers Γ index B D η e θ β := by
  intro m Δ g u p y below _ _ _
  have bad := ap (carry u no) below
  have sz := Order.Compose.small (supportSize index y (g θ) (g β))
  exact ⟨pad (fail bad sz) (by decide),sz⟩

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectVacant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectCore
section



/-! # Requesting one common bound for the rank or index test -/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {index : Bool}

def rulesFor (index : Bool) : List Rule :=
  CollectBounds.rules (predicate index) (by decide) (size index)

def rules : List Rule := rulesFor false ++ rulesFor true

theorem useRules (h : Ready Γ rules) (index : Bool) : Ready Γ (rulesFor index) := by
  apply h.restrict
  intro x m
  cases index
  · exact List.mem_append.mpr (.inl m)
  · exact List.mem_append.mpr (.inr m)

def Take (Γ : List (HF.Formula n)) (index : Bool) (B D η e θ α : Fin n)
    (Q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {v} {Ξ : List (HF.Formula v)} {f : Fin n → Fin v}, Force.extend f Γ Ξ →
    ∀ β, Pf Ξ (.mem β (f θ)) 24 → Pf Ξ (.mem (f α) β) 24 →
      Covers Ξ index (f B) (f D) (f η) (f e) (f θ) β → Pf Ξ (rename f Q) d

theorem Take.map {u : Fin n → Fin m} (b : Take Γ index B D η e θ α Q d)
    (a : Force.extend u Γ Δ) :
    Take Δ index (u B) (u D) (u η) (u e) (u θ) (u α) (rename u Q) d := by
  intro v Ξ f j z p q r
  rw [Line.rename_comp]
  exact b (Force.comp a j) z p q r

theorem Take.push (b : Take Γ index B D η e θ α Q d) (P : HF.Formula n) :
    Take (P :: Γ) index B D η e θ α Q d := by
  have h : Take (P :: Γ) index B D η e θ α (rename id Q) d := b.map (Joint.push Γ P)
  rw [renameId] at h
  exact @h

def WithLevel (Γ : List (HF.Formula n)) (B D η e : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ (index : Bool) (θ α V : Fin m), Pf Δ (stageTest index θ) 0 → Pf Δ (.mem α θ) 24 →
      Pf Δ (.mem (j η) θ) 0 → Pf Δ (level θ V) 0 →
      ∀ {Q : HF.Formula m} {d : Nat}, depth Q ≤ 430 →
        Take Δ index (j B) (j D) (j η) (j e) θ α Q d → Pf Δ Q (d+2^233)

theorem WithLevel.map {u : Fin n → Fin m} (b : WithLevel Γ B D η e)
    (a : Force.extend u Γ Δ) :
    WithLevel Δ (u B) (u D) (u η) (u e) :=
  fun r => b (Force.comp a r)

private theorem trivialBound (test : Pf Γ (stageTest index θ) 0)
    (lt : Pf Γ (.mem α θ) 24) (sz : depth Q ≤ 430)
    (b : Take Γ index B D η e θ α Q d)
    (cv : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ β, Covers Δ index (j B) (j D) (j η) (j e) (j θ) β) :
    Pf Γ Q (d+147) := by
  let P := andF (.mem α.succ 0) (.mem 0 θ.succ)
  let i := added P Γ
  have h := supportLimit (regularOf test) lt
  have u := b i 0 h.opened.right.pf h.opened.left.pf (cv i 0)
  exact pad (h.elim (p:=Q) (done u) sz) (by omega)

private theorem afterHead (k : SupportData Γ B D s η δ)
    (w : WithLevel Γ B D η e) (test : Pf Γ (stageTest index θ) 0)
    (lt : Pf Γ (.mem α θ) 24) (later : Pf Γ (.mem η θ) 0)
    (sz : depth Q ≤ 430) (b : Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^234) := by
  let P := ex (level θ.succ 0)
  have s₀ : depth P ≤ 200 := by
    have v := levelDepth θ.succ 0
    rw [show P = ex (level θ.succ 0) from rfl,depth_ex]; omega
  let i := Joint.push Γ P
  let j := added (level θ.succ 0) (P :: Γ)
  have h : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,Order.Compose.small s₀⟩
  let a := Force.comp i j
  have yes := w a index θ.succ α.succ 0 (carryStage a test) (carry a lt)
    (carry a later) h.opened.pf (Q:=rename Fin.succ Q) (d:=d) ((depth_rename _ _).le.trans sz) (b.map a)
  have u := h.elim (p:=Q) (done yes) sz
  let t := Joint.push Γ (Force.N P)
  have no := trivialBound (extra _ test) (extra _ lt) sz (b.push (Force.N P))
    (fun j β => noLevel ((k.map t).map j) (by
      have v : Pf (Force.N P :: Γ) (missing θ) 0 := get List.mem_cons_self
      have z := carry j v
      rw [renMissing] at z
      exact z))
  exact pad (excluded s₀ sz u no) (by omega)

theorem toCommon (k : SupportData Γ B D s η δ) (w : WithLevel Γ B D η e) :
    Common Γ B D η e := by
  intro m Δ f u index θ α test lt Q d sz z
  have b : Take Δ index (f B) (f D) (f η) (f e) θ α Q d := z
  let P := HF.Formula.mem (f η) θ
  let i := Joint.push Δ P
  have yes := afterHead (k.map (Force.comp u i)) (w.map (Force.comp u i)) (extra P test)
    (extra P lt) (get List.mem_cons_self) sz (b.push P)
  have no := trivialBound (extra _ test) (extra _ lt) sz (b.push (Force.N P))
    (fun j β => noEarly (carry j (get (u:=Force.N P) List.mem_cons_self)))
  exact pad (excluded (P:=P) (of_decide_eq_true rfl) sz yes no) (by omega)

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectCore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBump
section


/-! # A strict upper bound for two ranks below a regular level

Ordinal comparison chooses one of the two ranks as a weak upper
bound. The limit clause of regularity raises it once inside the level.
The continuation receives all three membership facts together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open Q5Bounds.Theory (ordinalFormula)
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF)
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose
open Order.Compose.Joint.Ordinals (Rise chooseBound)
open private Line.rename_and from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α β θ j z : Fin n} {Q : HF.Formula n}

private theorem aboveBump (e : EqEnv Γ) (r : Rise Γ α j) (o : Pf Γ (ordinalFormula z) 152)
    (m : Pf Γ (.mem j z) 24) : Pf Γ (.mem α z) 182 := by
  cases r with
  | same => exact pad m (by decide)
  | strict t => exact trans o m t
  | equal h => exact pad (ap (e.mem (e.symm h) (e.refl z)) m) (by decide)

private theorem higher (reg : Pf Γ (regularF θ) 24) (m : Pf Γ (.mem j θ) 24) :
    Hit Γ (ex (andF (.mem j.succ 0) (.mem 0 θ.succ))) 99 := by
  have h := Hit.mk reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and,Line.rename_and,Line.rename_and] at h
  have u : Hit Γ (.all (.imp (.mem 0 θ.succ)
    (ex (andF (.mem 1 0) (.mem 0 θ.succ.succ))))) 96 := h.right.right.left
  exact (u.atSlot j).ap m

private def joint (α β θ z : Fin n) :=
  andF (.mem z θ) (andF (.mem α z) (.mem β z))

private theorem pairBound (e : EqEnv Γ) (reg : Pf Γ (regularF θ) 24)
    (l : Rise Γ α j) (r : Rise Γ β j) (m : Pf Γ (.mem j θ) 24) :
    Pf Γ (ex (joint α.succ β.succ θ.succ 0)) (2^101) := by
  let P := andF (.mem j.succ 0) (.mem 0 θ.succ)
  have i := added P Γ
  have a := higher reg m
  have h := carry i (ordOfReg reg)
  rw [renOrd] at h
  have o := ordinalDown h (t:=0) a.opened.right.pf
  have left := aboveBump (e.map i) (l.map i) o a.opened.left.pf
  have right := aboveBump (e.map i) (r.map i) o a.opened.left.pf
  refine pad (a.elim (p:=ex (joint α.succ β.succ θ.succ 0)) (e:=242) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact Goal.witness 0 ((done a.opened.right.pf).leftRight ((done left).leftRight (done right)))

theorem bump (laws : Order.Compose.Joint.Ordinals.Inputs Γ) (reg : Pf Γ (regularF θ) 24)
    (init : Pf Γ (.mem α θ) 24) (lt : Pf Γ (.mem β θ) 24) (q : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f θ)) 24 → Pf Δ (.mem (f α) z) 24 →
        Pf Δ (.mem (f β) z) 24 → Pf Δ (rename f Q) d) : Pf Γ Q (d+2^219) := by
  let P := joint α.succ β.succ θ.succ 0
  let A := HF.Formula.mem α.succ 0
  let B := HF.Formula.mem β.succ 0
  let Ξ := P :: Γ.map (rename Fin.succ)
  have h : Hit Γ (ex P) (2^110+74) := by
    refine ⟨chooseBound laws (ordOfReg reg) init lt (of_decide_eq_true rfl) ?_,
      of_decide_eq_true rfl⟩
    intro Δ e j l r m _
    exact pairBound (laws.ground.equality.weaken e) (reg.weaken e) l r m
  have a : Hit Ξ (andF (.mem 0 θ.succ) (andF A B)) 0 := h.opened
  have i := Force.comp (added P Γ) (Force.comp (Joint.push Ξ A) (Joint.push (A :: Ξ) B))
  have u := body i 0 (extra B (extra A a.left.pf))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b := (u.inlineProof (extra A a.right.right.pf)).inlineProof a.right.left.pf
  exact pad (h.elim (p:=Q) (done b) q) (by omega)
end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBump

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBounded
section



/-! # A single bound from the regularity clause -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

private theorem recover
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) (l : Pf Γ (inLevelF x s) (2^200))
    (r : Pf Γ (.mem i θ) 24) (p : Pf Γ (atPair R σ x i) 24) :
    Pf Γ (below R σ β x) (2^230) := by
  let T := least R (Fin.succ ∘ σ) θ.succ x.succ 0
  let f := added T Γ
  have e : Hit Γ (ex T) (2^210) := by
    refine ⟨minimum paid top.reg r p,?_⟩
    have z : depth T ≤ 325 := leastSize size ..
    rw [depth_ex]; omega
  have z := carry f tab
  have v := carry f lev
  have c := carry f a
  rw [renSpec] at z
  rw [renLevel] at v
  rw [renClause] at c
  have entry := putLeast (laws.map f) (f _ pair) (top.map f) (carry f lt)
    size z (Rank.carryIn f l) (i:=0) e.opened.pf
  refine pad (e.elim (p:=below R σ β x) (e:=2^224) ?_
    (Order.Compose.small (belowSize size ..))) (by decide)
  rw [renBelow]
  exact done (useLeast size (carry f lt) v c (carry f b)
    (carry f t) (top.map f) (Rank.carryIn f l) e.opened.pf entry)

theorem collectedOf
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) : Collected Γ R σ s θ β := by
  intro m Δ f z x i l r p
  have e := carry z tab
  have v := carry z lev
  have c := carry z a
  rw [renSpec] at e
  rw [renLevel] at v
  rw [renClause] at c
  exact recover (paid.map z) (laws.map z) (z _ pair) (top.map z)
    (carry z lt) e v c (carry z b) (carry z t) l r p

/-- Retain the graph and the two universal clauses of regularity while
introducing the final strict bound above the previous head. -/
theorem afterBound
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j θ) 24)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^219) := by
  refine bump (d:=d) laws top.reg init b smallQ ?_
  intro m Δ f z β t l r
  have e := carry z tab
  have v := carry z lev
  have c := carry z a
  rw [renSpec] at e
  rw [renLevel] at v
  rw [renClause] at c
  exact body z β t l (collectedOf (paid.map z) (laws.map z) (z _ pair) (top.map z)
    (carry z lt) e v c r t)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBounded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBounds
section


/-! # Collect ordinal bounds uniformly without Choice -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

open Search.Reflection.Operation.Forward.Joint.Live (requestOf)
local notation "LimitClause" => Search.Reflection.Operation.Forward.Joint.Live.clause
local notation "LimitTest" => Search.Reflection.Operation.Forward.Joint.Live.test

private theorem withGraph
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^221) := by
  let T := andF (level s.succ 0) (LimitTest 0 θ.succ)
  let P := andF (.mem 0 θ.succ.succ) (LimitClause g.succ.succ 1 θ.succ.succ 0)
  let z := added T Γ
  let v := added P (T :: Γ.map (rename Fin.succ))
  let w := Force.comp z v
  have a : Hit Γ (ex T) 99 := requestOf top lt
  have s₀ := carry z tab
  rw [renSpec] at s₀
  have func := graphFunctional (laws.map z) (E.map z) size (top.map z).reg s₀
  have t := a.opened.right.atSlot g.succ
  rw [rename,Search.Reflection.Operation.Forward.Joint.Live.bound,Line.rename_comp,SetArithmetic.three_map] at t
  have p : Hit (T :: Γ.map (rename Fin.succ)) (ex P) (2^211+1) := t.ap func
  have lev := carry v a.opened.left.pf
  rw [renLevel] at lev
  have r := carry w tab
  rw [renSpec] at r
  refine pad (a.elim (p:=Q) (e:=d+2^219+48) ?_ smallQ) (by omega)
  refine (p.elim (p:=rename Fin.succ Q) (e:=d+2^219) ?_).raise (by omega)
  apply done
  refine afterBound (d:=d) (paid.map w) (laws.map w) (w _ pair) (top.map w)
    (carry w lt) r lev p.opened.right.pf p.opened.left.pf (carry w init)
    (by rw [depth_rename,depth_rename]; exact smallQ) ?_
  intro m Δ f h β t l q
  rw [Line.rename_comp,Line.rename_comp]
  exact body (f:=f ∘ (Fin.succ ∘ Fin.succ)) (Force.comp w h) β t l q

/-- Given a partial relation on V_s × θ, pick a single β with α ∈ β ∈ θ.
For each x in V_s with a witness in θ, the child can recover a witness
in β in any extended context. No choice function is assumed. -/
theorem collect (count : k ≤ 8) (size : depth R ≤ 300)
    (paid : GroundRules.Ready Γ (rules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^232) := by
  have a := separate (count:=count) (size:=size) (paid _ List.mem_cons_self) σ θ V
  have r : GroundRules.Ready Γ (minRules R count size) :=
    fun _ h => paid _ (.tail _ h)
  let w := added (spec R (Fin.succ ∘ σ) θ.succ 0 V.succ) Γ
  refine pad (a.elim (p:=Q) (e:=d+2^221) ?_ smallQ) (by omega)
  apply done
  refine withGraph (d:=d) (r.map w) (laws.map w) (E.map w) (w _ pair)
    (top.map w) (carry w lt) a.opened.pf (carry w init)
    (by rw [depth_rename]; exact smallQ) ?_
  intro m Δ f h β t l q
  rw [Line.rename_comp]
  exact body (Force.comp w h) β t l q

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollect
section



/-! # Collecting support bounds over the selectors of an actual mix

Whenever the contribution is nonvacuous, every selector belongs to
V_s with s strictly below the stage. The same two applications of the
generic collection rule serve both mixed conditions.
-/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open GroundRules (Ready)

private theorem withCollectTop (r : Ready Γ Collect.rules) (k : SupportData Γ B D s η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional e) 168)
    {index : Bool} (test : Pf Γ (stageTest index θ) 0) (init : Pf Γ (.mem α θ) 24)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (sz : depth Q ≤ 430) (body : Collect.Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^232) := by
  refine CollectBounds.collect (R:=Collect.predicate index) (σ:=two e θ)
    (by decide) (Collect.size index) (Collect.useRules r index) k.laws
    k.laws.ground.equality pair top lt init sz ?_
  intro m Δ f u β high before cv
  rw [SetArithmetic.two_map] at cv
  have stage := top.map u
  exact body u β high before
    (Collect.covered (k.map u) (e:=f e) (carry u fn)
      (Collect.carryStage u test) (stage.below high) cv)

theorem common (r : Ready Γ Collect.rules) (k : SupportData Γ B D s η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional e) 168) : Common Γ B D η e := by
  apply Collect.toCommon k
  intro m Δ j u index θ α V test init late levelAt Q d sz body
  let P := HF.Formula.mem (j s) θ
  let t := Joint.push Δ P
  let i := Force.comp u t
  let K := k.map i
  have reg := Collect.regularOf test
  have top : CheckRank.Frame (P :: Δ) θ V :=
    ⟨K.laws.ground,extra P reg,pad (extra P levelAt) (by decide)⟩
  have lt := (k.map u).below (ordOfReg reg) late
  have out := withCollectTop (r.map i) K (i _ pair) (e:=j e) (carry i fn)
    (extra P test) (extra P init) top (get List.mem_cons_self) sz (body.push P)
  exact pad (out.inlineProof lt) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportTyped
section


/-! # The typing clause of raw support for mixed conditions -/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

open PinBuild
open private Five.inRank from Hub.CodeSiteChooseFire
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem originalType (h : SupportData Γ B D s η δ)
    (r : Guard Γ B D η e w p y τ i x a b 144) : Hit Γ (typedParts τ i x a) 23000 := by
  let P := HF.Formula.mem y D
  let R := raw y
  let S := hasF y τ i x a
  have k := rawOfMember (extra P h.target) (p:=y) (get List.mem_cons_self)
  have v := k.pf.inlineProof r.image
  have E := (h.laws.ground.equality.push R).push S
  have q := typeAtHas E
    (y:=y) (τ:=τ) (i:=i) (x:=x) (a:=a)
    ⟨get (.tail _ List.mem_cons_self),k.size⟩ (get List.mem_cons_self)
  exact ⟨pad ((q.pf.inlineProof (extra R r.source)).inlineProof v) (by decide),q.size⟩

theorem guardLevel (h : SupportData Γ B D s η δ)
    (r : Guard Γ B D η e w p y τ i x a b 144) :
    Pf Γ (inLevelF b τ) (2^113) := by
  have orig := originalType h r
  have l := orig.right.right.right.pf
  let P := HF.Formula.mem p B
  let X := inLevelF a τ
  let Y := inLevelF p τ
  let Z := unionF a p b
  let C := coordinateF τ
  have v := (Five.inRank (extra P h.source) (y:=p) (get List.mem_cons_self)).inlineProof r.selector
  have cc := orig.left.pf
  have ord : Pf Γ (ordinalFormula τ) 24000 := by
    have co := orig.left
    rw [coordinateF,Line.rename_and] at co
    have rr : Hit Γ (regularF τ) 23048 := co.left
    rw [regularF,GraphKit.Orders.regular,Line.rename_and] at rr
    exact pad rr.left.pf (by decide)
  have lt := h.below ord r.later
  have m := Order.Compose.mono h.laws.ground ord (Decide.NameChild.existsLevel l) lt v
  let U := Force.comp (Force.comp (Force.comp (Joint.push Γ X) (Joint.push _ Y))
    (Joint.push _ Z)) (Joint.push _ C)
  have out := Joint.GuardRow.inside (s:=τ) (x:=a) (y:=p) (z:=b)
    (h.laws.map U) (regularAt (get List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (Joint.GuardRow.covered (get (.tail _ List.mem_cons_self)))
  have d := out.inlineProof (extra Z (extra Y (extra X cc)))
  have t := d.inlineProof (extra Y (extra X r.united))
  exact pad ((t.inlineProof (extra X m)).inlineProof l) (by decide)

theorem Guard.typedAt (r : Guard Γ B D η e w p y τ i x a b 144)
    (h : SupportData Γ B D s η δ) :
    Hit Γ (typed w τ i x b) (2^114) := by
  have orig := originalType h r
  have body := (done r.target).leftRight ((done orig.left.pf).leftRight
    ((done orig.right.left.pf).leftRight ((done orig.right.right.left.pf).leftRight
      (done (guardLevel h r)))))
  exact ⟨pad (body (typedSize ..)) (by decide),typedSize ..⟩

theorem typeSize (w : Fin n) : depth (hasType w) ≤ 430 := by
  have k := dep_coord (3 : Fin (n+4))
  have l := dep_in 1 (3 : Fin (n+4))
  have u := dep_in 0 (3 : Fin (n+4))
  have s : depth (rowF w.succ.succ.succ.succ 3 2 1 0) ≤ 64 := of_decide_eq_true rfl
  simp only [hasType,typed,depth_ex,depth_and,depth]
  omega

theorem renType (j : Fin n → Fin m) (w : Fin n) :
    rename j (hasType w) = hasType (j w) := by
  simp only [hasType,typed,Line.rename_ex,Line.rename_and,renRow,renCoord,renIn,rename]
  rfl

theorem packageType (r : Hit Γ (typed w τ i x b) d) : Pf Γ (hasType w) (d+48) := by
  suffices h : Goal Γ (hasType w) (d+48) from h (typeSize w)
  unfold hasType
  apply Goal.witness τ
  rw [Line.rename_ex]
  apply Goal.witness i
  rw [Line.rename_ex,Line.rename_ex]
  apply Goal.witness x
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Goal.witness b
  simp only [typed,Line.rename_and,renRow,renIn,renCoord,rename]
  exact done r.pf

theorem rowsTyped (h : SupportData Γ B D s η δ)
    (mix : Pf Γ (spec M V H B D η e) 0) (head : Hit Γ (raw H) 72) :
    Goal Γ (allTyped M) (2^115) := by
  let P := HF.Formula.mem 0 M.succ
  let U := fresh B.succ D.succ η.succ e.succ 0
  let i := added P Γ
  have v := carry i mix
  rw [specMap] at v
  have z : Hit (P :: Γ.map (rename Fin.succ))
      (orF (.mem 0 H.succ) U) 51 := read v (get (u:=P) (d:=0) List.mem_cons_self)
  let j := Force.comp i (Joint.push _ U)
  have old := ((head.shiftRaw i).under (.mem 0 H.succ)).typeAt
    (w:=0) (get (d:=0) List.mem_cons_self)
  have new : Pf (U :: P :: Γ.map (rename Fin.succ)) (hasType 0) (2^114+48+339) := by
    refine withFresh (B:=B.succ) (D:=D.succ) (η:=η.succ) (e:=e.succ) (w:=0)
      (d:=2^114+48) (get List.mem_cons_self) (typeSize ..) ?_
    intro m Δ f u p y τ i x a b g
    rw [renType]
    exact packageType (g.typedAt (h.map (Force.comp j u)))
  exact (done (Decide.Graph.casesOr z (typeSize ..) old.pf new)).imp.all.raise (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportTyped

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportCoordinate
section



/-! # Bounding a new row's coordinate

A low mixed row forces its coordinate below the regular stage.
At that coordinate the original row fits too, so the common support
bound on the images applies to the original row.
-/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open private coordinateLow from Hub.CodeSiteChooseRows
open private Joint.lowBound from Hub.ForcingJointLift
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private renameId from Hub.CodeSetBlock
open PinBuild

private theorem belowAtRow (k : Joint.Ordinals.Inputs Γ)
    (ord : Pf Γ (ordinalFormula θ) 160) (co : Pf Γ (coordinateF τ) 0)
    (low : Pf Γ (inLevelF w θ) 0) (r : Pf Γ (rowF w τ i x b) 144) :
    Pf Γ (.mem τ θ) (2^156) := by
  let P := ordinalFormula θ
  let A := rowF w τ i x b
  have lo := coordinateLow (τ:=τ) (η:=θ) (w:=w) (i:=i) (x:=x) (b:=b)
    ((k.ground.push P).push A) (get (.tail _ List.mem_cons_self))
    (pad (extra A (extra P low)) (by decide)) (get List.mem_cons_self)
  have u := (lo.inlineProof (extra P r)).inlineProof ord
  have t := ordOfReg (regularAt co)
  exact pad (k.reverse (pad ord (by decide)) (f:=id)
    (fun _ h => by rw [renameId]; exact h) τ t (pad u (by decide))) (by decide)

private theorem belowSource (k : Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (low : Pf Γ (inLevelF w θ) 0)
    (co : Pf Γ (coordinateF τ) 0) (lt : Pf Γ (.mem τ θ) 0)
    (ord : Pf Γ (ordinalFormula β) 160) (src : Pf Γ (hasF y τ i x a) 144)
    (live : Hit Γ (raw y) 72) (bd : Hit Γ (rank y θ β) 0) :
    Pf Γ (.mem τ β) (2^157) := by
  let P := andF (.mem 0 y.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  let u := added P Γ
  have v : Hit Γ (ex P) 144 := ⟨src,of_decide_eq_true rfl⟩
  have r := carry u reg
  have t := carry u co
  have o := carry u ord
  have b := bd.map u
  rw [renReg] at r
  rw [renCoord] at t
  rw [renOrd] at o
  rw [renRank] at b
  have yes := Joint.lowBound (w:=0) (t:=τ.succ) (i:=i.succ) (u:=x.succ) (b:=a.succ)
    (k.ground.map u) r ((Decide.NameChild.existsLevel low).shiftExists u)
    (live.shiftRaw u) (carry u lt) v.opened.left.pf v.opened.right.pf
  have j := b.atSlot 0
  simp only [rename,renIn] at j
  have earlier := ((j.ap v.opened.left.pf).ap yes).pf
  let A := inLevelF (0 : Fin (n+1)) β.succ
  let z := Joint.push (P :: Γ.map (rename Fin.succ)) A
  have use := belowAtRow (w:=0) (i:=i.succ) (x:=x.succ) (b:=a.succ)
    (θ:=β.succ) (τ:=τ.succ) (k.map (Force.comp u z))
    (extra A o) (extra A t) (get List.mem_cons_self) (pad (extra A v.opened.right.pf) (by decide))
  exact pad (v.elim (p:=.mem τ β) (done (use.inlineProof earlier))
    (of_decide_eq_true rfl)) (by decide)

private theorem atSourceBound (c : Covers Γ false B D η e θ β)
    (z : Guard Γ B D η e w p y τ i x a b 144)
    (reg : Pf Γ (regularF θ) 24) (lt : Pf Γ (.mem τ θ) 0) :
    Pf Γ (rank y θ β) (2^234+180) := by
  let R := HF.Formula.mem η θ
  have v := c (Joint.push Γ R) p y (get List.mem_cons_self)
    (extra R z.selector) (extra R z.image) (extra R z.linked)
  exact pad (v.pf.inlineProof (Order.Compose.trans (ordOfReg reg) lt z.later)) (by decide)

theorem belowMixed (h : SupportData Γ B D s η δ) (c : Covers Γ false B D η e θ β)
    (z : Guard Γ B D η e w p y τ i x a b 144) (reg : Pf Γ (regularF θ) 24)
    (low : Pf Γ (inLevelF w θ) 0) (ord : Pf Γ (ordinalFormula β) 160) :
    Pf Γ (.mem τ β) (2^235) := by
  let C := coordinateF τ
  let I := HF.Formula.mem τ θ
  let R := rank y θ β
  let Y := raw y
  let Y' := HF.Formula.mem y D
  let k := h.laws
  have u := Joint.push Γ C
  have co : Pf (C :: Γ) C 0 := get List.mem_cons_self
  have lt := belowAtRow (k.map u) (pad (extra C (ordOfReg reg)) (by decide)) co
    (extra C low) (extra C z.target)
  let j := Joint.push (C :: Γ) I
  let f := Force.comp u j
  have rankAt := atSourceBound (c.map f) (z.map f) (extra I (extra C reg)) (get List.mem_cons_self)
  have r := (rawOfMember (p:=y) (extra Y' h.target) (get List.mem_cons_self)).pf.inlineProof z.image
  let a₀ := Force.comp f (Joint.push _ R)
  let a₁ := Force.comp a₀ (Joint.push _ Y)
  have q := belowSource (τ:=τ) (θ:=θ) (β:=β) (w:=w) (y:=y) (i:=i) (x:=x) (a:=a) (k.map a₁) (reg:=extra Y (extra R (extra I (extra C reg))))
    (extra Y (extra R (extra I (extra C low)))) (extra Y (extra R (extra I co)))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (extra Y (extra R (extra I (extra C ord))))
    (extra Y (extra R (extra I (extra C z.source))))
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw ..)⟩
    ⟨get (.tail _ List.mem_cons_self),Order.Compose.small (supportSize false y θ β)⟩
  have out := (q.inlineProof (extra R (extra I (extra C r)))).inlineProof rankAt
  exact pad ((out.inlineProof lt).inlineProof (originalType h z).left.pf) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportCoordinate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportRanks
section



/-! # The rank clause of mixed raw support -/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem onNew (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (g : Guard Γ B D η e w p y τ i x a b 144)
    (reg : Pf Γ (regularF θ) 24) (low : Pf Γ (inLevelF w θ) 0)
    (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4) :
    Pf Γ (inLevelF w r) (2^236) := by
  let A := HF.Formula.mem τ β
  let B := rowF w τ i x b
  let C := HF.Formula.mem i τ
  let X := inLevelF x τ
  let Y := inLevelF b τ
  have src := g.typedAt h
  have lt := belowMixed h c g reg low layer.ordinal
  let u := Force.comp (Force.comp (Force.comp (Force.comp (Joint.push Γ A)
    (Joint.push _ B)) (Joint.push _ C)) (Joint.push _ X)) (Joint.push _ Y)
  have v := buildRank (τ:=τ) (w:=w) (i:=i) (x:=x) (a:=b) (layer.map u) (steps.map u)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),src.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have z := (done v).imp.imp.imp.imp.imp
  have size : depth (A.imp (B.imp (C.imp (X.imp (Y.imp (inLevelF w r)))))) ≤ 430 := by
    have s₁ : depth B ≤ 64 := of_decide_eq_true rfl
    have s₂ : depth X ≤ 60 := dep_in ..
    have s₃ : depth Y ≤ 60 := dep_in ..
    have s₄ := dep_in w r
    simp only [A,C,depth]; omega
  exact pad (ap (ap (ap (ap (ap (z size) lt) src.left.pf) src.right.right.left.pf)
    src.right.right.right.left.pf) src.right.right.right.right.pf) (by decide)

private theorem onMixed (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (mem : Pf Γ (.mem w M) 0) (low : Pf Γ (inLevelF w θ) 0)
    (old : Hit Γ (rank H θ α) 24) (lt : Pf Γ (.mem α β) 24)
    (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4) :
    Pf Γ (inLevelF w r) (2^236+400) := by
  let P := HF.Formula.mem w H
  let U := fresh B D η e w
  let j := Joint.push Γ U
  let i := Joint.push Γ P
  have y := (old.under P).atSlot w
  simp only [rename,renIn] at y
  have z := (y.ap (get (u:=P) (d:=0) List.mem_cons_self)).ap (extra P low)
  have first := retainRank (layer.map i) (steps.map i) z.pf (extra P lt)
  have second : Pf (U :: Γ) (inLevelF w r) (2^236+339) := by
    refine withFresh (B:=B) (D:=D) (η:=η) (e:=e) (w:=w) (d:=2^236)
      (get List.mem_cons_self) (Order.Compose.small (dep_in ..)) ?_
    intro m Δ f u p y τ i x a b g
    let v := Force.comp j u
    have k := carry v reg
    rw [renReg] at k
    rw [renIn]
    exact onNew (h.map v) (c.map v) g k (Rank.carryIn v low) (layer.map v) (steps.map v)
  exact pad (Decide.Graph.casesOr (read mix mem) (Order.Compose.small (dep_in ..))
    first second) (by decide)

private theorem boundRows (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (old : Hit Γ (rank H θ α) 24)
    (lt : Pf Γ (.mem α β) 24) (layer : Rank.Layer Γ β)
    (steps : Rank.Steps Γ β r 4) (next : Pf Γ (.mem r θ) 24) :
    Goal Γ (ranks M θ) (2^236+444) := by
  let P := HF.Formula.mem 0 M.succ
  let I := inLevelF 0 θ.succ
  let u := Force.comp (added P Γ) (Joint.push _ I)
  have a := carry u mix
  have o := carry u reg
  have t := old.map u
  rw [specMap] at a
  rw [renReg] at o
  rw [renRank] at t
  have v := onMixed (w:=0) (h.map u) (c.map u) a o
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    t (carry u lt) (layer.map u) (steps.map u)
  apply Goal.witness (P:=andF (.mem 0 θ.succ) (rank M.succ θ.succ 0)) r
  rw [Line.rename_and,renRank]
  exact (done next).leftRight (done v).imp.imp.all

private theorem atCommon (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (old : Hit Γ (rank H θ α) 24)
    (lt : Pf Γ (.mem α β) 24) (top : Pf Γ (.mem β θ) 24) :
    Goal Γ (ranks M θ) (2^236+1032) := by
  intro sz
  have L := supportLayer h.laws.ground reg top
  refine fourLevels (d:=2^236+444) h.laws.ground reg top sz ?_
  intro m Δ f i r steps next
  have z := old.map i
  have o := carry i reg
  have a := carry i mix
  rw [specMap] at a
  rw [renReg] at o
  rw [renRank] at z
  have v := boundRows (h.map i) (c.map i) a o z (carry i lt) (L.map i) steps next
  have size := (depth_rename f _).le.trans sz
  simp only [ranks,Line.rename_ex,Line.rename_and,renRank,rename] at size ⊢
  exact v size

theorem mixedRanks (h : SupportData Γ B D s η δ) (reg : Pf Γ (regularF θ) 0)
    (old : Hit Γ (ranks H θ) 123) (mix : Pf Γ (spec M V H B D η e) 0)
    (c : Common Γ B D η e) : Goal Γ (ranks M θ) (2^240) := by
  let P := andF (.mem 0 θ.succ) (rank H.succ θ.succ 0)
  let i := added P Γ
  have r := carry i reg
  rw [renReg] at r
  apply Goal.raise (d:=max 123 (2^236+1032+2^239)+48) _ (by decide)
  refine old.elim (e:=2^236+1032+2^239) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  intro sz
  refine c i false θ.succ 0 r old.opened.left.pf (Q:=ranks M.succ θ.succ)
    (d:=2^236+1032) sz ?_
  intro m Δ f u β top hi cov
  have j := Force.comp i u
  have o := carry j reg
  have a := carry j mix
  have t := old.opened.right.map u
  rw [renReg] at o
  rw [specMap] at a
  rw [renRank] at t
  have l := atCommon (h.map j) cov a (pad o (by decide)) t hi top
  have size := (depth_rename f _).le.trans sz
  simp only [ranks,Line.rename_ex,Line.rename_and,renRank,rename] at size ⊢
  exact l size

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportRanks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndex
section


/-! # Mixed row indices inherit the common bound for images -/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem indexAt (h : Hit Γ (idx y τ j) d) (r : Pf Γ (hasF y τ i x a) 144) :
    Pf Γ (.mem i j) (max (d+6) 144+1) := by
  have q := ((h.atSlot i).atSlot x).atSlot a
  exact (q.ap r).pf

private theorem indexOfGuard (E : EqEnv Γ)
    (z : Guard Γ B D η e w p y τ i x a b 144) (common : Covers Γ true B D η e θ β)
    (eq : Pf Γ (.eq θ τ) 2048) (iy : Pf Γ (.eq j i) 2048) :
    Pf Γ (.mem j β) (2^234+3000) := by
  let P := HF.Formula.mem η θ
  have late := ap (E.mem (E.refl η) (E.symm eq)) z.later
  have raw : Hit (P :: Γ) (idx y θ β) (2^234) := common (Joint.push Γ P) p y
    (get List.mem_cons_self) (extra P z.selector) (extra P z.image) (extra P z.linked)
  have moved := raw.pf.inlineProof late
  have t : ∀ l, Pf Γ (.eq (three y θ β l) (three y τ β l)) 2048 :=
    Fin.cases (pad (E.refl y) (by decide)) (Fin.cases eq
      (Fin.cases (pad (E.refl β) (by decide)) (fun l => l.elim0)))
  have sz : depth (idx (0 : Fin 3) 1 2) ≤ 100 := supportSize true ..
  have u := E.substitute (idx (0 : Fin 3) 1 2) (sz.trans (by decide))
    (three y θ β) (three y τ β) t
  rw [renIdx,renIdx] at u
  have v : Hit Γ (idx y τ β) (2^234+2100) :=
    ⟨pad (ap u moved) (by omega),Order.Compose.small (supportSize true y τ β)⟩
  exact pad (ap (E.mem (E.symm iy) (E.refl β)) (indexAt v z.source)) (by decide)

private theorem sameIndex (E : EqEnv Γ)
    (z : Guard Γ B D η e w p y τ i x a b 144) (common : Covers Γ true B D η e θ β)
    (q : Pf Γ (rowF w θ j x' a') 24) :
    Pf Γ (.mem j β) (2^234+3192) := by
  refine openRow (Q:=.mem j β) (e:=2^234+3096) q (of_decide_eq_true rfl) ?_
  intro m Δ f u _ _ t
  have g := z.map u
  refine openRow (Q:=.mem (f j) (f β)) (e:=2^234+3000) g.target (of_decide_eq_true rfl) ?_
  intro v Ξ l k _ _ r
  have h := Force.comp u k
  have D := E.map h
  have ⟨eq,iy,_⟩ := (t.map k).compare r D
  exact indexOfGuard D (z.map h) (common.map h) eq iy

private theorem reclaimIndex (E : EqEnv Γ) (z : Pf Γ (fresh B D η e w) 0)
    (q : Pf Γ (rowF w θ j x a) 24) (c : Covers Γ true B D η e θ β) :
    Pf Γ (.mem j β) (2^234+3192+339) := by
  refine withFresh (d:=2^234+3192) z (of_decide_eq_true rfl) ?_
  intro m Δ f u _ _ _ _ _ _ _ g
  have v := carry u q
  rw [renRow] at v
  exact sameIndex (E.map u) g (c.map u) v

private theorem headIndex (ord : Pf Γ (ordinalFormula β) 152)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24)
    (v : Pf Γ (.mem w H) 0) (q : Pf Γ (rowF w θ j x a) 24) :
    Pf Γ (.mem j β) 182 := by
  have row : Pf Γ (hasF H θ j x a) 60 := by
    refine Goal.witness (P:=andF (.mem 0 H.succ) (rowF 0 θ.succ j.succ x.succ a.succ))
      (d:=48) w ?_ (of_decide_eq_true rfl)
    rw [Line.rename_and,renRow]
    exact (done v).leftRight (done q)
  exact Order.Compose.trans ord prev (indexAt old (pad row (by decide)))

theorem mixedIndex (E : EqEnv Γ) (ord : Pf Γ (ordinalFormula β) 152)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Covers Γ true B D η e θ β)
    (r : Pf Γ (hasF M θ j x a) 0) : Pf Γ (.mem j β) (2^235) := by
  let P := andF (.mem 0 M.succ) (rowF 0 θ.succ j.succ x.succ a.succ)
  let A := HF.Formula.mem 0 H.succ
  let R := fresh B.succ D.succ η.succ e.succ 0
  have h : Hit Γ (ex P) 0 := ⟨r,of_decide_eq_true rfl⟩
  let i := added P Γ
  have u := carry i mix
  have o := carry i ord
  have t := old.map i
  rw [specMap] at u
  rw [renOrd] at o
  rw [renIdx] at t
  have v := h.opened.right.pf
  have z := read u h.opened.left.pf
  have y := headIndex (extra A o) (t.under A) (extra A (carry i prev))
    (w:=0) (get List.mem_cons_self) (extra A v)
  have k := Joint.push (P :: Γ.map (rename Fin.succ)) R
  have g := Force.comp i k
  have l := reclaimIndex (E.map g) (w:=0) (get (u:=R) List.mem_cons_self)
    (extra R v) (c.map g)
  have q := Decide.Graph.casesOr z (of_decide_eq_true rfl) y l
  exact pad (h.elim (p:=.mem j β) (done q) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndices
section


/-! # The index clause of mixed raw support -/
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem indexBound (E : EqEnv Γ) (ord : Pf Γ (ordinalFormula θ) 48)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24) (next : Pf Γ (.mem β θ) 24)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Covers Γ true B D η e θ β) :
    Goal Γ (Order.Compose.indices M θ) (2^235+50) := by
  let P := hasF M.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have o := carry u (ordinalDown ord next)
  have h := carry u mix
  have t := old.map u
  rw [renOrd] at o
  rw [specMap] at h
  rw [renIdx] at t
  have v := mixedIndex (x:=1) (j:=2) (a:=0) (E.map u) o t (carry u prev) h (c.map u)
    (get List.mem_cons_self)
  apply Goal.witness (P:=andF (.mem 0 θ.succ) (idx M.succ θ.succ 0)) β
  rw [Line.rename_and,renIdx]
  exact (done next).leftRight (done v).imp.all.all.all

theorem mixedIndices (E : EqEnv Γ) (co : Pf Γ (coordinateF θ) 0)
    (old : Hit Γ (Order.Compose.indices H θ) 123)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Common Γ B D η e) :
    Goal Γ (Order.Compose.indices M θ) (2^240) := by
  let P := andF (.mem 0 θ.succ) (idx H.succ θ.succ 0)
  let i := added P Γ
  have r := carry i co
  rw [renCoord] at r
  apply Goal.raise (d:=max 123 (2^235+50+2^239)+48) _ (by decide)
  refine old.elim (e:=2^235+50+2^239) ?_
  rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
  intro sz
  refine c i true θ.succ 0 r old.opened.left.pf (Q:=Order.Compose.indices M.succ θ.succ)
    (d:=2^235+50) sz ?_
  intro m Δ f u β top hi cov
  have j := Force.comp i u
  have o := carry j (ordOfReg (regularAt co))
  have h := carry j mix
  have t := old.opened.right.map u
  rw [renOrd] at o
  rw [specMap] at h
  rw [renIdx] at t
  have l := indexBound (E.map j) o t hi top h cov
  have q : depth (Order.Compose.indices (f M.succ) (f θ.succ)) ≤ 430 :=
    of_decide_eq_true rfl
  exact l q

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndices
