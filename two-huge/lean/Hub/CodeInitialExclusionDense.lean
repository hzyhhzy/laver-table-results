import Hub.CodeSitePowerShortEarlier
import Hub.CodeInitialExclusionTablesScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDense
section


/-! # From ground rows to the quantifier over arbitrary names

To deny a row at an arbitrary index is to deny it below every stronger
condition. Decode the index once under this denial and transport the
denial to the checked representative. A row for that representative
now suffices at any further refinement.
-/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open CodeInduction.ForcedFinish
open SetArithmetic (three)
open GraphKit (depth)
open Force (Pf Site pad ap comp carry checkAt edge carryValid carryEdge)
open DC.First
open Q5Bounds.Choice (solution)
open HeadForcing.Dependent (History atIndex nextLaw)
open Atoms.EqLogic (eqAt memAt)
open Decide (carryCheck)
open private lower from Hub.CodeSiteBuildRows

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p q t η R X u i a : Fin n}

private theorem asMem {σ : Fin 5 → Fin n}
    (h : Pf Γ (tr q w.carrier w.order σ (.mem 0 4)) 0) : Pf Γ (memAt w q (σ 0) (σ 4)) 0 := h

private theorem asBot {σ : Fin 5 → Fin n} {d} (h : Pf Γ .bot d) :
    Pf Γ (tr q w.carrier w.order σ .bot) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Dense.map {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (rows : Dense Γ w p η R X u) (j : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (f p) (f η) (f R) (f X) (f u) := by
  intro k Ξ g l
  exact rows (comp j l)

private theorem strongChallenge (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (mem : Pf Γ (memAt w q i t) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (ex (ex atIndex)))
      (2^249+2^247+208+10) := by
  refine introAt (d:=2^249+2^247+208) (a:=denial) (b:=.bot) _
    (by decide +kernel) ?_
  intro b Θ h r z hz zq no
  rw [rowMap] at no ⊢
  have oq := pad vq (by decide : 0 ≤ 512)
  have vq' := carryValid r oq
  have vz : Pf Θ (Force.valid (w.map h) z) 512 := pad hz (by decide)
  have zp := chainJoin (O.map r) (carryValid r vp) vq' vz zq (carryEdge r qp)
  have now := lower (A.map r) vq' vz zq (Foundation.carryMem r mem)
  refine asBot (w:=w.map h) (q:=z) ?_
  exact challenge (R:=h R) (X:=h X) (u:=h u) (i:=h i)
    (A.map r) (O.map r) (E.map r) (carryValid r vp) vz zp
    (carryCheck r ct) (pad now (by decide)) no (Dense.map rows r)

private theorem givenRow (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (mem : Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (.mem 0 4)) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (ex (ex atIndex)))
      (2^249+2^247+208+10) := by
  have old := asMem (w:=w) (σ:=Fin.cases i (tail R X t u)) mem
  change Pf Γ (memAt w q i t) 0 at old
  exact strongChallenge rows A O E vp ct vq qp old

private theorem one (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512) (i : Fin n) :
    Pf Γ (tr p w.carrier w.order (Fin.cases i (tail R X t u))
      (.imp (.mem 0 4) (ex (ex atIndex)))) (2^249+2^247+208+10+10) := by
  refine introAt (σ:=Fin.cases i (tail R X t u)) (C:=w.carrier) (D:=w.order)
    (d:=2^249+2^247+208+10) (a:=.mem (0:Fin 5) 4) (b:=ex (ex atIndex))
    p (by decide +kernel) ?_
  intro k Ξ g l q hq qp mem
  have atNew := givenRow (i:=g i) (q:=q) (Dense.map rows l) (A.map l) (O.map l)
    (E.map l) (carryValid l vp) (carryCheck l ct) hq qp
  rw [← rowMap] at atNew
  exact atNew mem

theorem Dense.rows (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512) :
    Pf Γ (tr p w.carrier w.order (Fin.cases u (three R X t)) nextLaw) (2^249+2^248) := by
  refine pad (introEvery (φ:=.imp (.mem 0 4) (ex (ex atIndex)))
    (d:=2^249+2^247+208+10+10) (by decide +kernel) ?_) (by decide)
  intro m Δ f j i
  have arg : f ∘ Fin.cases u (three R X t) = tail (f R) (f X) (f t) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))
  rw [arg]
  exact one (Dense.map rows j) (A.map j) (O.map j) (E.map j)
    (carryValid j vp) (carryCheck j ct) i

theorem Dense.solution (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (hist : Pf Γ (History w p t X u) (2^249)) :
    Pf Γ (tr p w.carrier w.order (three R X t) solution) (2^250) :=
  emitSolution A O vp hist (Dense.rows rows A O E vp ct)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPath
section



/-! # From paths in the larger order to exclusion

A path producer can refine the condition before fixing a sequence.
After the sequence has been chosen, each of its ground rows may be
established on another dense set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit.Premise (atIndex)
open Force (Pf Site K pad ap get carry comp)
open HeadForcing.Dependent (History)
open private renameId from Hub.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)} {p t η C B R X : Fin n}

def AcceptPath (Γ : List (HF.Formula n)) (p t η C B R X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v u, Pf Δ (.mem v (f C)) 512 → Pf Δ (entry (f B) v (f p)) (2^249) →
      Pf Δ (History ⟨f C,f B,f p⟩ v (f t) (f X) u) (2^249) →
      Dense Δ ⟨f C,f B,f p⟩ v (f η) (f R) (f X) u → Pf Δ .bot (2^250+5)

theorem Reply.accept (r : Reply Γ p t C B R X)
    (A : Foundation.Data Γ ⟨C,B,p⟩) (O : Force.Preorder Γ ⟨C,B,p⟩)
    (E : Order.EqEnv Γ) (ct : Pf Γ (Force.checkAt t η) 120) :
    AcceptPath Γ p t η C B R X := by
  intro m Δ f i v u vv vp hist rows
  exact r i v (pad vv (by decide)) (pad vp (by decide))
    (Dense.solution rows (A.map i) (O.map i) (E.map i) vv
      (pad (Decide.carryCheck i ct) (by decide)) hist)

def Paths (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Foundation.Data Γ ⟨C,B,q⟩ → Foundation.Data Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → AcceptPath Γ q t η C' B' r' x' →
    Pf Γ .bot (2^250+2^248)

theorem Paths.positive {Φ : List (HF.Formula 7)} (a : Paths Φ) :
    Positive (foundationTheory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z im low high v qp parts reply
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  have k : Force.extend f foundationTheory Γ := fun _ h => i _ (List.mem_append_left _ h)
  have w := applyTwo (P:=.mem 0 1) (by decide) c.part.test
    (conditionFixed c.toCore low v) (pad im.carrier (by decide))
  have e : Pf Γ (.mem q C') (2^248+125) := ap (w.left (of_decide_eq_true rfl)) v
  have u := Force.addContext Γ (.mem q C')
  have yes : AcceptPath Γ q t η C' B' r' x' := reply.accept (foundation k (high.pre q)) (high.pre q) c.upper.eq z.check
  have e₁ := carry u o
  have e₂ := carry u qp
  rw [renameId] at e₁ e₂
  have d := a (comp j u) (c.map u) e₁ p t η r x C B T C' B' r' x' q
    (z.map u) (im.map u) (low.map u) (high.map u) (carry u v) e₂ (parts.map u)
    (foundation (comp k u) ((low.map u).pre q))
    (foundation (comp k u) ((high.map u).pre q)) (get List.mem_cons_self)
    (fun l => yes (comp u l))
  exact (e.cut d).enlarge (of_decide_eq_true rfl) (by decide)

theorem ofPaths {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^236)
    (stable : Stable Φ) (a : Paths Φ) : Exclusion := by
  refine ofPositive (Shared.append foundationPaid s) ?_ ?_
    (by have z : Stable foundationTheory := Stable.closedMap _ id; exact fun {_} f g e => Stable.append z stable f g e) a.positive
  · intro p h
    exact (List.mem_append.mp h).elim (foundationCost p) (cost p)
  · rw [List.length_append,foundationLength]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPath
