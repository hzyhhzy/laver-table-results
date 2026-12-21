import Hub.CodeGroundUniversal
import Hub.CodeRowTheory
import Hub.CodeSetEqRegular
import Hub.CodeGroundReflection
import Hub.CodeCheckChild
import Hub.CodeOwnerNames
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChainActive
section



/-! # Opening the chain z ∈ a ∈ b ∈ x for an active child z of x -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open Atoms.EqLogic (activeDepth)
open Atoms.Mem (cap cheap)
open SetProof.Order (EqEnv)
open private SetProof.Order.support SetProof.Order.witnesses SetProof.Order.partsOf from Hub.CodeGroundUniversal

variable {v : HF.Formula n}

def Path (Γ : List (HF.Formula n)) (z x : Fin n) (v : HF.Formula n) (e : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (.mem (f z) a) 80 → Pf Δ (.mem a b) 80 → Pf Δ (.mem b (f x)) 80 →
      Pf Δ (rename f v) e

theorem Path.map (a : Path Γ z x v e) (i : Force.extend f Γ Δ) :
    Path Δ (f z) (f x) (rename f v) e := by
  intro m Λ g j u b zu ub bx
  rw [Line.rename_comp]
  exact a (comp i j) u b zu ub bx

private theorem fromOrdered (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (o : Pf Γ (ordered z y t) 24) (m : Pf Γ (.mem t x) 24) :
    Pf Γ v (e+99) := by
  let j := Prepared.shiftSlots n 2
  let Δ := SetProof.Order.witnesses z y t :: Γ.map (rename j)
  have i : Force.extend j Γ Δ := fun _ g => .tail _ (List.mem_map_of_mem g)
  have parts : Order.Parts Δ (j z) (j y) (j t) 1 0 :=
    SetProof.Order.partsOf List.mem_cons_self
  have h := eqs.map i
  have g : Pf Δ (.mem (j t) (j x)) 80 := pad (carry i m) (by decide)
  have body := c i 1 (j t) (h.leftMem parts.singleton) (h.leftMem parts.outer) g
  exact pad (Prepared.openBlock (n:=n) (m:=2) (v:=v) (e:=e) (u:=SetProof.Order.witnesses z y t)
    o body (of_decide_eq_true rfl) k) (by omega)

private theorem fromEntry (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (b : Pf Γ (entry x z y) 24) :
    Pf Γ v (e+147) := by
  let pair := andF (ordered z.succ y.succ 0) (.mem 0 x.succ)
  let Δ := pair :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have h : Pf Δ pair 0 := get List.mem_cons_self
  have k' : price (rename Fin.succ v) + 64 ≤ K := by rwa [price,depth_rename]
  have o := fromOrdered (eqs.map i) k' (Path.map c i)
    (h.left (of_decide_eq_true rfl)) (h.right (of_decide_eq_true rfl))
  exact pad (b.exE (q:=v) o (of_decide_eq_true rfl) k) (by omega)

private theorem openTag {l : HF.Formula (n+1)} (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (h : Pf Γ (ex (andF (entry x.succ z.succ 0) l)) 0)
    (dep : depth (ex (andF (entry x.succ z.succ 0) l)) ≤ 100) : Pf Γ v (e+195) := by
  let pair := andF (entry x.succ z.succ 0) l
  let Δ := pair :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have b : Pf Δ pair 0 := get List.mem_cons_self
  have d : depth pair ≤ 100 := by rw [depth_ex] at dep; exact Nat.le_trans (Nat.le_add_right _ 3) dep
  have k' : price (rename Fin.succ v) + 64 ≤ K := by rwa [price,depth_rename]
  have a := fromEntry (eqs.map i) k' (Path.map c i) (b.left (cap d (by decide)))
  exact pad (h.exE (q:=v) a (cheap dep (by decide)) k) (by omega)

theorem fromActive (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (h : Pf Γ (Atoms.EqLogic.active w p z x) 0) : Pf Γ v (e+195) := by
  have d := activeDepth w p z x
  unfold Atoms.EqLogic.active Q5Bounds.Choice.SetForcing.Certificate.activeF at h d
  exact openTag eqs k c h (d.trans (by decide))

theorem viaActive (eqs : EqEnv Γ) (a : depth u ≤ 2^250)
    (ih : Pf Γ (eval (beforeF (box (box u))) σ x) 0)
    (h : Pf Γ (Atoms.EqLogic.active w p z x) 0) : Pf Γ (eval u σ z) 355 := by
  refine fromActive (e:=160) eqs (by rw [price,evalDepth]; unfold K; omega) ?_ h
  intro m Δ f i a₁ b m₁ l g
  rw [mapEval]
  exact atThree a (carryEval i ih) m₁ l g

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChainActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChainInduction
section


/-! # Induction on active children by two strengthenings of ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open private renameId from Hub.CodeSetBlock
open SetProof.Order (EqEnv extra)

def children (w : Site r) (u : HF.Formula (r+1)) : HF.Formula (r+1) :=
  let s := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.imp (Atoms.EqLogic.active s 0 1 2)
    (eval u (fun i => i.succ.succ.succ) 1)))

def activeProgress (w : Site r) (u : HF.Formula (r+1)) : HF.Formula r :=
  .all (.imp (children w u) u)

def principle (w : Site r) (u : HF.Formula (r+1)) : HF.Formula r :=
  .imp (activeProgress w u) (.all u)

theorem evalZero (u : HF.Formula (r+1)) : eval u Fin.succ 0 = u := by
  rw [eval,show (Fin.cases 0 Fin.succ : Fin (r+1) → Fin (r+1)) = id
    from funext (Fin.cases rfl fun _ => rfl),renameId]

variable {s : Site r} {Λ : List (HF.Formula (r+1))} {Θ : List (HF.Formula r)}

theorem childrenDepth (s : Site r) (a : depth u ≤ 2^250) :
    depth (children s u) ≤ 2^250 + 3 := by
  have i := Atoms.EqLogic.activeDepth (((s.map Fin.succ).map Fin.succ).map Fin.succ) 0 1 2
  simp only [children,depth,evalDepth]
  omega

private theorem recover (eqs : EqEnv Λ) (a : depth u ≤ 2^250)
    (ih : Pf Λ (beforeF (box (box u))) 0) : Pf Λ (children s u) 365 := by
  let a₀ := Atoms.EqLogic.active (((s.map Fin.succ).map Fin.succ).map Fin.succ) 0 1 2
  let Δ := a₀ :: (Λ.map (rename Fin.succ)).map (rename Fin.succ)
  have g : Force.extend Fin.succ Λ (Λ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have i : Force.extend (Fin.succ ∘ Fin.succ) Λ Δ := comp g Atoms.Mem.bind
  have h : Pf Λ (eval (beforeF (box (box u))) Fin.succ 0) 0 := by rwa [evalZero]
  have b : Pf Δ (eval u (fun t => t.succ.succ.succ) 1) 355 :=
    viaActive (eqs.map i) a (carryEval i h) (get (u:=a₀) List.mem_cons_self)
  have dep := childrenDepth s a
  apply b.impI.allI.allI.enlarge _ le_rfl
  simp only [price,children,depth] at dep ⊢
  unfold a₀ K
  omega

private theorem strengthen (a : depth u ≤ 2^250) (b : Pf Λ u d)
    (ih : Pf Λ (beforeF (box (box u))) 0) : Pf Λ (box (box u)) (d+114) := by
  have h₁ := boxDepth u
  have h₂ := boxDepth (box u)
  rw [← evalZero u] at b
  rw [← evalZero (beforeF (box (box u)))] at ih
  have v := trim (by omega) (by omega) ih
  have t := trim (by omega) (by omega) v
  rw [← evalZero (box (box u))]
  exact pad (joinBox (by omega) (joinBox (by omega) b t) v) (by omega)

private theorem step (eqs : EqEnv Θ) (a : depth u ≤ 2^250)
    (g : Pf Θ (activeProgress s u) 0) :
    Pf Θ (progressiveF (box (box u))) 486 := by
  let p := beforeF (box (box u))
  let Δ := p :: Θ.map (rename Fin.succ)
  have ih : Pf Δ p 0 := get List.mem_cons_self
  have dep := childrenDepth s a
  have k : price (activeProgress s u) ≤ K := by
    simp only [price,activeProgress,depth,K]; omega
  have x := extra p (g.fresh.enlarge (max_le le_rfl k) le_rfl)
  have q := ap x (recover (s:=s) (eqs.next p) a ih)
  have h := strengthen a q ih
  have z := boxDepth u
  have z' := boxDepth (box u)
  apply h.impI.allI.enlarge
  · simp only [price,depth,p,beforeF,depth_rename,K]
    omega
  · decide

private theorem project (a : depth u ≤ 2^250) (h : Pf Θ (.all (box (box u))) d) :
    Pf Θ (.all u) (d+54) := by
  have z := boxDepth u
  have z' := boxDepth (box u)
  have k : price (.all (box (box u))) ≤ K := by simp only [price,depth,K]; omega
  have b := h.fresh.enlarge (max_le le_rfl k) le_rfl
  rw [← evalZero (box (box u))] at b
  have v := (splitBox (by omega) (splitBox (by omega) b).1).1
  rw [evalZero] at v
  apply v.allI.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem ofOrdinary (eqs : EqEnv Θ) (a : depth u ≤ 2^250)
    (ord : Pf Θ (inductionF (box (box u))) d) :
    Pf Θ (principle s u) (d+1024) := by
  let p := activeProgress s u
  have g : Pf (p :: Θ) p 0 := get List.mem_cons_self
  have e := step (eqs.push p) a g
  have b := ap (extra p ord) e
  have dep := childrenDepth s a
  apply (project a b).impI.enlarge
  · simp only [p,activeProgress,price,depth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChainInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness
section



/-! # Eliminating the two witnesses in a membership test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open Atoms.Mem (link hit sample found linkDepth sampleDepth foundDepth cap cheap useMem bind)

theorem hitEq (w : Site n) (p x y : Fin n) :
    hit w p x y = ex (andF (Atoms.EqLogic.active (w.map Fin.succ) p.succ 0 y.succ)
      (eqAt (w.map Fin.succ) p.succ x.succ 0)) := rfl

theorem carryMem (i : Force.extend f Γ Δ) (h : Pf Γ (memAt w p x y) d) :
    Pf Δ (memAt (w.map f) (f p) (f x) (f y)) d := by
  rw [← renMem]
  exact carry i h

theorem openHit (h : Pf Γ (hit w p x y) d)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z, Pf Δ (Atoms.EqLogic.active (w.map f) (f p) z (f y)) 512 →
        Pf Δ (eqAt (w.map f) (f p) (f x) z) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d e + 48) := by
  rw [hitEq] at h
  let pair := andF (Atoms.EqLogic.active (w.map Fin.succ) p.succ 0 y.succ)
    (eqAt (w.map Fin.succ) p.succ x.succ 0)
  have pd : depth pair ≤ 96 := by
    have a := Atoms.EqLogic.activeDepth (w.map Fin.succ) p.succ 0 y.succ
    have b := Atoms.EqLogic.eqDepth (w.map Fin.succ) p.succ x.succ 0
    unfold pair
    rw [depth_and]
    omega
  have b : Pf (pair :: Γ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have c := cap pd (by decide)
  have no := body (bind (Γ:=Γ) (a:=pair)) 0 (pad (b.left c) (by decide))
    (pad (b.right c) (by decide))
  have ed : depth (ex pair) ≤ 100 := by rw [GraphKit.depth_ex]; omega
  exact h.exE (q:=.bot) no (cheap ed (by decide)) (by change 24 + 64 ≤ K; decide)

theorem openFound (h : Pf Γ (found w p x y) d)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ u z, Pf Δ (valid (w.map f) u) 512 →
        Pf Δ (edge (w.map f) u (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) u z (f y)) 512 →
        Pf Δ (eqAt (w.map f) u (f x) z) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d e + 120) := by
  have i := bind (Γ:=Γ) (a:=sample w p x y)
  have a : Pf (sample w p x y :: Γ.map (rename Fin.succ)) (sample w p x y) 0 :=
    get List.mem_cons_self
  have c := cap (sampleDepth w p x y) (by decide)
  have l := a.left c
  have t := cap (linkDepth (w.map Fin.succ) 0 p.succ) (by decide)
  have no := openHit (e:=e) (a.right c) (by
    intro k Λ g j z act eq
    exact body (comp i j) (g 0) z (pad (carryValid j (l.left t)) (by decide))
      (pad (carryEdge j (l.right t)) (by decide)) act eq)
  exact pad (h.exE (q:=.bot) no (cheap (foundDepth w p x y) (by decide))
    (by change 24 + 64 ≤ K; decide)) (by omega)

theorem witness (h : Pf Γ (memAt w p x y) d) (v : Pf Γ (valid w q) e)
    (l : Pf Γ (edge w q p) e) {k : Nat}
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ u z, Pf Δ (valid (w.map f) u) 512 →
        Pf Δ (edge (w.map f) u (f q)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) u z (f y)) 512 →
        Pf Δ (eqAt (w.map f) u (f x) z) 512 → Pf Δ .bot k) :
    Pf Γ .bot (max (max d e) k + 160) := by
  have l' := v.andI l (cap (linkDepth w q p) (by decide))
  exact pad (openFound (useMem h l') body) (by omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationDensity
section



/-! # Density below a forced predecessor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

variable {t u v j : Fin n}

theorem liftFalse (i : Force.extend f Γ Δ)
    (h : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T) :
    Pf Δ (tr (w.map f) (f t) (Fin.cases (f b) (f ∘ σ)) (N φ)) T := by
  rw [← mapCases]
  exact carryTr i h

theorem expandSmall {a : HF.Formula n} (x : Pf Γ a 512) : Pf Γ a T :=
  pad x (by decide)

/-- At the last condition, the child hypothesis applies to the *original*
live predecessor, even though the two child witnesses need not be live. -/
theorem refuteAt (_a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vv : Pf Γ (valid w v) 512) (vt : Pf Γ (edge w v t) (T+5))
    (vq : Pf Γ (edge w v q) (T+25))
    (act : Pf Γ (Atoms.EqLogic.active w v z x) 512) (eq : Pf Γ (eqAt w v b z) (T+6)) :
    Pf Γ .bot (T+50) := by
  have yes := specializeClaim (e:=T+25) hh (specializeChild hh c act)
    (pad vv (by decide)) vq (pad nb (by decide)) (pad eq (by decide))
  have small : depth (N φ) ≤ B+4 := by
    unfold F at hh
    simp only [depth,B]
    omega
  have bad := Force.mp (a:=φ) (b:=.bot) small no
    (pad vv (by decide)) (pad vt (by decide)) yes
  exact pad bad (by decide)

theorem secondWitness (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vq : Pf Γ (valid w q) T) (vt : Pf Γ (valid w t) T) (vu : Pf Γ (valid w u) 512)
    (ut : Pf Γ (edge w u t) 512) (uq : Pf Γ (edge w u q) (T+20))
    (eq : Pf Γ (eqAt w u b j) 512) (mem : Pf Γ (memAt w u j x) (T+20)) :
    Pf Γ .bot (T+220) := by
  have self := Force.self a.order (expandSmall vu)
  apply pad (witness (k:=T+50) mem (pad (expandSmall vu) (by decide)) self ?_) (by decide)
  intro m Δ f i v z vv v_u act e
  have g := a.map i
  have eq' := descendEq g (carryValid i vu) vv v_u (carryEq i eq)
  have b_z := combineEq g vv eq' e
  have v_t := chain g (carryValid i vt) (expandSmall (carryValid i vu))
    (expandSmall vv) v_u (carryEdge i ut)
  have v_q := chain g (carryValid i vq) (expandSmall (carryValid i vu))
    (expandSmall vv) v_u (carryEdge i uq)
  exact refuteAt g hh (carryChildren i c) (carryName i nb) (liftFalse i no) vv
    (pad v_t (by decide)) (pad v_q (by decide)) act b_z

theorem firstWitness (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (vs : Pf Γ (valid w s) T) (vt : Pf Γ (valid w t) T)
    (pq : Pf Γ (edge w p q) 512) (sp : Pf Γ (edge w s p) T) (ts : Pf Γ (edge w t s) T)
    (eq : Pf Γ (eqAt w p y x) 512) (mem : Pf Γ (memAt w s b y) T) :
    Pf Γ .bot (T+400) := by
  have tp := chain a (expandSmall vp) vs vt ts sp
  apply pad (witness (k:=T+220) mem vt ts ?_) (by decide)
  intro m Δ f i u j vu ut act e
  have g := a.map i
  have up := chain g (expandSmall (carryValid i vp)) (carryValid i vt) (expandSmall vu)
    ut (carryEdge i tp)
  have uq := chain g (carryValid i vq) (expandSmall (carryValid i vp)) (expandSmall vu)
    up (carryEdge i pq)
  have jx := includeChild g (carryValid i vp) vu up (carryEq i eq) act
  exact secondWitness g hh (carryChildren i c) (carryName i nb) (liftFalse i no)
    (carryValid i vq) (carryValid i vt) vu ut (pad uq (by decide)) e (pad jx (by decide))

/-- Open a hypothetical negation one condition lower. This proves the
double negation with only a constant height increment before the cut. -/
theorem forceBeforeAt (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (vs : Pf Γ (valid w s) T)
    (pq : Pf Γ (edge w p q) 512) (sp : Pf Γ (edge w s p) T)
    (eq : Pf Γ (eqAt w p y x) 512) (mem : Pf Γ (memAt w s b y) T) :
    Pf Γ (tr w s (Fin.cases b σ) φ) (D-100) := by
  have i := Force.intoBelow Γ w s (Fin.cases b σ) (N φ)
  have no := Force.topForced Γ w s (Fin.cases b σ) (N φ)
  rw [mapCases] at no
  have refuted := firstWitness (a.map i) hh (carryChildren i c) (carryName i nb) no
    (carryValid i vq) (carryValid i vp) (carryValid i vs)
    (Force.topValid Γ w s (Fin.cases b σ) (N φ)) (carryEdge i pq) (carryEdge i sp)
    (Force.topEdge Γ w s (Fin.cases b σ) (N φ)) (carryEq i eq) (carryMem i mem)
  have sm : depth φ ≤ B := hh.trans (by decide)
  have sn : depth (N (N φ)) ≤ B+4 := by simp only [depth]; omega
  have nn := Force.impI (Γ:=Γ) (w:=w) (p:=s) (σ:=Fin.cases b σ)
    (a:=N φ) (b:=.bot) sn refuted
  have yes := Force.feed (a:=φ) (σ:=Fin.cases b σ) (d:=T+80*depth φ+80)
    a.order vs sn (by omega) nn (fun l v h => Force.stable l v sm h)
  exact pad yes (by unfold F at hh; unfold T D; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationDensity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundation
section



/-! # Deriving the ground induction step from progressivity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open private Force.trRename from Hub.CodeSiteTagRank

private theorem skipName {y : Fin n} :
    (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ Fin.cases y σ)) ∘
      (Fin.cases 0 (fun i : Fin r => i.succ.succ)) =
      Fin.cases (Fin.succ (0 : Fin (n+1))) ((Fin.succ ∘ Fin.succ) ∘ σ) :=
  funext (Fin.cases rfl fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem predecessor (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (pq : Pf Γ (edge w p q) 512) (eq : Pf Γ (eqAt w p y x) 512) :
    Pf Γ (tr w p (Fin.cases y σ) (beforeF φ)) (D-80) := by
  have h : depth (beforeF φ) ≤ B+4 := by
    unfold F at hh
    simp only [beforeF,depth,depth_rename,B]
    omega
  have i := Force.intoBinder Γ w
  let τ : Fin (r+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ Fin.cases y σ)
  have j := Force.intoBelow (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1)
  have k := comp i j
  have m : Pf _ (memAt ((w.map Fin.succ).map Fin.succ) 0 (Fin.succ 0) y.succ.succ) T :=
    Force.topForced (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1)
  have name' := carryName j (Force.topName Γ w)
  have yes := forceBeforeAt (p:=p.succ.succ) (b:=Fin.succ 0) (s:=0) (y:=y.succ.succ)
    (a.map k) hh (carryChildren k c)
    name' (carryValid k vq) (carryValid k vp)
    (Force.topValid (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1))
    (carryEdge k pq) (Force.topEdge (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1))
    (carryEq k eq) m
  apply pad (Force.allI (d:=D-90) h ?_) (by decide)
  apply Force.impI (d:=D-100) (by rw [beforeF,depth] at h; omega)
  rw [Force.trRename,skipName]
  exact yes

theorem progressAt (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T)
    (vp : Pf Γ (valid w p) 512) (pq : Pf Γ (edge w p q) 512)
    (ny : Pf Γ (named w y) T) (eq : Pf Γ (eqAt w p y x) 512) :
    Pf Γ (tr w p (Fin.cases y σ) φ) (D-70) := by
  have h : depth (progressiveF φ) ≤ B+4 := by
    unfold F at hh
    simp only [progressiveF,beforeF,depth,depth_rename,B]
    omega
  have pr := Force.allE h prog ny
  have pred := predecessor a hh c vq vp pq eq
  exact pad (Force.mp (a:=beforeF φ) (b:=φ) (e:=D-80)
    (by rw [progressiveF,depth] at h; omega) pr
    (pad vp (by decide)) (pad pq (by decide)) pred) (by decide)

set_option maxHeartbeats 650000 in
theorem proveClaim (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T) :
    Pf Γ (claim w q x σ φ) (D-54) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let Δ := Atoms.EqLogic.lower Γ w q
  have i : Force.extend Fin.succ Γ Δ := Atoms.EqLogic.liftLower Γ w q
  have v : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have l : Pf Δ (edge w' 0 q.succ) 512 := get List.mem_cons_self
  let Λ := eqAt w'' (Fin.succ 0) 0 x.succ.succ :: Force.binder Δ w'
  have j : Force.extend Fin.succ Δ Λ := fun _ u => .tail _ (Force.intoBinder Δ w' _ u)
  have k := comp i j
  have ny : Pf Λ (named w'' 0) T := get (.tail _ List.mem_cons_self)
  have eq : Pf Λ (eqAt w'' (Fin.succ 0) 0 x.succ.succ) 512 := get List.mem_cons_self
  have v' := carryValid j v
  have l' := carryEdge j l
  have yes := progressAt (p:=Fin.succ 0) (y:=0) (a.map k) hh (carryChildren k c)
    (carryValid k vq) (carryTr k prog) v' l' ny eq
  have room := claimDepth w q x σ hh
  apply yes.impI.impI.allI.impI.impI.allI.enlarge _ (by decide)
  simp only [Site.map,w'',w',claim,atCondition,
    compareAt,price,depth,K,Function.comp_def] at room ⊢
  omega

theorem proveStep (a : Data Γ w) (hh : depth φ ≤ F)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T) :
    Pf Γ (stepFormula w q σ φ) D := by
  let h := childClaims (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=h)
  have yes := proveClaim (x:=0) (a.map i) hh (get List.mem_cons_self)
    (carryValid i vq) (carryTr i prog)
  have room := stepDepth w q σ hh
  apply yes.impI.allI.enlarge _ (by decide)
  simp only [stepFormula,h,price,depth,K] at room ⊢
  omega

open private Force.writeTest from Hub.CodeGroundReflection
open private Line.Ground.depth_bound from Hub.ClassCost

theorem fromTotal (a : Data Γ w) (hh : depth φ ≤ F)
    (vq : Pf Γ (valid w q) T) (t : Pf Γ (total w q σ φ) (D+3)) :
    Pf Γ (tr w q σ (.all φ)) (D+20) := by
  have i := Force.intoBinder Γ w
  have t' := carry i t
  rw [renTotal] at t'
  have y := specializeTotal hh t' 0
  have valid' := carryValid i vq
  have edge' := Force.self (a.map i).order valid'
  have eq := ap ((a.map i).here.refl q.succ 0) valid'
  have yes := specializeClaim (e:=T+1) hh y (pad valid' (by decide)) edge'
    (pad (Force.topName Γ w) (by decide)) eq
  have h : depth (.all φ) ≤ B+4 := by
    unfold F at hh
    rw [depth,B]
    omega
  exact pad (Force.allI h yes) (by decide)

theorem forceInduction (a : Data Γ w) (hh : depth φ ≤ F)
    (ground : Pf Γ (rule w σ φ) D) (p : Fin n) :
    Pf Γ (tr w p σ (inductionF φ)) (D+30) := by
  have i := Force.intoBelow Γ w p σ (progressiveF φ)
  have vq := Force.topValid Γ w p σ (progressiveF φ)
  have prog := Force.topForced Γ w p σ (progressiveF φ)
  have br := proveStep (a.map i) hh vq prog
  have gr := carry i ground
  rw [renRule] at gr
  have all := ap (specializeRule hh gr 0) br
  have yes := fromTotal (a.map i) hh vq all
  have h : depth (inductionF φ) ≤ B+4 := by
    rw [Line.Ground.depth_induction,B]
    unfold F at hh
    omega
  exact Force.impI (a:=progressiveF φ) (b:=.all φ) h yes

def nameInduction : Prepare.Form :=
  rule Force.progressSite Force.progressSlots (invariantF Line.acceptable)

private theorem invariantDepthOf (b : HF.Formula 1) (h : depth b ≤ 2^245) :
    depth (invariantF b) ≤ F := by
  have d := Line.Ground.depth_line h
  rw [invariantF,depth,depth,F]
  omega

theorem invariantDepth : depth (invariantF Line.acceptable) ≤ F :=
  invariantDepthOf _ Line.acceptable_depth245

theorem nameInductionDepth : depth nameInduction ≤ 2^249+7 :=
  ruleDepth Force.progressSite Force.progressSlots invariantDepth

private theorem guardNames {Γ : List Prepare.Form} {u : Prepare.Form}
    (h : Pf Γ u (D+30)) (b : depth u ≤ 2^249) :
    Pf Γ (Prepare.onNames u) (D+42) := by
  have x : Pf (Prepare.live 8 :: Prepare.live 7 :: Prepare.live 6 ::
      Prepare.live 5 :: Prepare.live 4 :: Prepare.valid :: Γ) u (D+30) :=
    h.weaken fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))
  apply x.impI.impI.impI.impI.impI.impI.enlarge _ le_rfl
  simp only [price,Prepare.live,Prepare.valid,depth,K]
  omega

variable {Ω : List (HF.Formula 1)}

theorem foundation (a : Data (Prepare.site :: raised Ω) Force.progressSite)
    (ground : Pf (Prepare.site :: raised Ω) nameInduction D) :
    Prepare.Proof (Prepare.site :: raised Ω) (Prepare.onNames Prepare.induction) Prepare.H := by
  have b : depth (tr Force.progressSite 0 Force.progressSlots
      (inductionF (invariantF Line.acceptable))) ≤ 2^249 := by
    have d := invariantDepth
    unfold F at d
    apply (Line.Ground.depth_bound ..).trans
    rw [Line.Ground.depth_induction]
    omega
  rw [Prepare.induction,Force.writeTest]
  exact pad (guardNames (forceInduction a invariantDepth ground 0) b) (by decide)

/-- All equality inputs use the same four fresh slots as the existing
site laws. The induction instance stays in the original twelve slots. -/
theorem prepareLaws (laws : Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (e : Atoms.EqLaw Ω)
    (h : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T)
    (t : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
      ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T)
    (ground : Pf (Prepare.site :: raised Ω) nameInduction D) :
    Prepare.Laws Ω :=
  ⟨laws,foundation (Data.ofFixed laws e h t) ground⟩

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceHit
section




/-! # Building a membership witness at an arbitrary condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Hub.ClassCost
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

theorem putHit (a : Pf Γ (Atoms.EqLogic.active w p z y) d) (b : Pf Γ (eqAt w p x z) e) :
    Pf Γ (hit w p x y) (max d e+36) := by
  have r := activeDepth w p z y
  have t := eqDepth w p x z
  have v : depth (andF (Atoms.EqLogic.active w p z y) (eqAt w p x z)) ≤ 96 := by rw [depth_and]; omega
  have u : depth (hit w p x y) ≤ 100 := by
    have c := activeDepth (w.map Fin.succ) p.succ 0 y.succ
    have b := eqDepth (w.map Fin.succ) p.succ x.succ 0
    rw [hitEq,depth_ex,depth_and]
    omega
  have s := cap u (by decide)
  rw [hitEq] at s ⊢
  apply Deriv.exI z _ s
  rw [CodeInduction.Line.rename_and,renEq]
  exact a.andI b (cap v (by decide))

theorem putFound (v : Pf Γ (valid w s) d) (a : Pf Γ (edge w s q) e)
    (b : Pf Γ (hit w s x y) h) : Pf Γ (found w q x y) (max (max d e + 24) h + 36) := by
  have l := v.andI a (cap (linkDepth w s q) (by decide))
  have s' : depth (andF (link w s q) (hit w s x y)) ≤ 128 := by
    have i := activeDepth (w.map Fin.succ) s.succ 0 y.succ
    have j := eqDepth (w.map Fin.succ) s.succ x.succ 0
    have k := linkDepth w s q
    rw [depth_and,hitEq,depth_ex,depth_and]; omega
  apply Deriv.exI s _ (cap (foundDepth w q x y) (by decide))
  rw [Atoms.Mem.sample,CodeInduction.Line.rename_and,moveLink,moveHit]
  exact l.andI b (cap s' (by decide))
theorem Data.symmetry (a : Data Γ w) (v : Pf Γ (valid w p) 512)
    (e : Pf Γ (eqAt w p x y) 512) : Pf Γ (eqAt w p y x) T := by
  obtain ⟨l,r⟩ := Atoms.EqLogic.split a.expand v e
  exact pad (merge a.expand v (pad r (by decide)) (pad l (by decide))) (by decide)

theorem Data.lowerEq (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (e : Pf Γ (edge w q p) d)
    (b : Pf Γ (eqAt w p x y) h) :
    Pf Γ (eqAt w q x y) (max T (max d h)+4) := by
  have l := (Force.Laws.here a.order).down (r:=2) (.eq 0 1) p q (two x y)
  exact pad (ap (ap (ap (ap l vp) vq) e) b) (by unfold T; omega)

theorem denyFound (i : Force.extend f Γ Δ) (no : Pf Γ ((found w q x y).imp .bot) 512) :
    Pf Δ ((found (w.map f) (f q) (f x) (f y)).imp .bot) 512 := by
  have a := carry i no
  rw [rename,moveFound] at a
  exact a

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceHit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationSchema
section


/-! # Ground induction on active children for atomic equality -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction

structure Predicate where
  test : ∀ {n}, Site n → Fin n → HF.Formula n
  move : ∀ {n m} (f : Fin n → Fin m) (w : Site n) (x : Fin n),
    rename f (test w x) = test (w.map f) (f x)
  small : ∀ {n} (w : Site n) (x : Fin n), depth (test w x) ≤ 100

variable {A : Predicate}

def childrenAt (A : Predicate) (w : Site n) (x z : Fin n) :=
  HF.Formula.all ((Atoms.EqLogic.active (w.map Fin.succ) 0 z.succ x.succ).imp
    (A.test (w.map Fin.succ) z.succ))

def childIH (A : Predicate) (w : Site n) (x : Fin n) :=
  HF.Formula.all (childrenAt A (w.map Fin.succ) x.succ 0)

def progressFor (A : Predicate) (w : Site n) :=
  HF.Formula.all ((childIH A (w.map Fin.succ) 0).imp (A.test (w.map Fin.succ) 0))

def instanceFor (A : Predicate) (w : Site n) :=
  (progressFor A w).imp (.all (A.test (w.map Fin.succ) 0))

theorem moveAt (f : Fin n → Fin m) :
    rename f (childrenAt A w x z) = childrenAt A (w.map f) (f x) (f z) := by
  rw [childrenAt,rename,rename,A.move]
  rfl

theorem moveIH (f : Fin n → Fin m) :
    rename f (childIH A w x) = childIH A (w.map f) (f x) := by
  rw [childIH,rename,moveAt]
  rfl

theorem carryIH (i : Force.extend f Γ Δ) (h : Pf Γ (childIH A w x) d) :
    Pf Δ (childIH A (w.map f) (f x)) d := by
  rw [← moveIH]
  exact carry i h

theorem atDepth (A : Predicate) (w : Site n) (x z : Fin n) :
    depth (childrenAt A w x z) ≤ 102 := by
  have b := A.small (w.map Fin.succ) z.succ
  have c := Atoms.EqLogic.activeDepth (w.map Fin.succ) 0 z.succ x.succ
  simp only [childrenAt,depth]
  omega

theorem ihDepth (A : Predicate) (w : Site n) (x : Fin n) :
    depth (childIH A w x) ≤ 103 :=
  Nat.succ_le_succ (atDepth A (w.map Fin.succ) x.succ 0)

theorem schemaDepth (A : Predicate) (w : Site n) :
    depth (instanceFor A w) ≤ 106 := by
  have a := ihDepth A (w.map Fin.succ) 0
  have b := A.small (w.map Fin.succ) 0
  simp only [instanceFor,progressFor,depth]
  omega

theorem atChild (ih : Pf Γ (childIH A w x) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p z x) 512) : Pf Γ (A.test w z) 517 := by
  have one := (ih.allE z).enlarge
    (max_le le_rfl (Atoms.Mem.cap (ihDepth A w x) (by decide))) le_rfl
  rw [moveAt] at one
  have two := (one.allE p).enlarge
    (max_le le_rfl (Atoms.Mem.cap (atDepth A w x z) (by decide))) le_rfl
  rw [rename,A.move] at two
  exact ap two act

theorem useSchema (h : Pf Γ (instanceFor A w) (2^243))
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (childIH A (w.map f) x) 512 →
      Pf Δ (A.test (w.map f) x) (2^243)) (x : Fin n) :
    Pf Γ (A.test w x) (2^243+9) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=childIH A (w.map Fin.succ) 0)
  have u := body i 0 (get List.mem_cons_self)
  have v := A.small (w.map Fin.succ) 0
  have s : Pf Γ (progressFor A w) (2^243+6) := by
    apply u.impI.allI.enlarge _ le_rfl
    have a := ihDepth A (w.map Fin.succ) 0
    simp only [price,depth,K]
    omega
  have j := ((ap h s).allE x).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [A.move] at j
  exact j

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationSchema

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationTrans
section


/-! # The predicate for forced transitivity, with middle operand fixed -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild
  carryIncl eqDepth atLower inclDepth keep)
open Atoms.Mem (link linkDepth cap bind found introMem moveFound)
variable {j u t v : Fin n}

def transitiveAt (w : Site n) (p x y z : Fin n) :=
  (valid w p).imp ((eqAt w p x y).imp ((eqAt w p y z).imp (eqAt w p x z)))

def transitiveAll (w : Site n) (y : Fin n) :=
  let w' := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  HF.Formula.all (.all (.all (transitiveAt w' 2 1 y.succ.succ.succ 0)))

theorem renTransitiveAt (f : Fin n → Fin m) :
    rename f (transitiveAt w p x y z) =
      transitiveAt (w.map f) (f p) (f x) (f y) (f z) := by
  simp only [transitiveAt,rename,renEq]
  rfl

theorem transitiveDepth (w : Site n) (p x y z : Fin n) :
    depth (transitiveAt w p x y z) ≤ 89 := by
  have a := eqDepth w p x y
  have b := eqDepth w p y z
  have c := eqDepth w p x z
  simp only [transitiveAt,depth,valid]
  omega

def transitiveTest : Predicate where
  test := transitiveAll
  move f w y := by rw [transitiveAll,rename,rename,rename,renTransitiveAt]; rfl
  small w y := by
    have d := transitiveDepth (((w.map Fin.succ).map Fin.succ).map Fin.succ)
      2 1 y.succ.succ.succ 0
    simp only [transitiveAll,depth]
    omega

theorem specializeTrans (h : Pf Γ (transitiveTest.test w y) d) (p x z : Fin n) :
    Pf Γ (transitiveAt w p x y z) (d+6) := by
  have one := (h.allE p).enlarge
    (max_le le_rfl (cap (transitiveTest.small w y) (by decide))) le_rfl
  rw [rename,rename,renTransitiveAt] at one
  have u := transitiveDepth ((w.map Fin.succ).map Fin.succ) p.succ.succ 1 y.succ.succ 0
  have two := (one.allE x).enlarge
    (max_le le_rfl (cap (Nat.succ_le_succ (Nat.succ_le_succ u)) (by decide))) le_rfl
  rw [rename,renTransitiveAt] at two
  have v := transitiveDepth (w.map Fin.succ) p.succ x.succ y.succ 0
  have three := (two.allE z).enlarge
    (max_le le_rfl (cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [renTransitiveAt] at three
  exact three

theorem lowerTrans (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vu : Pf Γ (valid w u) 512) (vv : Pf Γ (valid w v) 512)
    (vu' : Pf Γ (edge w v u) 512)
    (a : Pf Γ (Atoms.EqLogic.active w u j y) 512)
    (left : Pf Γ (eqAt w u b j) 512) (right : Pf Γ (eqAt w v j z) 512) :
    Pf Γ (eqAt w v b z) (2^242+6) := by
  have t := specializeTrans (atChild ih a) v b z
  have h := Atoms.EqLogic.persist o e u v b j
  have l := ap (ap (ap (ap h vu) vv) vu') left
  exact pad (ap (ap (ap t vv) l) right) (by decide)

theorem lowerFound (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vs : Pf Γ (valid w s) 512) (vu : Pf Γ (valid w u) 512)
    (us : Pf Γ (edge w u s) 512) (a : Pf Γ (Atoms.EqLogic.active w u j y) 512)
    (left : Pf Γ (eqAt w u b j) 512)
    (m : Pf Γ (memAt w u j z) (Atoms.EqLogic.H+7))
    (no : Pf Γ ((found w s b z).imp .bot) 512) : Pf Γ .bot (2^242+300) := by
  have self := ap (o.refl u) vu
  apply pad (witness (k:=2^242+100) m (pad vu (by decide)) self ?_) (by decide)
  intro n' Δ f i v k vv vu' act eq
  have link' := Atoms.EqLogic.transAt (o.map i) (carryValid i vs) (carryValid i vu) vv
    vu' (carryEdge i us)
  have both := lowerTrans (o.map i) (e.map i) (carryIH i ih) (carryValid i vu) vv vu'
    (carryActive i a) (carryEq i left) eq
  have h := putFound vv link' (putHit act both)
  exact pad (ap (denyFound i no) h) (by decide)

theorem transWitness (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (sq : Pf Γ (edge w s q) 512)
    (m : Pf Γ (memAt w q b y) (Atoms.EqLogic.H+7))
    (inc : Pf Γ (included w p y z) Atoms.EqLogic.H)
    (no : Pf Γ ((found w s b z).imp .bot) 512) : Pf Γ .bot (2^242+460) := by
  have sp := ap (ap (ap (ap (ap (o.trans p q s) vp) vq) vs) sq) qp
  apply pad (witness (k:=2^242+300) m vs sq ?_) (by decide)
  intro n' Δ f i u j vu us a h
  have up := ap (ap (ap (ap (ap ((o.map i).trans (f p) (f s) u)
    (carryValid i vp)) (carryValid i vs)) vu) us) (carryEdge i sp)
  have mb := Atoms.EqLogic.atChild (atLower (carryIncl i inc) vu (pad up (by decide)))
    (pad a (by decide))
  exact lowerFound (o.map i) (e.map i) (carryIH i ih) (carryValid i vs) vu us a h mb
    (denyFound i no)

set_option maxHeartbeats 800000 in
theorem transFound (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (sq : Pf Γ (edge w s q) 512)
    (m : Pf Γ (memAt w q b y) (Atoms.EqLogic.H+7))
    (inc : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (found w s b z) (2^242+470) := by
  let Δ := (found w s b z).imp .bot :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ h)
  have o' : Force.Preorder Δ w := o.map i
  have e' : Expansion Δ w := e.map i
  have l : ∀ u ∈ Γ, u ∈ Δ := fun _ h => .tail _ h
  have bad := transWitness o' e' (ih.weaken l) (vp.weaken l) (vq.weaken l)
    (vs.weaken l) (qp.weaken l) (sq.weaken l) (m.weaken l) (inc.weaken l)
    (get List.mem_cons_self)
  apply bad.impI.classical.enlarge _ (by decide)
  have d := Atoms.Mem.foundDepth w s b z
  simp only [price,depth,K]
  omega

set_option maxHeartbeats 650000 in
theorem transMember (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (act : Pf Γ (Atoms.EqLogic.active w q b x) 512)
    (left : Pf Γ (included w p x y) Atoms.EqLogic.H)
    (right : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (memAt w q b z) (2^242+476) := by
  have m := Atoms.EqLogic.atChild (atLower left vq (pad qp (by decide))) (pad act (by decide))
  let Δ := link (w.map Fin.succ) 0 q.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := bind
  have l : Pf Δ (link (w.map Fin.succ) 0 q.succ) 0 := get List.mem_cons_self
  have r := cap (linkDepth (w.map Fin.succ) 0 q.succ) (by decide)
  have f := transFound (s:=0) (o.map i) (e.map i) (carryIH i ih)
    (carryValid i vp) (carryValid i vq) (pad (l.left r) (by decide)) (carryEdge i qp)
    (pad (l.right r) (by decide)) (carryMem i m) (carryIncl i right)
  exact introMem f

theorem transInclusion (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) (vp : Pf Γ (valid w p) 512)
    (left : Pf Γ (included w p x y) Atoms.EqLogic.H)
    (right : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (included w p x z) (2^242+490) := by
  let w' := w.map Fin.succ
  let Δ := lower Γ w p
  have i := liftLower Γ w p
  have j := liftChild Δ w' 0 x.succ
  have k := comp i j
  have vq : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have qp : Pf Δ (edge w' 0 p.succ) 512 := get List.mem_cons_self
  have act : Pf (selectChild Δ w' 0 x.succ)
      (Atoms.EqLogic.active (w'.map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have v' := carryValid j vq
  have l' := carryEdge j qp
  have m := transMember (o.map k) (e.map k) (carryIH k ih)
    (carryValid k vp) v' l' act (carryIncl k left) (carryIncl k right)
  have body := introChild (Γ:=Δ) (w:=w') (q:=0) (x:=x.succ) (y:=z.succ) m
  exact introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=z) body

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationTrans

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationTransFinish
section


/-! # Forced transitivity by induction on the middle operand -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild
  carryIncl eqDepth atLower inclDepth keep)
open Atoms.Mem (link linkDepth cap bind found introMem moveFound)
variable {j u t v : Fin n}

/-- Cut both sides into the equality equation. This lets the proof
of either inclusion use a full instance of atomic persistence. -/
theorem mergeTrans (e : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (l : Pf Γ (included w p x z) (2^242+490))
    (r : Pf Γ (included w p z x) (2^242+490)) :
    Pf Γ (eqAt w p x z) (2^242+500) := by
  let Δ := included w p z x :: included w p x z :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ h))
  have e' : Expansion Δ w := e.map i
  have h := Atoms.EqLogic.merge (p:=p) (x:=x) (y:=z) e' (v.weaken (fun _ t => .tail _ (.tail _ t)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r' : Pf (included w p x z :: Γ) (included w p z x) (2^242+490) :=
    r.weaken (fun _ t => .tail _ t)
  have a := inclDepth w p x z
  have b := inclDepth w p z x
  have c := eqDepth w p x z
  apply (l.cut (r'.cut h)).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem transitiveBody (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (xy : Pf Γ (eqAt w p x y) 512)
    (yz : Pf Γ (eqAt w p y z) 512) :
    Pf Γ (eqAt w p x z) (2^242+500) := by
  obtain ⟨l,r⟩ := Atoms.EqLogic.split e vp xy
  obtain ⟨a,b⟩ := Atoms.EqLogic.split e vp yz
  exact mergeTrans e vp (transInclusion o e ih vp l a) (transInclusion o e ih vp b r)

theorem transitiveOpen (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) (p x z : Fin n) :
    Pf Γ (transitiveAt w p x y z) (2^242+506) := by
  let Δ := eqAt w p y z :: eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have o' : Force.Preorder Δ w := o.map i
  have e' : Expansion Δ w := e.map i
  have h := transitiveBody (p:=p) (x:=x) (y:=y) (z:=z) o' e' (ih.weaken (fun _ t => .tail _ (.tail _ (.tail _ t))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have d := transitiveDepth w p x y z
  apply h.impI.impI.impI.enlarge _ le_rfl
  simp only [transitiveAt,price,depth,K] at d ⊢
  omega

theorem transitiveStep (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) :
    Pf Γ (transitiveTest.test w y) (2^243) := by
  let Δ := Γ.map (rename Fin.succ)
  let Λ := Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ u => List.mem_map_of_mem u
  have j : Force.extend Fin.succ Δ Λ := fun _ u => List.mem_map_of_mem u
  have k : Force.extend Fin.succ Λ (Λ.map (rename Fin.succ)) := fun _ u => List.mem_map_of_mem u
  have t := comp (comp i j) k
  have h := transitiveOpen (o.map t) (e.map t) (carryIH t ih) 2 1 0
  have b := transitiveDepth (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ))
    2 1 y.succ.succ.succ 0
  apply h.allI.allI.allI.enlarge _ (by decide)
  simp only [price,depth,K,Function.comp_def] at b ⊢
  omega

theorem transitivity (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ground : Pf Γ (instanceFor transitiveTest w) (2^243)) (p x y z : Fin n) :
    Pf Γ (transitiveAt w p x y z) T := by
  have h := useSchema ground (fun i _ ih => transitiveStep (o.map i) (e.map i) ih) y
  exact pad (specializeTrans h p x z) (by decide)

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationTransFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeChainInstances
section




/-! # The two atomic predicates and the predicate for verification -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open AtomicInduction
open SetProof.Order (EqEnv)
variable {Θ : List (HF.Formula r)} {s : Site r}

def atomic (A : Predicate) (s : Site r) := A.test (s.map Fin.succ) 0

theorem atomicPrinciple (A : Predicate) (s : Site r) :
    principle s (atomic A s) = instanceFor A s := by
  unfold principle activeProgress children eval atomic
  rw [A.move]
  rfl

theorem atomicProof (A : Predicate) (eqs : EqEnv Θ)
    (ord : Pf Θ (inductionF (box (box (atomic A s)))) 128) :
    Pf Θ (instanceFor A s) (2^243) := by
  rw [← atomicPrinciple]
  exact pad (ofOrdinary eqs ((A.small _ _).trans (by decide)) ord) (by decide)

def check (s : Site n) (q : Fin n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :=
  claim (s.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) u

theorem checkPrinciple (s : Site n) (q : Fin n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :
    principle s (check s q σ u) = ruleAt s q σ u := by
  unfold principle activeProgress children eval check
  rw [renClaim]
  rfl

def onNames (w : Site n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :=
  check (w.map Fin.succ) 0 (Fin.succ ∘ σ) u

theorem nameProof (eqs : EqEnv Γ) (small : depth u ≤ F)
    (ord : Pf (Γ.map (rename Fin.succ)) (inductionF (box (box (onNames w σ u)))) 128) :
    Pf Γ (rule w σ u) D := by
  have j := claimDepth (w.map Fin.succ |>.map Fin.succ)
    (Fin.succ (0 : Fin (n+1))) 0 (Fin.succ ∘ Fin.succ ∘ σ) small
  have minor : depth (onNames w σ u) ≤ 2^250 := j.trans (by decide)
  have a := ofOrdinary (s:=w.map Fin.succ) eqs.fresh minor ord
  rw [onNames, checkPrinciple] at a
  have bound := ruleDepth w σ small
  apply a.allI.enlarge _ (by decide)
  unfold rule at bound
  unfold price K
  omega

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeChainInstances

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinaryBase
section



/-! # The raw predicate for ordinary membership induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open Line (read read_rank)
open Line.Ground (old beforeF progressiveF inductionF)
open CodeInduction.Quot (nm lit ep mem memOpen pick epRank pickRank)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Line.read_imp from Hub.ClassCost
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Ground.shiftRead from Hub.CodeForcedFinish
open private Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F G : Ctx} {Γ : Assumptions F} {n k d e : Nat}
  {φ : HF.Formula (n+1)}

namespace RawInduction
abbrev Id (F : Ctx) := Variable F Kind.raw
abbrev A := 2^253 + 4096
abbrev bound := 2^251
variable {σ : Fin n → Id F} {x y z : Id F}

abbrev inc (x : Id F) : Id (.raw :: F) := .there x
abbrev next (σ : Fin n → Id F) := inc ∘ σ
abbrev vec (σ : Fin n → Id F) : Fin n → Raw F := nm ∘ σ
abbrev cons (x : Id F) (σ : Fin n → Id F) : Fin (n+1) → Raw F := Fin.cases (nm x) (vec σ)

def strengthened (φ : HF.Formula (n+1)) : HF.Formula (n+1) :=
  .all (.imp (.eq 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) φ))

def value (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :=
  read φ (cons x σ)

def testAt (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :=
  value (strengthened φ) x σ

def ihAt (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) : Form F :=
  Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc x)).imp
    ((guard top).conj (testAt φ .here (next σ))))

theorem strengthDepth (φ : HF.Formula (n+1)) :
    depth (strengthened φ) = depth φ + 2 := by
  simp only [strengthened,depth,depth_rename]
  omega

theorem valueRank (h : depth φ ≤ bound) (x : Id F) (σ : Fin n → Id F) :
    formulaRank (value φ x σ) ≤ 2^253+18 := by
  apply (Line.read_rank ..).trans
  unfold bound at h
  omega

theorem testRank (h : depth φ ≤ bound) (x : Id F) (σ : Fin n → Id F) :
    formulaRank (testAt φ x σ) ≤ 2^253+26 := by
  apply (Line.read_rank (strengthened φ) (cons x σ)).trans
  rw [strengthDepth]
  unfold bound at h
  omega

theorem shiftCons (x : Id F) (σ : Fin n → Id F) :
    old ∘ cons x σ = cons (inc x) (next σ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem moveValue (ρ : VariableRenaming F G) (φ : HF.Formula (n+1))
    (x : Id F) (σ : Fin n → Id F) :
    (value φ x σ).renameFree ρ = value φ (ρ x) (ρ ∘ σ) := by
  rw [value,value,Line.read_ambient,Line.read_ambient]
  rw [show (GraphKit.ambient φ (cons x σ)).renameFree ρ =
    inst (GraphKit.ambient φ (cons x σ)) (VariableSubstitution.of_renaming ρ) from
      (Formula.substituteMapped_of_renaming _ _).symm,Local.substAmbient]
  exact congrArg (GraphKit.ambient φ) (funext (Fin.cases rfl fun _ => rfl))

theorem shiftValue (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    (value φ x σ).weakenFree Kind.raw = value φ (inc x) (next σ) := by
  rw [value,Line.Ground.shiftRead,shiftCons]
  rfl

theorem childrenEq (φ : HF.Formula (n+1)) (σ : Fin n → Id F) :
    children (node (testAt φ .here (next σ))) = ihAt φ .here (next σ) := by
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  change Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc .here)).imp
    ((guard top).conj ((value (strengthened φ) .here (next σ)).renameFree ρ))) = _
  rw [moveValue]
  rfl

theorem shiftIH (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    (ihAt φ x σ).weakenFree Kind.raw = ihAt φ (inc x) (next σ) := by
  let ρ : VariableRenaming F (.raw :: F) := VariableRenaming.weaken Kind.raw
  change (ihAt φ x σ).renameFree ρ = _
  rw [ihAt,rename_forall]
  change Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (inc (inc x))).imp
    ((guard top).conj ((value (strengthened φ) .here (next σ)).renameFree
      (VariableRenaming.lift ρ)))) = _
  rw [moveValue]
  rfl

theorem skip (y x : Id F) (σ : Fin n → Id F) :
    Fin.cases (nm y) (cons x σ) ∘ (Fin.cases 0 fun i : Fin n => i.succ.succ) = cons y σ :=
  funext (Fin.cases rfl fun _ => rfl)

theorem testEq (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    testAt φ x σ = ((guard top).imp ((nameEquality top (nm (inc x))).imp
      (value φ .here (next σ)))).forallFreeTop Kind.raw := by
  rw [testAt,value,strengthened,Line.Ground.readAll,shiftCons,Line.read_imp,Line.read_rename]
  rw [skip (y:=.here),Line.read_ambient (.eq _ _)]
  rfl

theorem beforeEq (φ : HF.Formula (n+1)) (x : Id F) (σ : Fin n → Id F) :
    value (beforeF φ) x σ = ((guard top).imp ((mem .here (inc x)).imp
      (value φ .here (next σ)))).forallFreeTop Kind.raw := by
  rw [value,beforeF,Line.Ground.readAll,shiftCons,Line.read_imp,Line.read_rename]
  rw [skip (y:=.here),Line.read_ambient (.mem _ _)]
  rfl

theorem specialize (hh : depth φ ≤ bound)
    (h : Deduction Γ (testAt φ x σ) A d)
    (hy : Deduction Γ (guard (nm y)) A e) :
    Deduction Γ ((nameEquality (nm y) (nm x)).imp (value φ y σ)) A (max d e+2) := by
  have b : 34+4*depth (strengthened φ) ≤ A := by
    rw [strengthDepth,A]
    unfold bound at hh
    omega
  have r := Line.CheckChild.applyAll (ρ:=cons x σ) b h hy
  rw [Line.read_imp,Line.read_rename,skip,Line.read_ambient (.eq _ _)] at r
  exact r
open GroundMatrix.Equality (Laws)
open CodeInduction.Quot.Move (eqAt)
open private CodeInduction.Quot.moveEp from Hub.CodeRankDown

theorem openIH (hh : depth φ ≤ bound) (h : Deduction Γ (ihAt φ x σ) A 200) :
    Deduction (liftHyps .raw Γ) ((lit .here (inc x)).imp
      ((guard top).conj (testAt φ .here (next σ)))) A 202 := by
  apply (Local.Owner.opened h).enlarge _ le_rfl
  have r := testRank hh .here (next σ)
  have m : formulaRank (lit .here (inc x)) = 0 := rfl
  simp only [formulaRank,rank_guard,m,A]
  omega

theorem useWitness (hh : depth φ ≤ bound)
    (h : Deduction Γ (ihAt φ x σ) A 200)
    (g : Deduction Γ (guard (nm z)) 16000 15000) :
    Deduction (pick z x :: liftHyps .raw Γ) ((value φ z σ).weakenFree Kind.raw) A 15006 := by
  have t : Deduction (pick z x :: liftHyps .raw Γ)
      ((lit .here (inc x)).conj (ep (inc z) .here)) 0 0 := .hyp .here
  have a := epRank (inc z) .here
  have l : formulaRank (lit .here (inc x)) = 0 := rfl
  have u : Deduction (pick z x :: liftHyps .raw Γ) (testAt φ .here (next σ)) A 205 := by
    apply (((openIH hh h).weaken _).mp t.left).right.enlarge _ le_rfl
    have r := testRank hh .here (next σ)
    simp only [formulaRank,l,rank_guard,A]
    omega
  have e : Deduction (pick z x :: liftHyps .raw Γ)
      (nameEquality (nm (inc z)) (nm .here)) A 1 := by
    rw [eqAt]
    apply t.right.enlarge _ le_rfl
    simp only [formulaRank,l,A]
    omega
  have g' : Deduction (pick z x :: liftHyps .raw Γ) (guard (nm (inc z))) A 15002 := by
    have q := g.lift .raw
    rw [Line.Gen.wkGuard] at q
    exact (q.weaken _).enlarge (by decide) le_rfl
  rw [shiftValue]
  exact ((specialize hh u g').mp e).enlarge (by decide) (by decide)

theorem viaMember (hh : depth φ ≤ bound) (h : Deduction Γ (ihAt φ x σ) A 200)
    (g : Deduction Γ (guard (nm z)) 16000 15000)
    (m : Deduction Γ (mem z x) 16000 15012) :
    Deduction Γ (value φ z σ) A 15014 := by
  rw [memOpen] at m
  apply (m.exE (b:=pick z x) (q:=value φ z σ) (useWitness hh h g)).enlarge _ (by decide)
  have u := valueRank hh z σ
  have v := pickRank z x
  unfold A
  omega

theorem descend (hh : depth φ ≤ bound) (a : Laws Γ 16000 15000)
    (h : Deduction Γ (ihAt φ x σ) A 200)
    (gx : Deduction Γ (guard (nm x)) 16000 15000)
    (gy : Deduction Γ (guard (nm y)) 16000 15000)
    (gz : Deduction Γ (guard (nm z)) 16000 15000)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 15000)
    (m : Deduction Γ (mem z y) 16000 15000) :
    Deduction Γ (value φ z σ) A 15014 := by
  have mb := ((a.changeMember gz gz gy gx).mp (a.identity gz)).mp eq
  exact viaMember hh h gz ((mb.mp m).enlarge (by decide) (by decide))

theorem earlier (hh : depth φ ≤ bound) (a : Laws Γ 16000 14900)
    (h : Deduction Γ (ihAt φ x σ) A 100)
    (gx : Deduction Γ (guard (nm x)) 16000 100)
    (gy : Deduction Γ (guard (nm y)) 16000 100)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 100) :
    Deduction Γ (value (beforeF φ) y σ) A 15017 := by
  let Δ := mem .here (inc y) :: guard top :: liftHyps .raw Γ
  have a' : Laws Δ 16000 15000 :=
    (((a.lift .raw).weaken _).weaken _).enlarge le_rfl (by decide)
  have hx := gx.lift .raw
  have hy := gy.lift .raw
  have hi := h.lift .raw
  rw [Line.Gen.wkGuard] at hx hy
  rw [shiftIH] at hi
  rw [eqAt] at eq
  have he := eq.lift .raw
  rw [CodeInduction.Quot.moveEp,←eqAt] at he
  have yes := descend (x:=inc x) (y:=inc y) (z:=.here) (σ:=next σ) hh a'
    (((hi.weaken _).weaken _).enlarge le_rfl (by decide))
    (((hx.weaken _).weaken _).enlarge le_rfl (by decide))
    (((hy.weaken _).weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    (((he.weaken _).weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  rw [beforeEq]
  apply yes.intro.intro.allI.enlarge _ le_rfl
  have b := valueRank hh .here (next σ)
  have c := CodeInduction.Quot.memRank (F:=.raw::F) .here (inc y)
  simp only [formulaRank,rank_guard,A]
  omega

end RawInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinaryBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationOpen
section


/-! # Reopening an instance of ordinary induction in any set context -/
namespace Q5Bounds.Frontend.SetProof.Foundation
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit (depth)
open Force (Pf K pad get)
open SetArithmetic (rename)
open private renameId from Hub.CodeSetBlock

/-- Bind the slots from left to right, with the subject already bound. -/
def close : {n : Nat} → HF.Formula n → HF.Formula 0
  | 0, p => p
  | _+1, p => close (.all p)

variable {n m : Nat} {Γ : List (HF.Formula n)}

/-- Each specialization costs two levels. The variables supplied by
the assignment may repeat, including under the existing quantifiers. -/
theorem reopenAt {p : HF.Formula m} (σ : Fin m → Fin n)
    (u : depth p + m ≤ 2^252 + 32) (h : Order.closed n (close p) ∈ Γ) :
    Pf Γ (rename σ p) (2*m) := by
  induction m with
  | zero =>
    have e : σ = Fin.elim0 := funext (fun i => i.elim0)
    rw [e]
    exact get h
  | succ m ih =>
    have b : depth (.all p) + m ≤ 2^252 + 32 := by rw [depth]; omega
    have k : price (.all p) ≤ K := by unfold price K; omega
    have a := ih (p:=.all p) (σ ∘ Fin.succ) b h
    have t := a.specialise (σ 0) k
    have e : Fin.cases (σ 0) (σ ∘ Fin.succ) = σ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e] at t
    exact pad t (by omega)

theorem reopen {p : HF.Formula n} (u : depth p ≤ 2^252) (a : n ≤ 32)
    (h : Order.closed n (close p) ∈ Γ) : Pf Γ p 128 := by
  have t := reopenAt (p:=p) id (Nat.add_le_add u a) h
  rw [renameId] at t
  exact pad t (by omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary
section



/-! # Ordinary membership induction in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open Line (read read_rank)
open Line.Ground (old beforeF progressiveF inductionF)
open CodeInduction.Quot (nm lit ep mem memOpen pick epRank pickRank)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Line.read_imp from Hub.ClassCost
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.Ground.shiftRead from Hub.CodeForcedFinish
open private Line.Gen.wkGuard from Hub.CodeForcedFinish
variable {F G : Ctx} {Γ : Assumptions F} {n k d e : Nat}
  {φ : HF.Formula (n+1)}
namespace RawInduction
variable {σ : Fin n → Id F} {x y z : Id F}

open GroundMatrix.Equality (Laws)
open CodeInduction.Quot.Move (eqAt)
open private CodeInduction.Quot.moveEp from Hub.CodeRankDown

theorem applyProgress (hh : depth φ ≤ bound) (a : Laws Γ 16000 14900)
    (h : Deduction Γ (ihAt φ x σ) A 100)
    (gx : Deduction Γ (guard (nm x)) 16000 100)
    (gy : Deduction Γ (guard (nm y)) 16000 100)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 100)
    (prog : Deduction Γ (read (progressiveF φ) (vec σ)) A 100) :
    Deduction Γ (value φ y σ) A 15018 := by
  have b : 34+4*depth (progressiveF φ) ≤ A := by
    simp only [progressiveF,beforeF,depth,depth_rename,A]
    unfold bound at hh
    omega
  have f := Line.CheckChild.applyAll (ρ:=vec σ) b prog (gy.enlarge (by decide) le_rfl)
  rw [Line.read_imp] at f
  exact (f.mp (earlier hh a h gx gy eq)).enlarge (by decide) le_rfl

theorem rawStep (hh : depth φ ≤ bound) (a : Laws Γ 16000 14500)
    (prog : Deduction Γ (read (progressiveF φ) (vec σ)) A 1) :
    Deduction (CodeInduction.scope Γ (testAt φ .here (next σ))) (testAt φ .here (next σ)) A A := by
  let Θ := CodeInduction.scope Γ (testAt φ .here (next σ))
  let x : Id (.raw :: F) := .here
  let Δ := nameEquality top (nm (inc x)) :: guard top :: liftHyps .raw Θ
  have ax : Laws Θ 16000 14503 := ((a.lift .raw).weaken _).weaken _
  have ay : Laws Δ 16000 14900 :=
    (((ax.lift .raw).weaken _).weaken _).enlarge le_rfl (by decide)
  have gx : Deduction Θ (guard (nm x)) 0 0 := .hyp .here
  have ih : Deduction Θ (ihAt φ x (next σ)) 0 0 := by
    change Deduction Θ (ihAt φ .here (next σ)) 0 0
    rw [← childrenEq]
    exact .hyp (.there .here)
  have p := prog.lift .raw
  rw [Line.Ground.shiftRead] at p
  have p' : Deduction Θ (read (progressiveF φ) (vec (next σ))) A 4 :=
    (p.weaken _).weaken _
  have hi := ih.lift .raw
  have hx := gx.lift .raw
  have hp := p'.lift .raw
  rw [shiftIH] at hi
  rw [Line.Gen.wkGuard] at hx
  rw [Line.Ground.shiftRead] at hp
  have yes := applyProgress (x:=inc x) (y:=.here) (σ:=next (next σ)) hh ay
    (((hi.weaken _).weaken _).enlarge (by decide) (by decide))
    (((hx.weaken _).weaken _).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
    (((hp.weaken _).weaken _).enlarge le_rfl (by decide))
  change Deduction Θ (testAt φ .here (next σ)) A A
  rw [testEq]
  apply yes.intro.intro.allI.enlarge _ (by decide)
  have r := valueRank hh .here (next (next σ))
  have e : formulaRank (nameEquality (top : Raw (.raw :: .raw :: F)) (nm (inc x))) ≤ 18 := by
    change formulaRank (nameEquality (nm .here) (nm (inc x))) ≤ 18
    rw [eqAt]
    exact epRank _ _
  simp only [formulaRank,rank_guard,A]
  omega

theorem fromStrong (hh : depth φ ≤ bound) (a : Laws Γ 16000 14500)
    (all : Deduction Γ (hereditary (node (testAt φ .here (next σ)))) (A+512) (A+512)) :
    Deduction Γ (read (.all φ) (vec σ)) (A+512) (A+530) := by
  let Δ := guard top :: liftHyps .raw Γ
  have id' : Laws Δ 16000 14502 := (a.lift .raw).weaken _
  have gx : Deduction Δ (guard (nm .here)) 16000 14502 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have eq := id'.identity gx
  have b := testRank hh .here (next σ)
  have claim : Deduction Δ (testAt φ .here (next σ)) (A+512) (A+517) := by
    unfold hereditary at all
    have one := (Local.Owner.opened all).weaken (guard top)
    apply (one.mp gx).right.enlarge _ (by decide)
    simp only [formulaRank,CodeInduction.node,CodeInduction.H,rank_guard,A]
    omega
  have room : 34+4*depth (strengthened φ) ≤ A+512 := by
    rw [strengthDepth]
    unfold bound at hh
    unfold A
    omega
  have one := Line.CheckChild.applyAll (ρ:=cons .here (next σ)) room claim
    (gx.enlarge (by decide) le_rfl)
  rw [Line.read_imp,Line.read_rename,skip,Line.read_ambient (.eq _ _)] at one
  have yes := one.mp eq
  rw [Line.Ground.readAll]
  apply yes.intro.allI.enlarge _ (by decide)
  have c := Line.read_rank φ (cons .here (next σ))
  unfold bound at hh
  simp only [formulaRank,rank_guard,A]
  omega

theorem openInduction (hh : depth φ ≤ bound)
    (a : Laws Γ 16000 14400) (f : F.length ≤ 100) (g : Γ.length ≤ 200)
    (σ : Fin n → Id F) :
    Deduction Γ (read (inductionF φ) (vec σ)) (2^255) (A+540) := by
  let Δ := read (progressiveF φ) (vec σ) :: Γ
  have la : Laws Δ 16000 14500 := (a.weaken _).enlarge le_rfl (by decide)
  have h : Deduction Δ (read (progressiveF φ) (vec σ)) A 1 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have rk := testRank hh .here (next σ)
  have ind := CodeInduction.strong (Γ:=Δ) (testAt φ .here (next σ)) (rk.trans (by decide : 2^253+26 ≤ A)) (rawStep hh la h)
  have len : Δ.length ≤ 201 := Nat.succ_le_succ g
  have yes := fromStrong (σ:=σ) hh la (ind.enlarge (by omega) (by omega))
  have b := Line.read_rank (inductionF φ) (vec σ)
  rw [Line.Ground.depth_induction] at b
  rw [inductionF,Line.read_imp] at b ⊢
  apply yes.intro.enlarge _ (by decide)
  unfold bound at hh
  unfold A
  omega

def available (p : HF.Formula n) (d : Nat) :=
  ∀ {F : Ctx} {Γ : Assumptions F} {l : Nat},
    Laws Γ 16000 l → l ≤ 14150+2*n → F.length ≤ 64+n → Γ.length ≤ 160+n →
    ∀ σ : Fin n → Id F, Deduction Γ (read p (vec σ)) (2^255) d

theorem bindOne {p : HF.Formula (n+1)} (sm : depth p ≤ bound+40)
    (u : available p d) : available (.all p) (d+2) := by
  intro F Γ l a f g h σ
  let Δ := guard top :: liftHyps .raw Γ
  have v : Laws Δ 16000 (l+2) := (a.lift .raw).weaken _
  let τ : Fin (n+1) → Id (.raw :: F) := Fin.cases .here (next σ)
  have t := u v (by omega) (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega) τ
  have c : vec τ = Fin.cases top (old ∘ vec σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [c] at t
  rw [Line.Ground.readAll]
  apply t.intro.allI.enlarge _ le_rfl
  have b := Line.read_rank p (Fin.cases top (old ∘ vec σ))
  unfold bound at sm
  simp only [formulaRank,rank_guard]
  omega

theorem closeAvailable {p : HF.Formula n} (sm : depth p + n ≤ bound+40)
    (u : available p d) :
    Deduction start (read (close p) Fin.elim0) (2^255) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have h := u GroundMatrix.Equality.startLaws (by decide) (by decide)
      (by decide +kernel) Fin.elim0
    have t : vec (Fin.elim0 : Fin 0 → Id base) = Fin.elim0 := funext (fun i => i.elim0)
    rw [t] at h
    exact h
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

end RawInduction

theorem ordinary (φ : HF.Formula (n+1)) (arity : n ≤ 32) (small : depth φ ≤ 2^251) :
    Deduction start (read (close (inductionF φ)) Fin.elim0) (2^256) (2^254) := by
  have u : RawInduction.available (inductionF φ) (RawInduction.A+540) := by
    intro F Γ l a f g h σ
    exact RawInduction.openInduction small (a.enlarge le_rfl (by omega))
      (by omega) (by omega) σ
  have b : depth (inductionF φ) + n ≤ RawInduction.bound + 40 := by
    rw [Line.Ground.depth_induction,RawInduction.bound]
    omega
  exact (RawInduction.closeAvailable b u).enlarge (by decide)
    (by unfold RawInduction.A; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationMap
section


/-! # Changing the last test of a forcing side with its hypotheses in scope -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

abbrev Step (Γ : List (HF.Formula n)) (p q : HF.Formula n) (d : Nat) :=
  Prepare.MapProof Γ p q K d

def bind (Γ : List (HF.Formula n)) (a : HF.Formula (n+1)) :=
  a :: Γ.map (rename Fin.succ)

theorem liftBind {a : HF.Formula (n+1)} : Force.extend Fin.succ Γ (bind Γ a) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem keepAll {a b c : HF.Formula (n+1)}
    (h : Step (bind Γ a) b c d) : Step Γ (.all (a.imp b)) (.all (a.imp c)) (d+12) := by
  intro hab hac
  have r : price b + 64 ≤ K ∧ price c + 64 ≤ K := by
    simp only [price,depth] at hab hac ⊢; omega
  let src := HF.Formula.all (a.imp b)
  let Θ := a :: (src :: Γ).map (rename Fin.succ)
  have pre : Pf (src :: Γ) src 0 := get List.mem_cons_self
  have u : Pf Θ (a.imp b) 2 :=
    (pre.fresh.weaken fun _ i => .tail _ i).enlarge (by omega) le_rfl
  have body : Pf (b :: Θ) c d := by
    apply (h r.1 r.2).weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .tail _ List.mem_cons_self
    · exact .tail _ (.tail _ (.tail _ hu))
  apply ((ap u (get List.mem_cons_self : Pf Θ a 0)).cut body).impI.allI.enlarge
  · simp only [price,depth] at hab hac ⊢; omega
  · omega

theorem keepAnd {a b c : HF.Formula n}
    (h : Step (a :: Γ) b c d) : Step Γ (andF a b) (andF a c) (d+54) := by
  intro hab hac
  have r : price b + 64 ≤ K ∧ price c + 64 ≤ K := by
    simp only [price,depth_and] at hab hac ⊢; omega
  let Θ := andF a b :: Γ
  have pre : Pf Θ (andF a b) 0 := get List.mem_cons_self
  have s : price (andF a b) ≤ K := by omega
  have t := (h r.1 r.2).impI.impI
  have f := ((t.weaken (Θ:=Θ) fun _ i => .tail _ i).mp (pre.left s)).mp (pre.right s)
  have k : Pf Θ c (d+30) := by
    apply f.enlarge
    · simp only [price,depth] at r ⊢
      simp only [price,depth_and] at hab
      omega
    · omega
  exact ((pre.left s).andI k (by omega)).enlarge le_rfl (by omega)

theorem keepEx {a b c : HF.Formula (n+1)}
    (h : Step (bind Γ a) b c d) : Step Γ (ex (andF a b)) (ex (andF a c)) (d+114) :=
  Prepare.closeOne (keepAnd h)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationMap
