import Hub.CodeAddSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules
import Hub.CodeSetBlock
import Hub.CodeRowTheory
import Hub.CodeUnionAgreement
import Hub.CodeOwnerNames
import Hub.CodeRecognizePacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeedMul
section



/-! # The initial product

Use the same graph construction with the empty index as initial value.
The multiplication step, like the addition step, is vacuous at this index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.steps LaverWA0.VonNeumannArithmetic.iterate
  LaverWA0.VonNeumannArithmetic.times from Q5Bounds.Theory.VonNeumannArithmetic
open private inside ground close from Hub.CodeAddSeedBase

namespace multiply

private abbrev data : HF.Formula 3 := andF (entry 0 1 1) (functional 0)
private abbrev Δ := data :: inside.map (rename Fin.succ)

private theorem iteration :
    Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 2 1 1) 200 := by
  have t : Pf Δ data 0 := get List.mem_cons_self
  have e := t.left (by decide +kernel)
  have f := t.right (by decide +kernel)
  have z : Pf Δ (empty 1) 0 := get (.tail _ List.mem_cons_self)
  have step : Pf Δ (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 0 2 1) 19 :=
    vacuous z (by decide +kernel)
  have a := f.andI step (by decide +kernel)
  have c := e.andI (e.andI a (by decide +kernel)) (by decide +kernel)
  have b := z
  have block := z.andI (b.andI c (by decide +kernel)) (by decide +kernel)
  have inner : Pf Δ (ex (andF (empty 2) (andF (empty 0)
      (andF (entry 1 2 0) (andF (entry 1 2 2)
        (andF (functional 1) (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 1 3 2))))))) 156 :=
    Deriv.exI 1 block (by decide +kernel)
  have outer : Pf Δ (ex (ex (andF (empty 1) (andF (empty 0)
      (andF (entry 2 1 0) (andF (entry 2 3 3)
        (andF (functional 2) (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 2 4 3)))))))) 168 :=
    Deriv.exI 1 inner (by decide +kernel)
  refine pad (d:=180) ?_ (by decide)
  unfold LaverWA0.VonNeumannArithmetic.iterate
  exact Deriv.exI 0 outer (by decide +kernel)

private theorem lifted :
    Deriv (andF (entry 0 (Fin.succ 0) (Fin.succ 0)) (functional 0) :: inside.map (rename Fin.succ))
      (rename Fin.succ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 1 0 0)) K 200 := by
  change Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 2 1 1) 200
  exact iteration

private theorem body : Pf inside (LaverWA0.VonNeumannArithmetic.times 1 0 0) 808 := by
  have a := (ground.oneEntry 0 0).exE
    (q:=LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 1 0 0)
    lifted (by decide +kernel) (by decide +kernel)
  have x : Pf inside (number 1) 0 := get (.tail _ List.mem_cons_self)
  have z := ground.zero (x:=0) (get List.mem_cons_self)
  have r := z.andI a (by decide +kernel)
  exact x.andI (z.andI r (by decide +kernel)) (by decide +kernel)

theorem initial : Pf theory GroundMatrix.Terms.Multiplication.seedF 820 :=
  close body (by decide +kernel)

end multiply

/-- The closed multiplication seed in the original setup context. -/
theorem mulSeed : Fact start GroundMatrix.Terms.Multiplication.seedF cap :=
  (multiply.initial.transport le_rfl supply).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeedMul

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUniversalBlock
section



/-! # Reusing an open universal deduction under a later assignment -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open Prepared (shiftSlots)

def universals (n : Nat) : (m : Nat) → HF.Formula (n+m) → HF.Formula n
  | 0, p => p
  | m+1, p => universals n m (.all p)

variable {n m l d k : Nat} {Γ : List (HF.Formula l)}

theorem universalsDepth (p : HF.Formula (n+m)) :
    depth (universals n m p) = depth p + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [universals, ih, depth]; omega

/-- The last n slots keep their values. Each of the m new arguments
    is chosen in the destination context. Slots can coincide. -/
theorem Deriv.specialiseBlock {p : HF.Formula (n+m)} {ρ : Fin n → Fin l}
    (a : Deriv Γ (rename ρ (universals n m p)) k d) (σ : Fin (n+m) → Fin l)
    (old : ∀ i, σ (shiftSlots n m i) = ρ i)
    (room : price p + 4*m ≤ k) :
    Deriv Γ (rename σ p) k (d+2*m) := by
  induction m with
  | zero =>
    have e : σ = ρ := funext old
    rw [e]
    exact a
  | succ m ih =>
    have b := ih (p:=.all p) a (σ ∘ Fin.succ) old
      (by simp only [price, depth] at room ⊢; omega)
    have c := b.specialise (σ 0) (by simp only [price,depth] at room ⊢; omega)
    erw [show Fin.cases (σ 0) (σ ∘ Fin.succ) = σ from
      funext (Fin.cases rfl fun _ => rfl)] at c
    exact c.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUniversalBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers
section


/-! # Successor and the number predicate at the arithmetic rank

The projected successor of x in an arbitrary inductive set coincides with
any prescribed successor by extensionality. This is the successor part of
the argument in CodeNumeralGround, kept within the rank of the seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
abbrev induct (i : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet i

theorem successorTest (s : Pf Γ (successor a b) 256) (c : Fin n) :
    Pf Γ ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a))) 282 ∧
    Pf Γ ((orF (.mem c a) (.eq c a)).imp (.mem c b)) 282 := by
  have k := (s.allE c).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have g : Pf Γ (andF ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a)))
      ((orF (.mem c a) (.eq c a)).imp (.mem c b))) 258 := k
  exact ⟨g.left (of_decide_eq_true rfl),g.right (of_decide_eq_true rfl)⟩

theorem selfMember (E : Env Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have k := (E.push ((HF.Formula.mem a a).imp .bot)).refl a
    exact k.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

private theorem succIncl (t : Pf Γ (successor x a) 24)
    (u : Pf Γ (successor x b) 24) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 300 := by
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have l := extra w (successorTest (pad t (by decide)) y).1
  have r := extra w (successorTest (pad u (by decide)) y).2
  exact (ap r (ap l m)).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

theorem sameSucc (s : Env Γ) (l : Pf Γ (successor x a) 24)
    (r : Pf Γ (successor x b) 24) : Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (successor x.succ a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (successor x.succ b.succ) 24 := r.subst Fin.succ
  have both := (succIncl l' r' 0).andI (succIncl r' l' 0) (of_decide_eq_true rfl)
  have e : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp s.ext
  exact (((e.allE a).allE b).mp both.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem nextMember (t : Pf Γ (number a) 512) (k : Pf Γ (induct x) 0) :
    Pf Γ (ex (andF (successor a.succ 0) (.mem 0 x.succ))) 516 := by
  have g : Pf Γ ((induct x).imp (.mem a x)) 514 :=
    (t.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have step := k.right (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem a x).imp
      (ex (andF (successor a.succ 0) (.mem 0 x.succ)))) 26 :=
    (step.allE a).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap u (ap g k)

theorem isSuccNumber (s : Env Γ) (t : Pf Γ (number x) 512)
    (g : Pf Γ (successor x a) 24) : Pf Γ (number a) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u := (s.next Q).next P
  have g' : Pf D (successor x.succ.succ a.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q g)
  have l := sameSucc u (p.left (of_decide_eq_true rfl)) g'
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.mem l (u.refl 1)) (p.right (of_decide_eq_true rfl))
  have v := nextMember (a:=x.succ) (AddSeed.raise Q t) k
  have b := v.exE (q:=.mem a.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceKeep
section


/-! # Which entries survive an update at the new endpoint

The law excluding membership cycles of length two suffices. Given y ∈ v,
an empty key and the old key y both differ from v. For i ∈ y, neither i
nor a successor j of i can equal v. Otherwise y ∈ i or y = i, both
impossible. This argument needs no induction on the number predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

abbrev neg (p : HF.Formula n) := p.imp .bot

def noCycle : HF.Formula 0 := .all (.all (.imp (.mem 1 0) (neg (.mem 0 1))))

def retain (g h v : Fin n) : HF.Formula n :=
  .all (.all (.imp (neg (.eq 1 v.succ.succ))
    (.imp (entry g.succ.succ 1 0) (entry h.succ.succ 1 0))))

theorem retainDepth (g h v : Fin n) : depth (retain g h v) = 28 := by
  simp only [retain, neg, depth, entryDepth]
  rfl

structure Keep (Γ : List (HF.Formula n)) (g h y v : Fin n) : Prop where
  env : Env Γ
  reg : Order.closed n noCycle ∈ Γ
  hit : Pf Γ (.mem y v) 512
  stay : Pf Γ (retain g h v) 96

theorem Keep.push (k : Keep Γ g h y v) (p : HF.Formula n) :
    Keep (p :: Γ) g h y v :=
  ⟨k.env.push p, .tail _ k.reg, extra p k.hit, extra p k.stay⟩

theorem Keep.next (k : Keep Γ g h y v) (p : HF.Formula (n+1)) :
    Keep (p :: Γ.map (rename Fin.succ)) g.succ h.succ y.succ v.succ :=
  ⟨k.env.next p, .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) k.reg), AddSeed.raise p k.hit, AddSeed.raise p k.stay⟩

theorem Keep.asymm (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0) :
    Pf Γ (neg (.mem y i)) 5 := by
  have a : Deriv Γ (.all (.all (.imp (.mem 1 0) (neg (.mem 0 1))))) 0 0 := .hyp k.reg
  exact (((a.allE i).allE y).mp t).enlarge (of_decide_eq_true rfl) le_rfl

theorem Keep.notSelf (k : Keep Γ g h y v) : Pf Γ (neg (.mem y y)) 8 := by
  have t : Pf (.mem y y :: Γ) (.mem y y) 0 := get List.mem_cons_self
  exact (ap ((k.push _).asymm t) t).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem Keep.notEqual (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0) :
    Pf Γ (neg (.eq y i)) 24 := by
  let Δ := HF.Formula.eq y i :: Γ
  have e := k.env.push (.eq y i)
  have d : Pf Δ (.eq y i) 0 := get List.mem_cons_self
  have m := ap (e.mem (e.symm d) (e.refl y)) (extra _ t)
  exact (ap (extra _ k.notSelf) m).impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem Keep.before (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0)
    (s : Pf Γ (successor i j) 256) : Pf Γ (neg (.mem y j)) 320 := by
  let Δ := HF.Formula.mem y j :: Γ
  have u : Pf Δ (.mem y j) 0 := get List.mem_cons_self
  have f := ap (extra _ (successorTest s y).1) u
  have bad := ap (extra _ (k.notEqual t)) (ap f (extra _ (k.asymm t)))
  exact bad.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem Keep.separate (k : Keep Γ g h y v) (s : Pf Γ (neg (.mem y i)) 320) :
    Pf Γ (neg (.eq i v)) 520 := by
  let Δ := HF.Formula.eq i v :: Γ
  have e := k.env.push (.eq i v)
  have d : Pf Δ (.eq i v) 0 := get List.mem_cons_self
  have m := ap (e.mem (e.refl y) (e.symm d)) (extra _ k.hit)
  exact (ap (extra _ s) m).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem applyRetain (r : Pf Γ (retain g h v) 96) (i a : Fin n) :
    Pf Γ (.imp (neg (.eq i v)) (.imp (entry g i a) (entry h i a))) 100 := by
  apply ((r.allE i).allE a).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,neg,K,cap]
  decide

theorem Keep.copy (k : Keep Γ g h y v) (s : Pf Γ (neg (.mem y i)) 320)
    (m : Pf Γ (entry g i a) 128) : Pf Γ (entry h i a) 522 :=
  ap (ap (applyRetain k.stay i a) (k.separate s)) m

theorem Keep.initial (k : Keep Γ g h y v) (s : Pf Γ (empty i) 24)
    (m : Pf Γ (entry g i a) 128) : Pf Γ (entry h i a) 522 := by
  have e : Pf Γ (neg (.mem y i)) 320 := (s.allE y).enlarge (of_decide_eq_true rfl) (by decide)
  exact k.copy e m

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceKeep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSubst
section


/-! # Substitution at the new step

Specialize the structural congruence proof in CodeOrderTransport to
arithmetic rank and formulas of depth at most 1024. The final choice
rule keeps enough room for all three step witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {m f : Nat}

def Agree (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, Pf Γ (.eq (ρ i) (τ i)) d ∧ Pf Γ (.eq (τ i) (ρ i)) d

theorem congrFull (a : Env Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  Order.AtRank.congr a.toEqEnv P (by unfold K cap; omega) ρ τ h pos

theorem choose (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 128) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,cap]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSubst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceStep
section


/-! # One step in an addition graph

Open the old value, next index and new value in that order. Only the
two entry tests need to be transferred to the new graph. Prefixing the
new final step uses the same introduction rule.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def node (g i a j b : Fin n) : HF.Formula n :=
  andF (entry g i a) (andF (successor i j)
    (andF (successor a b) (entry g j b)))

def value (g i a j : Fin n) := ex (node g.succ i.succ a.succ j.succ 0)
def index (g i a : Fin n) := ex (value g.succ i.succ a.succ 0)
def one (g i : Fin n) := ex (index g.succ i.succ 0)
def steps (g y : Fin n) : HF.Formula n := .all (.imp (.mem 0 y.succ) (one g.succ 0))

theorem succDepth (i j : Fin n) : depth (successor i j) = 7 := rfl

theorem nodeDepth (g i a j b : Fin n) : depth (node g i a j b) = 33 := by
  simp only [node,depth_and,entryDepth,succDepth]
  rfl

theorem valueDepth (g i a j : Fin n) : depth (value g i a j) = 36 := by
  rw [value, depth_ex, nodeDepth]

theorem indexDepth (g i a : Fin n) : depth (index g i a) = 39 := by
  rw [index, depth_ex, valueDepth]

theorem oneDepth (g i : Fin n) : depth (one g i) = 42 := by
  rw [one, depth_ex, indexDepth]

theorem stepsDepth (g y : Fin n) : depth (steps g y) = 44 := by
  simp only [steps, depth, oneDepth]
  rfl

private theorem assemble (l : Pf Γ (entry h i a) 522)
    (s : Pf Γ (successor i j) 256) (t : Pf Γ (successor a b) 256)
    (r : Pf Γ (entry h j b) 522) : Pf Γ (node h i a j b) 594 := by
  have q := t.andI r (by rw [price, depth_and, succDepth, entryDepth]; decide)
  have k := s.andI q (by simp only [price, depth_and, succDepth, entryDepth]; decide)
  exact l.andI k (by change price (node h i a j b) ≤ K; rw [price,nodeDepth]; decide)

theorem oneStep (l : Pf Γ (entry h i a) 522)
    (s : Pf Γ (successor i j) 256) (t : Pf Γ (successor a b) 256)
    (r : Pf Γ (entry h j b) 522) : Pf Γ (one h i) 630 := by
  have v : Pf Γ (value h i a j) 606 :=
    Deriv.exI b (assemble l s t r) (by rw [price,depth_ex,nodeDepth]; decide)
  have u : Pf Γ (index h i a) 618 :=
    Deriv.exI j v (by rw [price,depth_ex,valueDepth]; decide)
  exact Deriv.exI a u (by rw [price,depth_ex,indexDepth]; decide)

private theorem Keep.replay (k : Keep Γ g h y v)
    (t : Pf Γ (.mem i y) 0) (u : Pf Γ (node g i a j b) 0) :
    Pf Γ (one h i) 630 := by
  have z : price (node g i a j b) ≤ K := by rw [price,nodeDepth]; decide
  have l := u.left z
  have m := u.right z
  have km : price (andF (successor i j) (andF (successor a b) (entry g j b))) ≤ K :=
    by simp only [price,depth_and,succDepth,entryDepth]; decide
  have s := pad (m.left km) (show 48 ≤ 256 by decide)
  have r := m.right km
  have kr : price (andF (successor a b) (entry g j b)) ≤ K :=
    by rw [price,depth_and,succDepth,entryDepth]; decide
  exact oneStep (k.copy (pad (k.asymm t) (by decide)) (pad l (by decide))) s
    (pad (r.left kr) (by decide)) (k.copy (k.before t s) (pad (r.right kr) (by decide)))

theorem Keep.old (k : Keep Γ g h y v)
    (t : Pf Γ (.mem i y) 0) (u : Pf Γ (one g i) 128) :
    Pf Γ (one h i) 774 := by
  let p := index g.succ i.succ 0
  let q := value g.succ.succ i.succ.succ 1 0
  let r := node g.succ.succ.succ i.succ.succ.succ 2 1 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  let Ξ := r :: Θ.map (rename Fin.succ)
  have ep : Pf Δ p 0 := get List.mem_cons_self
  have eq : Pf Θ q 0 := get List.mem_cons_self
  have er : Pf Ξ r 0 := get List.mem_cons_self
  have et : Pf Ξ (.mem i.succ.succ.succ y.succ.succ.succ) 0 :=
    AddSeed.raise r (AddSeed.raise q (AddSeed.raise p t))
  have hit := (((k.next p).next q).next r).replay et er
  have z : Pf Θ (one h.succ.succ i.succ.succ) 678 :=
    Deriv.exE (p:=r) (q:=one h.succ.succ i.succ.succ) eq hit
      (by rw [price,depth_ex]; unfold r; rw [nodeDepth]; decide) (by rw [price,oneDepth]; decide)
  have a : Pf Δ (one h.succ i.succ) 726 :=
    Deriv.exE (p:=q) (q:=one h.succ i.succ) ep z
      (by rw [price,depth_ex]; unfold q; rw [valueDepth]; decide) (by rw [price,oneDepth]; decide)
  exact Deriv.exE (p:=p) (q:=one h i) u a
    (by rw [price,depth_ex]; unfold p; rw [indexDepth]; decide) (by rw [price,oneDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSteps
section


/-! # The extended list of steps

A member i of v is an old index or equals y. The second case transports
the new step along i = y. Its three witnesses are the old terminal value,
the new terminal index, and the new terminal value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open SetArithmetic (two)

private theorem moveOne (a : Env Γ) (t : Pf Γ (one h y) 630)
    (e : Pf Γ (.eq i y) 0) : Pf Γ (one h i) 631 := by
  have d : Agree Γ (two h y) (two h i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))
    · exact ⟨pad (a.refl h) (by decide),pad (a.refl h) (by decide)⟩
    · exact ⟨a.symm e,pad e (by decide)⟩
  have f := congrFull a (one (0 : Fin 2) 1) (by rw [oneDepth]; decide) _ _ d (by decide)
  rw [oneDepth] at f
  have k : Pf Γ (.imp (one h y) (one h i)) 573 := f
  exact ap k t

private theorem Keep.each (k : Keep Γ g h y v)
    (s : Pf Γ (successor y v) 256) (old : Pf Γ (steps g y) 120)
    (last : Pf Γ (one h y) 630) (m : Pf Γ (.mem i v) 0) : Pf Γ (one h i) 798 := by
  have split := ap (successorTest s i).1 m
  let p := HF.Formula.mem i y
  let q := HF.Formula.eq i y
  have bound : price (steps g y) ≤ K := by rw [price,stepsDepth]; decide
  have f : Pf Γ (.imp p (one g i)) 122 := (old.allE i).enlarge (max_le le_rfl bound) le_rfl
  have x : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have l := (k.push p).old x (pad (ap (extra _ f) x) (by decide))
  have r := moveOne (k.env.push q) (i:=i) (extra q last) (get List.mem_cons_self)
  exact choose split l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [oneDepth]; decide)

theorem Keep.extend (k : Keep Γ g h y v) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (old : Pf Γ (steps g y) 120)
    (l : Pf Γ (entry g y c) 128) (r : Pf Γ (entry h v w) 522) :
    Pf Γ (steps h v) 804 := by
  have last := oneStep (k.copy (pad k.notSelf (by decide)) l) s t r
  let m := HF.Formula.mem 0 v.succ
  have f := (k.next m).each (i:=0) (AddSeed.raise m s) (AddSeed.raise m old)
    (AddSeed.raise m last) (get List.mem_cons_self)
  apply f.impI.allI.enlarge _ le_rfl
  simp only [price,depth,oneDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvancePatch
section


/-! # An update of a functional graph

The graph law here is independent of arithmetic. It asks only that a
functional graph can be updated at one key while preserving entries at
other keys. It does not assume a number or an iteration predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def patched (g v w h : Fin n) :=
  andF (functional h) (andF (entry h v w) (retain g h v))

def patch (g v w : Fin n) := ex (patched g.succ v.succ w.succ 0)

def patchF : HF.Formula 0 := .all (.all (.all (.imp (functional 2) (patch 2 1 0))))

theorem patchedDepth (g v w h : Fin n) : depth (patched g v w h) = 34 := by
  simp only [patched, depth_and, functionalDepth, entryDepth, retainDepth]
  rfl

theorem patchDepth (g v w : Fin n) : depth (patch g v w) = 37 := by
  rw [patch, depth_ex, patchedDepth]

structure Basis (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  reg : Order.closed n noCycle ∈ Γ
  update : Order.closed n patchF ∈ Γ

theorem Basis.push (k : Basis Γ) (p : HF.Formula n) : Basis (p :: Γ) :=
  ⟨k.env.push p, .tail _ k.reg, .tail _ k.update⟩

theorem Basis.fresh (k : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨k.env.fresh, List.mem_map_of_mem (f:=rename Fin.succ) k.reg,
    List.mem_map_of_mem (f:=rename Fin.succ) k.update⟩

theorem Basis.next (k : Basis Γ) (p : HF.Formula (n+1)) :
    Basis (p :: Γ.map (rename Fin.succ)) := k.fresh.push p

theorem Basis.make (k : Basis Γ) (f : Pf Γ (functional g) 120)
    (v w : Fin n) : Pf Γ (patch g v w) 121 := by
  have z : Pf Γ (.all (.all (.all (.imp (functional 2) (patch 2 1 0))))) 0 := get k.update
  have b : Pf Γ (.imp (functional g) (patch g v w)) 6 := by
    apply (((z.allE g).allE v).allE w).enlarge _ le_rfl
    simp only [price, depth_rename, depth, functionalDepth, patchDepth, K, cap]
    decide
  exact ap b f

structure Parts (Γ : List (HF.Formula n)) (g h y v w : Fin n) : Prop where
  keep : Keep Γ g h y v
  func : Pf Γ (functional h) 24
  last : Pf Γ (entry h v w) 48

theorem Basis.parts (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (p : Pf Γ (patched g v w h) 0) : Parts Γ g h y v w := by
  have a : price (patched g v w h) ≤ K := by rw [price,patchedDepth]; decide
  have b : price (andF (entry h v w) (retain g h v)) ≤ K := by
    rw [price, depth_and, entryDepth, retainDepth]
    decide
  have t := p.right a
  exact ⟨⟨k.env,k.reg,selfMember k.env s,pad (t.right b) (by decide)⟩,
    p.left a,t.left b⟩

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvancePatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRecord
section


/-! # The three witnesses of addition

The following strata are definitionally the existential body of the
von Neumann addition formula. At an updated graph the two initial
witnesses can be reused unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {o : Fin n}

def state (g x y c o b : Fin n) := andF (empty o) (andF (.eq x b)
  (andF (entry g o b) (andF (entry g y c) (andF (functional g) (steps g y)))))

def atBase (g x y c o : Fin n) :=
  ex (state g.succ x.succ y.succ c.succ o.succ 0)

def fromZero (g x y c : Fin n) :=
  ex (atBase g.succ x.succ y.succ c.succ 0)

def run (x y c : Fin n) := ex (fromZero 0 x.succ y.succ c.succ)

theorem emptyDepth (x : Fin n) : depth (empty x) = 2 := rfl
theorem eqDepth (x b : Fin n) : depth (.eq x b) = 0 := rfl
theorem numDepth (x : Fin n) : depth (number x) = 19 := rfl

theorem stateDepth (g x y c o b : Fin n) : depth (state g x y c o b) = 59 := by
  simp only [state, depth_and, emptyDepth, eqDepth, entryDepth, functionalDepth, stepsDepth]
  rfl

theorem baseDepth (g x y c o : Fin n) : depth (atBase g x y c o) = 62 := by
  rw [atBase,depth_ex,stateDepth]

theorem zeroDepth (g x y c : Fin n) : depth (fromZero g x y c) = 65 := by
  rw [fromZero,depth_ex,baseDepth]

theorem runDepth (x y c : Fin n) : depth (run x y c) = 68 := by
  rw [run,depth_ex,zeroDepth]

structure Record (Γ : List (HF.Formula n)) (g x y c o b : Fin n) : Prop where
  zero : Pf Γ (empty o) 24
  base : Pf Γ (.eq x b) 48
  first : Pf Γ (entry g o b) 72
  last : Pf Γ (entry g y c) 96
  func : Pf Γ (functional g) 120
  all : Pf Γ (steps g y) 120

theorem unpack (s : Pf Γ (state g x y c o b) 0) : Record Γ g x y c o b := by
  have p : price (state g x y c o b) ≤ K := by rw [price,stateDepth]; decide
  have q : price (andF (.eq x b) (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) (steps g y))))) ≤ K := by
    simp only [price,depth_and,eqDepth,entryDepth,functionalDepth,stepsDepth]
    decide
  have r : price (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) (steps g y)))) ≤ K := by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide
  have t : price (andF (entry g y c) (andF (functional g) (steps g y))) ≤ K := by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide
  have u : price (andF (functional g) (steps g y)) ≤ K := by
    rw [price,depth_and,functionalDepth,stepsDepth]
    decide
  have v := s.right p
  have w := v.right q
  have a := w.right r
  have d := a.right t
  exact ⟨s.left p,v.left q,w.left r,a.left t,d.left u,d.right u⟩

theorem Record.next (r : Record Γ g x y c o b) (p : HF.Formula (n+1)) :
    Record (p :: Γ.map (rename Fin.succ)) g.succ x.succ y.succ c.succ o.succ b.succ :=
  ⟨AddSeed.raise p r.zero, AddSeed.raise p r.base, AddSeed.raise p r.first,
    AddSeed.raise p r.last, AddSeed.raise p r.func, AddSeed.raise p r.all⟩

theorem Record.update (r : Record Γ g x y c o b) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (p : Parts Γ g h y v w) :
    Pf Γ (state h x v w o b) 924 := by
  have first := p.keep.initial r.zero (pad r.first (by decide))
  have all := p.keep.extend s t r.all (pad r.last (by decide)) (pad p.last (by decide))
  have f := p.func.andI all (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have m := p.last.andI f (by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide)
  have l := first.andI m (by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide)
  have q := r.base.andI l (by
    simp only [price,depth_and,eqDepth,entryDepth,functionalDepth,stepsDepth]
    decide)
  exact r.zero.andI q (by change price (state h x v w o b) ≤ K; rw [price,stateDepth]; decide)

theorem put (r : Pf Γ (state g x y c o b) 924) : Pf Γ (run x y c) 960 := by
  have a : Pf Γ (atBase g x y c o) 936 :=
    Deriv.exI b r (by rw [price,depth_ex,stateDepth]; decide)
  have p : Pf Γ (fromZero g x y c) 948 :=
    Deriv.exI o a (by rw [price,depth_ex,baseDepth]; decide)
  exact Deriv.exI g p (by rw [price,depth_ex,zeroDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRecord

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRun
section


/-! # Replacing the terminal index in an addition witness

Only the graph witness changes. At the innermost scope, apply the
single-key update to the original graph. Existential elimination then
discharges the update, base, empty index and original graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {o : Fin n}

theorem Basis.atState (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Record Γ g x y c o b) :
    Pf Γ (run x v w) 1008 := by
  let p := patched g.succ v.succ w.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have data : Pf Δ p 0 := get List.mem_cons_self
  have su : Pf Δ (successor y.succ v.succ) 256 := AddSeed.raise p s
  have tu : Pf Δ (successor c.succ w.succ) 256 := AddSeed.raise p t
  have u := (k.next p).parts su data
  have a := put ((r.next p).update su tu u)
  exact Deriv.exE (p:=p) (q:=run x v w) (k.make r.func v w) a
    (by rw [price,depth_ex]; unfold p; rw [patchedDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.atBase (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (AddAdvance.atBase g x y c o) 0) :
    Pf Γ (run x v w) 1056 := by
  let p := state g.succ x.succ y.succ c.succ o.succ 0
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atState (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) (unpack u)
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [stateDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.atZero (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (fromZero g x y c) 0) :
    Pf Γ (run x v w) 1104 := by
  let p := AddAdvance.atBase g.succ x.succ y.succ c.succ 0
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atBase (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) u
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [baseDepth]; decide)
    (by rw [price,runDepth]; decide)

theorem Basis.advance (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (r : Pf Γ (run x y c) 72) :
    Pf Γ (run x v w) 1152 := by
  let p := fromZero 0 x.succ y.succ c.succ
  have u : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have a := (k.next p).atZero (x:=x.succ) (y:=y.succ) (c:=c.succ) (v:=v.succ) (w:=w.succ)
    (AddSeed.raise p s) (AddSeed.raise p t) u
  exact Deriv.exE (p:=p) (q:=run x v w) r a
    (by rw [price,depth_ex]; unfold p; rw [zeroDepth]; decide)
    (by rw [price,runDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRun

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvance
section


/-! # Addition at a successor from an update law and membership asymmetry

Both input sentences concern arbitrary sets. The arithmetic deduction
costs 1250 above the height of the supplied set laws and has the same
rank bound as the addition seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def graph (x y c : Fin n) :=
  andF (number x) (andF (number y) (andF (number c) (run x y c)))

theorem graphDepth (x y c : Fin n) : depth (graph x y c) = 77 := by
  simp only [graph,depth_and,numDepth,runDepth]
  rfl

private theorem introGraph (nx : Pf Γ (number x) 24) (ny : Pf Γ (number y) 600)
    (nc : Pf Γ (number c) 600) (u : Pf Γ (run x y c) 1152) : Pf Γ (graph x y c) 1224 := by
  have v := nc.andI u (by rw [price,depth_and,numDepth,runDepth]; decide)
  have w := ny.andI v (by simp only [price,depth_and,numDepth,runDepth]; decide)
  exact nx.andI w (by change price (graph x y c) ≤ K; rw [price,graphDepth]; decide)

theorem Basis.sum (k : Basis Γ) (a : Pf Γ (graph x y c) 0)
    (s : Pf Γ (successor y v) 24) (t : Pf Γ (successor c w) 24) :
    Pf Γ (graph x v w) 1224 := by
  have f : price (graph x y c) ≤ K := by rw [price,graphDepth]; decide
  have p : price (andF (number y) (andF (number c) (run x y c))) ≤ K := by
    simp only [price,depth_and,numDepth,runDepth]
    decide
  have r : price (andF (number c) (run x y c)) ≤ K := by
    rw [price,depth_and,numDepth,runDepth]
    decide
  have b := a.right f
  have d := b.right p
  exact introGraph (a.left f)
    (isSuccNumber k.env (pad (b.left p) (by decide)) s)
    (isSuccNumber k.env (pad (d.left r) (by decide)) t)
    (k.advance (pad s (by decide)) (pad t (by decide)) (d.right r))

def premises := noCycle :: patchF :: AddSeed.theory

private theorem basis : Basis premises :=
  ⟨(AddSeed.env.push patchF).push noCycle,List.mem_cons_self,.tail _ List.mem_cons_self⟩

private def five := ((((premises.map (rename Fin.succ)).map (rename Fin.succ)).map
  (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

private theorem close {a b c d : HF.Formula 5} (u : Pf (c :: b :: a :: five) d 1224)
    (ha : depth a ≤ 77) (hb : depth b ≤ 77) (hc : depth c ≤ 77) (hd : depth d ≤ 77) :
    Pf premises (.all (.all (.all (.all (.all (a.imp (b.imp (c.imp d)))))))) 1250 := by
  unfold five at u
  apply u.impI.impI.impI.allI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

theorem pureAdvance : Pf premises advanceF 1250 := by
  let a := graph (4 : Fin 5) 3 2
  let b := successor (3 : Fin 5) 1
  let c := successor (2 : Fin 5) 0
  have k : Basis (c :: b :: a :: five) :=
    ((basis.fresh.fresh.fresh.fresh.fresh.push a).push b).push c
  have u := k.sum (x:=4) (y:=3) (c:=2) (v:=1) (w:=0)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact close (a:=a) (b:=b) (c:=c) (d:=graph 4 1 0) u (graphDepth ..).le (by decide +kernel)
    (by decide +kernel) (graphDepth ..).le

theorem priced (a : Fact start noCycle d) (b : Fact start patchF e) :
    Fact start advanceF (max 14150 (max d e) + 1250) := by
  have s : Supply start Fin.elim0 premises cap (max 14150 (max d e)) := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact a.enlarge le_rfl (by omega)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact b.enlarge le_rfl (by omega)
    exact (AddSeed.supply.facts p hp).enlarge le_rfl (by omega)
  exact pureAdvance.transport le_rfl s

theorem advance (a : Fact start noCycle (cap - 1250)) (b : Fact start patchF (cap - 1250)) :
    Fact start advanceF cap := (priced a b).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceCycle
section


/-! # Asymmetry of quotient membership

Induct on X with the unguarded predicate that no Y forms a membership
cycle with X. If Y belongs to X, take its representing literal child Z.
Membership of X in Y transfers to membership of X in Z. The induction
hypothesis at Z with parameter X contradicts the literal edge.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance.Cycle
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open CodeInduction.Quot
open Proof
open private CodeInduction.Quot.moveMem from Hub.CodeRankDown
variable {F G : Ctx} {Γ : Assumptions F}

private abbrev U := Kind.raw :: base
private abbrev V := Kind.raw :: U
private abbrev W := Kind.raw :: V
private abbrev X : CodeInduction.Quot.R V := .there .here
private abbrev Y : CodeInduction.Quot.R V := .here
private abbrev A : CodeInduction.Quot.R W := .there X
private abbrev B : CodeInduction.Quot.R W := .there Y
private abbrev Z : CodeInduction.Quot.R W := .here

private def free (x y : CodeInduction.Quot.R F) :=
  (mem x y).imp ((mem y x).imp .falsum)
private def safe (F : Ctx) : Form (.raw :: F) :=
  (free (.there .here) .here).forallFreeTop Kind.raw

private abbrev setup := children (safe base) :: liftHyps .raw start
private abbrev inside := mem Y X :: mem X Y :: liftHyps .raw setup
private abbrev branch := pick Y X :: liftHyps .raw inside

private theorem shift (ρ : VariableRenaming F G) (x y : CodeInduction.Quot.R F) :
    (mem x y).renameFree ρ = mem (ρ x) (ρ y) := by
  let σ : Actual F G := fun i => .fvar (ρ i)
  unfold mem
  rw [show (quotientMember (nm x) (nm y)).renameFree ρ =
    inst (quotientMember (nm x) (nm y)) σ from (@Formula.substituteMapped_of_renaming language [] F G (@ρ)
      (quotientMember (nm x) (nm y))).symm,subst_quotientMember]
  rfl

private theorem safeRename (ρ : VariableRenaming (.raw :: F) (.raw :: G))
    (e : ρ (.here : CodeInduction.Quot.R _) = .here) :
    (safe F).renameFree ρ = safe G := by
  unfold safe
  rw [rename_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let τ : VariableRenaming (.raw :: .raw :: F) (.raw :: .raw :: G) := VariableRenaming.lift ρ
  change ((mem (.there .here) .here).renameFree τ).imp
    (((mem .here (.there .here)).renameFree τ).imp .falsum) = _
  rw [shift,shift,show τ (.there (.here : CodeInduction.Quot.R _)) = .there .here from
    congrArg Variable.there e]
  rfl

private theorem freeRank (x y : CodeInduction.Quot.R F) : formulaRank (free x y) ≤ 32 := by
  have a := memRank x y
  have b := memRank y x
  simp only [free,formulaRank]
  omega

private theorem safeRank (F : Ctx) : formulaRank (safe F) ≤ 36 := by
  rw [safe,formulaRank_all]
  have a := freeRank (F:=.raw :: .raw :: F) (.there .here) .here
  omega

private theorem descend : Deduction (liftHyps .raw (liftHyps .raw setup))
    ((lit Z A).imp (safe V)) 16000 3 := by
  have t : Deduction setup (children (safe base)) 0 0 := .hyp .here
  unfold children underParam at t
  rw [safeRename _ rfl] at t
  have l := t.lift .raw
  rw [weaken_forall] at l
  change Deduction _ (((lit Z A).imp ((safe U).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)))).forallFreeTop Kind.raw) 0 1 at l
  rw [safeRename _ rfl] at l
  apply (Local.Owner.opened l).enlarge _ le_rfl
  have r := safeRank (.raw :: U)
  have q : formulaRank (lit Z A) = 0 := rfl
  rw [formulaRank,q]
  omega

private theorem applySafe (p : Deduction branch (safe V) 16000 7) :
    Deduction branch (free Z A) 16000 8 := by
  let σ : Actual (.raw :: W) W := VariableSubstitution.instantiateFreeTop (nm A)
  have h := p.allE (nm A)
  have r := freeRank (F:=.raw :: W) (.there .here) .here
  have q : (free (F:=.raw :: W) (.there .here) .here).instantiateFreeTop (nm A) =
      free Z A :=
    congrArg₂ Formula.imp (subst_quotientMember (nm (.there Z)) top σ)
      (congrArg₂ Formula.imp (subst_quotientMember top (nm (.there Z)) σ) rfl)
  rw [q] at h
  exact h.enlarge (by omega) le_rfl

private theorem pairs : Compose.Pairs branch 129 := by
  have p : Compose.Pairs start 118 := Local.Vacant.inSetup Quot.Input.pairsAtContext
  have t := Compose.liftPairs .raw ((Compose.liftPairs .raw p).weaken (children (safe base)))
  have u := (t.weaken (mem X Y)).weaken (mem Y X)
  exact ((Compose.liftPairs .raw u).weaken _).enlarge le_rfl (by decide)

private theorem moved (e : Deduction branch (ep B Z) 16000 1) :
    Deduction branch (mem A Z) 16000 14102 := by
  let Δ := ep B Z :: branch
  have q : Ref Δ (mem A B) := by
    rw [← CodeInduction.Quot.moveMem X Y]
    exact .there (.there (.there .here))
  have f := Move.container (Γ:=Δ) (x:=B) (y:=Z) (u:=A) (pairs.weaken _)
    (by decide) (by decide +kernel) .here q
  apply (e.cut f).enlarge _ le_rfl
  have r := memRank A Z
  have s := epRank B Z
  rw [formulaRank]
  omega

private theorem contradictionAtChild : Deduction branch .falsum 16000 14110 := by
  have t : Deduction branch ((lit Z A).conj (ep B Z)) 0 0 := .hyp .here
  have h : Deduction branch (lit Z A) 16000 1 := by
    apply t.left.enlarge _ le_rfl
    have r : formulaRank (lit Z A) = 0 := rfl
    have s := epRank B Z
    simp only [formulaRank,r]
    omega
  have g : Deduction branch (ep B Z) 16000 1 := by
    apply t.right.enlarge _ le_rfl
    have r : formulaRank (lit Z A) = 0 := rfl
    have s := epRank B Z
    simp only [formulaRank,r]
    omega
  have d := Diagonal.reflexive Z (by decide) (by decide +kernel)
    (pairs.enlarge le_rfl (by decide))
  have z := CodeInduction.Quot.put (h.enlarge le_rfl (show 1 ≤ 14000 by decide)) d
  have a := applySafe ((((descend.weaken _).weaken _).weaken (pick Y X)).mp h)
  exact ((a.mp z).mp (moved g)).enlarge (by decide) (by decide)

private theorem progressiveSafe : Deduction start (progressive (safe base)) 16000 14124 := by
  have m : Deduction inside (mem Y X) 0 0 := .hyp .here
  rw [memOpen] at m
  have n : Deduction inside .falsum 16000 14114 := by
    apply (Deduction.exE (b:=pick Y X) (q:=.falsum) m contradictionAtChild).enlarge _ le_rfl
    have r := pickRank Y X
    rw [formulaRank]
    omega
  unfold inside at n
  have z : Deduction setup (safe base) 16000 14117 := by
    apply n.intro.intro.allI.enlarge _ le_rfl
    have a := memRank X Y
    have b := memRank Y X
    simp only [formulaRank]
    omega
  unfold setup at z
  apply z.intro.allI.enlarge _ (by decide)
  have r := safeRank base
  simp only [formulaRank,rank_children]
  omega

private theorem safeAtStart : Deduction start (hereditary (safe base)) 16000 14125 := by
  have law : Deduction start ((progressive (safe base)).imp (hereditary (safe base))) 16000 62 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have r := safeRank base
      have l : base.length ≤ 32 := by decide +kernel
      omega
    · rw [height_hereditaryInduction]
      decide +kernel
  exact law.mp progressiveSafe

theorem asymmetry : Deduction start (Line.read noCycle Fin.elim0) 16000 14200 := by
  rw [Line.read_ambient]
  have t := safeAtStart
  unfold hereditary at t
  have a := Local.Owner.opened t
  have g : Deduction (guard top :: liftHyps .raw start) (guard top) 0 0 := .hyp .here
  have u : Deduction (guard top :: liftHyps .raw start) (safe base) 16000 14130 := by
    apply ((a.weaken _).mp g).enlarge _ (by decide)
    exact of_decide_eq_true rfl
  have b := Local.Owner.opened (D:=free X Y) u
  apply (b.weaken (guard (nm Y))).intro.allI.intro.allI.enlarge _ (by decide)
  exact of_decide_eq_true rfl

open GroundMatrix.Terms.Addition (cap Fact advanceF)

theorem byPatch (p : Fact start patchF (cap - 1250)) : Fact start advanceF cap :=
  advance (asymmetry.enlarge (by decide) (by decide)) p

end Q5Bounds.Frontend.SetProof.AddAdvance.Cycle
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceCycle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchKey
section


/-! # A bounded test for the first coordinate

The members of the code {{i},{i,a}} all contain v precisely when v = i.
This also handles the degenerate case i = a. The proofs open the pair
code twice and test the singleton when excluding the key.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open private AddSeed.scope AddSeed.scopeEnv AddSeed.openOrdered AddSeed.partsOf
  from Hub.CodeAddSeedBase

def key (v q : Fin n) : HF.Formula n := .all (.imp (.mem 0 q.succ) (.mem v.succ 0))

theorem keyDepth (v q : Fin n) : depth (key v q) = 2 := rfl

theorem leftMem (e : Env Γ) (u : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have a : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (u.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let no := neg (HF.Formula.eq x x)
  have m : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := ap m ((e.push _).refl x)
  have l : Pf Γ (orF (.eq x x) (.eq x y)) 15 :=
    (extra (neg (.eq x y)) t).impI.classical.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (a.right (of_decide_eq_true rfl)) l) (by decide)

private theorem toPart (e : Env Γ) (m : Pf Γ (.mem i s) 80) (u : Pf Γ (.eq v i) 8)
    (r : Fin n) : Pf (.eq r s :: Γ) (.mem v r) 81 := by
  have k := e.push (.eq r s)
  have b : Pf (.eq r s :: Γ) (.eq r s) 0 := get List.mem_cons_self
  exact ap (k.mem (k.symm (extra _ u)) (k.symm b)) (extra _ m)

private theorem atPart (e : Env Γ) (d : Parts Γ i a q s t) (u : Pf Γ (.eq v i) 8)
    (m : Pf Γ (.mem r q) 0) : Pf Γ (.mem v r) 105 :=
  orCases (doubletonOut d.outer m) (toPart e (leftMem e d.singleton) u r)
    (toPart e (leftMem e d.both) u r)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem keyAt (e : Env Γ) (d : Parts Γ i a q s t) (u : Pf Γ (.eq v i) 8) :
    Pf Γ (key v q) 111 := by
  let m := HF.Formula.mem 0 q.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  have b : Parts Δ i.succ a.succ q.succ s.succ t.succ :=
    ⟨AddSeed.raise m d.singleton, AddSeed.raise m d.both, AddSeed.raise m d.outer⟩
  have l := atPart (r:=0) (v:=v.succ) (e.next m) b (AddSeed.raise m u) (get List.mem_cons_self)
  exact l.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem notKeyAt (e : Env Γ) (d : Parts Γ i a q s t)
    (u : Pf Γ (neg (.eq v i)) 8) : Pf Γ (neg (key v q)) 109 := by
  have k : Pf (key v q :: Γ) (key v q) 0 := get List.mem_cons_self
  have h : Pf (key v q :: Γ) (.imp (.mem s q) (.mem v s)) 2 :=
    (k.allE s).enlarge (of_decide_eq_true rfl) le_rfl
  have m := ap h (extra _ (leftMem e d.outer))
  have bad := ap (extra _ u) (singletonOut (extra _ d.singleton) m)
  exact bad.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem keyOf (e : Env Γ) (d : Pf Γ (ordered i a q) 24) (u : Pf Γ (.eq v i) 8) :
    Pf Γ (key v q) 220 := by
  have z : Parts (AddSeed.scope Γ i a q) i.succ.succ a.succ.succ q.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have w : Pf (AddSeed.scope Γ i a q) (.eq v.succ.succ i.succ.succ) 8 :=
    AddSeed.raise _ (AddSeed.raise _ u)
  exact pad (AddSeed.openOrdered (p:=key v q) (d:=111) d
    (keyAt (AddSeed.scopeEnv e i a q) z w) (of_decide_eq_true rfl) (by decide)) (by decide)

theorem notKeyOf (e : Env Γ) (d : Pf Γ (ordered i a q) 24) (u : Pf Γ (neg (.eq v i)) 8) :
    Pf Γ (neg (key v q)) 220 := by
  have z : Parts (AddSeed.scope Γ i a q) i.succ.succ a.succ.succ q.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have w : Pf (AddSeed.scope Γ i a q) (neg (.eq v.succ.succ i.succ.succ)) 8 :=
    AddSeed.raise _ (AddSeed.raise _ u)
  exact pad (AddSeed.openOrdered (p:=neg (key v q)) (d:=109) d
    (notKeyAt (AddSeed.scopeEnv e i a q) z w) (of_decide_eq_true rfl) (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchKey

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePatchFilter
section



/-! # One separation test for graph updates

In the five slots of P the candidate is followed by the new pair code,
the old graph, the key and a spare parameter. The source set of the
separation is a separate argument in RawSeparate.sepF.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def eligible (q p g v : Fin n) : HF.Formula n :=
  .imp (neg (.eq q p)) (andF (.mem q g) (neg (key v q)))

def P : HF.Formula 5 := eligible 0 1 2 3

theorem small : depth P ≤ 100 := by decide +kernel

def target (q p g v A : Fin n) := andF (.mem q A) (eligible q p g v)

def test (q p g v A h : Fin n) :=
  andF ((HF.Formula.mem q h).imp (target q p g v A))
    ((target q p g v A).imp (.mem q h))

def selected (p g v A h : Fin n) : HF.Formula n :=
  .all (test 0 p.succ g.succ v.succ A.succ h.succ)

def separate (p g v A : Fin n) := ex (selected p.succ g.succ v.succ A.succ 0)

theorem shape : RawSeparate.sepF P =
    Atoms.Equation.closeFive (separate 1 2 3 0) := rfl

theorem sepDepth (p g v A : Fin n) : depth (separate p g v A) = 18 := rfl

def covers (g A : Fin n) : HF.Formula n := .all (.imp (.mem 0 g.succ) (.mem 0 A.succ))

structure State (Γ : List (HF.Formula n)) (g v w p A h : Fin n) : Prop where
  env : Env Γ
  func : Pf Γ (functional g) 0
  code : Pf Γ (ordered v w p) 24
  point : Pf Γ (.mem p A) 117
  prior : Pf Γ (covers g A) 123
  spec : Pf Γ (selected p g v A h) 0

theorem State.push (k : State Γ g v w p A h) (u : HF.Formula n) :
    State (u :: Γ) g v w p A h :=
  ⟨k.env.push u, extra u k.func, extra u k.code, extra u k.point,
    extra u k.prior, extra u k.spec⟩

theorem State.fresh (k : State Γ g v w p A h) :
    State (Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ h.succ :=
  ⟨k.env.fresh, k.func.subst Fin.succ, k.code.subst Fin.succ, k.point.subst Fin.succ,
    k.prior.subst Fin.succ, k.spec.subst Fin.succ⟩

theorem State.next (k : State Γ g v w p A h) (u : HF.Formula (n+1)) :
    State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ h.succ :=
  k.fresh.push u

theorem State.atPoint (k : State Γ g v w p A h) (q : Fin n) :
    Pf Γ (test q p g v A h) 2 :=
  (k.spec.allE q).enlarge (of_decide_eq_true rfl) le_rfl

theorem State.read (k : State Γ g v w p A h) (m : Pf Γ (.mem q h) 24) :
    Pf Γ (eligible q p g v) 51 :=
  (ap ((k.atPoint q).left (of_decide_eq_true rfl)) m).right (of_decide_eq_true rfl)

theorem State.write (k : State Γ g v w p A h) (m : Pf Γ (.mem q A) 126)
    (u : Pf Γ (eligible q p g v) 246) : Pf Γ (.mem q h) 271 :=
  ap ((k.atPoint q).right (of_decide_eq_true rfl)) (m.andI u (of_decide_eq_true rfl))

theorem State.original (k : State Γ g v w p A h) (m : Pf Γ (.mem q g) 24) :
    Pf Γ (.mem q A) 126 := by
  have r : Pf Γ (.imp (.mem q g) (.mem q A)) 125 :=
    (k.prior.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap r m

end Q5Bounds.Frontend.SetProof.Patch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePatchFilter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticSeparate
section



/-! # Closed Separation for the arithmetic graph proofs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower LaverWA0
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction.ForcedFinish
open GroundMatrix.Terms.Addition (Fact)

/-- All four free parameters and the candidate are still formal.
    The proof is shared by the update and uniqueness predicates. -/
theorem RawSeparate.arithmetic {p : HF.Formula 5} (small : GraphKit.depth p ≤ 100) :
    Fact start (RawSeparate.sepF p) 16323 :=
  (closedAtSetup (p:=RawSeparate.sepF p) (RawSeparate.sepSmall small)).enlarge
    (by decide) le_rfl

theorem Patch.separation : Fact start (RawSeparate.sepF Patch.P) 16323 :=
  RawSeparate.arithmetic Patch.small

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLowSeed
section


/-! # An inductive set at the arithmetic proof rank

Open the literal numeral owner once. For closure, replace an arbitrary
member by its numerical representative and use the successor numeral as
witness. The three final introductions and the eliminations of the two
existentials fit below height 2^224 when we keep the bounds from
`provide`. The name condition in the stronger omega witness is unnecessary.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open Proof
open Line (read)
open private Line.Ground.shiftRead from Hub.CodeForcedFinish
open private Line.Ground.readAll from Hub.CodeForcedFinish
open private Line.read_imp from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

namespace Positive.NumeralSet
open ForcedFinish.Link.Accept
open private Positive.tokenRank from Hub.CodePositiveNames
open private represented evidence from Hub.CodeNumeralSuccBase
open private pairsAtStep from Hub.CodeNumeralMove
variable {F : Ctx} {Γ : Assumptions F}

private theorem finishLow (w : Raw F)
    (h : Deduction (premise Γ w) (successorWitness top (old w)) (2^223) (2^223)) :
    Deduction Γ (Natural.closed w) (2^224) (2^223+3) := by
  have form : Natural.closed w =
      (((guard top).imp ((quotientMember top (old w)).imp
        (successorWitness top (old w)))).forallFreeTop Kind.raw) := by
    rw [Natural.closed,← Line.read_ambient,Natural.closedF,Line.Ground.readAll,Line.read_imp]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
    apply congrArg (Formula.imp (guard top))
    refine congrArg₂ Formula.imp ?_ ?_
    · rw [Line.read_ambient]
      rfl
    · exact congrArg (read successorWitnessF) (funext <| Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0)))
  rw [form]
  unfold premise at h
  apply h.intro.intro.allI.enlarge
  · have a := Rep.qrank top (old w)
    have b := successorWitnessRank top (old w)
    simp only [formulaRank,rank_guard]
    omega
  · decide

private theorem viaLow (h : Deduction withGuard
    (successorWitness (.fvar (.there arg)) (.fvar (.there w))) (2^221) (2^221)) :
    Deduction branch (Natural.closed top) (2^224) (2^223+3) := by
  have a := evidence
  unfold token at a
  have k : Deduction openToken
      ((successorWitness (.fvar arg) (.fvar w)).weakenFree Kind.num) (2^222) (2^222) := by
    rw [shiftWitness]
    apply (a.left.cut h).enlarge
    · have r := Rep.erank (.fvar (.there arg)) (name (F:=StepScope) .here)
      have z := successorWitnessRank (.fvar (.there arg) : Raw StepScope) (.fvar (.there w))
      simp only [formulaRank,rank_guard]
      omega
    · decide
  apply finishLow
  have d := Deduction.exE (b:=token arg) (q:=successorWitness (.fvar arg) (.fvar w)) represented k
  apply d.enlarge
  · have t := Positive.tokenRank arg
    have v := successorWitnessRank (.fvar arg) (.fvar w)
    omega
  · decide

private theorem stepLow :
    Deduction branch (ForcedFinish.Link.Accept.Natural.closed top) (2^224) (2^223+3) := by
  have m := quotient (Γ:=withGuard) (pairsAtStep.enlarge le_rfl (by decide))
    (by decide) (by decide) nextLiteral
  have s := replaceNumeral (Γ:=withGuard) .here (.there arg) (by decide) (by decide) pairsAtStep
    arithmetic .here priorGuard previous nextShape
  exact viaLow (provide nextGuard s m)

private theorem closedLow : Deduction branch (Positive.closed top) (2^224) (2^223+7) := by
  have step : Deduction branch (read Natural.closedF (fun _ => top))
      (2^224) (2^223+3) := by
    rw [Line.read_ambient]
    exact stepLow
  exact Line.CheckChild.pairI (by decide +kernel)
    (zero.enlarge (by decide : 32768 ≤ 2^224) le_rfl) step

private theorem lowWitness :
    Deduction branch ((read NumberSetup.seed (Fin.elim0 : Fin 0 → Raw ForcedFinish.base)).weakenFree
      Kind.raw) (2^224) (2^223+12) := by
  rw [Line.Ground.shiftRead,
    show old ∘ (Fin.elim0 : Fin 0 → Raw ForcedFinish.base) = Fin.elim0
      from funext (fun i => i.elim0)]
  refine Line.CheckChild.exI (n:=0) (ρ:=Fin.elim0) (p:=LaverWA0.VonNeumannArithmetic.inductiveSet 0)
    (k:=2^224) (d:=33) (e:=2^223+7) (by decide +kernel)
    (accessible.enlarge (by decide) le_rfl) ?_
  rw [show Fin.cases (top : Raw Owner) (Fin.elim0 : Fin 0 → Raw Owner) =
    (fun _ : Fin 1 => top) from funext (Fin.cases rfl fun i => i.elim0)]
  exact closedLow

end Positive.NumeralSet

open Positive.NumeralSet in
theorem NumberSetup.seedSmall :
    Deduction ForcedFinish.start (read NumberSetup.seed Fin.elim0) (2^240) (2^224) := by
  apply (Positive.NumeralSet.atSetup.exE (b:=members top) (q:=read NumberSetup.seed Fin.elim0)
    lowWitness).enlarge _ (by decide)
  have m := membersRank (top : Raw (.raw :: ForcedFinish.base))
  have r : formulaRank (read NumberSetup.seed (Fin.elim0 : Fin 0 → Raw ForcedFinish.base)) ≤ 98 :=
    (Line.read_rank ..).trans (by rw [NumberSetup.seedDepth])
  omega

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLowSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement
section




/-! # Comparing two iteration graphs at a number

The graphs may contain unrelated entries outside the requested initial segment.
The induction predicate only compares their outputs at indices contained in y.
It is shared by addition and multiplication. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction.ForcedFinish
open GroundMatrix.Terms.Addition (cap Fact)
open AddSeed
open AddAdvance (induct)
variable {n d : Nat} {Γ : List (HF.Formula n)} {X D i j y g h u v : Fin n}

/-- Reuse a five-argument ground law at the caller's rank, including
    when several arguments denote the same set. -/
theorem applyFive {p : HF.Formula 5} {k : Nat}
    (t : rename (Fin.elim0 : Fin 0 → Fin n) (Atoms.Equation.closeFive p) ∈ Γ)
    (room : price p + 20 ≤ k) (σ : Fin 5 → Fin n) :
    Deriv Γ (rename σ p) k 10 :=
  Deriv.specialiseBlock (n:=0) (m:=5) (p:=p) (ρ:=Fin.elim0) (d:=0)
    ((Deriv.hyp t).enlarge (Nat.zero_le k) le_rfl) σ (fun i => i.elim0) room

def inside (i y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.mem 0 y.succ))

def compareAt (g h i : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ i.succ.succ 1)
    (.imp (entry h.succ.succ i.succ.succ 0) (.eq 1 0))))

def test (y g h i : Fin n) := (inside i y).imp (compareAt g h i)

def P : HF.Formula 5 := test 1 2 3 0

theorem testDepth (y g h i : Fin n) : GraphKit.depth (test y g h i) = 29 := rfl

theorem separation : Fact start (RawSeparate.sepF P) 16323 :=
  RawSeparate.arithmetic (by unfold P; rw [testDepth]; exact of_decide_eq_true rfl)

def part (X y g h i : Fin n) := andF (.mem i X) (test y g h i)
def point (X y g h D i : Fin n) :=
  andF ((HF.Formula.mem i D).imp (part X y g h i)) ((part X y g h i).imp (.mem i D))
def subsetLaw (X y g h D : Fin n) : HF.Formula n :=
  .all (point X.succ y.succ g.succ h.succ D.succ 0)
def separated (X y g h : Fin n) := ex (subsetLaw X.succ y.succ g.succ h.succ 0)

theorem partDepth (X y g h i : Fin n) : depth (part X y g h i) = 32 := by
  rw [part,depth_and,testDepth]
  rfl

theorem pointDepth (X y g h D i : Fin n) : depth (point X y g h D i) = 36 := by
  simp only [point,depth_and,depth,partDepth]
  rfl

theorem sepDepth (X y g h : Fin n) : depth (separated X y g h) = 40 := by
  rw [separated,depth_ex,subsetLaw,depth,pointDepth]

theorem separate (s : Order.closed n (RawSeparate.sepF P) ∈ Γ) (X y g h : Fin n) :
    Pf Γ (separated X y g h) 10 := by
  have law : Order.closed n (Atoms.Equation.closeFive (separated 0 1 2 3)) ∈ Γ := s
  exact applyFive (k:=cap) (p:=separated 0 1 2 3) law (by rw [price,sepDepth]; exact of_decide_eq_true rfl)
    (Fin.cases X (Fin.cases y (Fin.cases g (Fin.cases h (Fin.cases X Fin.elim0)))))

def first (y g h : Fin n) : HF.Formula n :=
  .all (.imp (empty 0) (test y.succ g.succ h.succ 0))
def advance (y g h : Fin n) : HF.Formula n :=
  .all (.all (.imp (successor 1 0) (.imp (test y.succ.succ g.succ.succ h.succ.succ 1)
    (test y.succ.succ g.succ.succ h.succ.succ 0))))

structure Chain (Γ : List (HF.Formula n)) (X y g h D : Fin n) (d : Nat) : Prop where
  law : Pf Γ (subsetLaw X y g h D) 0
  base : Pf Γ (first y g h) d
  step : Pf Γ (advance y g h) d
  domain : Pf Γ (induct X) 0

theorem Chain.next (s : Chain Γ X y g h D d) (p : HF.Formula (n+1)) :
    Chain (p :: Γ.map (rename Fin.succ)) X.succ y.succ g.succ h.succ D.succ d :=
  ⟨AddSeed.raise p s.law,AddSeed.raise p s.base,AddSeed.raise p s.step,AddSeed.raise p s.domain⟩

theorem Chain.atPoint (s : Chain Γ X y g h D d) (i : Fin n) :
    Pf Γ (point X y g h D i) 2 :=
  (s.law.allE i).enlarge (by rw [price,depth,pointDepth]; exact of_decide_eq_true rfl) le_rfl

theorem Chain.write (s : Chain Γ X y g h D d) (a : Pf Γ (.mem i X) 24)
    (b : Pf Γ (test y g h i) (d+80)) : Pf Γ (.mem i D) (d+105) := by
  have t := a.andI b (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)
  exact pad (ap ((s.atPoint i).right (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) t) (by omega)

theorem Chain.read (s : Chain Γ X y g h D d) (a : Pf Γ (.mem i D) 0) :
    Pf Γ (part X y g h i) 27 :=
  ap ((s.atPoint i).left (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) a

def zeroMem (X i : Fin n) := andF (empty i) (.mem i X)
def stepMem (X i j : Fin n) := andF (successor i j) (.mem j X)
def existsNext (X i : Fin n) := ex (stepMem X.succ i.succ 0)
def closed (X : Fin n) : HF.Formula n := .all (.imp (.mem 0 X.succ) (existsNext X.succ 0))

theorem Chain.zero (s : Chain Γ X y g h D d) (a : Pf Γ (zeroMem X i) 0) :
    Pf Γ (ex (zeroMem D.succ 0)) (d+141) := by
  have e := a.left (of_decide_eq_true rfl)
  have b : Pf Γ ((empty i).imp (test y g h i)) (d+2) :=
    (s.base.allE i).enlarge (by simp only [price,depth,testDepth]; exact of_decide_eq_true rfl) le_rfl
  have v := s.write (a.right (of_decide_eq_true rfl)) (pad (ap b e) (by omega))
  exact pad (Deriv.exI (p:=zeroMem D.succ 0) i
    (e.andI v (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

theorem Chain.succ (s : Chain Γ X y g h D d) (m : Pf Γ (.mem i D) 0)
    (a : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext D i) (d+141) := by
  have t := a.left (of_decide_eq_true rfl)
  have u := (s.read m).right (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)
  have b : Pf Γ ((successor i j).imp ((test y g h i).imp (test y g h j))) (d+4) :=
    ((s.step.allE i).allE j).enlarge
      (by simp only [price,depth,depth_rename,testDepth]; exact of_decide_eq_true rfl) le_rfl
  have v := s.write (a.right (of_decide_eq_true rfl)) (pad (ap (ap b t) u) (by omega))
  exact pad (Deriv.exI (p:=stepMem D.succ i.succ 0) j
    (t.andI v (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

def starts (X : Fin n) := ex (zeroMem X.succ 0)

theorem Chain.begins (s : Chain Γ X y g h D d) : Pf Γ (starts D) (d+189) := by
  let b := zeroMem X.succ 0
  have x : Pf Γ (starts X) 24 := s.domain.left (of_decide_eq_true rfl)
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have q := (s.next b).zero (i:=0) a
  exact pad (Deriv.exE (p:=b) (q:=starts D) x q
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Chain.advanceAt (s : Chain Γ X y g h D d) (m : Pf Γ (.mem i D) 0) :
    Pf Γ (existsNext D i) (d+189) := by
  have x : Pf Γ (closed X) 24 := s.domain.right (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (x.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap z ((s.read m).left (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl))
  let b := stepMem X.succ i.succ 0
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have q := (s.next b).succ (j:=0) (AddSeed.raise b m) a
  exact pad (Deriv.exE (p:=b) (q:=existsNext D i) t q
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Chain.inductiveProof (s : Chain Γ X y g h D d) : Pf Γ (induct D) (d+219) := by
  let m := HF.Formula.mem 0 D.succ
  have t := (s.next m).advanceAt (i:=0) (get List.mem_cons_self)
  have b : Pf Γ (closed D) (d+195) :=
    t.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)
  exact pad (s.begins.andI b (of_decide_eq_true rfl)) (by omega)

theorem Chain.result (s : Chain Γ X y g h D d) (num : Pf Γ (number y) d) :
    Pf Γ (test y g h y) (d+245) := by
  have r : Pf Γ ((induct D).imp (.mem y D)) (d+2) :=
    (num.allE D).enlarge (of_decide_eq_true rfl) le_rfl
  have hit := ap r s.inductiveProof
  have m := ap ((s.atPoint y).left (by simp only [price,depth_and,depth,partDepth]; exact of_decide_eq_true rfl)) hit
  exact pad (m.right (by rw [price,depth_and,testDepth]; exact of_decide_eq_true rfl)) (by omega)

/-- Use the same separation law for two unrelated graphs. -/
theorem agreement (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (num : Pf Γ (number y) d) (base : Pf Γ (first y g h) d)
    (step : Pf Γ (advance y g h) d) : Pf Γ (test y g h y) (d+341) := by
  let a := induct (0 : Fin (n+1))
  let b := subsetLaw 1 y.succ.succ g.succ.succ h.succ.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let Θ := b :: Δ.map (rename Fin.succ)
  have x : Pf Δ a 0 := get List.mem_cons_self
  have v : Order.closed (n+1) (RawSeparate.sepF P) ∈ Δ :=
    .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) sep)
  have r := separate v 0 y.succ g.succ h.succ
  have s : Chain Θ 1 y.succ.succ g.succ.succ h.succ.succ 0 d :=
    ⟨get List.mem_cons_self,AddSeed.raise b (AddSeed.raise a base),
      AddSeed.raise b (AddSeed.raise a step),AddSeed.raise b x⟩
  have z := s.result (AddSeed.raise b (AddSeed.raise a num))
  have t := Deriv.exE (p:=b) (q:=test y.succ g.succ h.succ y.succ) r z
    (by change price (separated 0 y.succ g.succ h.succ) + 64 ≤ K; rw [price,sepDepth]; exact of_decide_eq_true rfl)
    (by rw [price,testDepth]; exact of_decide_eq_true rfl)
  have start' : Pf Γ (ex a) 0 := get seed
  exact pad (Deriv.exE (p:=a) (q:=test y g h y) start' t
    (of_decide_eq_true rfl) (by rw [price,testDepth]; exact of_decide_eq_true rfl)) (by omega)

theorem compareOutputs (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF P) ∈ Γ)
    (num : Pf Γ (number y) d) (base : Pf Γ (first y g h) d)
    (step : Pf Γ (advance y g h) d) (l : Pf Γ (entry g y u) d)
    (r : Pf Γ (entry h y v) d) : Pf Γ (.eq u v) (d+348) := by
  have t := agreement seed sep num base step
  have m : Pf (.mem (0 : Fin (n+1)) y.succ :: Γ.map (rename Fin.succ)) (.mem 0 y.succ) 0 :=
    get List.mem_cons_self
  have self : Pf Γ (inside y y) 6 :=
    m.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have both := ap t self
  have p : Pf Γ ((entry g y u).imp ((entry h y v).imp (.eq u v))) (d+346) :=
    ((both.allE u).allE v).enlarge
      (by simp only [price,depth_rename,depth,entryDepth]; exact of_decide_eq_true rfl) (by omega)
  exact pad (ap (ap p l) r) (by omega)

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
section




/-! # Introducing the two branches of the numerical pairing relation

The first branch uses the square of the second operand. The other
uses the square of the first operand, then adds both operands in order.
At most 170 levels above the supplied rows suffice for a decomposition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction
open private Line.rename_and Line.rename_pair Line.rename_prod Line.rename_plus Line.rename_number
  from Hub.ClassCost
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

def hit (z : Fin n) := ex (ex (components 1 0 z.succ.succ))

def lower (x y z : Fin n) := andF (.mem x y)
  (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)))

def upper (x y z : Fin n) := andF (.imp (.mem x y) .bot)
  (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
    (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)))))

private theorem prodDepth (x y z : Fin n) : depth (prodF x y z) = 129 := by
  rw [prodF,depth_rename]
  decide +kernel

private theorem plusDepth (x y z : Fin n) : depth (plus x y z) = 77 := by
  have h := depth_rename (three x y z) (plus (0 : Fin 3) 1 2)
  rw [Line.rename_plus] at h
  exact h.trans (by decide +kernel)

theorem lowerDepth (x y z : Fin n) : depth (lower x y z) = 137 := by
  simp only [lower,depth_and,depth,depth_ex,prodDepth,plusDepth]
  rfl

theorem upperDepth (x y z : Fin n) : depth (upper x y z) = 140 := by
  simp only [upper,depth_and,depth,depth_ex,prodDepth,plusDepth]
  rfl

theorem hitDepth (z : Fin n) : depth (hit z) = 153 := by
  have h : ∀ x y z : Fin (n+2), depth (pairF x y z) = 141 := by
    intro x y z
    change depth (.imp (.imp (lower x y z) .bot) (upper x y z)) = 141
    simp only [depth,lowerDepth,upperDepth]
    rfl
  have u : ∀ x : Fin (n+2), depth (number x) = 19 := fun _ => rfl
  simp only [hit,depth_ex,components,depth_and,h,u]
  rfl

theorem cover (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (p : Pf Γ (pairF x y z) d) : Pf Γ (hit z) (d+72) := by
  have b : Build Γ (hit z) K (d+72) := by
    refine Build.two (P:=components 1 0 z.succ.succ) (d:=d+48) x y ?_
    rw [components,Line.rename_and,Line.rename_number,Line.rename_and,
      Line.rename_number,Line.rename_pair]
    exact fun sm => ((done nx).and ((done ny).and (done p)) sm).enlarge le_rfl (by omega)
  exact b (by rw [price,hitDepth]; decide)

theorem left (h : Pf Γ p d) (a : depth p ≤ 200) (b : depth q ≤ 200) :
    Pf Γ (orF p q) (d+13) := by
  let no := p.imp .bot
  have l : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := extra (q.imp .bot) (ap l (extra no h))
  apply t.impI.classical.impI.enlarge _ (by omega)
  simp only [no,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem right (h : Pf Γ q d) (a : depth p ≤ 200) (b : depth q ≤ 200) :
    Pf Γ (orF p q) (d+2) := by
  apply (extra (p.imp .bot) h).impI.enlarge _ le_rfl
  simp only [price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairShell
section


/-! # Pairing from an exhibited square and sum witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction
open private Line.rename_and Line.rename_pair Line.rename_prod Line.rename_plus Line.rename_number
  from Hub.ClassCost
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

theorem fromLower (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (lt : Pf Γ (.mem x y) d) (m : Pf Γ (prodF y y t) d)
    (s : Pf Γ (plus t x z) d) : Pf Γ (hit z) (d+145) := by
  have w : Build Γ (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))) K (d+36) := by
    refine Build.one (d:=d+24) t ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact fun sm => ((done m).and (done s) sm).enlarge le_rfl (by omega)
  have a : Build Γ (lower x y z) K (d+60) :=
    fun sm => ((done lt).and w sm).enlarge le_rfl (by omega)
  have f : Pf Γ (pairF x y z) (d+73) :=
    left (p:=lower x y z) (q:=upper x y z) (a (by rw [price,lowerDepth]; decide))
      (by rw [lowerDepth]; decide) (by rw [upperDepth]; decide)
  exact cover (pad nx (by omega)) (pad ny (by omega)) f

theorem fromUpper (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (ge : Pf Γ (.imp (.mem x y) .bot) d) (m : Pf Γ (prodF x x t) d)
    (s : Pf Γ (plus t x u) d) (r : Pf Γ (plus u y z) d) : Pf Γ (hit z) (d+170) := by
  have w : Build Γ (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
      (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))) K (d+72) := by
    refine Build.two (d:=d+48) t u ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact fun sm => ((done m).and ((done s).and (done r)) sm).enlarge le_rfl (by omega)
  have a : Build Γ (upper x y z) K (d+96) :=
    fun sm => ((done ge).and w sm).enlarge le_rfl (by omega)
  have f : Pf Γ (pairF x y z) (d+98) :=
    right (p:=lower x y z) (q:=upper x y z) (a (by rw [price,upperDepth]; decide))
      (by rw [lowerDepth]; decide) (by rw [upperDepth]; decide)
  exact cover (pad nx (by omega)) (pad ny (by omega)) f

open GroundMatrix.Terms
open private CodeInduction.Line.rename_comp from Hub.ClassCost

def first : HF.Formula 0 := .all (.imp (empty 0) (hit 0))
def nextF : HF.Formula 0 := .all (.all (.imp (successor 1 0) ((hit 1).imp (hit 0))))

private theorem seedAt (q : HF.Formula 2) (h : Order.closed n (universals 0 2 q) ∈ Γ)
    (small : depth q ≤ 160) (z : Fin n) : Pf Γ (rename (fun _ => z) q) 4 :=
  Deriv.specialiseBlock (n:=0) (m:=2) (p:=q) (ρ:=Fin.elim0) (d:=0)
    (get h) (fun _ => z) (fun i => i.elim0)
    (by unfold price K GroundMatrix.Terms.Addition.cap; omega)

theorem freshLaw {u : HF.Formula 0} (t : Order.closed n u ∈ Γ) :
    Order.closed (n+1) u ∈ Γ.map (rename Fin.succ) := by
  have e := List.mem_map_of_mem (f:=rename Fin.succ) t
  unfold Order.closed at e ⊢
  rw [CodeInduction.Line.rename_comp,show (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (n+1)) = Fin.elim0
    from funext (fun i => i.elim0)] at e
  exact e

theorem zero (E : Env Γ) (a : Order.closed n Addition.seedF ∈ Γ)
    (b : Order.closed n Multiplication.seedF ∈ Γ) (e : Pf Γ (empty z) 0) :
    Pf Γ (hit z) 332 := by
  have l : Pf Γ (.imp (number z) (.imp (empty z) (plus z z z))) 4 :=
    seedAt (.imp (number 1) (.imp (empty 0) (plus 1 0 1))) a (of_decide_eq_true rfl) z
  have r : Pf Γ (.imp (number z) (.imp (empty z) (prodF z z z))) 4 :=
    seedAt (.imp (number 1) (.imp (empty 0) (prodF 1 0 0))) b (of_decide_eq_true rfl) z
  have no : Pf Γ (.imp (.mem z z) .bot) 162 :=
    (e.allE z).enlarge (of_decide_eq_true rfl) (by decide)
  have nz := E.zero e
  have h := ap (ap l nz) e
  exact fromUpper (d:=162) (pad nz (by decide)) (pad nz (by decide)) no (ap (ap r nz) e) h h

open private Line.rename_ex from Hub.ClassCost

theorem renameHit {m} (f : Fin n → Fin m) (i : Fin n) : rename f (hit i) = hit (f i) := by
  rw [hit,Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem beginAt (E : Env Γ) (a : Order.closed n Addition.seedF ∈ Γ)
    (b : Order.closed n Multiplication.seedF ∈ Γ) : Pf Γ (Order.closed n first) 338 := by
  let t := empty (0 : Fin (n+1))
  have p := zero (z:=0) (E.next t) (.tail _ (freshLaw a)) (.tail _ (freshLaw b))
    (get List.mem_cons_self)
  rw [Order.closed,first,rename,rename,renameHit]
  apply p.impI.allI.enlarge _ le_rfl
  simp only [t,price,depth,hitDepth]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairShell
