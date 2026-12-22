import Hub.CodeAddSeedMul
import Hub.CodeDecoderUnpairCut
import Hub.CodeDecoderReachOpen
import Hub.CodeDecideChecks
import Hub.CodePathSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetupArithmetic
section






/-! # Arithmetic inputs after constructing the initial graphs and successor steps -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open CodeInduction.ForcedFinish
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (Fact cap)

namespace Iteration

/-- Both comparisons use this same Separation instance. -/
def assumptions := NumberSetup.seed :: RawSeparate.sepF P :: AddSeed.theory

theorem supply : Supply start Fin.elim0 assumptions cap (2^224) := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact NumberSetup.seedSmall
  rcases List.mem_cons.mp hp with rfl | hp
  · exact separation.enlarge le_rfl (by decide)
  exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)

/-- The product graph iterates addition, so its step is allowed to use
    the already proved uniqueness of sums. -/
theorem compareBoth {d e : Nat}
    (add : Deriv assumptions Addition.uniqueF cap d)
    (mul : Deriv (Addition.uniqueF :: assumptions) Multiplication.uniqueF cap e)
    (room : 2^224 + d + e ≤ cap) :
    Fact start Addition.uniqueF cap ∧ Fact start Multiplication.uniqueF cap := by
  have a := add.transport le_rfl supply
  have next : Supply start Fin.elim0 (Addition.uniqueF :: assumptions) cap (2^224+d) := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact a
    exact (supply.facts p hp).enlarge le_rfl (Nat.le_add_right ..)
  exact ⟨a.enlarge le_rfl ((Nat.le_add_right _ e).trans room),
    (mul.transport le_rfl next).enlarge le_rfl room⟩

end Iteration

/-- The single-key update uses Separation and membership induction.
The proof does not assume the output graph is already available. -/
theorem additionStep : Fact start Addition.advanceF 18434 :=
  Patch.priced Patch.separation

/-- Both initial graphs and both successor steps have been constructed. -/
structure ArithmeticSteps : Prop where
  addUnique : Fact start Addition.uniqueF cap
  mulUnique : Fact start Multiplication.uniqueF cap

theorem ArithmeticSteps.ofPure {d e : Nat}
    (add : Deriv Iteration.assumptions Addition.uniqueF cap d)
    (mul : Deriv (Addition.uniqueF :: Iteration.assumptions) Multiplication.uniqueF cap e)
    (room : 2^224 + d + e ≤ cap) : ArithmeticSteps := by
  obtain ⟨a,b⟩ := Iteration.compareBoth add mul room
  exact ⟨a,b⟩

theorem ArithmeticSteps.calibration (h : ArithmeticSteps) : Calibration :=
  Multiplication.calibration ⟨AddSeed.seed,additionStep.enlarge le_rfl (by decide),h.addUnique⟩
    ⟨AddSeed.mulSeed,MulAdvance.advance,h.mulUnique⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetupArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchNumberLaws
section


/-! # Fixed laws for the numerical type of an arbitrary term graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

def equal : HF.Formula 0 :=
  .all (.imp (number 0) (.all (.imp (.eq 0 1) (number 0))))

def zero : HF.Formula 0 := .all (.imp (empty 0) (number 0))

def succ : HF.Formula 0 :=
  .all (.all (.imp (number 0) (.imp (successor 0 1) (number 1))))

structure Ground (Γ : List (HF.Formula n)) : Prop where
  eqn : Pf Γ (Order.closed n equal) (80*T)
  base : Pf Γ (Order.closed n zero) (80*T)
  step : Pf Γ (Order.closed n succ) (80*T)

structure Forced (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) : Prop where
  eqn : Pf Γ (tr w p Fin.elim0 equal) (80*T)
  base : Pf Γ (tr w p Fin.elim0 zero) (80*T)
  step : Pf Γ (tr w p Fin.elim0 succ) (80*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchNumberLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure
section



/-! # Numerical outputs from equality and Extensionality

Given an arbitrary inductive set, its empty member agrees with the
claimed zero, and a successor member agrees with the claimed successor.
Transport those memberships to obtain the universal number test.
This proof needs neither an inductive set as an axiom nor Pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}

namespace Pure
open AddSeed
open AddAdvance (induct)
open private AddAdvance.succIncl AddAdvance.nextMember
  from Hub.CodeAddSeedMul
variable {x y z : Fin n}

def theory : List (HF.Formula 0) :=
  [Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem,GroundMatrix.Equality.extF]

structure Basis (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ

theorem basis : Basis theory := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · exact List.mem_cons_self
  · exact .tail _ List.mem_cons_self
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem Basis.fresh (s : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨s.eq.fresh,List.mem_map_of_mem s.ext⟩

theorem Basis.push (s : Basis Γ) (p : HF.Formula n) : Basis (p :: Γ) :=
  ⟨s.eq.push p,.tail _ s.ext⟩

private theorem byMembers (s : Basis Γ)
    (l : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 x.succ).imp (.mem 0 y.succ)) 300)
    (r : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 y.succ).imp (.mem 0 x.succ)) 300) :
    Pf Γ (.eq x y) 340 := by
  have both := l.andI r (of_decide_eq_true rfl)
  have ext : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp s.ext
  exact (((ext.allE x).allE y).mp both.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem emptyEq (s : Basis Γ) (a : Pf Γ (empty x) 24) (b : Pf Γ (empty y) 24) :
    Pf Γ (.eq x y) 340 := by
  have u := vacuous (t:=.mem 0 y.succ) a (of_decide_eq_true rfl)
  have v := vacuous (t:=.mem 0 x.succ) b (of_decide_eq_true rfl)
  exact byMembers s (u.fresh.enlarge (of_decide_eq_true rfl) (by decide))
    (v.fresh.enlarge (of_decide_eq_true rfl) (by decide))

private theorem succEq (s : Basis Γ) (a : Pf Γ (successor z x) 24)
    (b : Pf Γ (successor z y) 24) : Pf Γ (.eq x y) 340 := by
  have a' : Pf (Γ.map (rename Fin.succ)) (successor z.succ x.succ) 24 := a.subst Fin.succ
  have b' : Pf (Γ.map (rename Fin.succ)) (successor z.succ y.succ) 24 := b.subst Fin.succ
  exact byMembers s (AddAdvance.succIncl a' b' 0) (AddAdvance.succIncl b' a' 0)

private theorem move (s : Basis Γ) (a : Pf Γ (.eq x y) 340) (b : Pf Γ (.mem x z) 24) :
    Pf Γ (.mem y z) 351 :=
  ap (Order.AtRank.mem (by decide) s.eq a (Order.AtRank.refl (by decide) s.eq z)) b

theorem emptyNumber (s : Basis Γ) (a : Pf Γ (empty x) 24) : Pf Γ (number x) 512 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (empty (0 : Fin (n+2))) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u : Basis D := (s.fresh.push Q).fresh.push P
  have a' : Pf D (empty x.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q a)
  have l := emptyEq u (p.left (of_decide_eq_true rfl)) a'
  have w := move u l (p.right (of_decide_eq_true rfl))
  have b := (k.left (of_decide_eq_true rfl)).exE (q:=.mem x.succ 0) w
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem succNumber (s : Basis Γ) (a : Pf Γ (number x) 512)
    (b : Pf Γ (successor x y) 24) : Pf Γ (number y) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u : Basis D := (s.fresh.push Q).fresh.push P
  have b' : Pf D (successor x.succ.succ y.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q b)
  have l := succEq u (p.left (of_decide_eq_true rfl)) b'
  have w := move u l (p.right (of_decide_eq_true rfl))
  have v := AddAdvance.nextMember (a:=x.succ) (AddSeed.raise Q a) k
  have t := v.exE (q:=.mem y.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem equalNumber (s : Basis Γ) (a : Pf Γ (number x) 0) (b : Pf Γ (.eq y x) 0) :
    Pf Γ (number y) 298 := by
  have ag : Order.AtRank.Agree K Γ (fun _ : Fin 1 => x) (fun _ => y) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) s.eq b,pad b (by decide)⟩
  have i : Pf Γ ((number x).imp (number y)) 297 :=
    Order.AtRank.congr s.eq (number (0 : Fin 1)) (of_decide_eq_true rfl) _ _ ag (by decide)
  exact ap i a

theorem eqn : Pf theory equal 310 := by
  let E := (basis.fresh.push (number 0)).fresh.push (.eq 0 1)
  have h := equalNumber (x:=1) (y:=0) E (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact h.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem base : Pf theory zero 518 := by
  have h := emptyNumber (x:=0) (basis.fresh.push (empty 0)) (get List.mem_cons_self)
  exact h.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem step : Pf theory succ 612 := by
  let E := (basis.fresh.fresh.push (number 0)).push (successor 0 1)
  have h := succNumber (x:=0) (y:=1) E (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact h.impI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Pure
end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticFirst
section




/-! # Agreement at the empty index

Move each record's initial entry to an arbitrary empty index by
extensionality. The two initial values both equal the first operand
for addition and are both empty for multiplication. Functionality
then compares all entries at this index, independently in each graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open AddAdvance (Agree)
open Search.Reflection.NumberLaws.Pure (Basis)

variable {n d e : Nat} {Γ : List (HF.Formula n)} {g h i j u v x : Fin n}

private theorem atKey (f : Pf Γ (functional g) 120) (i u v : Fin n) :
    Pf Γ ((entry g i u).imp ((entry g i v).imp (.eq u v))) 126 := by
  apply (((f.allE i).allE u).allE v).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

theorem congrFull {m : Nat} (E : Basis Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  Order.AtRank.congr E.eq P (by unfold K cap; omega) ρ τ h pos

/-- Transport just the index of an entry, keeping the graph and value fixed. -/
theorem moveKey (E : Basis Γ) (k : Pf Γ (.eq i j) d) (m : Pf Γ (entry g i u) e) :
    Pf Γ (entry g j u) (max (d+357) e + 1) := by
  have a : Agree Γ (three g i u) (three g j u) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq g) (by omega),pad (Order.AtRank.refl (k:=K) (by decide) E.eq g) (by omega)⟩
    · exact ⟨pad k (by omega),Order.AtRank.symm (by decide) E.eq k⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq u) (by omega),pad (Order.AtRank.refl (k:=K) (by decide) E.eq u) (by omega)⟩
  have s := congrFull E (entry (0 : Fin 3) 1 2) (by rw [entryDepth]; decide)
    _ _ a (by omega)
  rw [entryDepth] at s
  have t : Pf Γ ((entry g i u).imp (entry g j u)) (d+357) := s
  exact ap t m

/-- Two agreeing witnesses at a key suffice for comparison at that key. -/
theorem compareEntries (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (l : Pf Γ (entry g i u) d)
    (r : Pf Γ (entry h i v) d) (p : Pf Γ (.eq u v) d) :
    Pf Γ (compareAt g h i) (max d 128 + 32) := by
  let a := entry g.succ.succ i.succ.succ 1
  let b := entry h.succ.succ i.succ.succ 0
  let Δ := b :: a :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have B : Basis Δ := (E.fresh.fresh.push a).push b
  have f : Pf Δ (functional g.succ.succ) 120 :=
    extra b (extra a ((fg.subst Fin.succ).subst Fin.succ))
  have t : Pf Δ (functional h.succ.succ) 120 :=
    extra b (extra a ((fh.subst Fin.succ).subst Fin.succ))
  have w : Pf Δ (.eq u.succ.succ v.succ.succ) d :=
    extra b (extra a ((p.subst Fin.succ).subst Fin.succ))
  have l' : Pf Δ (entry g.succ.succ i.succ.succ u.succ.succ) d :=
    extra b (extra a ((l.subst Fin.succ).subst Fin.succ))
  have r' : Pf Δ (entry h.succ.succ i.succ.succ v.succ.succ) d :=
    extra b (extra a ((r.subst Fin.succ).subst Fin.succ))
  have x : Pf Δ a 0 := get (.tail _ List.mem_cons_self)
  have y : Pf Δ b 0 := get List.mem_cons_self
  have left := ap (ap (atKey f i.succ.succ 1 u.succ.succ) x) l'
  have right := ap (ap (atKey t i.succ.succ v.succ.succ 0) r') y
  have z := Order.AtRank.trans (by decide) B.eq (Order.AtRank.trans (by decide) B.eq left w) right
  apply z.impI.impI.allI.allI.enlarge
  · simp only [a,b,price,depth,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · omega

theorem firstOfEqual (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120)
    (p : Pf Γ (.eq u v) 350) : Pf Γ (first y g h) 760 := by
  let z := empty (0 : Fin (n+1))
  let Δ := z :: Γ.map (rename Fin.succ)
  have B : Basis Δ := E.fresh.push z
  have t : Pf Δ z 24 := get List.mem_cons_self
  have k : Pf Δ (.eq i.succ 0) 340 := Search.Reflection.NumberLaws.Pure.emptyEq B (AddSeed.raise z a) t
  have m : Pf Δ (.eq j.succ 0) 340 := Search.Reflection.NumberLaws.Pure.emptyEq B (AddSeed.raise z b) t
  have l' : Pf Δ (entry g.succ 0 u.succ) 698 :=
    moveKey (g:=g.succ) (u:=u.succ) B k (AddSeed.raise z l)
  have r' : Pf Δ (entry h.succ 0 v.succ) 698 :=
    moveKey (g:=h.succ) (u:=v.succ) B m (AddSeed.raise z r)
  have w : Pf Δ (.eq u.succ v.succ) 698 := pad (AddSeed.raise z p) (by decide)
  have q := compareEntries (g:=g.succ) (h:=h.succ) B (AddSeed.raise z fg) (AddSeed.raise z fh)
    l' r' w
  apply (extra (inside 0 y.succ) q).impI.impI.allI.enlarge
  · simp only [z,inside,compareAt,empty,price,depth,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · decide

theorem addFirst (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (s : Pf Γ (.eq x u) 48)
    (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (t : Pf Γ (.eq x v) 48)
    (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120) :
    Pf Γ (first y g h) 760 :=
  firstOfEqual E y a l fg b r fh (pad (Order.AtRank.trans (by decide) E.eq (Order.AtRank.symm (by decide) E.eq s) t) (by decide))

theorem mulFirst (E : Basis Γ) (y : Fin n)
    (a : Pf Γ (empty i) 24) (s : Pf Γ (empty u) 48)
    (l : Pf Γ (entry g i u) 72) (fg : Pf Γ (functional g) 120)
    (b : Pf Γ (empty j) 24) (t : Pf Γ (empty v) 48)
    (r : Pf Γ (entry h j v) 72) (fh : Pf Γ (functional h) 120) :
    Pf Γ (first y g h) 760 := by
  have w : Pf (empty v :: empty u :: Γ) (.eq u v) 340 :=
    Search.Reflection.NumberLaws.Pure.emptyEq ((E.push (empty u)).push (empty v))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z : Pf Γ (.eq u v) 350 :=
    (s.cut ((extra (empty u) t).cut w)).enlarge (of_decide_eq_true rfl) (by decide)
  exact firstOfEqual E y a l fg b r fh z

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseBase
section



/-! # Comparing the two iteration records

Use the number test on the second argument and open the two graph records
independently. In the combined context their graphs are in slots 5 and 2.
The two empty keys are in slots 4 and 1 and the initial values in 3 and 0.
Only the two final entries are compared. Both record eliminations cost
144 above the local comparison, and the final introductions cost 20.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open MulAdvance (scope up carry liftSlot witness openThree)

def AddNext : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {g h y : Fin n},
  Basis Γ → Pf Γ (functional g) 120 → Pf Γ (functional h) 120 →
  Pf Γ (AddAdvance.steps g y) 120 → Pf Γ (AddAdvance.steps h y) 120 →
  Pf Γ (advance y g h) 8000

def MulNext : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {g h y x : Fin n},
  Order.closed n Addition.uniqueF ∈ Γ →
  Basis Γ → Pf Γ (functional g) 120 → Pf Γ (functional h) 120 →
  Pf Γ (MulAdvance.steps g x y) 120 → Pf Γ (MulAdvance.steps h x y) 120 →
  Pf Γ (advance y g h) 8000

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticNext
section


/-! # Reading the same successor row in two iteration graphs

To compare entries at j assume j is contained in the endpoint y.
If j is the successor of i then i belongs to y, so both records supply a row
at i. Also i is contained in y, so the induction hypothesis compares the
previous values. Neither implication requires transitivity of y.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open AddAdvance (successorTest)
open private AddSeed.orLeft from Hub.CodeAddSeedBase
variable {n d : Nat} {Γ : List (HF.Formula n)} {a b i j y x g h : Fin n}

private theorem selfMember (E : Basis Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have t := Order.AtRank.refl (k:=K) (by decide) (E.eq.push ((HF.Formula.mem a a).imp .bot)) a
    exact t.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

theorem earlierIndex (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (ij : Pf Γ (inside j y) 0) (t : Pf Γ (test y g h i) 0) :
    Pf Γ (.mem i y) 513 ∧ Pf Γ (compareAt g h i) 512 := by
  have atI : Pf Γ ((HF.Formula.mem i j).imp (.mem i y)) 2 :=
    (ij.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  refine ⟨ap atI (selfMember E (pad s (by decide))),?_⟩
  let m := HF.Formula.mem 0 i.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  have elem : Pf Δ m 0 := get List.mem_cons_self
  have disj : Pf Δ (orF m (.eq 0 i.succ)) 16 :=
    AddSeed.orLeft elem (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have next : Pf Δ (successor i.succ j.succ) 256 :=
    pad (AddSeed.raise m s) (by decide)
  have sub : Pf Δ ((HF.Formula.mem 0 j.succ).imp (.mem 0 y.succ)) 2 :=
    extra m (ij.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  have old : Pf Γ (inside i y) 290 :=
    (ap sub (ap (successorTest next 0).2 disj)).impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap t old) (by decide)

theorem addRead (rows : Pf Γ (AddAdvance.steps g y) 120) (m : Pf Γ (.mem i y) 513) :
    Pf Γ (AddAdvance.one g i) 520 := by
  have a : Pf Γ ((HF.Formula.mem i y).imp (AddAdvance.one g i)) 122 :=
    (rows.allE i).enlarge (max_le le_rfl (by change price (AddAdvance.steps g y) ≤ K; rw [price,AddAdvance.stepsDepth]; decide)) le_rfl
  exact pad (ap a m) (by decide)

theorem mulRead (rows : Pf Γ (MulAdvance.steps g x y) 120) (m : Pf Γ (.mem i y) 513) :
    Pf Γ (MulAdvance.one g x i) 520 := by
  have a : Pf Γ ((HF.Formula.mem i y).imp (MulAdvance.one g x i)) 122 :=
    (rows.allE i).enlarge (max_le le_rfl (by change price (MulAdvance.steps g x y) ≤ K; rw [price,MulAdvance.stepsDepth]; decide)) le_rfl
  exact pad (ap a m) (by decide)

namespace Next

abbrev up (i : Fin n) := i.succ.succ

def scope (Γ : List (HF.Formula n)) (y g h : Fin n) :=
  inside 0 (up y) :: test (up y) (up g) (up h) 1 :: successor 1 0 ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem retained (E : Basis Γ) : Basis (scope Γ y g h) :=
  ((E.fresh.fresh.push _).push _).push _

theorem carry {p : HF.Formula n} (t : Pf Γ p d) :
    Pf (scope Γ y g h) (rename Fin.succ (rename Fin.succ p)) d :=
  extra _ (extra _ (extra _ ((t.subst Fin.succ).subst Fin.succ)))

theorem read (E : Basis Γ) :
    Pf (scope Γ y g h) (.mem 1 (up y)) 513 ∧
    Pf (scope Γ y g h) (compareAt (up g) (up h) 1) 512 :=
  earlierIndex (j:=0) (retained E) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))

theorem close (t : Pf (scope Γ y g h) (compareAt (up g) (up h) 0) 7900) :
    Pf Γ (advance y g h) 8000 := by
  apply t.impI.impI.impI.allI.allI.enlarge
  · simp only [price,depth,testDepth,AddAdvance.succDepth,inside,compareAt,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · decide

end Next
end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseOpen
section


/-! # Two independent triples of witnesses for uniqueness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open MulAdvance (scope up carry liftSlot witness openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h y x c o b u v : Fin n}

namespace Opening

structure Data (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  seed : Order.closed n NumberSetup.seed ∈ Γ
  sep : Order.closed n (RawSeparate.sepF P) ∈ Γ

theorem base : Data assumptions :=
  ⟨(AddSeed.env.push _).push _,List.mem_cons_self,.tail _ List.mem_cons_self⟩

open private CodeInduction.Line.rename_comp from Hub.ClassCost

theorem freshLaw {p : HF.Formula 0} (h : Order.closed n p ∈ Γ) :
    Order.closed (n+1) p ∈ Γ.map (rename Fin.succ) := by
  have a := List.mem_map_of_mem (f:=rename Fin.succ) h
  rw [Order.closed,CodeInduction.Line.rename_comp,
    show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun i => i.elim0)] at a
  exact a

open Search.Reflection.NumberLaws.Pure (Basis)

/-- The two uniqueness proofs compare the same rows. The principle giving
agreement at the endpoint depends on which closed laws are available. -/
structure Method (Γ : List (HF.Formula n)) : Prop where
  env : Basis Γ
  compare : ∀ {m : Nat} {Δ : List (HF.Formula m)} {y g h u v : Fin m},
    (∀ p : HF.Formula 0, Order.closed n p ∈ Γ → Order.closed m p ∈ Δ) →
    Pf Δ (number y) 48 → Pf Δ (first y g h) 760 → Pf Δ (advance y g h) 8000 →
    Pf Δ (entry g y u) 96 → Pf Δ (entry h y v) 96 → Pf Δ (.eq u v) 8348

theorem Method.push (s : Method Γ) (p : HF.Formula n) : Method (p :: Γ) := by
  refine ⟨s.env.push p,?_⟩
  intro m Δ y g h u v save
  exact s.compare (fun q h => save q (.tail _ h))

theorem Method.fresh (s : Method Γ) : Method (Γ.map (rename Fin.succ)) := by
  refine ⟨s.env.fresh,?_⟩
  intro m Δ y g h u v save
  exact s.compare (fun q h => save q (freshLaw h))

theorem Method.lift (s : Method Γ) (p : HF.Formula (n+3)) : Method (scope Γ p) :=
  ((s.fresh.push (ex (ex p))).fresh.push (ex p)).fresh.push p

theorem ground (s : Data Γ) : Method Γ := by
  refine ⟨⟨s.env.toEqEnv,s.env.ext⟩,?_⟩
  intro m Δ y g h u v save ny init step l r
  exact compareOutputs (d:=8000) (save _ s.seed) (save _ s.sep)
    (pad ny (by decide)) (pad init (by decide)) step (pad l (by decide)) (pad r (by decide))

theorem keep (a : Order.closed n Addition.uniqueF ∈ Γ) (p : HF.Formula (n+3)) :
    Order.closed (n+3) Addition.uniqueF ∈ scope Γ p := by
  have f : Order.closed (n+1) Addition.uniqueF ∈ ex (ex p) :: Γ.map (rename Fin.succ) :=
    .tail _ (freshLaw a)
  have g : Order.closed (n+2) Addition.uniqueF ∈
      ex p :: (ex (ex p) :: Γ.map (rename Fin.succ)).map (rename Fin.succ) :=
    .tail _ (freshLaw f)
  exact .tail _ (freshLaw g)

theorem inputs {R : HF.Formula n}
    (a : Pf Γ (andF (number x) (andF (number y) (andF (number c) R))) 0)
    (hr : depth R ≤ 120) : Pf Γ (number y) 48 ∧ Pf Γ R 72 := by
  have t := a.right (by simp only [price,K,cap,depth_and,AddAdvance.numDepth]; omega)
  have p : price (andF (number y) (andF (number c) R)) ≤ K := by
    simp only [price,K,cap,depth_and,AddAdvance.numDepth]
    omega
  exact ⟨t.left p,(t.right p).right
    (by simp only [price,K,cap,depth_and,AddAdvance.numDepth]; omega)⟩

structure Fields (Γ : List (HF.Formula n)) (g y c o b : Fin n)
    (init rows : HF.Formula n) : Prop where
  zero : Pf Γ (empty o) 24
  initial : Pf Γ init 48
  start : Pf Γ (entry g o b) 72
  last : Pf Γ (entry g y c) 96
  func : Pf Γ (functional g) 120
  steps : Pf Γ rows 120

theorem fields {s t : HF.Formula n}
    (a : Pf Γ (andF (empty o) (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t))))) 0)
    (hs : depth s ≤ 2) (ht : depth t ≤ 96) : Fields Γ g y c o b s t := by
  have p : price (andF (empty o) (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t))))) ≤ K := by
    simp only [price,K,cap,depth_and,AddAdvance.emptyDepth,entryDepth,functionalDepth]
    omega
  have q : price (andF s (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) t)))) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have r : price (andF (entry g o b) (andF (entry g y c) (andF (functional g) t))) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have m : price (andF (entry g y c) (andF (functional g) t)) ≤ K := by
    simp only [price,K,cap,depth_and,entryDepth,functionalDepth]
    omega
  have z : price (andF (functional g) t) ≤ K := by
    simp only [price,K,cap,depth_and,functionalDepth]
    omega
  have i := a.right p
  have j := i.right q
  have k := j.right r
  have l := k.right m
  exact ⟨a.left p,i.left q,j.left r,k.left m,l.left z,l.right z⟩

abbrev twice (i : Fin n) := liftSlot (liftSlot i)

theorem openBoth {L : HF.Formula (n+3)} {R : HF.Formula (n+3+3)}
    (s : Method Γ) (ny : Pf Γ (number y) 48)
    (a : Pf Γ (ex (ex (ex L))) 72) (b : Pf (scope Γ L) (ex (ex (ex R))) 72)
    (hl : depth L ≤ 128) (hr : depth R ≤ 128)
    (f : let Δ := scope (scope Γ L) R
         Method Δ → Pf Δ (number (twice y)) 48 → Pf Δ (up L) 0 → Pf Δ R 0 →
           Pf Δ (.eq (twice u) (twice v)) 8348) :
    Pf Γ (.eq u v) 8636 := by
  have t := f ((s.lift L).lift R) (carry (carry ny L) R)
    (carry (witness Γ L) R) (witness (scope Γ L) R)
  have q := openThree (p:=.eq (liftSlot u) (liftSlot v)) (u:=R) (e:=8348) b t hr
    (of_decide_eq_true rfl)
  exact openThree (p:=.eq u v) (u:=L) (e:=8492) a q hl (of_decide_eq_true rfl)

def four (Γ : List (HF.Formula 0)) :=
  (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

theorem close {Δ : List (HF.Formula 0)} {a b : HF.Formula 4}
    (t : Pf (b :: a :: four Δ) (.eq 1 0) 8636) (ha : depth a ≤ 129) (hb : depth b ≤ 129) :
    Pf Δ (.all (.all (.all (.all (a.imp (b.imp (.eq 1 0))))))) 8656 := by
  unfold four at t
  apply t.impI.impI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

end Opening
end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseStates
section


/-! # Comparing the last entries in two open records -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open MulAdvance (scope up carry liftSlot witness openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h y x c o b u v : Fin n}

namespace Opening
variable {a i j : Fin n}

theorem sums (next : AddNext) (s : Method Γ) (ny : Pf Γ (number y) 48)
    (l : Pf Γ (AddAdvance.state g x y u i a) 0) (r : Pf Γ (AddAdvance.state h x y v j b) 0) :
    Pf Γ (.eq u v) 8348 := by
  have p := AddAdvance.unpack l
  have q := AddAdvance.unpack r
  have init := addFirst s.env y p.zero p.base p.first p.func q.zero q.base q.first q.func
  have step := next s.env p.func q.func p.all q.all
  exact s.compare (fun _ h => h) ny init step p.last q.last

private theorem productFields (p : Pf Γ (MulAdvance.state g x y c o b) 0) :
    Fields Γ g y c o b (empty b) (MulAdvance.steps g x y) :=
  fields p (AddAdvance.emptyDepth _).le (MulAdvance.stepsDepth ..).le

theorem products (next : MulNext) (law : Order.closed n Addition.uniqueF ∈ Γ)
    (s : Method Γ) (ny : Pf Γ (number y) 48)
    (l : Pf Γ (MulAdvance.state g x y u i a) 0) (r : Pf Γ (MulAdvance.state h x y v j b) 0) :
    Pf Γ (.eq u v) 8348 := by
  have p := productFields l
  have q := productFields r
  have init := mulFirst s.env y p.zero p.initial p.start p.func q.zero q.initial q.start q.func
  have step := next law s.env p.func q.func p.steps q.steps
  exact s.compare (fun _ h => h) ny init step p.last q.last

private def addRecord (x y u : Fin n) :=
  AddAdvance.state (2 : Fin (n+3)) (liftSlot x) (liftSlot y) (liftSlot u) 1 0

private theorem addDepth (x y u : Fin n) : depth (addRecord x y u) ≤ 128 :=
  (AddAdvance.stateDepth ..).le.trans (by decide)

theorem addAt (next : AddNext) (s : Method Γ)
    (a : Pf Γ (AddAdvance.graph x y u) 0) (b : Pf Γ (AddAdvance.graph x y v) 0) :
    Pf Γ (.eq u v) 8636 := by
  have l := inputs (x:=x) (y:=y) (c:=u) (R:=AddAdvance.run x y u) a
    ((AddAdvance.runDepth ..).le.trans (by decide))
  have r := inputs (x:=x) (y:=y) (c:=v) (R:=AddAdvance.run x y v) b
    ((AddAdvance.runDepth ..).le.trans (by decide))
  let L := addRecord x y u
  let R := addRecord (liftSlot x) (liftSlot y) (liftSlot v)
  have right : Pf (scope Γ L) (ex (ex (ex R))) 72 := carry r.2 L
  refine openBoth (L:=L) (R:=R) (u:=u) (v:=v) s l.1 l.2 right
    (addDepth ..) (addDepth ..) (fun E ny p q => ?_)
  exact sums (g:=5) (h:=2) (x:=twice x) (y:=twice y) (u:=twice u) (v:=twice v)
    (i:=4) (a:=3) (j:=1) (b:=0) next E ny p q

theorem mulAt (next : MulNext) (law : Order.closed n Addition.uniqueF ∈ Γ) (s : Method Γ)
    (a : Pf Γ (MulAdvance.product x y u) 0) (b : Pf Γ (MulAdvance.product x y v) 0) :
    Pf Γ (.eq u v) 8636 := by
  have l := inputs (x:=x) (y:=y) (c:=u) (R:=MulAdvance.run x y u) a
    (MulAdvance.runDepth ..).le
  have r := inputs (x:=x) (y:=y) (c:=v) (R:=MulAdvance.run x y v) b
    (MulAdvance.runDepth ..).le
  let L := MulAdvance.record x y u
  let R := MulAdvance.record (liftSlot x) (liftSlot y) (liftSlot v)
  have right : Pf (scope Γ L) (ex (ex (ex R))) 72 := carry r.2 L
  refine openBoth (L:=L) (R:=R) (u:=u) (v:=v) s l.1 l.2 right
    (MulAdvance.recordDepth ..) (MulAdvance.recordDepth ..) (fun E ny p q => ?_)
  exact products (g:=5) (h:=2) (x:=twice x) (y:=twice y) (u:=twice u) (v:=twice v)
    (i:=4) (a:=3) (j:=1) (b:=0) next (keep (keep law L) R) E ny p q

end Opening
end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseStates

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticClose
section


/-! # Uniqueness for both arithmetic operations from the two successor cases -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0
open GroundMatrix.Terms
open AddSeed (Pf get)
open Opening
open private renameId from Hub.CodeSetBlock

theorem proveAdd {Ω : List (HF.Formula 0)} (next : AddNext) (method : Method Ω) :
    Pf Ω Addition.uniqueF 8656 := by
  let a := AddAdvance.graph (3 : Fin 4) 2 1
  let b := AddAdvance.graph (3 : Fin 4) 2 0
  have s : Method (b :: a :: four Ω) :=
    (method.fresh.fresh.fresh.fresh.push a).push b
  have t := addAt (x:=3) (y:=2) (u:=1) (v:=0) next s
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact Opening.close (a:=a) (b:=b) t ((AddAdvance.graphDepth ..).le.trans (by decide))
    ((AddAdvance.graphDepth ..).le.trans (by decide))

theorem proveMul {Ω : List (HF.Formula 0)} (next : MulNext) (method : Method Ω) :
    Pf (Addition.uniqueF :: Ω) Multiplication.uniqueF 8656 := by
  let Δ := Addition.uniqueF :: Ω
  let a := MulAdvance.product (3 : Fin 4) 2 1
  let b := MulAdvance.product (3 : Fin 4) 2 0
  have s : Method (b :: a :: four Δ) :=
    ((method.push Addition.uniqueF).fresh.fresh.fresh.fresh.push a).push b
  have h : Order.closed 0 Addition.uniqueF ∈ Δ := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext (fun i => i.elim0),
      renameId]
    exact List.mem_cons_self
  have law : Order.closed 4 Addition.uniqueF ∈ b :: a :: four Δ :=
    .tail _ (.tail _ (freshLaw (freshLaw (freshLaw (freshLaw h)))))
  have t := mulAt (x:=3) (y:=2) (u:=1) (v:=0) next law s
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact Opening.close (a:=a) (b:=b) t (MulAdvance.productDepth ..).le (MulAdvance.productDepth ..).le

theorem pureAdd (next : AddNext) : Pf assumptions Addition.uniqueF 8656 :=
  proveAdd next (Opening.ground Opening.base)

theorem pureMul (next : MulNext) :
    Pf (Addition.uniqueF :: assumptions) Multiplication.uniqueF 8656 :=
  proveMul next (Opening.ground Opening.base)

theorem arithmeticSteps (add : AddNext) (mul : MulNext) : ArithmeticSteps :=
  ArithmeticSteps.ofPure (pureAdd add) (pureMul mul) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRowBase
section



/-! # Comparing the previous entries and aligning the new keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)

variable {n d : Nat} {Γ : List (HF.Formula n)} {g h i j k u v a b c t : Fin n}

theorem atPrevious (prev : Pf Γ (compareAt g h i) 512)
    (a : Pf Γ (entry g i u) 24) (b : Pf Γ (entry h i v) 24) :
    Pf Γ (.eq u v) 518 := by
  have q : Pf Γ ((entry g i u).imp ((entry h i v).imp (.eq u v))) 516 := by
    apply ((prev.allE u).allE v).enlarge _ le_rfl
    simp only [price,depth,depth_rename,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  exact ap (ap q a) b

theorem nextEntry (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (t : Pf Γ (successor i k) 48) (h : Pf Γ (entry g k v) 72) :
    Pf Γ (entry g j v) 720 := by
  have q : Pf (successor i k :: Γ) (.eq k j) 340 :=
    Search.Reflection.NumberLaws.Pure.succEq (E.push _) (get List.mem_cons_self) (pad (extra _ s) (by decide))
  have e : Pf Γ (.eq k j) 343 :=
    (t.cut q).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (moveKey E e h) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRowBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRow
section


/-! # Addition iterations agree at the next row

Open both step witnesses. Their old entries agree by hypothesis, and
transport along that equality identifies the two new successor values.
Use the prescribed successor of the index for both new keys. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open AddAdvance (Agree succDepth)
open Search.Reflection.NumberLaws.Pure (Basis)

variable {n d : Nat} {Γ : List (HF.Formula n)} {g h i j k u v a b c t : Fin n}

open AddAdvance (node nodeDepth)
open MulAdvance (scope liftSlot carry openThree witness)

private theorem sameValue (E : Basis Γ) (e : Pf Γ (.eq a c) 518)
    (s : Pf Γ (successor a b) 72) (r : Pf Γ (successor c t) 72) :
    Pf Γ (.eq b t) 720 := by
  have m : Agree Γ (two a b) (two c b) 523 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.eq e⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq b) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq b) (by decide)⟩
  have p := congrFull E (successor (0 : Fin 2) 1) (by rw [succDepth]; decide) _ _ m (by decide)
  rw [succDepth] at p
  have q : Pf Γ ((successor a b).imp (successor c b)) 671 := p
  have u : Pf (successor c t :: successor c b :: Γ) (.eq b t) 340 :=
    Search.Reflection.NumberLaws.Pure.succEq ((E.push _).push _) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((ap q s).cut ((extra (successor c b) r).cut u)).enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem splitRow (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (w : Pf Γ (node g i a k b) 0) :
    Pf Γ (entry g i a) 24 ∧ Pf Γ (successor a b) 72 ∧ Pf Γ (entry g j b) 720 := by
  have z : price (node g i a k b) ≤ K := by rw [price,nodeDepth]; decide
  have m := w.right z
  have hm : price (andF (successor i k) (andF (successor a b) (entry g k b))) ≤ K :=
    by simp only [price,depth_and,succDepth,entryDepth]; decide
  have u := m.right hm
  have hu : price (andF (successor a b) (entry g k b)) ≤ K :=
    by rw [price,depth_and,succDepth,entryDepth]; decide
  exact ⟨w.left z,u.left hu,nextEntry E s (m.left hm) (u.right hu)⟩

private theorem compareNodes {w : Fin n}
    (E : Basis Γ) (fg : Pf Γ (functional g) 120) (fh : Pf Γ (functional h) 120)
    (s : Pf Γ (successor i j) 0) (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (node g i a k b) 0) (r : Pf Γ (node h i c w t) 0) :
    Pf Γ (compareAt g h j) 752 := by
  obtain ⟨u,x,y⟩ := splitRow E s l
  obtain ⟨v,z,m⟩ := splitRow E s r
  exact compareEntries E fg fh y m (sameValue E (atPrevious prev u v) x z)

private def addBody (g i : Fin n) := node (liftSlot g) (liftSlot i) 2 1 0

private theorem compareRight (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (s : Pf Γ (successor i j) 0)
    (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (node g i a k b) 0) (r : Pf Γ (AddAdvance.one h i) 520) :
    Pf Γ (compareAt g h j) 896 := by
  let V := addBody h i
  have B : Basis (scope Γ V) := ((E.fresh.push (ex (ex V))).fresh.push (ex V)).fresh.push V
  have q : Pf (scope Γ V) (compareAt (liftSlot g) (liftSlot h) (liftSlot j)) 752 :=
    compareNodes (g:=liftSlot g) (h:=liftSlot h) (i:=liftSlot i) (j:=liftSlot j)
      (a:=liftSlot a) (k:=liftSlot k) (b:=liftSlot b) (c:=2) (w:=1) (t:=0)
      B (carry fg V) (carry fh V) (carry s V) (carry prev V)
      (carry l V) (witness Γ V)
  exact openThree (u:=V) (p:=compareAt g h j) (e:=752) r q
    ((nodeDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)

theorem addRow (E : Basis Γ) (fg : Pf Γ (functional g) 120)
    (fh : Pf Γ (functional h) 120) (s : Pf Γ (successor i j) 0)
    (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (AddAdvance.one g i) 520) (r : Pf Γ (AddAdvance.one h i) 520) :
    Pf Γ (compareAt g h j) 7900 := by
  let U := addBody g i
  have B : Basis (scope Γ U) := ((E.fresh.push (ex (ex U))).fresh.push (ex U)).fresh.push U
  have q : Pf (scope Γ U) (compareAt (liftSlot g) (liftSlot h) (liftSlot j)) 896 :=
    compareRight (g:=liftSlot g) (h:=liftSlot h) (i:=liftSlot i) (j:=liftSlot j)
      (a:=2) (k:=1) (b:=0) B (carry fg U) (carry fh U) (carry s U) (carry prev U)
      (witness Γ U) (carry r U)
  exact pad (openThree (u:=U) (p:=compareAt g h j) (e:=896) l q
    ((nodeDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRowPayload
section



/-! # Comparing sums at a product step

A step carries a sum with the previous product on the left. After
transporting this argument, the two sums have the same inputs. One
specialization of the closed addition uniqueness law compares their
outputs. This works for arbitrary slots, including coincident slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms.Addition (cap uniqueF)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open AddAdvance (Agree graph graphDepth succDepth)
open MulAdvance (node nodeDepth one body bodyDepth scope up liftSlot witness carry openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h i j x u v k l w z : Fin n}

structure MulRowData (Γ : List (HF.Formula n)) (g x i u k w : Fin n) : Prop where
  old : Pf Γ (entry g i u) 24
  succ : Pf Γ (successor i k) 48
  sum : Pf Γ (graph u x w) 72
  last : Pf Γ (entry g k w) 72

theorem mulRowData (p : Pf Γ (node g x i u k w) 0) : MulRowData Γ g x i u k w := by
  have a : price (node g x i u k w) ≤ K := by rw [price,nodeDepth]; decide
  have b : price (andF (successor i k) (andF (graph u x w) (entry g k w))) ≤ K := by
    simp only [price,depth_and,succDepth,graphDepth,entryDepth]
    decide
  have c : price (andF (graph u x w) (entry g k w)) ≤ K := by
    rw [price,depth_and,graphDepth,entryDepth]
    decide
  have q := p.right a
  have r := q.right b
  exact ⟨p.left a,q.left b,r.left c,r.right c⟩

private theorem moveSum (E : Basis Γ) (e : Pf Γ (.eq u v) 518)
    (s : Pf Γ (graph u x w) 72) : Pf Γ (graph v x w) 1512 := by
  have a : Agree Γ (three u x w) (three v x w) 523 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.eq e⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq x) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq x) (by decide)⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq w) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq w) (by decide)⟩
  have h := congrFull E (graph (0 : Fin 3) 1 2) (by rw [graphDepth]; decide) _ _ a (by decide)
  rw [graphDepth] at h
  have b : Pf Γ ((graph u x w).imp (graph v x w)) 1511 := h
  exact ap b s

private def sumLaw : HF.Formula 4 :=
  .imp (graph 3 2 1) (.imp (graph 3 2 0) (.eq 1 0))

private theorem atSum (a : Order.closed n uniqueF ∈ Γ) (v x w z : Fin n) :
    Pf Γ ((graph v x w).imp ((graph v x z).imp (.eq w z))) 8 := by
  have u : Pf Γ (rename Fin.elim0 (universals 0 4 sumLaw)) 0 := get a
  let σ : Fin 4 → Fin n := Fin.cases z (Fin.cases w (Fin.cases x (Fin.cases v Fin.elim0)))
  exact Deriv.specialiseBlock (n:=0) (m:=4) (p:=sumLaw) (ρ:=Fin.elim0) u σ (fun i => i.elim0)
    (by simp only [price,sumLaw,depth,graphDepth]; decide)

theorem mulRowSum (a : Order.closed n uniqueF ∈ Γ) (E : Basis Γ)
    (e : Pf Γ (.eq u v) 518) (s : Pf Γ (graph u x w) 72) (t : Pf Γ (graph v x z) 72) :
    Pf Γ (.eq w z) 1514 :=
  ap (ap (atSum a v x w z) (moveSum E e s)) t

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRowPayload

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRow
section




/-! # Comparing a pair of product steps

Open the three witnesses in each graph separately. Their indices need
only be successors of the same old index. Move their new entries to the
given successor, compare the two sums, and conclude by functionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GroundMatrix.Terms.Addition (uniqueF)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open MulAdvance (node one body bodyDepth scope up liftSlot witness carry openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h i j x u v k l w z : Fin n}

open private CodeInduction.Line.rename_comp from Hub.ClassCost

private structure MulPair (Γ : List (HF.Formula n)) (g h i j : Fin n) : Prop where
  law : Order.closed n uniqueF ∈ Γ
  env : Basis Γ
  left : Pf Γ (functional g) 120
  right : Pf Γ (functional h) 120
  succ : Pf Γ (successor i j) 0
  prev : Pf Γ (compareAt g h i) 512

private theorem MulPair.next (a : MulPair Γ g h i j) (t : HF.Formula (n+1)) :
    MulPair (t :: Γ.map (rename Fin.succ)) g.succ h.succ i.succ j.succ :=
  ⟨.tail _ (Opening.freshLaw a.law),a.env.fresh.push t,AddSeed.raise t a.left,AddSeed.raise t a.right,
    AddSeed.raise t a.succ,AddSeed.raise t a.prev⟩

private theorem MulPair.opened (a : MulPair Γ g h i j) (p : HF.Formula (n+3)) :
    MulPair (scope Γ p) (liftSlot g) (liftSlot h) (liftSlot i) (liftSlot j) :=
  ((a.next (ex (ex p))).next (ex p)).next p

private theorem MulPair.agree (a : MulPair Γ g h i j) (u' : Pf Γ (node g x i u k w) 0)
    (v' : Pf Γ (node h x i v l z) 0) : Pf Γ (compareAt g h j) 1546 := by
  have p := mulRowData u'
  have q := mulRowData v'
  have e := atPrevious a.prev p.old q.old
  have y := mulRowSum a.law a.env e p.sum q.sum
  have f := nextEntry a.env a.succ p.succ p.last
  have t := nextEntry a.env a.succ q.succ q.last
  exact compareEntries (d:=1514) a.env a.left a.right (pad f (by decide)) (pad t (by decide)) y

private theorem MulPair.rightStep (a : MulPair Γ g h i j) (p : Pf Γ (node g x i u k w) 0)
    (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 1690 := by
  let t := body h x i
  have p' : Pf (scope Γ t)
      (node (liftSlot g) (liftSlot x) (liftSlot i) (liftSlot u) (liftSlot k) (liftSlot w)) 0 := by
    have z := carry p t
    unfold up at z
    rw [CodeInduction.Line.rename_comp,CodeInduction.Line.rename_comp] at z
    exact z
  have c := (a.opened t).agree (v:=2) (l:=1) (z:=0) p' (witness Γ t)
  exact openThree (u:=t) (p:=compareAt g h j) (e:=1546) r c (bodyDepth ..)
    (of_decide_eq_true rfl)

private theorem MulPair.both (a : MulPair Γ g h i j) (l : Pf Γ (one g x i) 520)
    (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 1834 := by
  let t := body g x i
  have r' : Pf (scope Γ t) (one (liftSlot h) (liftSlot x) (liftSlot i)) 520 := by
    have z := carry r t
    unfold up at z
    rw [CodeInduction.Line.rename_comp,CodeInduction.Line.rename_comp] at z
    exact z
  have c := (a.opened t).rightStep (u:=2) (k:=1) (w:=0) (x:=liftSlot x) (witness Γ t) r'
  exact openThree (u:=t) (p:=compareAt g h j) (e:=1690) l c (bodyDepth ..)
    (of_decide_eq_true rfl)

theorem mulRow (a : Order.closed n uniqueF ∈ Γ) (E : Basis Γ)
    (fg : Pf Γ (functional g) 120) (fh : Pf Γ (functional h) 120)
    (s : Pf Γ (successor i j) 0) (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (one g x i) 520) (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 7900 :=
  pad (MulPair.both ⟨a,E,fg,fh,s,prev⟩ l r) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmeticUniqueness
section





/-! # Agreement for the two kinds of arithmetic graph

The predecessor and its successor occupy slots 1 and 0 respectively.
Use the two row witnesses only after verifying the predecessor belongs
to the given iteration length. The product comparison can then use
the previously established uniqueness of addition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open LaverWA0 VonNeumannArithmetic
open AddSeed
open Next (up scope carry)

theorem addNext : AddNext := by
  intro n Γ g h y E fg fh l r
  obtain ⟨m,prev⟩ := Next.read (y:=y) (g:=g) (h:=h) E
  have a := addRead (g:=up g) (carry l) m
  have b := addRead (g:=up h) (carry r) m
  exact Next.close (y:=y) (g:=g) (h:=h)
    (addRow (j:=0) (Next.retained E) (carry fg) (carry fh)
      (get (.tail _ (.tail _ List.mem_cons_self))) prev a b)

theorem mulNext : MulNext := by
  intro n Γ g h y x add E fg fh l r
  obtain ⟨m,prev⟩ := Next.read (y:=y) (g:=g) (h:=h) E
  have a := mulRead (g:=up g) (x:=up x) (carry l) m
  have b := mulRead (g:=up h) (x:=up x) (carry r) m
  have unique : Order.closed (n+2) GroundMatrix.Terms.Addition.uniqueF ∈ scope Γ y g h :=
    .tail _ (.tail _ (.tail _ (Opening.freshLaw (Opening.freshLaw add))))
  exact Next.close (y:=y) (g:=g) (h:=h)
    (mulRow (j:=0) unique (Next.retained E) (carry fg) (carry fh)
      (get (.tail _ (.tail _ List.mem_cons_self))) prev a b)

/-- The two ground inductions now have all of their graph laws. -/
theorem groundCalibration : Calibration :=
  (arithmeticSteps addNext mulNext).calibration

end Q5Bounds.Frontend.SetProof.Iteration
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmeticUniqueness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftUnique
section



/-! # Aligning product and sum witnesses with prescribed outputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open GroundMatrix.Terms

abbrev Compare (Γ : List (HF.Formula n)) :=
  Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ

theorem uniqueLaw {v : HF.Formula 0} (A : Data Γ) (C : Compare Γ)
    (p : Pf Iteration.assumptions v d) : Pf Γ (Order.closed n v) d := by
  apply (p.subst (Fin.elim0 : Fin 0 → Fin n)).weaken
  intro u h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have E := A.basis.env
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A.seed
  · exact C
  · exact E.r
  · exact E.s
  · exact E.t
  · exact E.m
  · exact E.ext
  · exact E.pair

theorem sameAdd (A : Data Γ) (C : Compare Γ)
    (g : Pf Γ (plus x y u) 22000) (h : Pf Γ (plus x y v) 48) :
    Pf Γ (.eq u v) 22002 := by
  have a := uniqueLaw A C (Iteration.pureAdd Iteration.addNext)
  let σ : Fin 4 → Fin n := Fin.cases v (three u y x)
  have w := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0)
    (p:=.imp (plus 3 2 1) (.imp (plus 3 2 0) (.eq 1 0))) a σ (fun i => i.elim0)
    (by simp only [depth,price,Unpair.plusDepth]; decide)
  simp only [rename,Line.rename_plus] at w
  exact ap (ap w g) h

theorem sameMul (A : Data Γ) (C : Compare Γ)
    (g : Pf Γ (prodF x y u) 48) (h : Pf Γ (prodF x y v) 48) :
    Pf Γ (.eq u v) 17322 := by
  have a := uniqueLaw A C ((Iteration.pureMul Iteration.mulNext).inlineProof
    (Iteration.pureAdd Iteration.addNext))
  let σ : Fin 4 → Fin n := Fin.cases v (three u y x)
  have w := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0)
    (p:=.imp (prodF 3 2 1) (.imp (prodF 3 2 0) (.eq 1 0))) a σ (fun i => i.elim0)
    (by simp only [depth,price,Unpair.prodDepth]; decide)
  simp only [rename,Line.rename_prod] at w
  exact ap (ap w g) h

theorem moveSum (E : Env Γ) (l : Pf Γ (.eq t u) 17322) (g : Pf Γ (plus t i v) 48) :
    Pf Γ (plus u i v) 22000 := by
  have h : AddAdvance.Agree Γ (three t i v) (three u i v) 18000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    exact ⟨pad (E.refl v) (by decide),pad (E.refl v) (by decide)⟩
  have a := congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at a
  exact pad (ap a g) (by decide)

theorem moveProduct (E : Env Γ) (l : Pf Γ (.eq t u) 22002) (g : Pf Γ (prodF b i t) 48) :
    Pf Γ (prodF b i u) 26000 := by
  have h : AddAdvance.Agree Γ (three b i t) (three b i u) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad (E.refl b) (by decide),pad (E.refl b) (by decide)⟩
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
  have a := congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide) _ _ h (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at a
  exact pad (ap a g) (by decide)

theorem align (A : Data Γ) (C : Compare Γ)
    (m : Pf Γ (prodF x i t) 48) (a : Pf Γ (plus t i u) 48)
    (p : Pf Γ (prodF x i r) 48) (q : Pf Γ (plus r i s) 48)
    (g : Pf Γ (prodF b i s) 48) : Pf Γ (prodF b i u) 26000 :=
  moveProduct A.basis.env (sameAdd A C (moveSum A.basis.env (sameMul A C p m) q) a) g

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeft
section



/-! # Reduction of the left successor equation to additive interchange -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open GroundMatrix.Terms

abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n (Values.sep (point 1 0)) ∈ Γ

theorem Exchange.map (E : Exchange Γ) (k : Force.extend f Γ Δ) : Exchange Δ :=
  fun i => E (Force.comp k i)

theorem small : depth (point (1 : Fin 2) 0) ≤ 1000 := by
  have q := pairSize (2 : Fin 3) 0 1
  rw [point,depth,depth,AddAdvance.succDepth]
  change depth (pair (1 : Fin 2).succ 0 (0 : Fin 2).succ) ≤ 200 at q
  omega

open private LeftProof.advance from Hub.CodeDecoderReachOpen

theorem paired (A : Data Γ) (X : Exchange Γ) (I : Ind Γ)
    (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (point x i) (2^212+696) := by
  have c : Values.Cases Γ (point 1 0) x (2^212) := by
    refine ⟨small,?_,?_⟩
    · intro m Δ f k a h
      rw [testAt]
      let p := successor (f x).succ 0
      have u := start (b:=0) (i:=a.succ) ((A.map k).basis.env.next p)
        (num (bind Δ p) (num k nx)) (carry (bind Δ p) h) (get List.mem_cons_self)
      exact pad (close (x:=f x) (i:=a) u) (by decide)
    intro m Δ f k a b s h
    rw [testAt] at h ⊢
    let p := successor (f x).succ 0
    have j := bind Δ p
    have z := Force.comp k j
    have t := carry j h
    rw [pointMap] at t
    have v := specialize (b:=0) t (get List.mem_cons_self)
    have r : Pf (p :: Δ.map (rename Fin.succ)) (pair (f x).succ 0 b.succ) (2^210+1960) := by
      refine pad (takePair (p:=pair (f x).succ 0 b.succ) (e:=2^210+1864) v (pairSize ..) ?_) (by decide)
      intro l Θ g y t u m h r
      rw [pairMap]
      have o := Force.comp z y
      have e : Pf _ (successor (f x).succ 0) 24 :=
        get (Γ:=p :: Δ.map (rename Fin.succ)) List.mem_cons_self
      have ne := succMap y e
      have ns := succMap y (succMap j s)
      have l := LeftProof.advance (A.map o) (X.map o) (num o nx) ne ns m h r
      exact l
    exact pad (close (x:=f x) (i:=b) r) (by decide)
  rw [← testAt]
  exact c.induct A.seed I ni

theorem atIndex (A : Data Γ) (X : Exchange Γ) (I : Ind Γ) (C : Compare Γ)
    (s : Pf Γ (successor x b) 24) (m : Pf Γ (prodF x i t) 48)
    (h : Pf Γ (plus t i u) 48) : Pf Γ (prodF b i u) (2^213) := by
  have z : Pf Γ (MulAdvance.product x i t) 48 := m
  have l := z.left (show price (MulAdvance.product x i t) ≤ K by rw [price,MulAdvance.productDepth]; decide)
  have y := (z.right (show price (MulAdvance.product x i t) ≤ K by rw [price,MulAdvance.productDepth]; decide)).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  have a := specialize (paired A X I (pad l (by decide)) (pad y (by decide))) s
  refine pad (takePair (p:=prodF b i u) (e:=26000) a (by rw [Unpair.prodDepth]; decide) ?_) (by decide)
  intro k Δ f j r v p q g
  rw [Line.rename_prod]
  exact align (A.map j) (closedMap j C) (prodMap j m) (plusMap j h) p q g

theorem derive (A : Data Γ) (X : Exchange Γ) (I : Ind Γ) (C : Compare Γ) : Left Γ := by
  let p := successor (4 : Fin (n+5)) 3
  let q := prodF (4 : Fin (n+5)) 2 1
  let r := plus (1 : Fin (n+5)) 2 0
  let Ξ := ((((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)
  let Δ := r :: q :: p :: Ξ
  let f := fun i : Fin n => i.succ.succ.succ.succ.succ
  have k : Force.extend f Γ Δ := by
    intro u h
    have v : rename Fin.succ (rename Fin.succ (rename Fin.succ (rename Fin.succ
        (rename Fin.succ u)))) ∈ Ξ :=
      List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_map_of_mem (List.mem_map_of_mem h))))
    simp only [Line.rename_comp] at v
    exact .tail _ (.tail _ (.tail _ v))
  have a := atIndex (x:=4) (b:=3) (i:=2) (t:=1) (u:=0) (A.map k) (X.map k)
    (closedMap k I) (closedMap k C)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  unfold Δ Ξ at a
  have b := a.impI.impI.impI.allI.allI.allI.allI.allI
  apply b.enlarge _ (by decide)
  simp only [p,q,r,price,depth,AddAdvance.succDepth,Unpair.prodDepth,Unpair.plusDepth]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeft

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeSetup
section


/-! # Separation for addition with a successor in the first position

The parameter x is fixed. The induction predicate quantifies over
all its successors to keep just one free parameter in the scheme. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open GroundMatrix.Terms

def addRows (x b i y c : Fin n) :=
  andF (plus x i y) (andF (successor y c) (plus b i c))

def addPair (x b i : Fin n) := ex (ex (addRows x.succ.succ b.succ.succ i.succ.succ 1 0))

def addPoint (x i : Fin n) :=
  HF.Formula.all (.imp (successor x.succ 0) (addPair x.succ 0 i.succ))

abbrev AddInd (Γ : List (HF.Formula n)) :=
  Order.closed n (Values.sep (addPoint 1 0)) ∈ Γ

theorem addPairSize (x b i : Fin n) : depth (addPair x b i) ≤ 200 := by
  simp only [addPair,depth_ex,addRows,depth_and,Unpair.plusDepth,AddAdvance.succDepth]
  decide

theorem addSmall : depth (addPoint (1 : Fin 2) 0) ≤ 1000 := by
  have q := addPairSize (1 : Fin 2).succ 0 (0 : Fin 2).succ
  rw [addPoint,depth,depth,AddAdvance.succDepth]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint
section


/-! # A common sum after exchanging the two right summands

Fix only the initial summand t. The test at i quantifies over x
and a proposed value v of t+x. The two witnesses are the value u
of t+i and a common result z of u+x and v+i.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_comp
  from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen

def rows (t i x v u z : Fin n) :=
  andF (plus t i u) (andF (plus u x z) (plus v i z))

def common (t i x v : Fin n) :=
  ex (ex (rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0))

def point (t i : Fin n) : HF.Formula n :=
  .all (.all (.imp (plus t.succ.succ 1 0) (common t.succ.succ i.succ.succ 1 0)))

abbrev Ind (Γ : List (HF.Formula n)) :=
  Order.closed n (Values.sep (point 1 0)) ∈ Γ

theorem commonDepth (t i x v : Fin n) : depth (common t i x v) = 89 := by
  simp only [common,rows,depth_ex,depth_and,Unpair.plusDepth]
  rfl

theorem pointDepth (t i : Fin n) : depth (point t i) = 92 := by
  simp only [point,depth,commonDepth,Unpair.plusDepth]
  rfl

theorem small : depth (point (1 : Fin 2) 0) ≤ 1000 := by rw [pointDepth]; decide

theorem commonMap (f : Fin n → Fin m) (t i x v : Fin n) :
    rename f (common t i x v) = common (f t) (f i) (f x) (f v) := by
  simp only [common,rows,Line.rename_ex,Line.rename_and,Line.rename_plus]
  rfl

theorem pointMap (f : Fin n → Fin m) (t i : Fin n) :
    rename f (point t i) = point (f t) (f i) := by
  simp only [point,rename,Line.rename_plus,commonMap]
  rfl

theorem testAt (t i : Fin n) : Values.test (point 1 0) t i = point t i := by
  rw [Values.test,pointMap]
  rfl

theorem emit (l : Pf Γ (plus t i u) d) (a : Pf Γ (plus u x z) d)
    (r : Pf Γ (plus v i z) d) : Pf Γ (common t i x v) (d+72) := by
  have h : Build Γ (common t i x v) K (d+72) := by
    refine Build.two (P:=rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0)
      (d:=d+48) u z ?_
    simp only [rows,Line.rename_and,Line.rename_plus]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact h (fit (by rw [commonDepth]; decide))

theorem takeSums (h : Pf Γ (common t i x v) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {u z : Fin m}, Pf Δ (plus (f t) (f i) u) 48 →
        Pf Δ (plus u (f x) z) 48 → Pf Δ (plus (f v) (f i) z) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let r := rows t.succ.succ i.succ.succ x.succ.succ v.succ.succ 1 0
  let Θ := ex r :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ r
  have u : Pf (Unpair.twoOpen Γ r) r 0 := get List.mem_cons_self
  have a : price r ≤ K := by simp only [r,rows,price,depth_and,Unpair.plusDepth]; decide
  have b := u.right a
  have c : price (andF (plus (1 : Fin (n+2)) x.succ.succ 0)
      (plus v.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,Unpair.plusDepth]; decide
  have l := use j (u:=1) (z:=0) (pad (u.left a) (by decide)) (b.left c) (b.right c)
  have w : Pf Θ (ex r) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp]; exact l)
    (room (by simp only [r,rows,depth_ex,depth_and,Unpair.plusDepth]; decide))
    (room (by rw [depth_rename]; omega))
  exact h.exE (p:=ex r) f (room (by change depth (common t i x v) ≤ 4000; rw [commonDepth]; decide)) (room (sm.trans (by decide)))

theorem atValue (h : Pf Γ (point t i) d) (a : Pf Γ (plus t x v) e) :
    Pf Γ (common t i x v) (max (d+4) e+1) := by
  have g := (h.allE x).enlarge (max_le le_rfl (fit (by simp only [depth,commonDepth,Unpair.plusDepth]; decide))) le_rfl
  simp only [rename,Line.rename_plus,commonMap] at g
  have k := (g.allE v).enlarge (max_le le_rfl
    (fit (by simp only [depth,Unpair.plusDepth,commonDepth]; decide))) le_rfl
  rw [rename,Line.rename_plus,commonMap] at k
  exact ap k a

def branch (Γ : List (HF.Formula n)) (t : Fin n) :=
  plus t.succ.succ 1 0 :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (t : Fin n) :
    Force.extend (Fin.succ ∘ Fin.succ) Γ (branch Γ t) := by
  intro u h
  rw [← Line.rename_comp]
  exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))

theorem close (a : Pf (branch Γ t) (common t.succ.succ i.succ.succ 1 0) d) :
    Pf Γ (point t i) (d+10) := by
  unfold branch at a
  apply a.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,Unpair.plusDepth,commonDepth]
  decide
theorem indexNumber (h : Pf Γ (plus t i u) 48) : Pf Γ (number i) 512 := by
  have l : Pf Γ (AddAdvance.graph t i u) 48 := h
  have g := l.right (show price (plus t i u) ≤ K by rw [price,Unpair.plusDepth]; decide)
  exact pad (g.left (by
    simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)) (by decide)

private theorem changeEnds (E : Env Γ) (l : Pf Γ (.eq r u) 22002)
    (a : Pf Γ (.eq s w) 22002) (g : Pf Γ (plus r b s) 1320) :
    Pf Γ (plus u b w) 24000 := by
  have h : AddAdvance.Agree Γ (three r b s) (three u b w) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad (E.refl b) (by decide),pad (E.refl b) (by decide)⟩
    exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  have c := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide)
    _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at c
  exact pad (ap c g) (by decide)

private theorem align (A : Data Γ) (C : LeftProof.Compare Γ)
    (sx : Pf Γ (successor x b) 24) (si : Pf Γ (successor i j) 24)
    (a : Pf Γ (plus t i u) 48) (k : Pf Γ (plus v j w) 24)
    (l : Pf Γ (plus t i r) 48) (m : Pf Γ (plus r x z) 48)
    (p : Pf Γ (plus v i z) 48) : Pf Γ (plus u b w) 24048 := by
  have e := LeftProof.sameAdd A C (pad l (by decide)) a
  apply Values.pickSucc (e:=24000) A (pad (plusNumber m) (by decide))
    (by rw [Unpair.plusDepth]; decide)
  intro n Δ f h s _ ss
  rw [Line.rename_plus]
  have l' := advanceSum (A.map h) (pad (plusMap h m) (by decide)) (succMap h sx) ss
  have r' := advanceSum (A.map h) (pad (plusMap h p) (by decide)) (succMap h si) ss
  have e' := LeftProof.sameAdd (A.map h) (closedMap h C) (pad r' (by decide))
    (pad (plusMap h k) (by decide))
  exact changeEnds (A.map h).basis.env (carry h e) e' l'

theorem finish (A : Data Γ) (C : LeftProof.Compare Γ)
    (f : Pf Γ (point t i) 27066)
    (sx : Pf Γ (successor x b) 24) (si : Pf Γ (successor i j) 24)
    (a : Pf Γ (plus t i u) 48) (h : Pf Γ (plus t x v) 24) (k : Pf Γ (plus v j w) 24) :
    Pf Γ (plus u b w) 27119 := by
  refine pad (takeSums (p:=plus u b w) (e:=24048) (atValue f h)
    (by rw [Unpair.plusDepth]; decide) ?_) (by decide)
  intro n Δ g e r z l m p
  rw [Line.rename_plus]
  exact align (A.map e) (closedMap e C) (succMap e sx) (succMap e si)
    (plusMap e a) (plusMap e k) l m p

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeRows
section


/-! # Introducing and using adjacent sums

An adjacent pair of sums has two witnesses with a successor
relation between them. Opening the witnesses under an arbitrary
continuation keeps that relation available for the next step. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open GroundMatrix.Terms

theorem addPairMap (f : Fin n → Fin m) (x b i : Fin n) :
    rename f (addPair x b i) = addPair (f x) (f b) (f i) := by
  simp only [addPair,Line.rename_ex,addRows,Line.rename_and,Line.rename_plus]
  rfl

theorem addPointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (addPoint x i) = addPoint (f x) (f i) := by
  rw [addPoint,rename,rename,addPairMap]
  rfl

theorem addTestAt (x i : Fin n) : Values.test (addPoint 1 0) x i = addPoint x i := by
  rw [Values.test,addPointMap]; rfl

theorem addEmit (l : Pf Γ (plus x i t) d) (a : Pf Γ (successor t u) d)
    (r : Pf Γ (plus b i u) d) : Pf Γ (addPair x b i) (d+72) := by
  have v : Build Γ (addPair x b i) K (d+72) := by
    refine Build.two (P:=addRows x.succ.succ b.succ.succ i.succ.succ 1 0) (d:=d+48) t u ?_
    rw [addRows,Line.rename_and,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact v (fit ((addPairSize ..).trans (by decide)))

theorem takeAddPair (h : Pf Γ (addPair x b i) d)
    (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t u : Fin m}, Pf Δ (plus (f x) (f i) t) 48 →
        Pf Δ (successor t u) 48 → Pf Δ (plus (f b) (f i) u) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let v := addRows x.succ.succ b.succ.succ i.succ.succ 1 0
  have d₀ := addPairSize x b i
  change depth (ex (ex v)) ≤ 200 at d₀
  rw [depth_ex,depth_ex] at d₀
  let Θ := ex v :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ v
  have u : Pf (Unpair.twoOpen Γ v) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  have h₁ := u.right r
  have s : price (andF (successor (1 : Fin (n+2)) 0) (plus b.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,AddAdvance.succDepth,Unpair.plusDepth]; decide
  have l := use j (t:=1) (u:=0) (pad (u.left r) (by decide)) (h₁.left s) (h₁.right s)
  have w : Pf Θ (ex v) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp];exact l)
    (room (by rw [depth_ex];omega)) (room (by rw [depth_rename];omega))
  exact h.exE (p:=ex v) f (room ((addPairSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem addSpecialize (h : Pf Γ (addPoint x i) d) (s : Pf Γ (successor x b) 24) :
    Pf Γ (addPair x b i) (max (d+2) 24+1) := by
  have l := addPairSize x.succ (0 : Fin (n+1)) i.succ
  have a := (h.allE b).enlarge (max_le le_rfl (show price (addPoint x i) ≤ K by
    rw [price,addPoint,depth,depth,AddAdvance.succDepth]
    unfold K GroundMatrix.Terms.Addition.cap
    omega)) le_rfl
  rw [rename,addPairMap] at a
  exact ap a s

theorem addClose (h : Pf (successor x.succ 0 :: Γ.map (rename Fin.succ))
    (addPair x.succ 0 i.succ) d) : Pf Γ (addPoint x i) (d+6) := by
  have l := addPairSize x.succ (0 : Fin (n+1)) i.succ
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeStep
section


/-! # Building adjacent sums by numerical induction

At zero the two old arguments are the outputs. After one step the
previous upper output becomes the new lower output and one successor
supplies the new upper output. Both graph updates run in parallel.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open GroundMatrix.Terms

private theorem initial (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24)
    (sx : Pf Γ (successor x b) 24) : Pf Γ (addPair x b i) 4170 := by
  have nb := AddAdvance.isSuccNumber E nx sx
  exact addEmit (d:=4098) (sumZero E (pad nx (by decide)) e)
    (pad sx (by decide)) (sumZero E (pad nb (by decide)) e)

private theorem advanceLower (A : Data Γ) (h : Pf Γ (plus x i t) 48)
    (s : Pf Γ (successor i j) 24) (g : Pf Γ (successor t u) 48) :
    Pf Γ (plus x j u) 1368 := by
  let p := successor t u
  have a := advanceSum (v:=u) (A.map (Force.addContext Γ p))
    (pad (extra p h) (by decide)) (extra p s) (get List.mem_cons_self)
  exact a.inlineProof g

private theorem advanceBoth (A : Data Γ) (s : Pf Γ (successor i j) 24)
    (l : Pf Γ (plus x i t) 48) (g : Pf Γ (successor t u) 48)
    (r : Pf Γ (plus b i u) 48) : Pf Γ (addPair x b j) 1488 := by
  have old := advanceLower A l s g
  have nu := plusNumber r
  refine Values.pickSucc (p:=addPair x b j) (e:=1440) A (pad nu (by decide))
    ((addPairSize ..).trans (by decide)) ?_
  intro m Δ f k v nv sv
  rw [addPairMap]
  have step := advanceSum (A.map k) (pad (plusMap k r) (by decide)) (succMap k s) sv
  exact addEmit (d:=1368) (plusMap k old) (pad sv (by decide)) (pad step (by decide))

theorem adjacent (A : Data Γ) (I : AddInd Γ)
    (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) : Pf Γ (addPoint x i) 4872 := by
  have c : Values.Cases Γ (addPoint 1 0) x 4176 := by
    refine ⟨addSmall,?_,?_⟩
    · intro m Δ f k a h
      rw [addTestAt]
      let p := successor (f x).succ 0
      have u := initial (b:=0) (i:=a.succ) ((A.map k).basis.env.next p)
        (num (bind Δ p) (num k nx)) (carry (bind Δ p) h) (get List.mem_cons_self)
      exact addClose (x:=f x) (i:=a) u
    intro m Δ f k a b s h
    rw [addTestAt] at h ⊢
    let p := successor (f x).succ 0
    have j := bind Δ p
    have z := Force.comp k j
    have t := carry j h
    rw [addPointMap] at t
    have v := addSpecialize (b:=0) t (get List.mem_cons_self)
    have r : Pf (p :: Δ.map (rename Fin.succ)) (addPair (f x).succ 0 b.succ) 1584 := by
      refine takeAddPair (p:=addPair (f x).succ 0 b.succ) (e:=1488) v (addPairSize ..) ?_
      intro l Θ g y t u m h r
      rw [addPairMap]
      have o := Force.comp z y
      have ns := succMap y (succMap j s)
      exact advanceBoth (A.map o) ns m h r
    exact pad (addClose (x:=f x) (i:=b) r) (by decide)
  rw [← addTestAt]
  exact c.induct A.seed I ni

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeStep
