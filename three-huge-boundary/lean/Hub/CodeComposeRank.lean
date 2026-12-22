import Hub.CodeUnionQuotient
import Hub.ForcingMeasureRegistryUnique
import Hub.CodeDecideChecks
import Hub.ForcingGraphIndexStatement
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRank
section



/-! # The induction predicate for uniqueness of rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

/-- The order of arguments matches the level computation. -/
def rank (s u : Fin n) := binary rankFormula u s

theorem renRank (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (rank s u) = rank (σ s) (σ u) := by
  rw [rank,Measure.Pinned.renBinary]; rfl

theorem rankSize (s u : Fin n) : depth (rank s u) ≤ 60 := by
  rw [rank,binary,depth_rename]; decide +kernel

def holds (s : Fin n) := HF.Formula.all (.all ((rank s.succ.succ 1).imp
  ((rank s.succ.succ 0).imp (.eq 1 0))))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (holds s) = holds (σ s) := by
  simp only [holds,rename,renRank]; rfl

theorem renPrior (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prior s) = prior (σ s) := by
  rw [prior,rename,rename,rename,renHolds]; rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 70 := by
  have a := rankSize s.succ.succ 1
  have b := rankSize s.succ.succ 0
  simp only [holds,depth]; omega

def gain (t u : Fin n) := ex (andF (rank t.succ 0) (.mem 0 u.succ))

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankGraph
section


/-! # Reading the child contribution to a rank computation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

def step (x w : Fin n) := orF (.mem x w) (.eq x w)
def into (u v : Fin n) :=
  HF.Formula.all ((step 0 v.succ).imp (.mem 0 u.succ))

def has (g t u : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (into u.succ 0))

def fromChild (g t x : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (step x.succ 0))

def via (g s x : Fin n) :=
  ex (andF (.mem 0 s.succ) (fromChild g.succ 0 x.succ))

def row (g s u : Fin n) :=
  andF (.all (.imp (.mem 0 u.succ) (via g.succ s.succ 0)))
    (.all (.imp (.mem 0 s.succ) (has g.succ 0 u.succ)))

def valid (g : Fin n) :=
  HF.Formula.all (.all ((entry g.succ.succ 1 0).imp (row g.succ.succ 1 0)))

def trace (g s u : Fin n) := andF (valid g) (entry g s u)

theorem renValid (σ : Fin n → Fin m) (g : Fin n) :
    rename σ (valid g) = valid (σ g) := rfl

theorem renRow (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (row g s u) = row (σ g) (σ s) (σ u) := rfl

theorem rankEq (s u : Fin n) : rank s u = ex (trace 0 s.succ u.succ) := by
  rw [rank,binary,GraphKit.rankFormula,GraphKit.computation,Line.rename_comp,
    SetArithmetic.two_map,Q5Bounds.Theory.StructuralRecursion.template,Line.rename_ex,
    Line.rename_and,renEntry]
  rfl

theorem read (h : Hit Γ (rank s u) d) :
    Hit Γ (ex (trace 0 s.succ u.succ)) d := by
  rw [← rankEq]
  exact h

theorem output (h : Hit Γ (valid g) d) (a : Pf Γ (entry g s u) e) :
    Pf Γ (rank s u) (max d e+36) := by
  have w : Goal Γ (ex (trace 0 s.succ u.succ)) (max d e+36) := by
    apply Goal.witness (P:=trace 0 s.succ u.succ) g
    rw [trace,Line.rename_and,renValid,renEntry]
    exact (done h.pf).leftRight (done a)
  rw [←rankEq] at w
  exact w (small (rankSize ..))

theorem atEntry (h : Hit Γ (valid g) d) (a : Pf Γ (entry g s u) e) :
    Hit Γ (row g s u) (max (d+4) e+1) := by
  have b := h.atSlot s
  rw [rename,rename,renEntry,renRow] at b
  have c := b.atSlot u
  rw [rename,renEntry,renRow] at c
  exact c.ap a

theorem child (h : Hit Γ (row g s u) d) (a : Pf Γ (.mem t s) e) :
    Hit Γ (has g t u) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem t s).imp (has g t u)) (d+26) := h.right.atSlot t
  exact b.ap a

theorem explain (h : Hit Γ (row g s u) d) (a : Pf Γ (.mem x u) e) :
    Hit Γ (via g s x) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem x u).imp (via g s x)) (d+26) := h.left.atSlot x
  exact b.ap a

theorem included (eq : EqEnv Γ) (h : Hit Γ (into u w) 24) : Pf Γ (.mem w u) 27 := by
  have p : Hit Γ ((step w w).imp (.mem w u)) 26 := h.atSlot w
  have b : Goal Γ (step w w) 4 :=
    (done (Order.extra ((HF.Formula.mem w w).imp .bot) (eq.refl w))).imp
  exact (p.ap (b (of_decide_eq_true rfl))).pf

theorem lower (eq : EqEnv Γ) (a : Pf Γ (rank s u) 0) (b : Pf Γ (.mem t s) 0) :
    Pf Γ (gain t u) 256 := by
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := child (atEntry B.left B.right.pf) (t:=t.succ) (Force.carry (added P Γ) b)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (into u.succ.succ 0)
  have G := B.left.push D
  rw [renValid] at G
  have k := output G C.opened.left.pf
  have m := included ((eq.next P).next D) C.opened.right
  have sz : depth (gain t u) ≤ 430 := by
    rw [gain,depth_ex,depth_and,depth]; have := rankSize t.succ 0; omega
  refine pad (A.elim (e:=160) ?_ sz) (by decide)
  rw [gain,Line.rename_ex,Line.rename_and,renRank,rename]
  refine Goal.raise (C.elim (e:=96) ?_) (by decide)
  rw [Line.rename_ex,Line.rename_and,renRank,rename]
  refine Goal.witness (P:=andF (rank t.succ.succ.succ 0) (.mem 0 u.succ.succ.succ)) 0 ?_
  rw [Line.rename_and,renRank,rename]
  exact (done k).leftRight (done m)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrd
section


/-! # Every existing rank computation on an ordinal returns its argument -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

open Q5Bounds.Theory (ordinalFormula)
def F (s : Fin n) := (ordinalFormula s).imp (.all ((rank s.succ 0).imp (.eq 0 s.succ)))
def prev (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (F 0))

theorem renF (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (F s) = F (σ s) := by
  simp only [F,rename,renOrd,renRank]; rfl

theorem renPrev (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prev s) = prev (σ s) := by
  rw [prev,rename,rename,rename,renF]; rfl

theorem fSize (s : Fin n) : depth (F s) ≤ 100 := by
  have a := rankSize s.succ 0
  have b := ordDepth s
  simp only [F,depth]; omega

def FixedPoint : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u x : Fin n}, EqEnv Γ →
    Pf Γ (prev s) 0 → Pf Γ (ordinalFormula s) 0 → Pf Γ (rank s u) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x s) 1024

def Contained : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u x : Fin n}, EqEnv Γ →
    Pf Γ (prev s) 0 → Pf Γ (ordinalFormula s) 0 → Pf Γ (rank s u) 0 →
    Pf Γ (.mem x s) 0 → Pf Γ (.mem x u) 1024

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrd

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdInduct
section



/-! # Closing the ordinal rank induction

Use the prior induction hypothesis in both directions to identify
the computed output with the ordinal by extensionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}

private theorem identify (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : Pf Γ (prev s) 0) (o : Pf Γ (ordinalFormula s) 0) (k : Pf Γ (rank s u) 0) :
    Pf Γ (.eq u s) 1055 := by
  let P := HF.Formula.mem 0 u.succ
  let Q := HF.Formula.mem 0 s.succ
  have ass (p : HF.Formula (n+1)) :
      Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have j := carry (up Γ) h
  have r := carry (up Γ) k
  have w := carry (up Γ) o
  rw [renPrev] at j
  rw [renRank] at r
  rw [renOrd] at w
  have f := a (x:=0) (eq.next P) (extra P j) (extra P w) (extra P r) (ass P)
  have g := b (x:=0) (eq.next Q) (extra Q j) (extra Q w) (extra Q r) (ass Q)
  have both := ((done f).imp.leftRight (done g).imp).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u s) (both (of_decide_eq_true rfl))

private theorem atOrdinal (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : Pf Γ (prev s) 0) : Goal Γ (F s) 1063 := by
  let P := ordinalFormula s
  let Q := rank s.succ 0
  have j := added Q (P :: Γ)
  have m := carry j (extra P h)
  have w : Pf (P::Γ) P 0 := get List.mem_cons_self
  rw [renPrev] at m
  have l := identify (s:=s.succ) (u:=0) a b ((eq.push P).next Q)
    (j _ (.tail _ ext)) m (carry j w) (get List.mem_cons_self)
  exact (done l).imp.all.imp

theorem fixed (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : closed n (inductionF (F 0)) ∈ Γ) : Pf Γ (.all (F 0)) 1500 := by
  let P := prev (0 : Fin (n+1))
  have t := atOrdinal (s:=0) a b (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have f := fSize (0 : Fin (n+1))
  have g := fSize (0 : Fin (n+2))
  have i : Pf Γ (.all (.imp (prev 0) (F 0))) 1069 :=
    t.imp.all (by simp only [P,prev,depth]; omega)
  have q : Pf Γ (closed n (inductionF (F 0))) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,rename,renF] at q
  have p : Pf Γ ((HF.Formula.all (.imp (prev 0) (F 0))).imp (.all (F 0))) 0 := q
  exact pad (ap p i) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFrame
section



/-! The four hypotheses for transferring the rank bound to the upper section. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0 CodeInduction
open Order.Compose (sub)
open Order.Compose
open Line.Ground (inductionF)

def cutFrame : List (HF.Formula 3) :=
  [sub 0 1,Rho.rank 1 2,Order.closed 3 (inductionF (Rho.F 0)),
    Order.closed 3 (PureZFCore.sentence .extensionality)] ++ Stored.theory 3

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBound
section




/-! Every stage in W has a rank in λ because W is included in Y.
The rank computation of such an ordinal returns the ordinal itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open Order.Compose
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Premise (atIndex)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n}

private theorem ordinalAt (st : Pf Γ (atIndex dcStage z) 0) :
    Pf Γ (ordinalFormula z) 72 := by
  have sz : depth (atIndex dcStage z) ≤ 580 := (depth_rename ..).le.trans stageDepth
  simp only [atIndex,dcStage,GraphKit.Orders.both,GraphKit.stage,Line.rename_and] at st sz
  have a := st.left (capGap (sz.trans (by decide)))
  rw [depth_and] at sz
  have b := a.left (capGap (by omega))
  rw [depth_and] at sz
  exact b.left (capGap (by omega))

private theorem recover (e : Order.EqEnv Γ)
    (h : Pf Γ (.all (Rho.F 0)) 1500) (o : Pf Γ (ordinalFormula x) 72)
    (g : Pf Γ (Rho.gain x z) 259) : Pf Γ (.mem x z) 1600 := by
  have all := Hit.mk h (by have := Rho.fSize (0 : Fin (n+1)); rw [depth]; omega)
  have u := all.atSlot x
  rw [Rho.renF] at u
  let P := andF (Rho.rank x.succ 0) (.mem 0 z.succ)
  have sz : depth (Rho.gain x z) ≤ 430 := by
    have := Rho.rankSize x.succ 0
    simp only [Rho.gain,depth_ex,depth_and,depth]; omega
  have c := Hit.mk g sz
  have q := ((u.ap o).fresh.under P).ap c.opened.left.pf
  have r := ap ((e.next P).mem q.pf ((e.next P).refl z.succ)) c.opened.right.pf
  exact pad (c.elim (p:=.mem x z) (done r) (of_decide_eq_true rfl)) (by decide)

private theorem boundAt (e : Order.EqEnv Γ)
    (h : Pf Γ (.all (Rho.F 0)) 1500)
    (a : Pf Γ (sub w y) 0) (b : Pf Γ (Rho.rank y z) 0) :
    Pf Γ (bound w z) 3000 := by
  let P := HF.Formula.mem 0 w.succ
  let Q := atIndex dcStage (0 : Fin (n+1))
  let T := P :: Γ.map (rename Fin.succ)
  let r := HF.Formula.mem (0 : Fin (n+1)) y.succ
  have i : Force.extend Fin.succ Γ (Q :: T) := fun _ p => .tail _ (.tail _ (List.mem_map_of_mem p))
  have E := e.map i
  have j := carry i h
  rw [rename,Rho.renF] at j
  have k := carry i b
  rw [Rho.renRank] at k
  have l : Pf (Q :: T) r 3 :=
    Order.extra _ (((Hit.mk a (of_decide_eq_true rfl)).fresh.start).pf)
  have t := Rho.lower (s:=y.succ) (u:=z.succ) (t:=0) (E.push r) (Order.extra r k)
    (get List.mem_cons_self)
  have v := recover (x:=0) (z:=z.succ) E j (ordinalAt (get List.mem_cons_self)) (t.inlineProof l)
  have m : depth Q ≤ 580 := (depth_rename ..).le.trans stageDepth
  apply v.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,P,K]; omega

theorem cutOf (a : Rho.FixedPoint) (b : Rho.Contained) : Pf cutFrame (bound 0 2) 3000 := by
  have e : Order.EqEnv cutFrame := ((((Stored.env 3).push _).push _).push _).push _
  have h := Rho.fixed a b e (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _)))
  exact boundAt (y:=1) e h (get (.head _)) (get (.tail _ (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBound
