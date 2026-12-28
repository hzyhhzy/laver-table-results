import Hub.CodeOwnerBinary
import Hub.ForcingGraphOrdinalGap
import Hub.ForcingCheckLowRules
import Hub.ForcingHierarchyTable
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
import Hub.CodeFamilyCleanValue
import Hub.CodeUnionQuotient
import Hub.ForcingGraphIndexScope
import Hub.CodeComposeRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLevel
section


/-! # Uniqueness of levels by induction on arbitrary input sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Lambda
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m : Nat} {Γ : List (HF.Formula n)} {s u v w t x y : Fin n}

def holds (s : Fin n) := HF.Formula.all (.all ((level s.succ.succ 1).imp
  ((level s.succ.succ 0).imp (.eq 1 0))))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (holds s) = holds (σ s) := by
  simp only [holds,rename,renLevel]; rfl

theorem renPrior (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prior s) = prior (σ s) := by
  rw [prior,rename,rename,rename,renHolds]; rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 70 := by
  have a := levelDepth s.succ.succ 1
  have b := levelDepth s.succ.succ 0
  simp only [holds,depth]; omega

def Inclusion : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u v x : Fin n}, EqEnv Γ →
    Pf Γ (prior s) 0 → Pf Γ (level s u) 0 → Pf Γ (level s v) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x v) 1024

private theorem direction (inc : Inclusion) (eq : EqEnv Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (level s u) 0) (r : Pf Γ (level s v) 0) :
    Goal (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 u.succ).imp (.mem 0 v.succ)) 1026 := by
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have h := carry i ih
  have a := carry i l
  have b := carry i r
  rw [renPrior] at h
  rw [renLevel] at a b
  exact (done (inc (x:=0) (eq.next P) h a b (get List.mem_cons_self))).imp

private theorem agree (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (level s u) 0) (r : Pf Γ (level s v) 0) :
    Pf Γ (.eq u v) 1055 := by
  have both := ((direction inc eq ih l r).leftRight (direction inc eq ih r l)).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem holdsAt (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) : Pf Γ (holds s) 1067 := by
  let L := level s.succ.succ 1
  let R := level s.succ.succ 0
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have fresh := Force.comp (up Γ) (up (Γ.map (rename Fin.succ)))
  have h := carry fresh ih
  rw [renPrior] at h
  have env : EqEnv (R::L::Δ) := (eq.fresh.fresh.push L).push R
  have ext' : closed (n+2) (PureZFCore.sentence .extensionality) ∈ R::L::Δ :=
    .tail _ (.tail _ (fresh _ ext))
  have res := agree (s:=s.succ.succ) (u:=1) (v:=0) inc env ext'
    (extra R (extra L h)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have proof : Goal Γ (holds s) 1067 := (done res).imp.imp.all.all
  exact proof (small (holdDepth s))

private theorem progress (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 1073 := by
  let P := prior (0 : Fin (n+1))
  have p := holdsAt (s:=0) inc (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (prior 0) (holds 0))) 1073 := (done p).imp.all
  have h := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  exact q (by simp only [prior,depth]; omega)

theorem unique (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (rename Fin.elim0 (GraphCollect.Assemble.Gap.univalent GraphKit.levelFormula)) 1500 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  have all : Pf Γ (.all (holds 0)) 1074 := ap a (progress inc eq ext)
  change Pf Γ (rename Fin.elim0 (.all (holds 0))) 1500
  rw [rename,renHolds]
  exact pad all (by decide)

private theorem one (ih : Pf Γ (prior s) 0) (t₀ : Pf Γ (.mem t s) 24)
    (a : Pf Γ (level t w) 60) (b : Pf Γ (level t y) 60) :
    Pf Γ (.eq w y) 62 := by
  have sz : depth (prior s) ≤ 430 := by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega
  have c := (Hit.mk ih sz).atSlot t
  rw [rename,rename,renHolds] at c
  have d := (c.ap t₀).atSlot w
  rw [rename,rename,renLevel,rename,renLevel,rename] at d
  have h := d.atSlot y
  rw [rename,renLevel,rename,renLevel,rename] at h
  exact ((h.ap a).ap b).pf

private theorem enter (eq : EqEnv Γ) (same : Pf Γ (.eq w y) 62)
    (a : Pf Γ (sub x w) 24) (b : Hit Γ (powers v y) 24) :
    Pf Γ (.mem x v) 230 := by
  have ch := eq.substitute (sub 0 1) (of_decide_eq_true rfl) (two x w) (two x y)
    (d:=62) (Fin.cases (pad (eq.refl x) (by decide)) (Fin.cases same fun i => i.elim0))
  have r : Hit Γ ((sub x y).imp (.mem x v)) 26 := b.atSlot x
  exact pad (r.ap (ap ch a)).pf (by decide)

private theorem send (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (t₀ : Pf Γ (.mem t s) 24) (a : Pf Γ (level t w) 60)
    (sx : Pf Γ (sub x w) 24) (b : Pf Γ (level s v) 0) :
    Pf Γ (.mem x v) 400 := by
  have A := (Hit.mk b (small (levelDepth ..))).graph
  let P := record 0 s.succ v.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) t₀)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers v.succ.succ 0)
  have G := B.left.push D
  rw [renGood] at G
  have e := Force.comp (added P Γ) (added D _)
  have h := Force.carry e ih
  have k := Force.carry e a
  rw [renPrior] at h
  rw [renLevel] at k
  have same := one h (Force.carry e t₀) k (levelOf G C.opened.left.pf)
  have got := enter (x:=x.succ.succ) ((eq.next P).next D) same (Force.carry e sx) C.opened.right
  exact pad (A.elim (C.elim (done got)) (of_decide_eq_true rfl)) (by decide)

/-- Read the first record backwards at x, and the other record forwards
at the very same child t. Uniqueness is used only on t ∈ s. -/
theorem inclusion : Inclusion := by
  intro n Γ s u v x eq ih a b xu
  have A := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push E
  rw [renGood] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j b
  rw [renPrior] at h
  rw [renLevel] at k
  have L := C.opened.right.opened
  have got := send (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    h (C.opened.left.push E).pf (levelOf J L.left.pf) L.right.pf k
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Lambda
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUpper
section




/-! # Every member of the computed level belongs to the section
An index β below the rank of L is the rank of a child or a member of
such a rank. Hence β ∈ L. Then V({β}) ∈ L by two applications of closure.
This is the power set of V(β), so transitivity puts the member in L. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex levelFormula singleFormula rankFormula)
open Force (Pf pad ap get carry comp)
open SetArithmetic (rename two)
open GraphCollect.Assemble.Gap (closedAt applyClosed closedMap univalent)
open Q5Bounds.Theory (transitiveFormula)
open Decide.Graph (casesOr)
open private renameId from Hub.CodeSetBlock

open private Order.make from Hub.CodeSetOrderPairs
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {L x u v s t y z w : Fin n}

structure Upper (Γ : List (HF.Formula n)) (L : Fin n) : Prop where
  eq : EqEnv Γ
  transitive : Pf Γ (transitiveFormula L) 0
  ranks : Pf Γ (closedAt rankFormula L) 0
  levels : Pf Γ (closedAt levelFormula L) 0
  singles : Pf Γ (closedAt singleFormula L) 0
  pairs : pairLaw n ∈ Γ
  complete : closed n (Hierarchy.Compute.total .level) ∈ Γ
  unique : closed n (univalent levelFormula) ∈ Γ

theorem Upper.map (a : Upper Γ L) (i : Force.extend f Γ Δ) : Upper Δ (f L) := by
  have r := carry i a.ranks
  have l := carry i a.levels
  have s := carry i a.singles
  rw [closedMap] at r l s
  exact ⟨a.eq.map i,carry i a.transitive,r,l,s,i _ a.pairs,
    DecoderArithmetic.Values.closedMap i a.complete,
    DecoderArithmetic.Values.closedMap i a.unique⟩

theorem Upper.down (a : Upper Γ L) (h : Pf Γ (.mem x L) d) (j : Pf Γ (.mem y x) e) :
    Pf Γ (.mem y L) (max d e+6) := by
  have t : Hit Γ (transitiveFormula L) 0 := ⟨a.transitive,of_decide_eq_true rfl⟩
  have u : Hit Γ ((HF.Formula.mem x L).imp (sub x L)) 2 := t.atSlot x
  exact pad (ap ((u.ap h).atSlot y).pf j) (by omega)

private theorem rankChild (a : Upper Γ L) (h : Pf Γ (.mem t L) 24)
    (u : Pf Γ (Rho.rank t v) 60) (i : Hit Γ (Rho.step x v) 24) :
    Pf Γ (.mem x L) 92 := by
  have p := applyClosed (L:=L) (P:=rankFormula) (x:=t) (u:=v) (by decide +kernel)
    a.ranks (pad h (by decide)) u
  let Q := HF.Formula.eq x v
  have a₁ := a.eq.push Q
  have y := ap (a₁.mem (a₁.symm (get (u:=Q) (d:=0) List.mem_cons_self))
    (a₁.refl L)) (extra Q p)
  let B := HF.Formula.mem x v
  have j : Force.extend id Γ (B :: Γ) := by
    intro r hr
    rw [renameId]
    exact .tail _ hr
  have w := (a.map j).down (y:=x) (x:=v) (extra B p) (get (d:=0) List.mem_cons_self)
  exact casesOr i (of_decide_eq_true rfl) w y

theorem Upper.index (a : Upper Γ L) (l : Pf Γ (Rho.rank L u) 0)
    (xu : Pf Γ (.mem x u) 24) : Pf Γ (.mem x L) 236 := by
  have A := Rho.read ⟨l,small (Rho.rankSize ..)⟩
  let P := Rho.trace 0 L.succ u.succ
  have B := A.opened
  have C := Rho.explain (Rho.atEntry B.left B.right.pf) (x:=x.succ) (carry (added P Γ) xu)
  let D := andF (.mem 0 L.succ.succ) (Rho.fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [Rho.renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (Rho.step x.succ.succ.succ 0)
  have J := G.push E
  rw [Rho.renValid] at J
  have j := comp (comp (added P Γ) (added D _)) (added E _)
  have h := C.opened.right.opened
  have got := rankChild (x:=x.succ.succ.succ) (t:=1) (v:=0) (a.map j)
    (C.opened.left.push E).pf (Rho.output J h.left.pf) h.right
  refine A.elim (p:=.mem x L) (e:=188) ?_ (of_decide_eq_true rfl)
  exact C.elim (e:=140) (C.opened.right.elim (e:=92) (done got))

theorem Upper.before (a : Upper Γ L) (s : Fin n) : Pf Γ (Lambda.prior s) 8 := by
  have h : Pf Γ (closed n (univalent levelFormula)) 0 := get a.unique
  change Pf Γ (rename Fin.elim0 (.all (Lambda.holds 0))) 0 at h
  rw [rename,Lambda.renHolds] at h
  have t : Hit Γ (.all (Lambda.holds 0)) 0 := ⟨h,by
    have := Lambda.holdDepth (0 : Fin (n+1))
    rw [depth]
    omega⟩
  have r : Goal Γ (Lambda.prior s) 8 :=
    (done (extra (.mem 0 s.succ) t.fresh.pf)).imp.all
  exact r (by
    have := Lambda.holdDepth (0 : Fin (n+1))
    simp only [Lambda.prior,depth]; omega)

theorem Upper.total (a : Upper Γ L) (s : Fin n) : Hit Γ (ex (level s.succ 0)) 2 := by
  have h : Pf Γ (closed n (Hierarchy.Compute.total .level)) 0 := get a.complete
  rw [closed,Hierarchy.Compute.total,rename,Hierarchy.Compute.predicate,
    Hierarchy.Compute.availableMap] at h
  have t : Hit Γ (.all (Hierarchy.Compute.available .level 0)) 0 := ⟨h,by
    have := Hierarchy.Compute.availableDepth .level (0 : Fin (n+1))
    rw [depth]
    omega⟩
  have v := t.atSlot s
  rw [Hierarchy.Compute.availableMap,Hierarchy.Compute.available,
    Hierarchy.Compute.resultEq,Hierarchy.levelSyntax] at v
  exact v

theorem Upper.send (a : Upper Γ L) (tx : Pf Γ (.mem t s) 80)
    (w₀ : Pf Γ (level t w) 60) (xw : Pf Γ (sub x w) 24)
    (v₀ : Pf Γ (level s v) 0) : Pf Γ (.mem x v) 488 := by
  let P := Lambda.prior s
  let M := HF.Formula.mem t s
  have m := a.eq.push P
  have r := Lambda.send (x:=x) (t:=t) (w:=w) (s:=s) (v:=v) (m.push M)
    (get (.tail _ (.head _))) (get (.head _))
    (extra _ (extra _ w₀)) (extra _ (extra _ xw)) (extra _ (extra _ v₀))
  exact r.inlineProof (extra P tx) |>.inlineProof (a.before s)

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUpper

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLower
section


/-! # Every set is a subset of the level at its rank

Read one edge of the rank graph to get the child's actual rank, then
one edge of the level graph at that rank. The induction hypothesis
makes the child a subset of this second output, exactly the premise
of the power-set clause. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_ex depth_and)
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {t s u v w : Fin n}

open Force (carry comp)

def below (s u : Fin n) := HF.Formula.all ((level u.succ 0).imp (sub s.succ 0))
def holds (s : Fin n) := HF.Formula.all ((Rho.rank s.succ 0).imp (below s.succ 0))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renBelow (f : Fin n → Fin m) (s u : Fin n) :
    rename f (below s u) = below (f s) (f u) := by
  rw [below,rename,rename,renLevel,renSub]
  rfl

theorem renHolds (f : Fin n → Fin m) (s : Fin n) :
    rename f (holds s) = holds (f s) := by
  rw [holds,rename,rename,Rho.renRank,renBelow]
  rfl

theorem renPrior (f : Fin n → Fin m) (s : Fin n) :
    rename f (prior s) = prior (f s) := by
  rw [prior,rename,rename,rename,renHolds]
  rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 80 := by
  have := Rho.rankSize s.succ 0
  have := levelDepth (0 : Fin (n+1)).succ 0
  simp only [holds,below,sub,depth]
  omega

theorem use (p : Hit Γ (holds s) d) (ru : Pf Γ (Rho.rank s u) 24)
    (lv : Pf Γ (level u v) 60) : Pf Γ (sub s v) (max (max (d+2) 24+3) 60+1) := by
  have a := p.atSlot u
  rw [rename,Rho.renRank,renBelow] at a
  have b := (a.ap ru).atSlot v
  rw [rename,renLevel,renSub] at b
  exact (b.ap lv).pf

private theorem enter (q : Hit Γ (holds t) 3) (a : Pf Γ (level s u) 0)
    (b₀ : Pf Γ (Rho.rank t v) 24) (h : Pf Γ (.mem v s) 24) : Pf Γ (.mem t u) 180 := by
  have w := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=v.succ) (Force.carry (added P Γ) h)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) v.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have e := (q.push P).push D
  rw [renHolds,renHolds] at e
  have g' := carry (comp (added P Γ) (added D _)) b₀
  rw [Rho.renRank] at g'
  have t' := use e g' k
  have p := c.opened.right.atSlot t.succ.succ
  rw [rename,renSub,rename] at p
  have r := (p.ap t').pf
  exact pad (w.elim (c.elim (done r)) (by rw [depth]; decide)) (by decide)

private theorem member (E : EqEnv Γ) (p : Hit Γ (holds t) 3) (a : Pf Γ (Rho.rank s u) 0)
    (b : Pf Γ (level u v) 0) (ts : Pf Γ (.mem t s) 0) : Pf Γ (.mem t v) 304 := by
  have h := Hit.mk (Rho.lower E a ts) (by
    rw [Rho.gain,depth_ex,depth_and,depth]
    have := Rho.rankSize t.succ 0
    omega)
  let P := andF (Rho.rank t.succ 0) (.mem 0 u.succ)
  have q := p.push P
  rw [renHolds] at q
  have r := carry (added P Γ) b
  rw [renLevel] at r
  exact h.elim (p:=.mem t v) (e:=180) (done (enter q r h.opened.left.pf h.opened.right.pf)) (of_decide_eq_true rfl)

theorem included (E : EqEnv Γ) (i : Pf Γ (prior s) 0)
    (a : Pf Γ (Rho.rank s u) 0) (b : Pf Γ (level u v) 0) : Pf Γ (sub s v) 310 := by
  let p := HF.Formula.mem 0 s.succ
  have j : Hit Γ (prior s) 0 := ⟨i,by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega⟩
  have f := (j.push p)
  rw [renPrior] at f
  have k := f.atSlot 0
  rw [rename,rename,renHolds] at k
  have h := carry (added p Γ) a
  rw [Rho.renRank] at h
  have l := Force.carry (added p Γ) b
  rw [renLevel] at l
  have r := member (E.next p) (k.ap (e:=0) (get List.mem_cons_self)) h l (get List.mem_cons_self)
  have g : Goal Γ (sub s v) 310 := (done r).imp.all
  exact g (of_decide_eq_true rfl)

theorem progress (E : EqEnv Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 328 := by
  let i := prior (0 : Fin (n+1))
  let Δ := i :: Γ.map (rename Fin.succ)
  let p := Rho.rank (Fin.succ (0 : Fin (n+1))) 0
  let q := level (Fin.succ (0 : Fin (n+2))) 0
  have b : Pf Δ i 0 := get List.mem_cons_self
  have c := carry (comp (added p Δ) (added q _)) b
  rw [show i = prior 0 from rfl,renPrior] at c
  have r : Pf (p :: Δ.map (rename Fin.succ)) (Rho.rank (Fin.succ (0 : Fin (n+1))) 0) 0 :=
    get List.mem_cons_self
  have l := carry (added q _) r
  rw [Rho.renRank] at l
  have t := included (v:=0) (((E.next i).next p).next q) c l (get List.mem_cons_self)
  have k := holdDepth (0 : Fin (n+1))
  have k₂ := holdDepth (0 : Fin (n+2))
  have v : Goal Γ (.all (.imp (prior 0) (holds 0))) 328 := (done t).imp.all.imp.all.imp.all
  exact v (by simp only [prior,depth]; omega)

theorem general (E : EqEnv Γ) (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (.all (holds 0)) 329 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  exact ap a (progress E)

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLower

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexEqual
section



/-! # Extensionality identifies the section with the level at its rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex levelFormula singleFormula rankFormula)
open Force (Pf pad ap get carry comp)
open SetArithmetic (rename two)
open GraphCollect.Assemble.Gap (closedAt applyClosed closedMap univalent)
open Q5Bounds.Theory (transitiveFormula)
open private Order.make from Hub.CodeSetOrderPairs
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {L x u v s t y z w : Fin n}

theorem Upper.belowPower (a : Upper Γ L) (tl : Pf Γ (.mem t L) 236)
    (w₀ : Pf Γ (level t w) 60) (xw : Pf Γ (sub x w) 24) :
    Pf Γ (.mem x L) 590 := by
  have sing := Hit.mk (Order.make a.pairs t t) (of_decide_eq_true rfl)
  let P := doubleton t.succ t.succ 0
  let Q := level (Fin.succ (0 : Fin (n+1))) 0
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have b := a.map i
  have l := b.total 0
  have r := applyClosed (P:=singleFormula) (x:=t.succ) (u:=0) (d:=236) (by decide +kernel)
    b.singles (carry i tl) (pad sing.opened.pf (by decide))
  have tx := b.eq.leftMem (x:=t.succ) (y:=t.succ) (z:=0) (pad sing.opened.pf (by decide))
  have c := b.map j
  have v := applyClosed (P:=levelFormula) (x:=1) (u:=0) (d:=242) (by decide +kernel)
    c.levels (carry j r) (pad l.opened.pf (by decide))
  have h := carry (comp i j) w₀
  rw [renLevel] at h
  have m := c.send (x:=x.succ.succ) (s:=1) (t:=t.succ.succ) (v:=0) (carry j tx) h
    (carry (comp i j) xw) l.opened.pf
  have k := c.down (x:=0) (y:=x.succ.succ) v m
  refine sing.elim (p:=.mem x L) (e:=542) ?_ (of_decide_eq_true rfl)
  exact l.elim (e:=494) (done k)

theorem Upper.backward (a : Upper Γ L) (k : Pf Γ (Rho.rank L s) 0)
    (l : Pf Γ (level s u) 0) (xu : Pf Γ (.mem x u) 0) :
    Pf Γ (.mem x L) 734 := by
  have A := (Hit.mk l (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push E
  rw [renGood] at J
  have j := comp (comp (added P Γ) (added D _)) (added E _)
  have h := carry j k
  rw [Rho.renRank] at h
  have V := C.opened.right.opened
  have b := a.map j
  have t := b.index (x:=1) h (C.opened.left.push E).pf
  have got := b.belowPower (t:=1) (w:=0) (x:=x.succ.succ.succ) t
    (levelOf J V.left.pf) V.right.pf
  refine A.elim (p:=.mem x L) (e:=686) ?_ (of_decide_eq_true rfl)
  exact C.elim (e:=638) (C.opened.right.elim (e:=590) (done got))

open Line.Ground (inductionF)

theorem Upper.identify (a : Upper Γ L) (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ind : closed n (inductionF Q) ∈ Γ) (k : Pf Γ (Rho.rank L s) 0)
    (l : Pf Γ (level s u) 0) : Pf Γ (.eq u L) 800 := by
  have t := Hit.mk (general a.eq ind) (by
    have := holdDepth (0 : Fin (n+1))
    rw [depth]
    omega)
  have e := t.atSlot L
  rw [renHolds] at e
  have d := use e (pad k (by decide)) (pad l (by decide))
  have right := Hit.mk d (of_decide_eq_true rfl)
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have r := carry i k
  have v := carry i l
  rw [Rho.renRank] at r
  rw [renLevel] at v
  have b := (a.map i).backward (x:=0) r v (get List.mem_cons_self)
  have both := ((done b).imp.leftRight (done right.fresh.pf)).all
  exact pad (ap (Decide.CheckUnique.extAt (get (d:=0) ext) u L)
    (both (of_decide_eq_true rfl))) (by decide)

theorem Upper.sectionLevel (a : Upper Γ L)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ind : closed n (inductionF Q) ∈ Γ) (k : Pf Γ (Rho.rank L s) 0) :
    Pf Γ (level s L) 2000 := by
  have t := a.total s
  let P := level s.succ 0
  have i := added P Γ
  have b := a.map i
  have r := carry i k
  rw [Rho.renRank] at r
  have v := b.identify (u:=0) (DecoderArithmetic.Values.closedMap i ext)
    (DecoderArithmetic.Values.closedMap i ind) r t.opened.pf
  have z := b.eq.substitute levelFormula (by decide +kernel)
    (two 0 s.succ) (two L.succ s.succ) (d:=800)
    (Fin.cases v (Fin.cases (pad (b.eq.refl _) (by decide)) fun j => j.elim0))
  have h : Pf _ (level s.succ L.succ) 1900 :=
    pad (ap z t.opened.pf) (by decide +kernel)
  refine pad (d:=1948) (t.elim (p:=level s L) (e:=1900) ?_ (small (levelDepth ..))) (by decide)
  rw [renLevel]
  exact done h

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexEqual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique
section




/-! # Level uniqueness in the raw witness scope

Transport a closed level calculation with no free representatives. Its
four equality rules hold in the current scope. The two additional
hypotheses come from ground proofs carried through the seven binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient levelFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

private def levelLaws : List (HF.Formula 0) :=
  Order.closed 0 (inductionF Order.Compose.Lambda.Q) ::
  Order.closed 0 (PureZFCore.sentence .extensionality) :: Stored.theory 0

private theorem levelEnv : Order.EqEnv levelLaws :=
  ((Stored.env 0).push _).push _

private theorem levelInputs : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
    levelLaws (2^253+4650) := by
  have a : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
      (Stored.theory 0) (2^253+4650) :=
    Stored.init eqLaws (by decide) _ (fun i => i.elim0)
  refine ⟨a.live, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient]
    have d := Hierarchy.inductionGround Order.Compose.Lambda.Q
      ((Order.Compose.Lambda.holdDepth (0 : Fin 1)).trans (by decide))
    rw [show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact DC.atRanks (d.enlarge (by decide) le_rfl)
  rcases List.mem_cons.mp h with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (DC.atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  exact a.facts p h

theorem DC.levelUnique : D scope (ambient (univalent levelFormula) Fin.elim0) (ceiling-1000000) := by
  have h := Order.Compose.Lambda.unique Order.Compose.Lambda.inclusion levelEnv (.tail _ (.head _)) (.head _)
  have v := h.transport le_rfl levelInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexIdentify
section





/-! # The fixed section is the level at its rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

namespace DC
open GraphKit (singleFormula)
open Order.Compose (level)
open Order.Compose.Enclose (Upper)
open Q5Bounds.Theory (transitiveFormula)
open Line.Ground (inductionF)

def TransitiveAtFirst := D scope (ambient (transitiveFormula (0 : Fin 1))
  (fun _ => nm (arrive L))) (2^253+2^240)

private def inputs : List (HF.Formula 2) :=
  [rename (fun _ => 0) (transitiveFormula (0 : Fin 1)),
    closedAt rankFormula 0,
    closedAt levelFormula 0,
    closedAt singleFormula 0,
    Order.pairLaw 2,Order.closed 2 (Hierarchy.Compute.total .level),
    Order.closed 2 (univalent levelFormula),Order.closed 2 (PureZFCore.sentence .extensionality),
    Order.closed 2 (inductionF Order.Compose.Enclose.Q),Order.Compose.Rho.rank 0 1]

private def frameTheory := inputs ++ Stored.theory 2
private def sites := two (arrive L) kappa

private theorem closedSource {P : HF.Formula 2} (h : ClosedAtFirst P) :
    D scope (ambient (closedAt P (0 : Fin 2)) (nm ∘ sites)) (2^253+2^241) := by
  rw [← closedMap (fun _ : Fin 1 => (0 : Fin 2)) P 0,Local.ambientRename]
  exact h

private theorem proofInputs (a : TransitiveAtFirst) (levelUnique : TightAt levelFormula) (singleUnique : TightAt singleFormula) :
    Stored.S scope sites frameTheory (2^253+2^241) := by
  have hk := (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have hl := (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have v : ∀ i, H scope (sites i) (2^253+2^241) :=
    Fin.cases (Stored.grow hl) (Fin.cases (Stored.grow hk) fun i => i.elim0)
  have st := Stored.init eqLaws (d:=2^253+2^241) (by decide) sites v
  refine ⟨v,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    have zero : (nm ∘ sites) ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Local.ambientRename]; exact Stored.grow a
    · exact closedSource (firstClosure ranksRegistered rankTight (by decide +kernel))
    · exact closedSource (firstClosure levelsRegistered levelUnique (by decide +kernel))
    · exact closedSource (firstClosure singletonRegistered singleUnique (by decide +kernel))
    · rw [Order.pairLaw,Local.ambientRename,zero]
      exact Stored.grow (atRanks (Pairing.ground.enlarge (by decide) le_rfl))
    · rw [Order.closed,Local.ambientRename,zero]; exact Stored.grow (atRanks (Hierarchy.Compute.atSetup .level))
    · rw [Order.closed,Local.ambientRename,zero]; exact Stored.grow levelUnique
    · rw [Order.closed,Local.ambientRename,zero]
      exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
    · rw [Order.closed,Local.ambientRename,zero]
      have i := Hierarchy.inductionGround Order.Compose.Enclose.Q
        ((Order.Compose.Enclose.holdDepth _).trans (by decide))
      exact Stored.grow (atRanks (i.enlarge (by decide) le_rfl))
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      have r := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
      rw [Compose.weaken,value,binaryMap] at r
      exact Stored.grow r
  · exact st.facts _ h

private theorem identify : Pf frameTheory (level 1 0) 2000 := by
  have eq : Order.EqEnv frameTheory :=
    (Stored.env 2).weaken fun _ i => List.mem_append_right _ i
  have h : Upper frameTheory 0 := ⟨eq,
    get (.head _),
    get (.tail _ (.head _)),
    get (.tail _ (.tail _ (.head _))),
    get (.tail _ (.tail _ (.tail _ (.head _)))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩
  exact h.sectionLevel
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))

theorem firstLevelOf (a : TransitiveAtFirst) (levelUnique : TightAt levelFormula) (singleUnique : TightAt singleFormula) :
    D scope (levelLaw (arrive L) kappa) (2^253+2^242) := by
  have h := identify.transport le_rfl (proofInputs a levelUnique singleUnique)
  rw [Line.read_ambient,level,Local.ambientRename,SetArithmetic.two_map] at h
  exact Stored.grow h

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexIdentify

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewSingle
section






/-! # A singleton has a unique value, by Extensionality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient levelFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

open GraphKit (singleFormula)
open VonNeumannArithmetic (doubleton)
open Force (Pf get ap)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Order.Compose (Goal done)
open private Decide.Graph.doubleIncl from Hub.CodeFamilyCleanValue

private theorem singleEq {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (a : Pf Γ (doubleton s s u) 0) (b : Pf Γ (doubleton s s v) 0) : Pf Γ (.eq u v) 59 := by
  have l : Pf (Γ.map (rename Fin.succ)) (doubleton s.succ s.succ u.succ) 0 := a.subst Fin.succ
  have r : Pf (Γ.map (rename Fin.succ)) (doubleton s.succ s.succ v.succ) 0 := b.subst Fin.succ
  have both := ((done (Decide.Graph.doubleIncl l r 0)).leftRight (done (Decide.Graph.doubleIncl r l 0))).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem singleLaw {Γ : List (HF.Formula 0)}
    (q : closed 0 (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (univalent singleFormula) 75 := by
  let L := doubleton (2 : Fin 3) 2 1
  let R := doubleton (2 : Fin 3) 2 0
  let Δ := R :: L :: (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ))
  have ext : closed 3 (PureZFCore.sentence .extensionality) ∈ Δ :=
    .tail _ (.tail _ ((Order.Compose.up _ ) _ ((Order.Compose.up _) _ ((Order.Compose.up Γ) _ q))))
  have p := singleEq (s:=2) (u:=1) (v:=0) ext (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  refine (show Order.Compose.Goal Γ (univalent singleFormula) 75 from ?_) (of_decide_eq_true rfl)
  apply Order.Compose.Goal.all
  apply Order.Compose.Goal.all
  apply Order.Compose.Goal.all
  exact (done p).imp.imp



theorem DC.singleUnique : D scope (ambient (univalent singleFormula) Fin.elim0) (ceiling-1000000) := by
  have h := singleLaw (Γ:=levelLaws) (.tail _ (.head _))
  have v := h.transport le_rfl levelInputs
  rw [Line.read_ambient, show nm ∘ (Fin.elim0 : Fin 0 → Idx frame) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewSingle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLow
section



/-! # Three elementary inputs at the allowance of the order tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient levelFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

open GraphKit (singleFormula)
open VonNeumannArithmetic (doubleton)
open Force (Pf get ap)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Order.Compose (Goal done)



theorem DC.levelTotalLow : D scope (ambient (Hierarchy.Compute.total .level) Fin.elim0) (2^253+2^240) :=
  Stored.grow (DC.atRanks (Hierarchy.Compute.atSetup .level))

theorem DC.levelUniqueLow : D scope (ambient (univalent levelFormula) Fin.elim0) (2^253+2^240) := by
  have h := Order.Compose.Lambda.unique Order.Compose.Lambda.inclusion levelEnv (.tail _ (.head _)) (.head _)
  have v := h.transport le_rfl levelInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

theorem DC.singleUniqueLow : D scope (ambient (univalent singleFormula) Fin.elim0) (2^253+2^240) := by
  have h := singleLaw (Γ:=levelLaws) (.tail _ (.head _))
  have v := h.transport le_rfl levelInputs
  rw [Line.read_ambient, show nm ∘ (Fin.elim0 : Fin 0 → Idx frame) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTrans
section


/-! # From literal transitivity of the first section to transitivity on the quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.putMember from Hub.ForcingGraphGapDomain

open Compose (atRaw rIff rConj)
open private Quot.moveMem from Hub.CodeRankDown
open private Stored.readMember from Hub.ForcingGraphDownBase
open private Stored.stepA Stored.sectionRule from Hub.ForcingGraphDownBase
open private Index.through Index.sends Index.sectionLaw from Hub.ForcingGraphIndexScope
open private Index.keepGraph from Hub.ForcingGraphIndexScope
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private fwd from Hub.CodeCoordBase
open Stored (transitiveA xSlot twice)
open Q5Bounds.Theory (transitiveFormula)

namespace DC
variable {r : Idx F}

/-- The order tests have passed through the graph and the section declarations.
There are still enough steps available to use the literal descent rule. -/
private theorem closeFirst (h : Deduction Γ (Stored.sectionRule a r) 100 2)
    (o : RawUnion.OrderTests Γ 114) (small : F.length ≤ 18) (short : Γ.length ≤ 18) :
    Deduction Γ (transitiveA a) 6000 154 := by
  let i := lit (xSlot F) (twice a)
  let j := lit .here (xSlot F)
  let Δ := j :: i :: liftHyps .raw (liftHyps .raw Γ)
  have v : Deduction Δ (Stored.sectionRule (twice a) (twice r)) 100 10 := by
    have w := (((h.lift .raw).lift .raw).weaken i).weaken j
    rw [Stored.sectionRule,weaken_forall,weaken_forall] at w
    exact w.enlarge le_rfl (by decide)
  have m := (o.lift.lift.weaken i).weaken j
  have y : RawUnion.OrderTests Δ 123 :=
    ⟨m.down.enlarge le_rfl (by decide),m.trans.enlarge le_rfl (by decide)⟩
  have z := Stored.stepA (t:=.here) (u:=xSlot F) v y (by simp only [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply z.intro.intro.allI.allI.enlarge _ le_rfl
  simp only [i,j,formulaRank,formulaRank_all,Graph.litRank]; decide

private theorem pass (h : D Γ (transitiveA a) 300) (l : D Γ (lit x a) 24) :
    D Γ (Index.sends x a) 900 := by
  have u := h.lift .raw
  rw [Compose.weaken,Stored.rTransitiveA,transitiveA] at u
  have i := u.allE (nm (up x))
  rw [atRaw,rename_forall] at i
  have k : D (liftHyps .raw Γ)
      ((lit (up x) (up a)).imp ((lit .here (up x)).imp (lit .here (up a)))) 304 := by
    have j := i.allE top
    rw [atRaw] at j
    exact j.enlarge (of_decide_eq_true rfl) (by decide)
  exact (k.mp (l.lift .raw)).allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem descend (s : D Γ (sectionAt a c) 400) (o : D Γ (transitiveA a) 200)
    (e : RawSeparate.Laws Γ 16000) (hx : H Γ x 20) (hy : H Γ y 20)
    (m : D Γ (mem x a) 10) (l : D Γ (mem y x) 0) :
    D Γ (mem y a) 30050 := by
  rw [memOpen] at m
  let P := pick x a
  let Δ := P :: liftHyps .raw Γ
  have row : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨raw,eq⟩ := Stored.splitBoth row ((pickRank ..).trans (by decide))
  have v := (s.lift .raw).weaken P
  rw [Compose.weaken,rSection] at v
  have t := (o.lift .raw).weaken P
  rw [Compose.weaken,Stored.rTransitiveA] at t
  have live : H Δ .here 520 := by
    have u := (fwd (Index.sectionLaw (Stored.grow v) .here)).mp raw
    have low (i j : Idx (.raw :: F)) : formulaRank (lower i j) = 0 := rfl
    apply u.right.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low,Graph.litRank,K]; omega
  have old := (l.lift .raw).weaken P
  rw [Quot.moveMem] at old
  have z := Stored.moveContainer (x:=up x) (u:=.here) (z:=up y) (d:=30000) ((e.lift .raw).weaken P) (by decide)
    (Stored.grow ((hx.lift .raw).weaken P)) (Stored.grow live)
    (Stored.grow ((hy.lift .raw).weaken P)) (Stored.grow eq) (Stored.grow old)
  have h : D Δ ((mem y a).weakenFree Kind.raw) 30023 := by
    rw [Quot.moveMem]
    exact Index.through (pass (Stored.grow t) (Stored.grow raw)) z
  apply (m.exE (b:=P) (q:=mem y a) h).enlarge _ (by decide)
  have i := memRank y a
  have j : formulaRank P ≤ 18 := pickRank _ _
  unfold K; omega

private theorem onQuotient (s : D Γ (sectionAt a c) 100) (o : D Γ (transitiveA a) 154)
    (e : RawSeparate.Laws Γ 14146) :
    D Γ (atGraph a (transitiveFormula 0)) 30100 := by
  let P := mem .here (up a)
  let Q := mem .here (xSlot F)
  let Δ := P :: guard top :: liftHyps .raw Γ
  let Ξ := Q :: guard top :: liftHyps .raw Δ
  have v := ((s.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,rSection] at v
  have v' := ((v.lift .raw).weaken (guard top)).weaken Q
  rw [Compose.weaken,rSection] at v'
  have z := ((o.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,Stored.rTransitiveA] at z
  have z' := ((z.lift .raw).weaken (guard top)).weaken Q
  rw [Compose.weaken,Stored.rTransitiveA] at z'
  have l := (((((e.lift .raw).weaken (guard top)).weaken P).lift .raw).weaken (guard top)).weaken Q
  have hx : H Δ .here 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have hy : H Ξ .here 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have p : D Δ (mem .here (up a)) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have m := ((p.lift .raw).weaken (guard top)).weaken Q
  rw [Quot.moveMem] at m
  have t := descend (x:=xSlot F) (y:=.here) (Stored.grow v') (Stored.grow z')
    (fun q h => (l q h).enlarge le_rfl (by decide))
    (Stored.grow (((hx.lift .raw).weaken (guard top)).weaken Q)) (Stored.grow hy)
    (Stored.grow m) ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  change D Γ (ambient (transitiveFormula (0 : Fin 1)) (nm ∘ (fun _ => a))) _
  rw [transitiveFormula,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readAll,
    Stored.readImp,Stored.readMember,Stored.readMember]
  apply t.intro.intro.allI.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := memRank (.here : Idx (.raw :: .raw :: F)) (xSlot F)
  have k := memRank (.here : Idx (.raw :: .raw :: F)) (VariableRenaming.weaken .raw (VariableRenaming.weaken .raw a))
  simp only [P,Q,formulaRank,formulaRank_all,guardRank,K]; omega

private theorem middleTrans : D middle (atGraph .here (transitiveFormula 0)) 30100 := by
  have l := (setupInputs.push .raw (roster classKey .here)).push .raw first
  have m : Deduction middle first 0 0 := .hyp .here
  have s : Deduction middle (sectionAt .here (up (up (up initialP)))) 100 2 :=
    m.right.enlarge (by decide +kernel) (by decide)
  have t := closeFirst (Γ:=middle) (a:=.here) (r:=up (up (up initialP))) s l.order
    (by decide +kernel) (by decide +kernel)
  exact onQuotient (s.enlarge (by decide) (by decide)) (t.enlarge (by decide) le_rfl) l.laws

theorem firstTrans : D scope
    (ambient (transitiveFormula (0 : Fin 1)) (fun _ => nm (arrive L))) (2^253+2^240) := by
  have u := Index.keepGraph (P:=second) middleTrans
  have v := Index.keepGraph (P:=Third.law) u
  have w := Index.keepGraph (P:=ranked (up L)) v
  exact Stored.grow (Index.keepGraph (P:=ranked (up Third.Y)) w)

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTrans

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFirstLevel
section




/-! # The fixed section at the first critical rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

theorem firstLevelFunded : D scope (levelLaw (arrive L) kappa) (2^253+2^242) :=
  firstLevelOf firstTrans levelUniqueLow singleUniqueLow

theorem firstLevel : LevelAt := Stored.grow firstLevelFunded

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFirstLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialCore
section





/-! # The two ordinal ranks before either stage assumption -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry comp)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF subF certificateFormula)
open Order.Compose (Hit done small sub level renLevel)
open Order.Compose
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U L Y i a b r t : Fin n}
  {p q : HF.Formula n}

/-- Three bounded pullbacks. First reflect from R to V, enlarge V to H,
then use E(T)=H and E(W)=T. Here W is the first image of the critical level. -/
def Stairs (Γ : List (HF.Formula n)) (E W R l : Fin n) : Prop :=
  ∃ T H V t r, Pf Γ (entry E W T) 0 ∧ Pf Γ (entry E T H) 0 ∧
    Pf Γ (entry E V R) 0 ∧ Pf Γ (sub V H) 0 ∧
    Pf Γ (entry E l t) 0 ∧ Pf Γ (entry E t r) 0 ∧ Pf Γ (.mem r R) 800

theorem Stairs.map (s : Stairs Γ E W R l) (i : Force.extend f Γ Δ) :
    Stairs Δ (f E) (f W) (f R) (f l) := by
  obtain ⟨T,H,V,t,r,wt,th,vr,b,lt,top,tr⟩ := s
  exact ⟨f T,f H,f V,f t,f r,carry i wt,carry i th,carry i vr,carry i b,
    carry i lt,carry i top,carry i tr⟩

structure Part (Γ : List (HF.Formula n)) (E W R L Y l : Fin n) : Prop where
  back : Pf Γ (covered E R) 0
  test : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0
  ly : Pf Γ (entry E L Y) 0
  same : W = Y
  fixed : Pf Γ (fixedOn E L) 0
  stairs : Stairs Γ E W R l

theorem Part.map (s : Part Γ E W R L Y l) (i : Force.extend f Γ Δ) :
    Part Δ (f E) (f W) (f R) (f L) (f Y) (f l) :=
  ⟨carry i s.back,renLaw _ i s.test,carry i s.ly,congrArg f s.same,carry i s.fixed,s.stairs.map i⟩

structure Core (Γ : List (HF.Formula n)) (E W R L Y κ l : Fin n) : Prop where
  upper : Enclose.Upper Γ L
  part : Part Γ E W R L Y l
  rank : FunctionAt Γ E rankFormula
  domain : Pf Γ (total E R) 0
  firstMove : Pf Γ (entry E κ l) 0
  first : Pf Γ (Rho.rank L κ) 0
  second : Pf Γ (Rho.rank Y l) 0
  values : Pf Γ (.all (Rho.value 0)) 0
  ordinalId : Pf Γ (.all (Rho.F 0)) 0

theorem Core.map (c : Core Γ E W R L Y κ l) (j : Force.extend f Γ Δ) :
    Core Δ (f E) (f W) (f R) (f L) (f Y) (f κ) (f l) := by
  have b := carry j c.first
  have t := carry j c.second
  have o := carry j c.values
  have a := carry j c.ordinalId
  rw [Rho.renRank] at b t
  rw [rename,Rho.renValue] at o
  rw [rename,Rho.renF] at a
  exact ⟨c.upper.map j,c.part.map j,c.rank.map j,carry j c.domain,carry j c.firstMove,b,t,o,a⟩

variable (c : Core Γ E W R L Y κ l)
include c

theorem Core.ranks : Pf Γ (entry E κ l) 1200 ∧ Pf Γ (.mem κ W) 1500 ∧ Pf Γ (.mem l R) 800 :=
  by
    obtain ⟨T,H,V,t,r,wt,th,vr,b,lt,top,tr⟩ := c.part.stairs
    have a := applyTwo (P:=.mem 0 1) (by decide) c.part.test top vr
    have r₃ : Pf Γ ((HF.Formula.mem r R).imp (.mem t V)) 124 :=
      a.right (of_decide_eq_true rfl)
    have inc : Pf Γ ((HF.Formula.mem t V).imp (.mem t H)) 2 :=
      (b.allE t).enlarge (of_decide_eq_true rfl) le_rfl
    have mid := applyTwo (P:=.mem 0 1) (by decide) c.part.test lt th
    have r₂ : Pf Γ ((HF.Formula.mem t H).imp (.mem l T)) 124 :=
      mid.right (of_decide_eq_true rfl)
    have z := applyTwo (P:=.mem 0 1) (by decide) c.part.test c.firstMove wt
    have q : Pf Γ ((HF.Formula.mem l T).imp (.mem κ W)) 124 :=
      z.right (of_decide_eq_true rfl)
    have im : Pf Γ (image E l) 12 :=
      Deriv.exI (p:=entry E.succ l.succ 0) t lt (of_decide_eq_true rfl)
    have low : Pf Γ (.mem l R) 13 :=
      ap (u:=image E l) (v:=.mem l R)
        ((c.part.back.allE l).enlarge (of_decide_eq_true rfl) le_rfl) im
    exact ⟨pad c.firstMove (by decide),pad (ap q (ap r₂ (ap inc (ap r₃ tr)))) (by decide),pad low (by decide)⟩

theorem Core.ord (r : Pf Γ (Rho.rank x y) d) :
    Pf Γ (ordinalFormula y) (max 4 d + 1) := by
  have t := Hit.mk c.values (by have := Rho.valueSize (0 : Fin (n+1)); rw [depth]; omega)
  have a := t.atSlot x
  rw [Rho.renValue] at a
  have b := a.atSlot y
  rw [rename,Rho.renRank,renOrd] at b
  exact (b.ap r).pf

open private Early.Index.DC.recover from Hub.CodeComposeRank

theorem Core.insideImage (m : Pf Γ (.mem x W) 0) (o : Pf Γ (ordinalFormula x) 72) :
    Pf Γ (.mem x l) 1600 := by
  have t : Pf Γ (.mem x Y) 3 := by
    rw [← c.part.same]
    exact pad m (by decide)
  have w := Rho.lower (s:=Y) (u:=l) (t:=x) (c.upper.eq.push (.mem x Y))
    (Order.extra _ c.second) (get List.mem_cons_self)
  exact Early.Index.DC.recover c.upper.eq (pad c.ordinalId (by decide)) o (w.inlineProof t)

theorem Core.critical : Pf Γ (.mem κ l) 3100 := by
  let j := Force.addContext Γ (.mem κ W)
  have k := (c.map j).insideImage (x:=κ) (get List.mem_cons_self)
    (Order.extra _ (pad (c.ord c.first) (by decide)))
  exact k.inlineProof c.ranks.2.1

theorem Core.point (mx : Pf Γ (.mem x L) d) : Pf Γ (entry E x x) (max 2 d + 1) :=
  ap (u:=.mem x L) (v:=entry E x x)
    ((c.part.fixed.allE x).enlarge (of_decide_eq_true rfl) le_rfl) mx

theorem Core.fixed (mx : Pf Γ (.mem x κ) 0) : Pf Γ (entry E x x) 237 :=
  c.point (c.upper.index c.first (pad mx (by decide)))

theorem Core.fixedBelow (xL : Pf Γ (.mem x L) 242) : Pf Γ (fixedOn E x) 255 := by
  let M := HF.Formula.mem 0 x.succ
  have j := Order.added M Γ
  have b := c.map j
  have t := b.upper.down (y:=0) (carry j xL) (get (d:=0) List.mem_cons_self)
  exact (done (b.point t)).imp.all (of_decide_eq_true rfl)

theorem Core.levelFixed (mx : Pf Γ (.mem x κ) 0) : Pf Γ (fixedLevel E x) 500 := by
  let M := level x.succ 0
  have j := Order.added M Γ
  have b := c.map j
  have xL := b.upper.index b.first (pad (carry j mx) (by decide))
  have t : Pf (M::Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have v := applyClosed (P:=levelFormula) (x:=x.succ) (u:=0) (by decide +kernel)
    b.upper.levels xL (pad t (by decide))
  have c₀ := ((done t).leftRight ((done (b.point v)).leftRight (done (b.fixedBelow v))))
  let B := andF M (andF (entry E.succ 0 0) (fixedOn E.succ 0))
  have sz : depth (ex B) ≤ 430 := by
    have h₁ := levelDepth x.succ 0
    have h₂ : depth (entry E.succ 0 0) ≤ 30 := of_decide_eq_true rfl
    have h₃ : depth (fixedOn E.succ 0) ≤ 32 := of_decide_eq_true rfl
    simp only [B,M,depth_ex,depth_and]; omega
  have k := Deriv.exFresh (p:=B) (c₀ (by rw [depth_ex] at sz; exact Nat.le_of_add_right_le sz))
    (capGap (sz.trans (by decide)))
  exact pad ((c.upper.total x).elim (p:=ex B) (done k) sz) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialCore
