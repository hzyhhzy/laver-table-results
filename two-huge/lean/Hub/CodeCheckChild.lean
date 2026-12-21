import Hub.CodeForcedFinish
import Hub.CodeRootPairOrder
import Hub.CodePositive
import Hub.CodeChild
import Hub.MatrixEvalTable
import Hub.CodeSetNumeral
import Hub.CodePositiveNames
import Hub.CodeRowTheory
import Hub.CodeNumeralMoveQuot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckChild
section



/-! # Active children of check names

Follow the entry supplied by `Certificate.activeF` to the pair that belongs
to the parent. The first clause in the parent's recursion graph justifies
this pair by a predecessor and a graph entry. `replaceF` identifies the
first coordinate. Reusing the same graph then certifies the child.

The argument works for every input set, including ω. Only the parent,
its input and the child need explicit guards. Each existential supplies
the guard for its own witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.CheckChild
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Ground (old)
open Q5Bounds.Choice.SetForcing
open RawAccessibleNames (guard)
open VonNeumannArithmetic (ordered entry ex andF empty)
open SetArithmetic (two three rename)
open GraphKit (depth)

open ForcedFinish.Link (both quantified)
open private Ground.shiftRead from Hub.CodeForcedFinish
open private Ground.readAll from Hub.CodeForcedFinish
open private Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Gen.wkGuard from Hub.CodeForcedFinish
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder

variable {F : Ctx} {Γ : Assumptions F} {n r d e k : Nat}

def under (Γ : Assumptions F) (a b : Form (.raw :: F)) :=
  b :: a :: guard top :: liftHyps .raw Γ

def push (ρ : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (old ∘ ρ)

/-! ## Guarded existential rules for the ambient reading -/

theorem carry {p : HF.Formula n} {ρ : Fin n → Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (read p ρ) k d) :
    Deduction (under Γ a b) (read p (old ∘ ρ)) k (d+4) := by
  rw [← Ground.shiftRead]
  exact (((h.lift .raw).weaken _).weaken _).weaken _

theorem carryGuard {x : Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (guard x) k d) :
    Deduction (under Γ a b) (guard (old x)) k (d+4) := by
  rw [old,← Gen.wkGuard]
  exact (((h.lift .raw).weaken _).weaken _).weaken _

theorem assume {p : Form F} (i : Ref Γ p) : Deduction Γ p k d :=
  (Deduction.hyp i).enlarge (Nat.zero_le _) (Nat.zero_le _)

open private ForcedFinish.Link.oppose from Hub.CodeRootPairOrder

private theorem byContra {q : Form F} (rq : formulaRank q + 16 ≤ k)
    (d₀ : Deduction (q.neg :: Γ) .falsum k d) : Deduction Γ q k (d+3) := by
  obtain ⟨u,ur,uh⟩ := d₀
  refine ⟨.byContradiction u,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank]
    omega
  · simp only [Proof.byContradiction,Proof.falseE,Proof.height]
    omega

set_option maxHeartbeats 500000 in
private theorem consume {a b : Form (.raw :: F)} {q : Form F}
    (rp : formulaRank (quantified (both a b)) + 16 ≤ k)
    (rq : formulaRank q + 16 ≤ k)
    (h : Deduction Γ (quantified (both a b)) k d)
    (body : Deduction (under Γ a b) (q.weakenFree Kind.raw) k e) :
    Deduction Γ q k (max d e + 24) := by
  let Δ := q.neg :: Γ
  let Θ := under Δ a b
  simp only [quantified,both,Proof.formulaRank_all,formulaRank] at rp
  have w : Deduction Θ (q.weakenFree Kind.raw) k (e+10) := by
    have j := (((body.intro.intro.intro.weaken (q.neg.weakenFree Kind.raw)).weaken
      (guard top)).weaken a).weaken b
    apply (((j.mp (Deduction.hyp (.there (.there .here)))).mp
      (Deduction.hyp (.there .here))).mp (Deduction.hyp .here)).enlarge
    · simp only [Proof.formulaRank_weaken,formulaRank]
      omega
    · omega
  have v : Deduction Θ .falsum k (e+12) := by
    apply (ForcedFinish.Link.oppose w (.there (.there (.there .here)))).enlarge
    · rw [Proof.formulaRank_weaken]; omega
    · omega
  have z : Deduction (guard top :: liftHyps .raw Δ) (a.imp (b.imp .falsum)) k (e+14) := by
    apply v.intro.intro.enlarge _ le_rfl
    simp only [formulaRank]
    omega
  have t : Deduction (both a b :: guard top :: liftHyps .raw Δ) .falsum k (e+16) :=
    ((Deduction.hyp .here).mp (z.weaken _)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)
  have all : Deduction Δ (((guard top).imp ((both a b).imp .falsum)).forallFreeTop Kind.raw)
      k (e+19) := by
    apply t.intro.intro.allI.enlarge _ le_rfl
    simp only [both,formulaRank]
    omega
  refine (byContra (d:=max d e + 21) rq ?_).enlarge le_rfl le_rfl
  exact ((h.weaken _).mp all).enlarge (max_le le_rfl le_rfl) (by omega)

theorem usePair {p q : HF.Formula (n+1)} {ρ : Fin n → Raw F}
    {u : HF.Formula r} {σ : Fin r → Raw F}
    (rp : 34 + 4 * depth (ex (andF p q)) ≤ k)
    (ru : 34 + 4 * depth u ≤ k)
    (h : Deduction Γ (read (ex (andF p q)) ρ) k d)
    (body : Deduction (under Γ (read p (push ρ)) (read q (push ρ)))
      (read u (old ∘ σ)) k e) :
    Deduction Γ (read u σ) k (max d e + 24) := by
  have shape : read (ex (andF p q)) ρ =
      quantified (both (read p (push ρ)) (read q (push ρ))) := by
    change (read (.all (.imp (andF p q) .bot)) ρ).imp .falsum = _
    rw [Ground.readAll]
    rfl
  rw [shape] at h
  rw [← Ground.shiftRead] at body
  refine consume ?_ ?_ h body
  · rw [← shape]
    have := read_rank (ex (andF p q)) ρ
    omega
  · have := read_rank u σ
    omega

theorem project {p q : HF.Formula n} {ρ : Fin n → Raw F}
    (room : 34 + 4 * depth (andF p q) ≤ k)
    (h : Deduction Γ (read (andF p q) ρ) k d) :
    Deduction Γ (read p ρ) k (d+8) ∧ Deduction Γ (read q ρ) k (d+8) := by
  apply ForcedFinish.Link.Convert.get _ h
  change formulaRank (read (andF p q) ρ) + 16 ≤ k
  have := read_rank (andF p q) ρ
  omega

theorem applyAll {p : HF.Formula (n+1)} {ρ : Fin n → Raw F} {x : Raw F}
    (room : 34 + 4 * depth (.all p) ≤ k)
    (h : Deduction Γ (read (.all p) ρ) k d)
    (g : Deduction Γ (guard x) k e) :
    Deduction Γ (read p (Fin.cases x ρ)) k (max d e + 2) := by
  have := read_rank (.all p) ρ
  exact (Ground.specialiseAt p ρ x (h.enlarge le_rfl (le_max_left ..))
    (g.enlarge le_rfl (le_max_right ..))).enlarge (by omega) le_rfl

theorem pairI {p q : HF.Formula n} {ρ : Fin n → Raw F}
    (room : 34 + 4 * depth (andF p q) ≤ k)
    (a : Deduction Γ (read p ρ) k d) (b : Deduction Γ (read q ρ) k e) :
    Deduction Γ (read (andF p q) ρ) k (max d e + 4) := by
  let x := (read p ρ).imp ((read q ρ).imp .falsum)
  have v : Deduction (x :: Γ) x 0 0 := .hyp .here
  apply (((v.mp (a.weaken _)).mp (b.weaken _)).intro).enlarge
  · change max _ (formulaRank (read (andF p q) ρ)) ≤ k
    have := read_rank (andF p q) ρ
    omega
  · omega

theorem exI {p : HF.Formula (n+1)} {ρ : Fin n → Raw F} {x : Raw F}
    (room : 34 + 4 * depth (ex p) ≤ k)
    (g : Deduction Γ (guard x) k d) (h : Deduction Γ (read p (Fin.cases x ρ)) k e) :
    Deduction Γ (read (ex p) ρ) k (max d e + 5) := by
  have v : Deduction (read (.all (.imp p .bot)) ρ :: Γ)
      (read (.all (.imp p .bot)) ρ) k 0 := assume .here
  have z := applyAll (by change 34 + 4 * depth (.imp (.all (.imp p .bot)) .bot) ≤ k at room
                         rw [depth] at room
                         omega) v (g.weaken _)
  change Deduction _ ((read p (Fin.cases x ρ)).imp .falsum) _ _ at z
  apply ((z.mp (h.weaken _)).intro).enlarge
  · change max _ (formulaRank (read (ex p) ρ)) ≤ k
    have := read_rank (ex p) ρ
    omega
  · omega

open private read_imp from Hub.ClassCost

/-! ## Identifying the child in the pair that appears in the check name

The pure set law below is sufficient. No properties of the order or of
the empty tag enter the identification of the first coordinate. -/

/-- With a common Kuratowski pair, either first coordinate may serve
as the output of the same graph entry. -/
def replaceF : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.all (.all
    (.imp (ordered 6 5 4) (.imp (ordered 3 2 4) (.imp (entry 1 0 3) (entry 1 0 6))))))))))

/-- The two slots are the ground input and the child name. -/
def childF : HF.Formula 2 :=
  ex (andF (.mem 0 1) (rename (three 2 0 0) GraphKit.Checks.formula))

theorem atOrder (x y z : Fin n) (ρ : Fin n → Raw F) :
    read (ordered x y z) ρ = read (ordered 0 1 2) (three (ρ x) (ρ y) (ρ z)) := by
  rw [show ordered x y z = rename (three x y z) (ordered 0 1 2) from rfl,
    read_rename,SetArithmetic.three_map]

theorem atEntry (g i x : Fin n) (ρ : Fin n → Raw F) :
    read (entry g i x) ρ = read (entry 0 1 2) (three (ρ g) (ρ i) (ρ x)) := by
  rw [show entry g i x = rename (three g i x) (entry 0 1 2) from rfl,
    read_rename,SetArithmetic.three_map]

theorem atMem (x y : Fin n) (ρ : Fin n → Raw F) :
    read (.mem x y) ρ = read (.mem 0 1) (two (ρ x) (ρ y)) := by
  rw [show HF.Formula.mem x y = rename (two x y) (.mem 0 1) from rfl,
    read_rename,SetArithmetic.two_map]

theorem carryThree {p : HF.Formula 3} {x y z : Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (read p (three x y z)) k d) :
    Deduction (under Γ a b) (read p (three (old x) (old y) (old z))) k (d+4) := by
  rw [← SetArithmetic.three_map]
  exact carry h

theorem carryLaw {a b : Form (.raw :: F)}
    (h : Deduction Γ (read replaceF Fin.elim0) k d) :
    Deduction (under Γ a b) (read replaceF Fin.elim0) k (d+4) := by
  have t := carry (a:=a) (b:=b) h
  rwa [show old ∘ (Fin.elim0 : Fin 0 → Raw F) = Fin.elim0 from funext (fun i => Fin.elim0 i)] at t

theorem hit {p q : Form F} (a : Deduction Γ (p.imp q) k d)
    (b : Deduction Γ p k e) : Deduction Γ q k (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) (by omega)

private theorem last (ρ : Fin 7 → Raw F) :
    read (.imp (ordered 6 5 4) (.imp (ordered 3 2 4) (.imp (entry 1 0 3) (entry 1 0 6)))) ρ =
      (read (ordered 0 1 2) (three (ρ 6) (ρ 5) (ρ 4))).imp
      ((read (ordered 0 1 2) (three (ρ 3) (ρ 2) (ρ 4))).imp
      ((read (entry 0 1 2) (three (ρ 1) (ρ 0) (ρ 3))).imp
        (read (entry 0 1 2) (three (ρ 1) (ρ 0) (ρ 6))))) := by
  rw [read_imp,read_imp,read_imp,atOrder 6,atOrder 3,atEntry 1 0 3,atEntry 1 0 6]

theorem replaceEntry {x y z a b g i : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (Y : Deduction Γ (guard y) k d)
    (Z : Deduction Γ (guard z) k d) (A : Deduction Γ (guard a) k d)
    (B : Deduction Γ (guard b) k d) (G : Deduction Γ (guard g) k d)
    (I : Deduction Γ (guard i) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three x y z)) k d)
    (r : Deduction Γ (read (ordered 0 1 2) (three a b z)) k d)
    (h : Deduction Γ (read (entry 0 1 2) (three g i a)) k d) :
    Deduction Γ (read (entry 0 1 2) (three g i x)) k (d+17) := by
  unfold replaceF at law
  have first := applyAll (by apply le_trans _ room; decide +kernel) law X
  have second := applyAll (by apply le_trans _ room; decide +kernel) first Y
  have third := applyAll (by apply le_trans _ room; decide +kernel) second Z
  have fourth := applyAll (by apply le_trans _ room; decide +kernel) third A
  have fifth := applyAll (by apply le_trans _ room; decide +kernel) fourth B
  have sixth := applyAll (by apply le_trans _ room; decide +kernel) fifth G
  have finalStep := applyAll (by apply le_trans _ room; decide +kernel) sixth I
  rw [last] at finalStep
  exact (hit (hit (hit finalStep l) r) h).enlarge le_rfl (by omega)

/-! ## Exposing the local clause of the check-name computation -/

open private Q5Bounds.Theory.StructuralRecursion.goodFormula
  from Q5Bounds.Theory.StructuralRecursion

def op : HF.Formula 2 := ex (andF (empty 0) (ordered 2 0 1))

def goodF : HF.Formula 1 := Q5Bounds.Theory.StructuralRecursion.goodFormula op 0

def graphF : HF.Formula 2 := StructuralRecursion.template op

theorem computation (w x z : Raw F) :
    read GraphKit.Checks.formula (three w x z) = read graphF (two x w) := by
  rw [GraphKit.Checks.formula,GraphKit.computation,read_rename,read_rename,
    SetArithmetic.two_map,SetArithmetic.two_map]
  rfl

theorem atGood (g : Fin n) (ρ : Fin n → Raw F) :
    read (Q5Bounds.Theory.StructuralRecursion.goodFormula op g) ρ = read goodF (fun _ => ρ g) := by
  rw [show Q5Bounds.Theory.StructuralRecursion.goodFormula op g =
    rename (fun _ => g) goodF from rfl,read_rename]
  rfl

theorem finish {x u y g : Raw F}
    (room : 2048 ≤ k)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g y u)) k d) :
    Deduction Γ (read childF (two x u)) k (d+18) := by
  have check : Deduction Γ (read GraphKit.Checks.formula (three u y y)) k (d+9) := by
    rw [computation,graphF,StructuralRecursion.template]
    refine (exI (x:=g) (e:=d+4) (by apply le_trans _ room; decide +kernel) G ?_).enlarge le_rfl (by omega)
    refine (pairI (d:=d) (e:=d) (by apply le_trans _ room; decide +kernel) ?_ ?_).enlarge le_rfl (by omega)
    · rw [atGood]; exact ok
    · rw [atEntry]; exact row
  unfold childF
  refine (exI (x:=y) (e:=d+13) (by apply le_trans _ room; decide +kernel) Y ?_).enlarge le_rfl (by omega)
  refine (pairI (d:=d) (e:=d+9) (by apply le_trans _ room; decide +kernel) ?_ ?_).enlarge le_rfl (by omega)
  · rw [atMem]; exact m
  · rw [read_rename,SetArithmetic.three_map]; exact check

/-- The inner two clauses of the justification. The outermost slot is
the current pair, followed by its parent and the computation graph. -/
def valueF : HF.Formula 4 :=
  ex (andF (entry 4 1 0) (rename (two 2 0) op))

def reasonF : HF.Formula 3 :=
  ex (andF (.mem 0 2) valueF)

private def firstF : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (rename (three 0 2 3) reasonF))

private def secondF : HF.Formula 3 :=
  .all (.imp (.mem 0 2) (ex (andF (entry 4 1 0)
    (.all (.imp (rename (two 0 1) op) (.mem 0 3))))))

private theorem good :
    goodF = .all (.all (.imp (entry 2 1 0) (andF firstF secondF))) := rfl

theorem justify {x w t g : Raw F}
    (room : 2048 ≤ k) (X : Deduction Γ (guard x) k d)
    (W : Deduction Γ (guard w) k d) (T : Deduction Γ (guard t) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g x w)) k d)
    (m : Deduction Γ (read (.mem 0 1) (two t w)) k d) :
    Deduction Γ (read reasonF (three t x g)) k (d+16) := by
  rw [good] at ok
  have a := applyAll (by apply le_trans _ room; decide +kernel) ok X
  have b := applyAll (by apply le_trans _ room; decide +kernel) a W
  rw [read_imp,atEntry] at b
  have v := (project (by apply le_trans _ room; decide +kernel) (hit b row)).1
  unfold firstF at v
  have r := applyAll (by apply le_trans _ room; decide +kernel) v T
  rw [read_imp,atMem,read_rename,SetArithmetic.three_map] at r
  exact (hit r m).enlarge le_rfl (by omega)

/-! ## Following an active entry back to a predecessor of the input -/

private theorem readAs {p q : Form F} (eq : p = q) (h : Ref Γ p) :
    Deduction Γ q k d := by
  rw [← eq]
  exact assume h

private theorem childRank : 34 + 4 * depth childF ≤ 2048 := by decide +kernel

private theorem fromTag {x u y g t c a : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d) (A : Deduction Γ (guard a) k d)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g y a)) k d)
    (tag : Deduction Γ (read op (two t a)) k d) :
    Deduction Γ (read childF (two x u)) k (d+63) := by
  unfold op at tag
  refine (usePair (e:=d+39) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) tag ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine finish (y:=old y) (g:=old g) (d:=d+21) room
    ((carryGuard Y).enlarge le_rfl (by omega))
    ((carryGuard G).enlarge le_rfl (by omega)) ?_
    ((carry ok).enlarge le_rfl (by omega)) ?_
  · rw [← SetArithmetic.two_map]
    exact (carry m).enlarge le_rfl (by omega)
  · refine replaceEntry (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
      (carryGuard T) (carryGuard A) (B:=assume (.there (.there .here)))
      (b:=top) (G:=carryGuard G) (I:=carryGuard Y) (l:=carryThree l) (r:=?_)
      (h:=carryThree row)
    exact readAs (atOrder 2 0 1 (push (two t a))) .here

private theorem fromValue {x u y g t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (val : Deduction Γ (read valueF (Fin.cases y (three t x g))) k d) :
    Deduction Γ (read childF (two x u)) k (d+91) := by
  unfold valueF at val
  refine (usePair (e:=d+67) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) val ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromTag (a:=top) (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
    (carryGuard T) (assume (.there (.there .here))) (carryGuard Y) (carryGuard G)
    ?_ (carry ok) (carryThree l) ?_ ?_
  · rw [← SetArithmetic.two_map]
    exact carry m
  · exact readAs (atEntry 4 1 0 (push (Fin.cases y (three t x g)))) (.there .here)
  · let ρ := push (Fin.cases y (three t x g))
    exact readAs ((read_rename op (two 2 0) ρ).trans
      (congrArg (read op) (SetArithmetic.two_map ρ 2 0))) .here

private theorem fromReason {x u g t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d) (G : Deduction Γ (guard g) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (p : Deduction Γ (read reasonF (three t x g)) k d) :
    Deduction Γ (read childF (two x u)) k (d+119) := by
  unfold reasonF at p
  refine (usePair (e:=d+95) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) p ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromValue (y:=top) (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
    (carryGuard T) (assume (.there (.there .here))) (carryGuard G) ?_
    (carry ok) (carryThree l) (assume .here)
  exact readAs (atMem 0 2 (push (three t x g))) (.there .here)

private theorem fromPair {x w u t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (W : Deduction Γ (guard w) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w x x)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (m : Deduction Γ (read (.mem 0 1) (two t w)) k d) :
    Deduction Γ (read childF (two x u)) k (d+163) := by
  rw [computation,graphF,StructuralRecursion.template] at parent
  refine (usePair (e:=d+139) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) parent ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromReason (g:=top) (d:=d+20) room
    ((carryLaw law).enlarge le_rfl (by omega))
    ((carryGuard U).enlarge le_rfl (by omega)) ((carryGuard C).enlarge le_rfl (by omega))
    ((carryGuard T).enlarge le_rfl (by omega)) (assume (.there (.there .here))) ?_
    ((carryThree l).enlarge le_rfl (by omega)) ?_
  · exact readAs (atGood 0 (push (two x w))) (.there .here)
  · refine justify (d:=d+4) room (carryGuard X) (carryGuard W) (carryGuard T) ?_ ?_ ?_
    · exact readAs (atGood 0 (push (two x w))) (.there .here)
    · exact readAs (atEntry 0 1 2 (push (two x w))) .here
    · rw [← SetArithmetic.two_map]
      exact carry m

private theorem fromEntry {x w u c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (W : Deduction Γ (guard w) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w x x)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three w u c)) k d) :
    Deduction Γ (read childF (two x u)) k (d+191) := by
  unfold entry at row
  refine (usePair (e:=d+167) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) row ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromPair (t:=top) (d:=d+4) room (carryLaw law) (carryGuard X) (carryGuard W)
    (carryGuard U) (carryGuard C) (assume (.there (.there .here))) (carryThree parent) ?_ ?_
  · exact readAs (atOrder 2 3 0 (push (three w u c))) (.there .here)
  · exact readAs (atMem 0 1 (push (three w u c))) .here

/-- A child active in a check name is itself a check name of a member
of the input. The same recursion graph certifies both values. -/
theorem extract {v w u s c D : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (hv : Deduction Γ (guard v) k d) (hw : Deduction Γ (guard w) k d)
    (hu : Deduction Γ (guard u) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w v v)) k d)
    (act : Deduction Γ (read (Certificate.activeF 0 1 2 3 4) (Atomic.five s u w c D)) k d) :
    Deduction Γ (read childF (two v u)) k (d+256) := by
  unfold Certificate.activeF at act
  refine (usePair (e:=d+195) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) act ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromEntry (c:=top) (d:=d+4) room (carryLaw law) (carryGuard hv) (carryGuard hw)
    (carryGuard hu) (assume (.there (.there .here))) (carryThree parent) ?_
  exact readAs (atEntry 3 2 0 (push (Atomic.five s u w c D))) (.there .here)

end Q5Bounds.Frontend.CodeInduction.Line.CheckChild
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
section



/-! # One guarded inductive set of literal numeral names suffices -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open Proof
open private renameExists renameGuard from Hub.CodePositiveNames
open private rankBody shiftCover from Hub.CodePositive
open private Line.Gen.wkGuard from Hub.CodeForcedFinish
open private Line.Ground.shiftRead from Hub.CodeForcedFinish
open private Line.read_imp from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

variable {F G : Ctx} {Γ : Assumptions F} {d : Nat}

def closed (w : Raw F) := read (LaverWA0.VonNeumannArithmetic.inductiveSet 0)
  (fun _ : Fin 1 => w)

def slice (F : Ctx) : Form (.raw :: F) :=
  (guard top).conj ((closed top).conj (namesOnly top))

def omegaSet (F : Ctx) : Form F := (slice F).existsFreeTop Kind.raw

private theorem shiftNames (u : Variable F Kind.raw) :
    (namesOnly (.fvar u)).weakenFree Kind.raw = namesOnly (.fvar (.there u)) := by
  rw [namesOnly,weaken_forall]
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let τ : VariableRenaming (.num :: .raw :: F) (.num :: .raw :: .raw :: F) :=
    VariableRenaming.lift ρ
  have r : ((literal (F:=.raw :: F) .here).existsFreeTop Kind.num :
      Form (.raw :: F)).renameFree ρ = (literal .here).existsFreeTop Kind.num := by
    rw [renameExists]
    apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
    exact congrArg₂ Formula.conj (renameGuard τ .here) rfl
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.imp rfl r

private theorem closedRank (w : Raw F) : formulaRank (closed w) ≤ 16000 :=
  (Line.read_rank (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) _).trans
    (by decide +kernel)

private theorem memberOf {x w : Raw F} (g : Deduction Γ (guard w) 32768 8)
    (c : Deduction Γ (closed w) 32768 8) (n : Deduction Γ (natural x) 0 0) :
    Deduction Γ (quotientMember x w) 32768 12 := by
  have arg : LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2) =
      SetArithmetic.rename (fun _ => 0) (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) := rfl
  unfold natural VonNeumannArithmetic.number at n
  have u := Line.CheckChild.applyAll (k:=32768) (by decide +kernel)
    (n.enlarge (Nat.zero_le _) le_rfl) g
  rw [Line.read_imp,arg,Line.read_rename,Line.CheckChild.atMem] at u
  have v := Line.CheckChild.hit u c
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by decide)

private theorem fromSet (i : Variable F Kind.raw)
    (g : Deduction Γ (guard (.fvar i)) 32768 4)
    (c : Deduction Γ (closed (.fvar i)) 32768 4)
    (s : Deduction Γ (namesOnly (.fvar i)) 32768 4) :
    Deduction Γ (coverage F) 65536 560 := by
  let Δ := natural top :: guard top :: liftHyps .raw Γ
  let w : Raw (.raw :: F) := .fvar (.there i)
  have g' := g.lift .raw
  have c' := c.lift .raw
  have s' := s.lift .raw
  rw [Line.Gen.wkGuard] at g'
  rw [closed,Line.Ground.shiftRead] at c'
  rw [shiftNames] at s'
  have m : Deduction Δ (quotientMember top w) 32768 12 :=
    memberOf (((g'.weaken _).weaken _).enlarge le_rfl (by decide))
      (((c'.weaken _).weaken _).enlarge le_rfl (by decide)) (.hyp .here)
  have a : Deduction Δ (namesOnly w) 32768 7 := (s'.weaken _).weaken _
  have rep : Deduction Δ (represents .here) 32768 540 := by
    apply (a.cut ((m.weaken _).cut (memberRep .here w (.there .here) .here))).enlarge
    · have r := namesRank w
      have b := Link.Accept.Rep.qrank top w
      have e := repRank (F:=.raw :: F) .here
      simp only [formulaRank]; omega
    · decide
  have u : Deduction (liftHyps .raw Γ) (coverBody F) 32768 542 := by
    apply rep.intro.intro.enlarge _ le_rfl
    have r := rankBody F
    simp only [coverBody,formulaRank] at r ⊢
    omega
  exact u.allI.enlarge (max_le (by decide) ((Nat.add_le_add_right (rankBody F) 2).trans
    (by decide))) (by decide)

private theorem atSet (Γ : Assumptions F) :
    Deduction (slice F :: liftHyps .raw Γ) ((coverage F).weakenFree Kind.raw) 65536 560 := by
  rw [shiftCover]
  have a : Deduction (slice F :: liftHyps .raw Γ) (slice F) 0 0 := .hyp .here
  have c := closedRank (top : Raw (.raw :: F))
  have s := namesRank (top : Raw (.raw :: F))
  apply fromSet .here
  · apply a.left.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega
  · apply a.right.left.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega
  · apply a.right.right.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega

/-- The representation proof uses only the inductive set and the
literal numeral description of its members. -/
theorem coverFromOmega (h : Deduction Γ (omegaSet F) (2^253) (2^253-1)) :
    Deduction Γ (coverage F) (2^253) (2^253) := by
  apply (Deduction.exE (b:=slice F) (q:=coverage F) h (atSet Γ)).enlarge _ (by decide)
  have c := closedRank (top : Raw (.raw :: F))
  have s := namesRank (top : Raw (.raw :: F))
  have r := rankBody F
  simp only [slice,coverage,formulaRank_all,formulaRank,rank_guard]
  omega

end Q5Bounds.Frontend.SetProof.Positive
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootRead
section



/-! # Plugging numerical terms into the verifier

The lemmas here compute the translated syntax in an open proof. A
register can hold any term of the number sort. No standard-model
evaluation of a register or of a comparison is used. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open NumericalEndpoint (translate liftKind)
open private LaverWA0.NumericalEndpoint.term LaverWA0.NumericalEndpoint.var
  from Q5Bounds.Compiler.Calibration

abbrev Env (B : SortContext sig) (F : Ctx) :=
  VariableSubstitution language (B.map liftKind) [] F

variable {F : Ctx} {B : SortContext sig}

def plug (β : Env B F) (p : MatrixEval.Limited.Form B) : Form F :=
  (translate p).substituteMapped β VariableSubstitution.empty

def val (β : Env B F) (x : Arg B) : Num F :=
  (LaverWA0.NumericalEndpoint.term x).substituteMapped β VariableSubstitution.empty

def extendAt (β : Env B F) (x : Num F) : Env (N :: B) F :=
  VariableSubstitution.cons x β

theorem val_top (β : Env B F) (x : Num F) :
    val (extendAt β x) MatrixEval.Limited.top = x := by
  unfold val MatrixEval.Limited.top
  rw [LaverWA0.NumericalEndpoint.term]
  rfl

private theorem tPlus (u v : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.plus u v) =
      .app (σ := language) .add (.cons (LaverWA0.NumericalEndpoint.term u)
        (.cons (LaverWA0.NumericalEndpoint.term v) .nil)) := by
  rw [MatrixEval.Limited.plus,LaverWA0.NumericalEndpoint.term]; rfl

private theorem tTimes (u v : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.times u v) =
      .app (σ := language) .mul (.cons (LaverWA0.NumericalEndpoint.term u)
        (.cons (LaverWA0.NumericalEndpoint.term v) .nil)) := by
  rw [MatrixEval.Limited.times,LaverWA0.NumericalEndpoint.term]; rfl

private theorem tSucc (u : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.succ u) =
      .app (σ := language) .succ (.cons (LaverWA0.NumericalEndpoint.term u) .nil) := by
  rw [MatrixEval.Limited.succ,LaverWA0.NumericalEndpoint.term]; rfl

private theorem shifted (u : Arg B) :
    LaverWA0.NumericalEndpoint.term (shift u) =
      (LaverWA0.NumericalEndpoint.term u).weakenBound Kind.num := by
  match u with
  | .bvar v =>
    change LaverWA0.NumericalEndpoint.term (.bvar (.there v) : Arg (N :: B)) = _
    rw [LaverWA0.NumericalEndpoint.term,LaverWA0.NumericalEndpoint.term]
    rfl
  | .fvar v => nomatch v
  | .app Item1SchemaChallenge.Func.zero .nil =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.numeral (B := N :: B) 0) = _
    rw [MatrixEval.Limited.numeral,LaverWA0.NumericalEndpoint.term,LaverWA0.NumericalEndpoint.term]
    rfl
  | .app Item1SchemaChallenge.Func.succ (.cons u .nil) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.succ (shift u)) = _
    erw [tSucc,tSucc,shifted u]
    rfl
  | .app Item1SchemaChallenge.Func.add (.cons u (.cons v .nil)) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.plus (shift u) (shift v)) = _
    erw [tPlus,tPlus,shifted u,shifted v]
    rfl
  | .app Item1SchemaChallenge.Func.mul (.cons u (.cons v .nil)) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.times (shift u) (shift v)) = _
    erw [tTimes,tTimes,shifted u,shifted v]
    rfl
termination_by u.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem val_shift (β : Env B F) (x : Num F) (u : Arg B) :
    val (extendAt β x) (shift u) = val β u := by
  unfold val
  rw [shifted]
  have e := (FirstOrder.Term.substituteMapped_weakenBound Kind.num β
    VariableSubstitution.empty (LaverWA0.NumericalEndpoint.term u))
  have h := (congrArg (fun t : FirstOrder.Term language [.num] F .num => t.instantiateTop x) e).trans
    (FirstOrder.Term.instantiateTop_weakenBound x _)
  simp only [FirstOrder.Term.instantiateTop,FirstOrder.Term.substitute,Substitution.instantiateTop] at h
  erw [FirstOrder.Term.substituteMapped_comp] at h
  refine Eq.trans ?_ h
  congr 1
  · funext s v
    cases v with
    | here => rfl
    | there i => exact (FirstOrder.Term.instantiateTop_weakenBound x (β i)).symm
  · funext s v
    cases v

theorem plug_equal (β : Env B F) (x y : Arg B) :
    plug β (.equal x y) = .equal (val β x) (val β y) := rfl

theorem plug_lt (β : Env B F) (x y : Arg B) :
    plug β (RawEndpoint.lt x y) = lt (val β x) (val β y) := by
  unfold plug RawEndpoint.lt val lt
  rw [translate,translate]
  erw [tPlus,tSucc,shifted,shifted,LaverWA0.NumericalEndpoint.term]
  erw [← FirstOrder.Term.substituteMapped_weakenBound,← FirstOrder.Term.substituteMapped_weakenBound]
  rfl

theorem plug_open (β : Env B F) (x : Num F) (p : MatrixEval.Limited.Form (N :: B)) :
    ((translate p).substituteMapped
      (VariableSubstitution.liftBound (σ := language) Kind.num β)
      (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.empty)).instantiateTop x =
    plug (extendAt β x) p := by
  simp only [Formula.instantiateTop,Formula.substitute,Substitution.instantiateTop,plug]
  erw [Formula.substituteMapped_comp]
  congr 1
  · funext s v
    cases v with
    | here => rfl
    | there i => exact FirstOrder.Term.instantiateTop_weakenBound x (β i)
  · funext s v
    cases v

theorem val_succ (β : Env B F) (x : Arg B) :
    val β (MatrixEval.Limited.succ x) = succ (val β x) := by
  unfold val; rw [tSucc]; rfl

theorem val_plus (β : Env B F) (x y : Arg B) :
    val β (MatrixEval.Limited.plus x y) = plus (val β x) (val β y) := by
  unfold val; rw [tPlus]; rfl

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootInput
section



/-! Substitution at the input of a bounded verifier. The variables of
a test are its limit, proposed output and input. In the rejection branch
the last two slots both receive the input. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Source (Deduction)
open Uniform (inputScope)
open private Q5Bounds.Frontend.Uniform.atOutput Q5Bounds.Frontend.Uniform.underSetup
  from Hub.MatrixEvalTable

variable {F : Ctx}

def inputs (L z : Num F) : Env [N,N,N] F :=
  extendAt (extendAt (extendAt (B := []) VariableSubstitution.empty z) z) L

private theorem under (t : Uniform.Table) (G : Ctx)
    (β : VariableSubstitution language [.num,.num,.num] [] F)
    (σ : Actual G F) :
    (Q5Bounds.Frontend.Uniform.underSetup t G).substituteMapped β σ =
      t.substituteMapped β VariableSubstitution.empty := by
  induction G with
  | nil =>
    have e : @σ = @VariableSubstitution.empty language [] F := by funext _ i; cases i
    rw [e]; rfl
  | cons i G ih =>
    simp only [Q5Bounds.Frontend.Uniform.underSetup,VariableRenaming.lift_id]
    erw [← Formula.substituteMapped_of_renaming]
    erw [Formula.substituteMapped_comp]
    exact ih _

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootHeader
section


namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)

open MatrixEval (P Arg)
open MatrixEval.Limited (compile)

variable {F : Ctx} {B : SortContext sig} {Γ : Assumptions F}

def checked (β : Env B F) (L : Arg B) (ρ : Nat → Arg B) (p : P) :=
  plug β (compile L ρ p)

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootHeader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRoot
section



/-! # A positive syntactic consequence of non-rejection

The five choices made here are terms built from the decomposition of
the input. The limit is chosen after these values are in scope. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (P E Arg shift)
open MatrixEval.Limited (assign)
open Source (Deduction)

variable {F : Ctx} {Γ : Assumptions F} {d r : Nat}
    {i p h t a b z u : Num F}
def queried (L z : Num F) (q : P) : Form F :=
  checked (inputs L z) MatrixEval.Limited.top MatrixEval.registers q
end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRoot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRejectSupport
section


/-! # The answer register is absent from the rejection test

The register scan is on the test tree before either translation. It
does not evaluate literals or unfold the arithmetic graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

def absentE : E → Bool
  | .var i => i != 0
  | .lit _ => true
  | .bin _ a b => absentE a && absentE b

def absent : P → Bool
  | .eq a b | .lt a b => absentE a && absentE b
  | .both a b | .either a b | .imp a b | .iff a b => absent a && absent b
  | .all _ p | .ex _ p | .neg p => absent p

theorem absentReject : absent MatrixEval.reject = true := by decide +kernel

variable {B : SortContext sig} {x y z : Arg B} {ρ τ : Nat → Arg B}

private def Agree (ρ τ : Nat → Arg B) := ∀ i, i ≠ 0 → ρ i = τ i

private theorem Agree.lift (h : Agree ρ τ) : Agree (wks ρ) (wks τ) :=
  fun i hi => congrArg shift (h i hi)

private theorem Agree.bind (h : Agree ρ τ) (j : Nat) : Agree (assign ρ j) (assign τ j) := by
  intro i hi
  unfold assign
  rw [h i hi]

private theorem Agree.limit (h : Agree ρ τ) (a : E) (e : absentE a = true) :
    bound ρ a = bound τ a := by
  induction a with
  | var i => rw [bound,bound,h i (by simpa [absentE] using e)]
  | lit => rfl
  | bin _ x y ih jh =>
    rw [absentE,Bool.and_eq_true] at e
    rw [bound,bound,ih e.1,jh e.2]

private theorem Agree.term (h : Agree ρ τ) (a : E) (e : absentE a = true) (z : Arg B) :
    graph ρ z a = graph τ z a := by
  induction a generalizing B with
  | var i => rw [graph,graph,h i (by simpa [absentE] using e)]
  | lit => rfl
  | bin _ x y ih jh =>
    rw [absentE,Bool.and_eq_true] at e
    rw [graph,graph,h.limit x e.1,h.lift.limit y e.2,ih h.lift e.1,jh h.lift.lift e.2]

private theorem Agree.compare (h : Agree ρ τ) (a b : E) (e : (absentE a && absentE b) = true)
    (lt : Bool) : compareAt ρ a b lt = compareAt τ a b lt := by
  rw [Bool.and_eq_true] at e
  unfold compareAt
  rw [h.limit a e.1,h.lift.limit b e.2,h.lift.term a e.1,h.lift.lift.term b e.2]

/-- Register 0 may be reassigned before compiling without changing
any bound or operation graph in the resulting arithmetic formula. -/
private theorem Agree.program (h : Agree ρ τ) (p : P) (e : absent p = true) (L : Arg B) :
    compile L ρ p = compile L τ p := by
  induction p generalizing B with
  | eq a b => exact h.compare a b e false
  | lt a b => exact h.compare a b e true
  | neg p ih => rw [compile,compile,ih h e]
  | either p q ih jh | both p q ih jh | imp p q ih jh | iff p q ih jh =>
    rw [absent,Bool.and_eq_true] at e
    rw [compile,compile,ih h e.1,jh h e.2]
  | all i p ih | ex i p ih => rw [compile,compile,ih (h.bind i) e]

def repeated : Nat → Arg [N,N,N]
  | 0 | 1 => .bvar (.there (.there .here))
  | _ => numeral 0

theorem repeated_eq :
    compile top MatrixEval.registers MatrixEval.reject = compile top repeated MatrixEval.reject := by
  apply Agree.program _ _ absentReject
  intro i h
  rcases i with _|(_|i)
  · exact (h rfl).elim
  · rfl
  · rfl

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRejectSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRejectRename
section


/-! # Preserving an unused number slot in the set language

Use a variable in the arithmetic context to mark the slot. Arithmetic
binders shift that variable. The auxiliary set binders of operation
graphs shift only the map from arithmetic variables to set slots. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Q5Bounds.Frontend.CodeInduction.Line.rename_comp
  from Hub.ClassCost

variable {B : SortContext sig} {n m : Nat} {i : Variable B N} {x y z : Arg B}
  {p q : MatrixEval.Limited.Form B}

private def next (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private def Fixed (f : Fin n → Fin n) (p : HF.Formula n) := rename f p = p

section
variable {f : Fin n → Fin n} {a b : HF.Formula n} {u : HF.Formula (n+1)}

private theorem Fixed.arrow (h : Fixed f a) (g : Fixed f b) :
    Fixed f (.imp a b) := congrArg₂ HF.Formula.imp h g

private theorem Fixed.neg (h : Fixed f a) : Fixed f (.imp a .bot) := h.arrow rfl

private theorem Fixed.pair (h : Fixed f a) (g : Fixed f b) :
    Fixed f (andF a b) := (h.arrow g.neg).neg

private theorem Fixed.all (h : Fixed (next f) u) : Fixed f (.all u) :=
  congrArg HF.Formula.all h

private theorem Fixed.some (h : Fixed (next f) u) : Fixed f (ex u) := h.neg.all.neg

private theorem Fixed.named (a : HF.Formula m) (g : Fin m → Fin n)
    (h : f ∘ g = g) : Fixed f (rename g a) := by
  rw [Fixed,Q5Bounds.Frontend.CodeInduction.Line.rename_comp,h]

end

private def Keeps (i : Variable B N) (s : Slots B [] n) (f : Fin n → Fin n) :=
  ∀ j, j ≠ i → f (s.bound j) = s.bound j

private theorem Keeps.up {s : Slots B [] n} {f : Fin n → Fin n} (h : Keeps i s f) :
    Keeps i s.up (next f) := fun j hj => congrArg Fin.succ (h j hj)

private theorem Keeps.bind {s : Slots B [] n} {f : Fin n → Fin n} (h : Keeps i s f) :
    Keeps (.there i) s.bind (next f) := by
  intro j hj
  cases j with
  | here => rfl
  | there j => exact congrArg Fin.succ (h j (fun e => hj (congrArg Variable.there e)))

/-- A term assembled without the specified variable. -/
inductive Safe {B : SortContext sig} (i : Variable B N) : Arg B → Prop where
  | var {j : Variable B N} : j ≠ i → Safe i (.bvar j)
  | zero : Safe i (numeral 0)
  | succ {x : Arg B} : Safe i x → Safe i (MatrixEval.Limited.succ x)
  | sum {x y : Arg B} : Safe i x → Safe i y → Safe i (plus x y)
  | prod {x y : Arg B} : Safe i x → Safe i y → Safe i (times x y)

theorem Safe.shifted (a : Safe i x) : Safe (.there i) (shift x) := by
  induction a with
  | var h => exact .var (fun e => h (Variable.there.inj e))
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | sum _ _ ih jh => exact .sum ih jh
  | prod _ _ ih jh => exact .prod ih jh

theorem here : Safe (.there i) top := .var (by intro h; cases h)

private theorem Safe.graph (a : Safe i x) (S : Symbols) (s : Slots B [] n)
    (f : Fin n → Fin n) (fix : Keeps i s f) (t : Fin n) (ht : f t = t) :
    Fixed f (SetArithmetic.graph S s t x) := by
  induction a generalizing n with
  | var h =>
    rw [SetArithmetic.graph]
    exact congrArg₂ HF.Formula.eq ht (fix _ h)
  | zero =>
    rw [numeral,SetArithmetic.graph]
    exact Fixed.named _ _ (funext fun _ => ht)
  | succ _ ih =>
    rw [MatrixEval.Limited.succ,SetArithmetic.graph]
    refine Fixed.some ((ih s.up (next f) fix.up 0 rfl).pair (Fixed.named _ _ ?_))
    rw [SetArithmetic.two_map]
    exact congrArg (SetArithmetic.two 0) (congrArg Fin.succ ht)
  | sum _ _ ih jh =>
    rw [plus,SetArithmetic.graph]
    refine Fixed.some (Fixed.some ((ih s.up.up _ fix.up.up 1 rfl).pair
      ((jh s.up.up _ fix.up.up 0 rfl).pair (Fixed.named _ _ ?_))))
    rw [SetArithmetic.three_map]
    exact congrArg (SetArithmetic.three 1 0) (congrArg Fin.succ (congrArg Fin.succ ht))
  | prod _ _ ih jh =>
    rw [times,SetArithmetic.graph]
    refine Fixed.some (Fixed.some ((ih s.up.up _ fix.up.up 1 rfl).pair
      ((jh s.up.up _ fix.up.up 0 rfl).pair (Fixed.named _ _ ?_))))
    rw [SetArithmetic.three_map]
    exact congrArg (SetArithmetic.three 1 0) (congrArg Fin.succ (congrArg Fin.succ ht))

/-- Any renaming fixing all the other slots leaves the translated formula
unchanged, even if the answer slot is identified with another slot. -/
def Stable (i : Variable B N) (p : MatrixEval.Limited.Form B) :=
  ∀ ⦃n : Nat⦄ (S : Symbols) (s : Slots B [] n) (f : Fin n → Fin n),
    (∀ j, j ≠ i → f (s.bound j) = s.bound j) →
    rename f (SetArithmetic.formula S s p) = SetArithmetic.formula S s p

theorem eq (a : Safe i x) (b : Safe i y) : Stable i (.equal x y) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.some ((a.graph S s.up _ (Keeps.up h) 0 rfl).pair
    (b.graph S s.up _ (Keeps.up h) 0 rfl))

theorem Stable.and (a : Stable i p) (b : Stable i q) : Stable i (p.conj q) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.pair (a S s f h) (b S s f h)

theorem Stable.neg (a : Stable i p) : Stable i p.neg := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.neg (a S s f h)

theorem Stable.arrow (a : Stable i p) (b : Stable i q) : Stable i (p.imp q) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.arrow (a S s f h) (b S s f h)

theorem Stable.or (a : Stable i p) (b : Stable i q) : Stable i (p.disj q) := a.neg.arrow b

theorem Stable.both (a : Stable i p) (b : Stable i q) : Stable i (p.iff q) :=
  (a.arrow b).and (b.arrow a)

theorem Stable.exists {p : MatrixEval.Limited.Form (N::B)} (a : Stable (.there i) p) :
    Stable i (.existsE N p) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.some (Fixed.pair (Fixed.named _ _ rfl) (a S s.bind _ (Keeps.bind h)))

theorem Stable.all {p : MatrixEval.Limited.Form (N::B)} (a : Stable (.there i) p) :
    Stable i (.forallE N p) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.all (Fixed.arrow (Fixed.named _ _ rfl) (a S s.bind _ (Keeps.bind h)))

theorem lt (a : Safe i x) (b : Safe i y) : Stable i (RawEndpoint.lt x y) :=
  (eq (a.shifted.sum here.succ) b.shifted).exists

theorem exBound {p : MatrixEval.Limited.Form (N::B)} (a : Safe i x)
    (h : Stable (.there i) p) : Stable i (exLt x p) :=
  ((lt here a.shifted).and h).exists

theorem allBound {p : MatrixEval.Limited.Form (N::B)} (a : Safe i x)
    (h : Stable (.there i) p) : Stable i (allLt x p) :=
  ((lt here a.shifted).arrow h).all

theorem op (o : Op) (a : Safe i x) (b : Safe i y) (c : Safe i z) :
    Stable i (operation x y z o) := by
  cases o
  · exact eq (a.sum b) c
  · exact eq (a.prod b) c
  · exact ((lt a b).arrow (eq ((b.prod b).sum a) c)).and
      ((lt a b).neg.arrow (eq (((a.prod a).sum a).sum b) c))

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRejectRename

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRejectMatrix
section


/-! # The translated rejection matrix ignores the answer slot

Use the same variable for the input and the answer, then track the
unused slot through every bound, comparison, and arithmetic graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

open Q5Bounds.Theory
open CodeInduction.ForcedFinish.Link
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {B : SortContext sig} {i : Variable B N} {z : Arg B} {ρ : Nat → Arg B}

private def Ready (i : Variable B N) (ρ : Nat → Arg B) := ∀ j, Safe i (ρ j)

private theorem Ready.push (a : Ready i ρ) : Ready (.there i) (wks ρ) :=
  fun j => (a j).shifted

private theorem Ready.assignAt (a : Ready i ρ) (k : Nat) :
    Ready (.there i) (MatrixEval.Limited.assign ρ k) := by
  intro j
  unfold MatrixEval.Limited.assign
  split
  · exact here
  · exact (a j).shifted

private theorem literal (j : Nat) : Safe i (numeral j) := by
  induction j with
  | zero => exact .zero
  | succ _ ih => exact ih.succ

private theorem Ready.limit (a : Ready i ρ) (x : E) : Safe i (bound ρ x) := by
  induction x with
  | var j => exact (a j).succ
  | lit n => exact (literal n).succ
  | bin o x y h g =>
    exact (((h.prod h).sum (g.prod g)).sum ((h.prod g).sum (h.sum g))).succ

private theorem Ready.term (a : Ready i ρ) (c : Safe i z) (x : E) :
    Stable i (MatrixEval.Limited.graph ρ z x) := by
  induction x generalizing B with
  | var j => exact eq (a j) c
  | lit n => exact eq (literal n) c
  | bin o x y ih jh =>
    rw [MatrixEval.Limited.graph]
    have u := exBound (a.push.limit y) ((jh a.push.push here).and
      (op o here.shifted here c.shifted.shifted))
    exact exBound (a.limit x) ((ih a.push here).and u)

private theorem Ready.cmp (a : Ready i ρ) (x y : E) (less : Bool) :
    Stable i (MatrixEval.Limited.compareAt ρ x y less) := by
  unfold MatrixEval.Limited.compareAt
  have endpt : Stable (B:=N::N::B) (.there (.there i))
      (if less then RawEndpoint.lt prev top else .equal prev top) := by
    split
    · exact lt here.shifted here
    · exact eq here.shifted here
  have u := exBound (a.push.limit y) ((a.push.push.term here y).and endpt)
  exact exBound (a.limit x) ((a.push.term here x).and u)

private theorem Ready.form (a : Ready i ρ) (c : Safe i z) (p : P) :
    Stable i (MatrixEval.Limited.compile z ρ p) := by
  induction p generalizing B with
  | eq x y => exact a.cmp x y false
  | lt x y => exact a.cmp x y true
  | neg p ih => exact (ih a c).neg
  | either p q ih jh => exact (ih a c).or (jh a c)
  | both p q ih jh => exact (ih a c).and (jh a c)
  | imp p q ih jh => exact (ih a c).arrow (jh a c)
  | iff p q ih jh => exact (ih a c).both (jh a c)
  | all j p ih => exact allBound c (ih (a.assignAt j) c.shifted)
  | ex j p ih => exact exBound c (ih (a.assignAt j) c.shifted)

private def answer : Variable [N,N,N] N := .there .here

private theorem init : Ready answer repeated := by
  intro j
  rcases j with _|(_|j)
  · exact .var (by intro h; cases h)
  · exact .var (by intro h; cases h)
  · exact .zero

def diagonal := SetArithmetic.three (0 : Fin 3) 2 2

theorem matrix_eq : rename diagonal Accept.matrix = Accept.matrix := by
  unfold Accept.matrix
  rw [repeated_eq]
  apply init.form (z:=top) (.var (by intro h; cases h)) MatrixEval.reject
    ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind.bind.bind diagonal
  intro j h
  cases j with
  | here => rfl
  | there j =>
    cases j with
    | here => exact (h rfl).elim
    | there j =>
      cases j with
      | here => rfl
      | there j => cases j

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRejectMatrix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRejectBranch
section


/-! # The paired input in the two-witness rejection context

Syntactic equality of assumptions means that this substitution costs
no rank or height. The original raw binders and guards stay in scope. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish CodeInduction.ForcedFinish.Link
open Source.Forcing.Realize.Critical
open Source (Deduction)
open Line (read)
open SetArithmetic (three)

theorem matrix_read {F : Ctx} (ρ : Fin 3 → Raw F) :
    read Accept.matrix ρ = read Accept.matrix (three (ρ 0) (ρ 2) (ρ 2)) := by
  have r := Line.read_rename Accept.matrix diagonal ρ
  rw [matrix_eq,diagonal,SetArithmetic.three_map] at r
  exact r

def input : Variable Accept.scope Kind.num := GraphKit.after Accept.params .here

def reduced : Assumptions Accept.scope :=
  read Accept.matrix (three top (name input) (name input)) ::
    Accept.step (Accept.step start Accept.v) (Accept.push Accept.v)

theorem branch_eq : Accept.branch = reduced :=
  congrArg (fun p => p :: Accept.step (Accept.step start Accept.v) (Accept.push Accept.v))
    (matrix_read (Accept.push (Accept.push Accept.v)))

theorem reject (h : Deduction reduced Accept.certificate (2^254) (2^254-4)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) := by
  rw [branch_eq]
  exact h

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRejectBranch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRejectLimit
section




/-! # A single numerical representative for the rejection limit

Opening the certificate at a fresh numerical variable gives the query
with that variable as its limit and the original input in both remaining
positions. The unused raw answer needs no numerical representative. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish CodeInduction.ForcedFinish.Link
open Source.Forcing.Realize.Critical
open Source (Deduction)
open Line (read)
open SetArithmetic (three)

open Proof
open private Q5Bounds.Frontend.Uniform.atOutput from Hub.MatrixEvalTable

open private Accept.price from Hub.CodeLinkUnary
open private Positive.tokenRank from Hub.CodePositiveNames

def opened := Positive.bind reduced .here

def query : Form (.num :: Accept.scope) :=
  Root.queried (number .here) (number (.there input)) MatrixEval.reject

private theorem direct (t : Uniform.Table) :
    ((Q5Bounds.Frontend.Uniform.atOutput (Uniform.atInput t) Uniform.input).substituteFree
      (VariableSubstitution.weakenBound (σ := language) Kind.num Accept.σ)).openBoundTop (σ:=language) Kind.num =
    t.substituteMapped (Root.inputs (number .here) (number (.there input)))
      VariableSubstitution.empty := by
  simp only [Q5Bounds.Frontend.Uniform.atOutput,Uniform.atInput,Formula.substituteFree,
    Formula.openBoundTop,Formula.substitute,Substitution.free_map]
  erw [Formula.substituteMapped_comp,Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  erw [Root.under]
  congr 1
  funext i v
  cases v with
  | here => rfl
  | there i =>
    cases i with
    | here => rfl
    | there j =>
      cases j with
      | here => rfl
      | there i => cases i

theorem shape : query.existsFreeTop (σ:=language) Kind.num = Accept.certificate := by
  have e : (CodeChecks.searchIn MatrixEval.reject Accept.σ).openBoundTop (σ:=language) Kind.num = query :=
    direct (Uniform.table MatrixEval.reject)
  rw [← e,Formula.existsFreeTop_openBoundTop]
  rfl

private theorem select {F : Ctx} {Γ : Assumptions F} {k d e : Nat}
    {u : Variable F Kind.raw} {p : Form (.num :: F)} (room : 64 ≤ k) (rank : formulaRank p ≤ 43)
    (h : Deduction Γ (Positive.represents u) k d) (b : Deduction (Positive.bind Γ u) p k e) :
    Deduction Γ (p.existsFreeTop Kind.num) k (max d (e+4)+1) := by
  obtain ⟨t,r,a⟩ := b
  have w : Deduction (Positive.bind Γ u)
      ((p.existsFreeTop Kind.num : Form F).weakenFree Kind.num) k (e+1) :=
    ⟨t.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  apply (Deduction.exE (b:=Positive.token u) (q:=p.existsFreeTop Kind.num) h w).enlarge _ le_rfl
  have m := Positive.tokenRank u
  rw [formulaRank_ex]
  change max k (max k (max _ (max 0 _ + 1) + 4)) ≤ k
  omega

theorem assemble
    (h : Deduction Accept.branch (Positive.represents .here) (2^254) (2^254-10))
    (test : Deduction opened query (2^254) (2^254-10)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) := by
  have rank := Accept.price
  rw [← shape,formulaRank,formulaRank_ex] at rank
  have small : formulaRank query ≤ 43 := by omega
  rw [branch_eq] at h
  apply reject
  rw [← shape]
  exact (select (by decide) small h test).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRejectLimit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeReject
section



/-! # Rejection calibration from the conversion at one numerical limit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish CodeInduction.ForcedFinish.Link
open Source.Forcing.Realize.Critical
open Source (Deduction)
open Line (read)
open SetArithmetic (three)

open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical.Local (substAmbient)
open private Line.Gen.wk from Hub.CodeForcedFinish
open private Numeric.shift from Hub.CodeChild
open private Positive.tokenRank from Hub.CodePositiveNames

abbrev scope : Ctx := .num :: Accept.scope
abbrev limit : Raw scope := .fvar (.there .here)
abbrev original : Variable scope Kind.num := .there input

private theorem shiftRead {F : Ctx} {n : Nat} (p : HF.Formula n) (ρ : Fin n → Raw F) :
    (read p ρ).weakenFree Kind.num =
      read p ((fun x : Raw F => x.weakenFree Kind.num) ∘ ρ) := by
  rw [Line.read_ambient,Line.read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.num :: F)
    (VariableRenaming.weaken Kind.num) (ρ i)

theorem raw : Deduction opened
    (read Accept.matrix (three limit (name original) (name original))) 0 0 := by
  have h : Deduction opened
      ((read Accept.matrix (three top (name input) (name input))).weakenFree Kind.num) 0 0 :=
    .hyp (.there .here)
  rw [shiftRead,SetArithmetic.three_map] at h
  exact h

theorem originalGuard : Deduction opened (guard (name original)) 0 0 := by
  let r : Ref (Accept.step start Accept.v) (guard (name (.there Accept.input))) :=
    .there (.there (Numeric.shift .raw Accept.valid))
  let s : Ref reduced (guard (name input)) := .there (.there (.there (Numeric.shift .raw r)))
  exact .hyp (.there (Numeric.shift .num s))

theorem limitGuard : Deduction opened (guard limit) 0 0 := .hyp (.there (.there (.there .here)))

theorem representative :
    Deduction opened (guard (name .here)) 32 3 ∧
    Deduction opened (nameEquality limit (name .here)) 32 3 := by
  have h : Deduction opened (Positive.token (F:=Accept.scope) .here) 0 0 := .hyp .here
  have r := Positive.tokenRank (F:=Accept.scope) .here
  unfold Positive.token at h r
  exact ⟨h.left.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide),
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

theorem ofCoverage (h : Deduction start (Positive.coverage base) (2^253) (2^253))
    (test : Deduction opened query (2^254) (2^254-10)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) :=
  assemble (Positive.rejectLimit h) test

end Q5Bounds.Frontend.SetProof.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePositiveMatrix
section





/-! # One conversion rule for both open verifier matrices

The last argument is always the original numeral. The limit and output
are represented by guarded numerals. On rejection the output register
can use the input itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Line (read)
open SetArithmetic (three)
open private Line.check_cost from Hub.CodeRootPairOrder

namespace GroundMatrix

variable {F : Ctx} {Γ : Assumptions F}

structure Slot (Γ : Assumptions F) (x : Raw F) (i : Variable F Kind.num) : Prop where
  raw : Deduction Γ (guard x) 32 3
  numeric : Deduction Γ (guard (name i)) 32 3
  matchName : x = name i ∨ Deduction Γ (nameEquality x (name i)) 32 3

theorem Slot.direct {i : Variable F Kind.num}
    (h : Deduction Γ (guard (name i)) 0 0) : Slot Γ (name i) i :=
  ⟨h.enlarge (by decide) (by decide), h.enlarge (by decide) (by decide), .inl rfl⟩

theorem Slot.via {x : Raw F} {i : Variable F Kind.num}
    (g : Deduction Γ (guard x) 0 0)
    (h : Deduction Γ (guard (name i)) 32 3 ∧
      Deduction Γ (nameEquality x (name i)) 32 3) : Slot Γ x i :=
  ⟨g.enlarge (by decide) (by decide), h.1, .inr h.2⟩

def test (p : MatrixEval.P) (l n z : Variable F Kind.num) : Form F :=
  CodeReadout.plug (Uniform.table p) (CodeReadout.args (number l) (number n) (number z))

/-- The ambient context extends the verifier input, so all its laws
remain available. The proof transforms a matrix at three open slots.
There are no search quantifiers in its input or output. -/
def Rule : Prop :=
  ∀ (B : Ctx) (extra : Assumptions (B ++ base)), B.length ≤ 15 → extra.length ≤ 13 →
    ∀ (p : MatrixEval.P), Line.ScreenDepth.cost p ≤ 2^240 → Uniform.testDepth p ≤ 42 →
    ∀ (x y : Raw (B ++ base)) (l n z : Variable (B ++ base) Kind.num),
      let Δ := extra ++ Telescope.extend start B
      Slot Δ x l → Slot Δ y n → Deduction Δ (guard (name z)) 0 0 →
      Deduction Δ (read (Search.matrix p) (three x y (name z))) 0 0 →
      Deduction Δ (test p l n z) (2^254) (2^254-10)

private abbrev yes : Ctx := .num :: .num :: .raw :: .raw :: fields
private abbrev no : Ctx := [.num,.raw,.raw]

theorem Rule.positive (r : Rule) : Deduction Positive.matched
    (ReturnCheck.test Positive.request) (2^256) (2^255) := by
  have u := r yes (Positive.matched.take 13) (by decide) (by decide)
    MatrixEval.check Line.check_cost (Uniform.depth_check.le.trans (by decide))
    Positive.rawLimit Positive.rawOutput .here ReturnCheck.output Positive.original
    (.via Positive.rawLimitGuard Positive.limitRep)
    (.via Positive.rawOutputGuard Positive.outputRep) Positive.originalGuard Positive.raw
  exact u.enlarge (show 2^254 ≤ 2^256 by decide) (show 2^254-10 ≤ 2^255 by decide)

theorem Rule.negative (r : Rule) :
    Deduction Rejection.opened Rejection.query (2^254) (2^254-10) :=
  r no (Rejection.opened.take 6) (by decide) (by decide)
    MatrixEval.reject Line.ScreenDepth.total MatrixEval.reject_depth.le
    Rejection.limit (name Rejection.original) .here Rejection.original Rejection.original
    (.via Rejection.limitGuard Rejection.representative)
    (.direct Rejection.originalGuard) Rejection.originalGuard Rejection.raw

end GroundMatrix

theorem Calibration.fromOmega
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384)
    (h : Deduction start (Positive.omegaSet base) (2^253) (2^253-1))
    (r : GroundMatrix.Rule) : Calibration := by
  have c := Positive.coverFromOmega h
  exact ⟨transfer,Rejection.ofCoverage c r.negative,(Positive.ofCoverage c r.positive).positive⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePositiveMatrix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
section




/-! # Extensionality and equality at arbitrary hereditary terms

Build the two columns of matching children once, before opening
the verifier matrix. All five closed laws then move to larger
scopes using one lift per binder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Equality
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open ForcedFinish
open Line (read)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open CodeInduction.Quot
open Link.Accept.Natural (same)
open private CodeInduction.Quot.columns CodeInduction.Quot.Input.introAll
  from Hub.CodeRankDown

abbrev extF := PureZFCore.sentence .extensionality

section
open CodeInduction.Quot.Input (add pairsAdd)
private abbrev scope := .raw :: .raw :: base
private abbrev x : CodeInduction.Quot.R scope := .there .here
private abbrev y : CodeInduction.Quot.R scope := .here
private abbrev inside := same (nm x) (nm y) :: add (add start)

private theorem atNames : Deduction inside (nameEquality (nm x) (nm y)) 16000 14012 := by
  have p : Compose.Pairs inside 131 := (pairsAdd (pairsAdd Positive.NumeralSet.pairsStart)).weaken _
  have diag := Diagonal.reflexive .here (by decide) (by decide +kernel)
    ((Compose.liftPairs .raw p).enlarge le_rfl (by decide))
  obtain ⟨l,r⟩ := CodeInduction.Quot.columns (Γ:=inside) (x:=x) (y:=y) (by decide)
    (by decide +kernel) ((Deduction.hyp (.there (.there .here))).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    ((Deduction.hyp (.there .here)).enlarge (show 0 ≤ 16000 by decide) le_rfl) diag
    ((Deduction.hyp .here).enlarge (show 0 ≤ 16000 by decide) le_rfl)
  have m := Merge.byColumns x y (p.enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
  rw [Move.eqAt]
  exact ((m.mp l).mp r).enlarge (by decide) (by decide)

theorem extensionality : Deduction start (read extF Fin.elim0) 16000 14017 := by
  rw [Line.read_ambient]
  have t := CodeInduction.Quot.Input.introAll
    (CodeInduction.Quot.Input.introAll atNames.intro)
  exact t.enlarge (by decide +kernel) le_rfl

end

structure Laws (Γ : Assumptions F) (k d : Nat) : Prop where
  room : 16000 ≤ k
  refl : Deduction Γ (read Order.eqRefl Fin.elim0) k d
  symm : Deduction Γ (read Order.eqSymm Fin.elim0) k d
  trans : Deduction Γ (read Order.eqTrans Fin.elim0) k d
  mem : Deduction Γ (read Order.eqMem Fin.elim0) k d
  ext : Deduction Γ (read extF Fin.elim0) k d

theorem startLaws : Laws start 16000 14150 :=
  ⟨le_rfl,Order.Input.eqReflAtSetup,Order.Input.eqSymmAtSetup,
    Order.Input.eqTransAtSetup,Order.Input.eqMemAtSetup,
    extensionality.enlarge le_rfl (by decide)⟩

private theorem liftClosed (s : Kind) {p : HF.Formula 0}
    (h : Deduction Γ (read p Fin.elim0) k d) :
    Deduction (liftHyps s Γ) (read p Fin.elim0) k (d+1) := by
  have a := h.lift s
  rw [Line.read_ambient,Link.Accept.Natural.shift] at a
  rw [Line.read_ambient]
  have e : (fun i : Fin 0 => (Fin.elim0 i : Raw F).weakenFree s) =
      (Fin.elim0 : Fin 0 → Raw (s :: F)) := funext (fun i => i.elim0)
  rw [e] at a
  exact a

theorem Laws.lift (h : Laws Γ k d) (s : Kind) : Laws (liftHyps s Γ) k (d+1) :=
  ⟨h.room,liftClosed s h.refl,liftClosed s h.symm,liftClosed s h.trans,
    liftClosed s h.mem,liftClosed s h.ext⟩

theorem Laws.weaken (h : Laws Γ k d) (p : Form F) : Laws (p :: Γ) k (d+1) :=
  ⟨h.room,h.refl.weaken p,h.symm.weaken p,h.trans.weaken p,h.mem.weaken p,h.ext.weaken p⟩

theorem Laws.enlarge {r e : Nat} (h : Laws Γ k d) (kr : k ≤ r) (de : d ≤ e) : Laws Γ r e :=
  ⟨h.room.trans kr,h.refl.enlarge kr de,h.symm.enlarge kr de,h.trans.enlarge kr de,
    h.mem.enlarge kr de,h.ext.enlarge kr de⟩

private theorem atExtension (B : Ctx) :
    Laws (Telescope.extend start B) 16000 (14150+B.length) := by
  induction B with
  | nil => exact startLaws
  | cons s B ih => exact ih.lift s

private theorem atPrefix (h : Laws Γ k d) (extra : Assumptions F) :
    Laws (extra ++ Γ) k (d+extra.length) := by
  induction extra with
  | nil => exact h
  | cons p _ ih => exact ih.weaken p

theorem inBranch (B : Ctx) (extra : Assumptions (B ++ base)) (small : B.length ≤ 15)
    (short : extra.length ≤ 13) :
    Laws (extra ++ Telescope.extend start B) 16000 14178 :=
  (atPrefix (atExtension B) extra).enlarge le_rfl (by omega)

private theorem specialize {n : Nat} {p : HF.Formula (n+1)} {ρ : Fin n → Raw F}
    {x : Raw F} {e : Nat} (h : Laws Γ k d) (small : GraphKit.depth (.all p) ≤ 256)
    (u : Deduction Γ (read (.all p) ρ) k e) (v : Deduction Γ (guard x) k d) :
    Deduction Γ (read p (Fin.cases x ρ)) k (max e d + 2) :=
  Line.CheckChild.applyAll (by have := h.room; omega) u v

variable {x y z w : Raw F}

theorem Laws.identity (h : Laws Γ k d) (a : Deduction Γ (guard x) k d) :
    Deduction Γ (nameEquality x x) k (d+2) := by
  have u := specialize h (by decide) h.refl a
  rw [Line.read_ambient] at u
  exact u.enlarge le_rfl (by omega)

theorem Laws.reverse (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d) :
    Deduction Γ ((nameEquality x y).imp (nameEquality y x)) k (d+4) := by
  have u := specialize h (by decide) h.symm a
  have v := specialize h (by decide) u b
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by omega)

theorem Laws.chain (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d)
    (c : Deduction Γ (guard z) k d) :
    Deduction Γ ((nameEquality x y).imp ((nameEquality y z).imp (nameEquality x z))) k (d+6) := by
  have u := specialize h (by decide) h.trans a
  have v := specialize h (by decide) u b
  have t := specialize h (by decide) v c
  rw [Line.read_ambient] at t
  exact t.enlarge le_rfl (by omega)

theorem Laws.changeMember (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d)
    (c : Deduction Γ (guard z) k d) (e : Deduction Γ (guard w) k d) :
    Deduction Γ ((nameEquality x y).imp ((nameEquality z w).imp
      ((quotientMember x z).imp (quotientMember y w)))) k (d+8) := by
  have u := specialize h (by decide) h.mem a
  have v := specialize h (by decide) u b
  have t := specialize h (by decide) v c
  have s := specialize h (by decide) t e
  rw [Line.read_ambient] at s
  exact s.enlarge le_rfl (by omega)

theorem Laws.extensional (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d) :
    Deduction Γ ((same x y).imp (nameEquality x y)) k (d+4) := by
  have u := specialize h (by decide) h.ext a
  have v := specialize h (by decide) u b
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by omega)

theorem Laws.matched (h : Laws Γ k d) (low : 3 ≤ d) {i : Variable F Kind.num}
    (s : Slot Γ x i) : Deduction Γ (nameEquality x (name i)) k (d+2) := by
  have enough : 32 ≤ k := (by decide : 32 ≤ 16000).trans h.room
  rcases s.matchName with rfl | e
  · exact h.identity (s.numeric.enlarge enough low)
  · exact e.enlarge enough (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Equality
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
