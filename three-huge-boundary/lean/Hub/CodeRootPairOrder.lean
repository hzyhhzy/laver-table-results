import Q5Bounds.Q5.Lower.Frontend.CodeRootChoose
import Hub.CodeSetBlock
import Hub.CodeSafeRow
import Hub.CodeForcedFinish
import Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
import Hub.CodeChild
import Hub.ContextProof
import Hub.Bundle

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder
section


/-! # The order comparison on the second half of a square shell

All order reasoning here generates numerical proofs in the frontend.
The induction that rules out a positive increment returning to its
starting point has just one free numerical parameter.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open private Eqn sym trans liftLeft liftSucc succAdd addSucc assoc inst seq1 seq2 seq3 S Z U V
  from Hub.CodeSetBlock

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

private theorem conflict {p : Form F} (hp : formulaRank p = 0)
    (h : Deduction Γ p 16 d) (g : Deduction Γ p.neg 16 e) :
    Deduction Γ .falsum 16 (max d e + 2) := by
  obtain ⟨a,ar,ah⟩ := h
  obtain ⟨b,br,bh⟩ := g
  refine ⟨.contradiction a b,?_,?_⟩
  · rw [rank_contradiction]
    exact max_le br (max_le ar (by simp only [formulaRank,hp]; decide))
  · rw [height_contradiction]
    omega

private theorem refute {p : Form F} (hp : formulaRank p = 0)
    (h : Deduction (p :: Γ) .falsum 16 d) :
    Deduction Γ p.neg 16 (d + 2) := by
  obtain ⟨a,ar,ah⟩ := h
  refine ⟨.notI a,?_,?_⟩
  · simp only [notI,rank,formulaRank,hp]
    omega
  · simp only [notI,height]; omega

private theorem nonzero (x : Num F) :
    Deduction Γ (Formula.equal (succ x) zero).neg 16 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .nonzero)
  have a : Deduction Γ (.forallE .num (.neg (.equal (S U) Z))) 3 0 := by
    cases F <;> exact ⟨p,le_rfl,le_rfl⟩
  exact (a.allEBound x).enlarge (show 4 ≤ 16 by decide) le_rfl

private theorem cancel (h : Eqn Γ (succ x) (succ y) d) :
    Eqn Γ x y (max d 2 + 1) := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .injective)
  have a : Deduction Γ (.forallE .num (.forallE .num
      ((Formula.equal (S V) (S U)).imp (.equal V U)))) 6 0 := by
    cases F <;> exact ⟨p,le_rfl,le_rfl⟩
  let t := x.weakenBound Kind.num
  have b : Deduction Γ (.forallE .num ((Formula.equal (S t) (S U)).imp
      (.equal t U))) 7 1 := a.allEBound x
  have c : Deduction Γ ((Formula.equal (succ x) (succ y)).imp (.equal x y)) 16 2 := by
    have g : Deduction Γ ((Formula.equal (succ (t.instantiateTop y)) (succ y)).imp
        (.equal (t.instantiateTop y) y)) 16 2 :=
      (b.allEBound y).enlarge (show 7 ≤ 16 by decide) le_rfl
    simpa [t] using! g
  exact c.mp h

private def fixed (x y : Num F) := Formula.equal (succ (plus x y)) x

private theorem noNext (x y : Num F) :
    Deduction [(fixed x y).neg] (fixed (succ x) y).neg 16 40 := by
  let Δ := [fixed (succ x) y, (fixed x y).neg]
  have h : Eqn Δ (succ (plus (succ x) y)) (succ x) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have g : Deduction Δ (fixed x y).neg 16 0 :=
    (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have r : Eqn Δ (succ (plus x y)) x 30 :=
    (trans (sym (succAdd x y)) (cancel h)).enlarge le_rfl
      (by simp only [Δ,List.length_cons,List.length_nil]; decide)
  exact (refute rfl (conflict rfl r g)).enlarge le_rfl (by decide)

/-- A positive difference never gives equality, also at nonstandard numbers. -/
theorem notFixed (x y : Num F) :
    Deduction Γ (Formula.equal (succ (plus x y)) x).neg 16 (Γ.length + 52) := by
  let n : Num [.num,.num] := .fvar .here
  let t : Num [.num,.num] := .fvar (.there .here)
  let p := (fixed n t).neg
  have ar : Arithmetic p := rfl
  have a := nonzero (Γ := []) (plus zero (.fvar .here : Num [.num]))
  obtain ⟨u,ur,uh⟩ := a
  obtain ⟨w,wr,wh⟩ := noNext n t
  let s := Proof.paInduction (F := [.num]) (Γ := []) p (by simp) ar u w
  have c : Deduction [] p 16 50 := by
    refine ⟨Proof.allEHere (p := p) (s.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      exact max_le ((rank_paInduction p (by simp) ar u w).trans
        (max_le (max_le ur wr) (show 1 + max 8 (2 * 1 + 6) ≤ 16 by decide)))
        (show 1 + 3 ≤ 16 by decide)
    · erw [height_allEHere,height_lift,height_paInduction,List.length_nil]
      apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
      · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right wh 2)
          (Nat.add_le_add_right uh 1)).trans (by decide))
      · decide
  exact (inst (seq2 x y) c).enlarge le_rfl (by omega)

private theorem loop (w : Num F)
    (first : Eqn Γ (plus x y) z d) (second : Eqn Γ (plus z (succ w)) x 0) :
    Deduction Γ .falsum 16 (max d Γ.length + 64) := by
  have e := trans (liftLeft (succ w) first) second
  have b := trans (liftSucc (sym (assoc x y w))) (trans (sym (addSucc (plus x y) w)) e)
  exact (conflict rfl b (notFixed x (plus y w))).enlarge le_rfl (by omega)

private abbrev v (i : Variable F Kind.num) : Num F := .fvar i

/-- The equation in the upper shell gives the negative comparison
needed to open the second arm of the square pairing formula. -/
theorem noReverseVar (i j k : Variable F Kind.num)
    (a : Deduction Γ (Formula.equal (plus (v i) (v j)) (v k)) 16 d) :
    Deduction Γ (lt (v k) (v i)).neg 16 (max d Γ.length + 80) := by
  let claim := lt (v k) (v i)
  let fresh := Formula.equal
    (plus (v (.there k)) (succ (v .here))) (v (F := .num :: F) (.there i))
  let Δ := fresh :: liftHyps .num (claim :: Γ)
  have eq : Eqn Δ (plus (v (.there k)) (succ (v .here))) (v (.there i)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have old : Eqn Δ (plus (v (.there i)) (v (.there j))) (v (.there k)) (d+3) :=
    ((a.weaken claim).lift .num).weaken fresh
  obtain ⟨bad,br,bh⟩ := loop (v .here) old eq
  let intro : Proof (claim :: Γ) (lt (v k) (v i)) := .hyp .here
  have impossible : Deduction (claim :: Γ) .falsum 16 (max d Γ.length + 78) := by
    refine ⟨intro.exEBound (q := .falsum) bad,?_,?_⟩
    · erw [rank_exEBound]; change max 0 (max bad.rank 5) ≤ 16; omega
    · erw [height_exEBound]
      change max 0 (bad.height+3) + 1 ≤ _
      apply Nat.succ_le_succ
      apply max_le (Nat.zero_le _)
      exact (Nat.add_le_add_right bh 3).trans (by
        simp only [Δ,List.length_cons,liftHyps,List.length_map]
        omega)
  exact refute rfl impossible

theorem noReverse (a : Deduction Γ (Formula.equal (plus x y) z) 16 d) :
    Deduction Γ (lt z x).neg 16 (max d (Γ.length + 84) + 1) := by
  let i : Variable [.num,.num,.num] Kind.num := .here
  let j : Variable [.num,.num,.num] Kind.num := .there .here
  let k : Variable [.num,.num,.num] Kind.num := .there (.there .here)
  let q := Formula.equal (plus (v i) (v j)) (v k)
  have e : Deduction [q] (lt (v k) (v i)).neg 16 81 :=
    noReverseVar i j k ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  have b : Deduction Γ ((Formula.equal (plus x y) z).imp (lt z x).neg) 16 (83+Γ.length) := by
    have r := inst (Γ := Γ) (seq3 x y z) (p := q.imp (lt (v k) (v i)).neg) e.intro
    simpa [q,i,j,k,v,seq3,seq2,seq1,lt,plus,VariableSubstitution.cons,
      Formula.substituteFree,Substitution.free_map,Formula.substitute,Formula.substituteMapped,
      FirstOrder.Term.substituteMapped,Arguments.substituteMapped,VariableSubstitution.weakenBound]
      using! r
  exact (b.mp a).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCalibrate
section



/-! # Hereditary numerals at readout

A literal member of ν(n+1) has the form ν(m) with m < n+1. Cancelling
one successor gives m ≤ n, so downward closure at the input supplies
its guard. The only use of induction on names is in downward closure.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

namespace Calibrate
open Root (Num succ plus zero)
open private Q5Bounds.Frontend.CodeInduction.Root.Eqn
  Q5Bounds.Frontend.CodeInduction.Root.trans
  Q5Bounds.Frontend.CodeInduction.Root.sym
  Q5Bounds.Frontend.CodeInduction.Root.addSucc from Hub.CodeSetBlock

open private Q5Bounds.Frontend.CodeInduction.Root.leOfAdd from Hub.CodeSetBlock
open Q5Bounds.Frontend.CodeInduction.Root (Eqn trans sym addSucc cancel conflict nonzero leOfAdd)

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

private theorem strip (i : Variable F Kind.num) (t y : Num F)
    (h : Ref Γ (.equal (plus (number i) (succ t)) y)) :
    Eqn Γ (succ (plus (number i) t)) y 6 := by
  have a : Eqn Γ (plus (number i) (succ t)) y 0 := (Deduction.hyp h).enlarge (by decide) le_rfl
  exact (trans (sym (addSucc _ _)) a).enlarge le_rfl (by decide)

private theorem upTo (i j : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) (succ (number j))) 4 1) :
    Deduction Γ (Numeric.upTo i j) 16 (Γ.length + 40) := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) (succ (number (.there j)))
  let Δ := p :: liftHyps .num Γ
  have a := strip (Γ:=Δ) (.there i) top (succ (number (.there j))) .here
  have b := leOfAdd (.there i) (.there j) top (cancel a)
  apply (Deduction.exE (b:=p) (q:=Numeric.upTo i j) h b).enlarge
  · change 16 ≤ 16; decide
  · simp only [Δ,liftHyps,List.length_cons,List.length_map]
    omega

private theorem empty (i : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) zero) 4 1) :
    Deduction Γ (guard (name i)) 16 14 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) zero
  let Δ := p :: liftHyps .num Γ
  have a := strip (Γ:=Δ) (.there i) top zero .here
  have b := conflict rfl a (nonzero _)
  obtain ⟨u,r,s⟩ := b
  have c : Deduction Δ (guard (name (.there i))) 16 9 := by
    refine ⟨u.falseE,?_,?_⟩
    · change max u.rank 13 ≤ 16; omega
    · change max u.height 0 + 1 ≤ 9
      omega
  apply (Deduction.exE (b:=p) (q:=guard (name i)) h c).enlarge
  · change 16 ≤ 16; decide
  · decide

open private Q5Bounds.Frontend.CodeInduction.Numeric.shift
  from Hub.CodeChild

/-- Specialise the numeral axiom before choosing a representative for
the arbitrary member. -/
private def edge (n : Num F) : Form (.raw::F) :=
  member top (nu (n.weakenFree Kind.raw))

private abbrev fiber (n : Num F) : Form (.num::.raw::F) :=
  (Formula.equal (.fvar (.there .here)) (name .here)).conj
    (numLess top ((n.weakenFree Kind.raw).weakenFree Kind.num))

private abbrev inner (Γ : Assumptions F) (n : Num F) :=
  fiber n :: liftHyps .num (edge n :: liftHyps .raw Γ)

private def point : Option (Variable F Kind.num) → Num F
  | none => zero
  | some i => succ (number i)

private theorem special (j : Option (Variable F Kind.num)) (f : Ref Γ (numeralLaw F))
    (u : Variable F Kind.raw) :
    Deduction Γ ((member (.fvar u) (nu (point j))).iff
      (numeralMembers (.fvar u) (point j))) 7 2 := by
  cases j with
  | none => exact ((Deduction.hyp f).allEBound (.fvar u)).allEBound zero
  | some i => exact ((Deduction.hyp f).allEBound (.fvar u)).allEBound (succ (number i))

private theorem forward {p q : Form F} (s : Deduction Γ (p.iff q) 7 2)
    (h : Ref Γ p) (hp : formulaRank p = 0) (hq : formulaRank q = 0) : Deduction Γ q 7 4 := by
  obtain ⟨w,wr,wh⟩ := s
  refine ⟨w.forward.mp (.hyp h),?_,?_⟩
  · simp only [Proof.rank,rank_forward,formulaRank,hp,hq]
    omega
  · simp only [Proof.height,height_forward]
    omega

private theorem child (n : Num F) (j : Option (Variable F Kind.num)) (e : n = point j) (N : Ref Γ (numeralLaw F))
    (a : Deduction (inner Γ n) (guard (name .here)) (2*F.length + 160)
       (2*F.length + Γ.length + 160)) :
    Deduction (edge n :: liftHyps .raw Γ) (guard top) (2*F.length+160)
      (2*F.length + Γ.length+170) := by
  let E := edge n :: liftHyps .raw Γ
  have f : Ref E (numeralLaw _) := .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift _ N)
  have s : Deduction E ((edge n).iff (numeralMembers top (n.weakenFree Kind.raw))) 7 2 :=
    by
      subst n
      cases j with
      | none => exact special none f .here
      | some i => exact special (some (.there i)) f .here
  have hit : Deduction E ((fiber n).existsFreeTop Kind.num) 7 4 := forward s .here rfl rfl
  have i : Deduction (inner Γ n) (fiber n) 0 0 := .hyp .here
  let t : Raw (.num::.raw::F) := .fvar (.there .here)
  have rr : Deduction (inner Γ n) (.equal t t) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction (inner Γ n) (.equal (name .here) t) 4 3 :=
    i.left.eqSubstBound (.equal (.bvar .here) (.fvar (.there .here))) rr
  have h := e.eqSubstBound (H _).abstractFreeTop a
  apply (Deduction.exE (b:=fiber n) (q:=guard top) hit h).enlarge
  · change max 7 (max (max (2*F.length+160) (max 4 15)) 16) ≤ _
    omega
  · omega

private theorem assemble (n : Num F) (j : Option (Variable F Kind.num)) (e : n = point j) (N : Ref Γ (numeralLaw F))
    (a : Deduction (inner Γ n) (guard (name .here)) (2*F.length + 160)
       (2*F.length + Γ.length + 160)) :
    Deduction Γ (guard (nu n)) (2*F.length+160) (2*F.length+Γ.length+180) := by
  have m := Deduction.allI (Deduction.intro (child n j e N a))
  have p := Deduction.allI (Deduction.intro (makeGuard_cost (Γ:=Γ)))
  have use : Deduction Γ (((children (H F)).imp (H F)).instantiateFreeTop (nu n)) 32 27 := by
    apply (Deduction.allE (b:=(children (H F)).imp (H F)) p (nu n)).enlarge
    · simp only [formulaRank,rank_children,H,rank_guard]; decide
    · decide
  have step : Deduction Γ ((children (H F)).instantiateFreeTop (nu n))
      (2*F.length + 160) (2*F.length + Γ.length + 172) := by
    have hm := m.enlarge (show max (max (2*F.length+160) 13) 15 ≤ 2*F.length+160 by omega) le_rfl
    have eq : (children (H F)).instantiateFreeTop (nu n) = ((edge n).imp (guard top)).forallFreeTop Kind.raw := by rw [e]; cases j <;> rfl
    rw [eq]; exact hm
  have eq : (H F).instantiateFreeTop (nu n) = guard (nu n) := by rw [e]; cases j <;> rfl
  rw [← eq]
  apply (Deduction.mp (p:=(children (H F)).instantiateFreeTop (nu n))
      (q:=(H F).instantiateFreeTop (nu n)) use step).enlarge
  · omega
  · omega

/-- The empty numeral has no possible counterexample to progress. -/
theorem guard_zero (N : Ref Γ (numeralLaw F)) :
    Deduction Γ (guard (nu zero)) (2*F.length+160) (2*F.length+Γ.length+180) := by
  apply assemble zero none rfl N
  have p : Deduction (inner Γ zero) (fiber zero) 0 0 := .hyp .here
  have lo : Deduction (inner Γ zero) (numLess (number .here) zero) 4 1 :=
    p.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  exact (empty .here lo).enlarge (by omega) (by omega)

/-- An arbitrary guarded numerical variable can be used one step further.
Neither its value nor a standardness hypothesis enters the proof. -/
theorem guard_succ (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (g : Ref Γ (guard (name i))) :
    Deduction Γ (guard (nu (succ (number i)))) (2*F.length+160) (2*F.length+Γ.length+180) := by
  apply assemble _ (some i) rfl N
  let n := succ (number i)
  let E := inner Γ n
  have N' : Ref E (numeralLaw _) :=
    .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .num
      (.there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .raw N)))
  have g' : Ref E (guard (name (.there (.there i)))) :=
    .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .num
      (.there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .raw g)))
  have p : Deduction E (fiber n) 0 0 := .hyp .here
  have lo : Deduction E (numLess (number .here) (succ (number (.there (.there i))))) 4 1 :=
    p.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  apply (Numeric.guardedRoot .here (.there (.there i)) N' g' (upTo _ _ lo)).enlarge
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons, E, inner, liftHyps, List.length_map]; omega

end Calibrate
end Q5Bounds.Frontend.CodeInduction
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCalibrate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceRead
section



noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic

open SetArithmetic (rename)

def positive : HF.Formula 8 :=
  rename (fun _ => 1) (searchF MatrixEval.check)

def readout : HF.Formula 8 := .imp response positive

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceVerify
section


/-! # Opening a rank certificate in the actual verifier context -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Q5Bounds.Choice.SetForcing
open Line (read)
open Line.Ground (atNames Live onNames rotate inductionF progressiveF invariantF)
open SetArithmetic (two)
open private condRank from Hub.CodeForcedFinish

variable {k d : Nat} {F : Ctx} {Γ : Assumptions F}

private def named (N i : Raw F) : Form F :=
  (guard i).conj (read (.mem 0 1) (two i N))

def fixed : Fin 9 → Raw Env := fun j => field ⟨j.val,by omega⟩

/-- The three arguments used at specialisation, the single instance
of set induction, and the links between the names and the input. -/
def certificate (B : HF.Formula 1) (links : Form Env) : Form Env :=
  (named (field 3) (field 8)).conj <| (named (field 3) (field 9)).conj <|
    (named (field 3) (field 10)).conj <|
      (atNames (inductionF (invariantF B)) fixed).conj links

def step (B : HF.Formula 1) := atNames (progressiveF (invariantF B)) fixed

private structure Fact (Γ : Assumptions F) (p : Form F) (k d : Nat) : Prop where
  proof : Deduction Γ p k d
  rank : formulaRank p + 2 ≤ k

private theorem Fact.parts {p q : Form F} (a : Fact Γ (p.conj q) k d) :
    Fact Γ p k (d+1) ∧ Fact Γ q k (d+1) := by
  have h := a.rank
  rw [formulaRank] at h
  exact ⟨⟨a.proof.left.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩,
    ⟨a.proof.right.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩⟩

private theorem usable {N i : Raw F} {e : Nat} (a : Fact Γ (named N i) k d)
    (lo : d+1 ≤ e) : Live Γ N i k e :=
  ⟨a.parts.1.proof.enlarge le_rfl lo,a.parts.2.proof.enlarge le_rfl lo⟩

private theorem align :
    (Line.Ground.insert (Line.Ground.insert (Line.Ground.insert fixed (field 8))
      (field 9)) (field 10) ∘ onNames rotate) = η := by
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

theorem verify (B : HF.Formula 1) (links : Form Env)
    (cap : 520 ≤ k) (room : Line.Ground.allCost B ≤ k)
    (rank : formulaRank (certificate B links) + 2 ≤ k)
    (check : Deduction (localΓ B (certificate B links)) (step B) k (k+d)) :
    Deduction (localΓ B (certificate B links)) (sound B) k (k+d+14) := by
  have facts : Fact (localΓ B (certificate B links)) (certificate B links) k 0 :=
    ⟨(Deduction.hyp (.there .here)).enlarge (Nat.zero_le _) le_rfl,rank⟩
  obtain ⟨i,t⟩ := facts.parts
  obtain ⟨a,t⟩ := t.parts
  obtain ⟨s,t⟩ := t.parts
  have rule := t.parts.1.proof.enlarge le_rfl (show 4 ≤ k+d by omega)
  have c : Fact (localΓ B (certificate B links)) condition k 0 :=
    ⟨(Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) le_rfl,
      (Nat.add_le_add_right condRank 2).trans (by omega)⟩
  obtain ⟨g,u⟩ := c.parts
  obtain ⟨m,e⟩ := u.parts
  have hit := Line.Ground.closeAt B fixed room rule check
    (g.proof.enlarge le_rfl (by omega)) (m.proof.enlarge le_rfl (by omega))
    (e.proof.enlarge le_rfl (by omega))
    (usable i (by omega)) (usable a (by omega)) (usable s (by omega))
  rw [align] at hit
  exact hit

/-- Eliminate a readout implication stored with the names. The newly
available root truth and the readout refer to the same condition. -/
theorem readLink (B : HF.Formula 1) (ψ : HF.Formula 8) (links : Form Env)
    (cap : 520 ≤ k)
    (rank : formulaRank (certificate B
      ((atNames (.imp Line.Ground.response ψ) η).conj links)) + 2 ≤ k) :
    Deduction (given B (certificate B ((atNames (.imp Line.Ground.response ψ) η).conj links)))
      (atNames ψ η) k 10 := by
  let info := certificate B ((atNames (.imp Line.Ground.response ψ) η).conj links)
  have facts : Fact (given B info) info k 0 :=
    ⟨(Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) le_rfl,rank⟩
  have link := facts.parts.2.parts.2.parts.2.parts.2.parts.1
  have c : Fact (given B info) condition k 0 :=
    ⟨(Deduction.hyp (.there (.there (.there .here)))).enlarge (Nat.zero_le _) le_rfl,
      (Nat.add_le_add_right condRank 2).trans (by omega)⟩
  obtain ⟨g,u⟩ := c.parts
  obtain ⟨m,e⟩ := u.parts
  have hit := Line.Ground.forceMPAt Line.Ground.response ψ η link.proof
    ((Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _))
    (g.proof.enlarge le_rfl (by decide)) (m.proof.enlarge le_rfl (by decide))
    (e.proof.enlarge le_rfl (by decide))
  exact hit.enlarge (max_le le_rfl (le_trans (Nat.le_succ _) link.rank)) le_rfl

private theorem named_rank (N a : Raw F) : formulaRank (named N a) ≤ 18 :=
  max_le (show 11 ≤ 18 by decide) (Line.read_rank (.mem 0 1) (two a N))

theorem certificate_rank {B : HF.Formula 1} {links : Form Env}
    (cap : 520 ≤ k) (room : Line.Ground.allCost B + 1 ≤ k)
    (link : formulaRank links + 2 ≤ k) :
    formulaRank (certificate B links) + 2 ≤ k := by
  have rule : formulaRank (atNames (inductionF (invariantF B)) fixed) + 2 ≤ k := by
    have h := Line.Ground.forceRank (inductionF (invariantF B)) fixed
    rw [Line.Ground.depth_induction,invariantF,GraphKit.depth,GraphKit.depth] at h
    unfold Line.Ground.allCost at room
    exact (Nat.add_le_add_right h 2).trans (by omega)
  have n (i : Fin 11) : formulaRank (named (field 3) (field i)) + 2 ≤ k :=
    (Nat.add_le_add_right (named_rank _ _) 2).trans (by omega)
  have pack (p q : Form Env) (a : formulaRank p + 2 ≤ k) (b : formulaRank q + 2 ≤ k) :
      formulaRank (p.conj q) + 2 ≤ k := by rw [formulaRank]; omega
  exact pack _ _ (n 8) (pack _ _ (n 9) (pack _ _ (n 10) (pack _ _ rule link)))

abbrev laws (links : Form Env) := certificate Line.acceptable links

private theorem covers {B : HF.Formula 1} (h : GraphKit.depth B ≤ 2^250) :
    Line.Ground.allCost B + 1 ≤ 2^256 :=
  le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Line.Ground.depth_line h) 7)) 363) 1)
    (by decide : 363 + 16 * (2^250 + 970 + 7) + 1 ≤ 2^256)
open Source.Forcing.Realize.Critical

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceVerify

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeScreenedCheck
section


/-! # Depth bound for reading the accepted matrix certificate -/
namespace Q5Bounds.Frontend.CodeInduction.Line

open Q5Bounds.Q5.Lower
open private Q5Bounds.Frontend.CodeInduction.Line.ScreenDepth.cost_eq
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

private theorem check_cost : ScreenDepth.cost MatrixEval.check ≤ 2^240 := by
  rw [Q5Bounds.Frontend.CodeInduction.Line.ScreenDepth.cost_eq]
  decide +kernel

theorem check_depth : GraphKit.depth (searchF MatrixEval.check) ≤ 2^250 := by
  have h := check_cost
  have a := ScreenDepth.search_depth MatrixEval.check
  omega

end Q5Bounds.Frontend.CodeInduction.Line
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeScreenedCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceApply
section




noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)

open Line.Ground (atNames readout)
open GraphKit (depth depth_rename)

def attached (links : Form Env) := (atNames readout η).conj links

def returned (links : Form Env) :=
  atNames Line.Ground.positive η :: given Line.acceptable (laws (attached links))

private theorem small {φ : HF.Formula 8} (h : depth φ ≤ 2^250+1) :
    formulaRank (atNames φ η) + 2 ≤ 2^256 := by
  apply le_trans (Nat.add_le_add_right (Line.Ground.forceRank φ η) 2)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) _) _)
  decide

theorem price_readout : formulaRank (atNames readout η) + 2 ≤ 2^256 := by
  apply small
  have a : depth Line.satF ≤ 800 := Line.satDepth
  rw [readout,depth,Line.Ground.response,Line.Ground.positive,depth_rename,depth_rename]
  have cap (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+1 :=
    Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1
  exact cap _ _ a Line.check_depth

private theorem spend {F : Ctx} {p q : Form F} {Γ : Assumptions F} {k : Nat}
    (base : 520 ≤ k) (rp : formulaRank p + 2 ≤ k) (rq : formulaRank q ≤ 28)
    (got : Deduction Γ p k 10) (take : Deduction (p :: Γ) q k (k-2)) :
    Deduction Γ q k k := by
  apply (got.cut take).enlarge
  · rw [formulaRank]; omega
  · omega

private theorem pairCap {p q : Form Env} {k : Nat} (a : formulaRank p + 2 ≤ k)
    (b : formulaRank q + 2 ≤ k) : formulaRank (p.conj q) + 2 ≤ k := by
  rw [formulaRank]
  omega

private theorem price_attached {links : Form Env} (h : formulaRank links + 2 ≤ 2^256) :
    formulaRank (attached links) + 2 ≤ 2^256 :=
  pairCap price_readout h

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCalibrateReturn
section



/-! # The input numeral and its successor after all name parameters are bound -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.CodeInduction.Numeric.shift
  from Hub.CodeChild

namespace Calibrate
open Root (zero succ)
variable {F : Ctx} {Γ : Assumptions F}

open ForcedFinish
open Source.Forcing.Realize.Critical.CodeChecks (opened)

private def carryLaw (B : Ctx) (h : Ref Γ (numeralLaw F)) :
    Ref (Telescope.extend Γ B) (numeralLaw _) := by
  induction B with
  | nil => exact h
  | cons s B ih => exact Q5Bounds.Frontend.CodeInduction.Numeric.shift s ih

private def carryGuard (B : Ctx) (i : Variable F Kind.num) (h : Ref Γ (guard (name i))) :
    Ref (Telescope.extend Γ B) (guard (name (GraphKit.after B i))) := by
  induction B with
  | nil => exact h
  | cons s B ih => exact Q5Bounds.Frontend.CodeInduction.Numeric.shift s ih

/-- The two fields below the seven exclusions and the input pair are
still available after opening the names, condition and readout. -/
def inputLaw (links : Form Env) : Ref (returned links) (numeralLaw Env) := by
  let n : Ref opened (numeralLaw _) :=
    .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
  let i : Ref ForcedFinish.start (numeralLaw base) := .there (carryLaw [.num,.num] n)
  exact .there (.there (.there (.there (.there (.there (carryLaw fields i))))))

def inputGuard (links : Form Env) : Ref (returned links) (guard (name z)) := by
  let n : Ref opened (guard (name .here)) :=
    .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
  let i : Ref ForcedFinish.start (guard (name (.there (.there .here)))) := .there (carryGuard [.num,.num] _ n)
  exact .there (.there (.there (.there (.there (.there (carryGuard fields _ i))))))

end Calibrate
end Q5Bounds.Frontend.CodeInduction
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCalibrateReturn

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAnswer
section




namespace Q5Bounds.Frontend.CodeInduction.Answer
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

open Source.Forcing.Realize.Critical

variable {F B : Ctx} {Γ : Assumptions F} {k d : Nat}

theorem afterLift (B : Ctx) (q : Form F) :
    Telescope.lift q B =
      q.substituteFree (VariableSubstitution.of_renaming (GraphKit.after B)) := by
  induction B with
  | nil =>
    change q = q.substituteMapped VariableSubstitution.boundId VariableSubstitution.freeId
    rw [Formula.substituteMapped_id]
  | cons i B ih =>
    rw [Telescope.lift,ih]
    let ρ : Actual F (B ++ F) := VariableSubstitution.of_renaming (GraphKit.after B)
    change (inst q ρ).renameMapped VariableRenaming.id (VariableRenaming.weaken i) = _
    rw [← Formula.substituteMapped_of_renaming (VariableRenaming.weaken i) (inst q ρ)]
    exact inst_subst q ρ (VariableSubstitution.of_renaming (VariableRenaming.weaken i))

theorem answer_rank : formulaRank conclusion ≤ 28 := by
  change max 0 (max 11 (max 0 (formulaRank (Uniform.atInput (Uniform.table MatrixEval.check))))) ≤ 28
  rw [Uniform.rank_atInput]
  exact max_le (by decide) (max_le (by decide) (max_le (by decide) Uniform.check_rank))

end Q5Bounds.Frontend.CodeInduction.Answer
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGuardOutput
section


/-! # Bounding the rank of a telescope of witnesses -/
namespace Q5Bounds.Frontend.CodeInduction.Answer
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem bound (B : Ctx) (p : Form (B ++ F)) (r : formulaRank p ≤ 28) :
    formulaRank (Telescope.witnesses F B p) ≤ 28 := by
  induction B with
  | nil => exact r
  | cons s B ih =>
    apply ih (p.existsFreeTop s)
    have h : sortRank s ≤ 1 := by cases s <;> decide
    rw [formulaRank_ex]; omega
end Q5Bounds.Frontend.CodeInduction.Answer
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGuardOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkBind
section



/-! # Moving one guarded set witness into the raw existential telescope -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}

def quantified (p : Form (.raw :: F)) : Form F :=
  (((guard top).imp (p.imp .falsum)).forallFreeTop Kind.raw).imp .falsum

private theorem oppose {p : Form F} (h : Deduction Γ p k d) (a : Ref Γ p.neg) :
    Deduction Γ .falsum (max k (formulaRank p+8)) (d+2) := by
  obtain ⟨r,u,v⟩ := h
  refine ⟨.contradiction r (.hyp a),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank]; omega
  · simp only [Proof.height_contradiction,Proof.height]; omega

private theorem finish {p q : Form F}
    (x : Deduction (q.neg :: Γ) p k d) :
    Deduction (p.imp .falsum :: Γ) q
      (max k (max (formulaRank p) (formulaRank q)+12)) (d+10) := by
  obtain ⟨r,u,v⟩ := x
  let t : Proof (q.neg :: p.imp .falsum :: Γ) .falsum :=
    .mp (.hyp (.there .here)) (((Proof.intro r).weaken _).weaken _ |>.mp (.hyp .here))
  refine ⟨.byContradiction t,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,t,Proof.rank,formulaRank]
    omega
  · simp only [Proof.byContradiction,Proof.falseE,t,Proof.height]
    omega

private theorem cap_guard (x : Raw F) : formulaRank (guard x) = 11 := rfl

private theorem price {p q : Form (.raw :: F)} {a : Form F}
    (hp : formulaRank p + 20 ≤ k) (hq : formulaRank q + 20 ≤ k) (low : 50 ≤ k)
    (b : Proof (p :: guard top :: liftHyps .raw Γ) q)
    (br : b.rank ≤ k) (bh : b.height ≤ d)
    (u : a = q.existsFreeTop Kind.raw) :
    Deduction (quantified p :: Γ) a k (d+24) := by
  subst a
  let e : Form F := q.existsFreeTop Kind.raw
  let no : Form (.raw :: F) := (e.weakenFree Kind.raw).neg
  have step : Deduction (p :: guard top :: liftHyps .raw Γ) (e.weakenFree Kind.raw) k (d+1) :=
    ⟨b.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  have y := (((step.intro.intro.weaken no).weaken (guard top)).weaken p).mp
      (Deduction.hyp (.there .here)) |>.mp (Deduction.hyp .here)
  have z := oppose y (.there (.there .here))
  have n := Deduction.allI (s := Kind.raw) (Γ := e.neg :: Γ) z.intro.intro
  apply (finish n).enlarge
  · simp only [e,formulaRank_weaken,formulaRank_ex,formulaRank_all,formulaRank,
      Nat.zero_max,cap_guard,show sortRank Kind.raw = 0 from rfl]
    omega
  · simp only [Nat.zero_max]; omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkBind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkScope
section


/-! # Transporting a finite block of hereditary names into the frontend -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open ScopeTransfer (slots)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}

def guardedScope (Γ : Assumptions F) : (n : Nat) → Assumptions (slots n ++ F)
  | 0 => Γ
  | n+1 => guard top :: liftHyps .raw (guardedScope Γ n)

def guardedEx (F : Ctx) : (n : Nat) → Form (slots n ++ F) → Form F
  | 0, p => p
  | n+1, p => guardedEx F n (quantified p)

private theorem guard_rank (x : Raw F) : formulaRank (guard x) = 11 := rfl

private theorem one {p : Form (.raw :: F)} :
    formulaRank (quantified p) ≤ max 12 (formulaRank p) + 8 := by
  simp only [quantified,formulaRank_all,formulaRank,guard_rank]
  omega

theorem moveBlock (n : Nat) (p q : Form (slots n ++ F))
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 + 8*n ≤ k)
    (body : Deduction (p :: guardedScope Γ n) q k d) :
    Deduction (guardedEx F n p :: Γ) (Telescope.witnesses F (slots n) q) k (d+24*n) := by
  induction n generalizing d with
  | zero => exact body.enlarge le_rfl (by omega)
  | succ n ih =>
    change Form (.raw :: (ScopeTransfer.slots n ++ F)) at p q
    change formulaRank p + 20 + 8*(n+1) ≤ k at hp
    change formulaRank q + 20 + 8*(n+1) ≤ k at hq
    obtain ⟨b,br,bh⟩ := body
    have u : Deduction (quantified p :: guardedScope Γ n)
        (q.existsFreeTop Kind.raw) k (d+24) :=
      price (p:=p) (q:=q) (by omega) (by omega) (by omega) b br bh rfl
    have s := one (p:=p)
    apply (ih (quantified p) (q.existsFreeTop Kind.raw) (by omega) (by omega) _ u).enlarge le_rfl
    · omega
    · rw [formulaRank_ex,show sortRank Kind.raw = 0 from rfl]; omega

theorem ranks (n : Nat) (p : Form (ScopeTransfer.slots n ++ F)) :
    formulaRank (guardedEx F n p) ≤ max 12 (formulaRank p) + 8*n ∧
    formulaRank (Telescope.witnesses F (ScopeTransfer.slots n) p) = formulaRank p := by
  induction n with
  | zero => exact ⟨(le_max_right ..).trans (Nat.le_add_right _ _),rfl⟩
  | succ n ih =>
    change Form (.raw :: (ScopeTransfer.slots n ++ F)) at p
    constructor
    · have h := (ih (quantified p)).1
      have s := one (p:=p)
      apply h.trans
      change max 12 (formulaRank (quantified p)) + 8*n ≤ max 12 (formulaRank p) + 8*(n+1)
      omega
    · apply (ih (p.existsFreeTop Kind.raw)).2.trans
      rw [formulaRank_ex, show sortRank Kind.raw = 0 from rfl, Nat.zero_max]
      rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkScope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
section


/-! # Cost of reading set-language conjunctions and existential binders -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d k i j : Nat} {p q u v : Form F}

def both (p q : Form F) := (p.imp (q.imp .falsum)).imp .falsum

structure Convert (p q : Form F) (i : Nat) : Prop where
  lower : formulaRank q ≤ formulaRank p
  upper : formulaRank p ≤ formulaRank q + 8*i
  run : ∀ {Γ : Assumptions F} {k d : Nat}, formulaRank p + 16 ≤ k →
    Deduction Γ p k d → Deduction Γ q k (d+12*i)

namespace Convert
theorem same (p : Form F) : Convert p p 0 :=
  ⟨le_rfl,le_rfl,fun _ a => a⟩

private theorem get (rank : formulaRank (both p q) + 16 ≤ k)
    (a : Deduction Γ (both p q) k d) :
    Deduction Γ p k (d+8) ∧ Deduction Γ q k (d+8) := by
  unfold both at a
  obtain ⟨t,tr,th⟩ := a
  simp only [both,formulaRank] at rank
  constructor
  · refine ⟨.byContradiction ((t.weaken p.neg).mp (.intro (.intro
      (.contradiction (.hyp (.there .here)) (.hyp (.there (.there .here))))))),?_,?_⟩
    · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
      omega
    · simp only [Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
      omega
  · refine ⟨.byContradiction ((t.weaken q.neg).mp (.intro (.intro
      (.contradiction (.hyp .here) (.hyp (.there (.there .here))))))),?_,?_⟩
    · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
      omega
    · simp only [Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
      omega

theorem join (a : Convert p u i) (b : Convert q v j) :
    Convert (both p q) (u.conj v) (i+j+1) := by
  obtain ⟨l,r,h⟩ := a
  obtain ⟨m,s,g⟩ := b
  refine ⟨?_,?_,?_⟩
  · simp only [both,formulaRank]; omega
  · simp only [both,formulaRank]; omega
  · intro Γ k d room src
    obtain ⟨x,y⟩ := get room src
    simp only [both,formulaRank] at room
    exact ((h (by omega) x).andI (g (by omega) y)).enlarge
      (by simp only [formulaRank]; omega) (by omega)

private theorem guardRank (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem binder {a b : Form (.raw :: F)} (c : Convert a b i) :
    Convert (quantified a) (quantified b) (i+1) := by
  obtain ⟨l,r,h⟩ := c
  refine ⟨?_,?_,?_⟩
  · simp only [quantified,formulaRank,formulaRank_all,guardRank]; omega
  · simp only [quantified,formulaRank,formulaRank_all,guardRank]; omega
  · intro Γ k d room src
    simp only [quantified,formulaRank,formulaRank_all,guardRank] at room
    let B : Form (.raw :: F) := (guard top).imp (b.imp .falsum)
    let Δ := B.forallFreeTop Kind.raw :: Γ
    let Θ := a :: guard top :: liftHyps Kind.raw Δ
    obtain ⟨t,tr,th⟩ := h (Γ:=Θ) (k:=k) (d:=0) (by omega)
      ((Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl)
    unfold quantified at src ⊢
    obtain ⟨x,xr,xh⟩ := src
    let z : Proof Θ B := Proof.allEHere (p:=B) (.hyp (.there (.there .here)))
    let n : Proof Δ (((guard top).imp (a.imp .falsum)).forallFreeTop Kind.raw) :=
      .allI (.intro (.intro ((z.mp (.hyp (.there .here))).mp t)))
    refine ⟨.intro ((x.weaken _).mp n),?_,?_⟩
    · simp only [n,z,B,Proof.rank,Proof.rank_allEHere,formulaRank_all,formulaRank,guardRank]
      omega
    · simp only [n,z,Proof.height,Proof.height_allEHere]
      omega

end Convert
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFinish
section


noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Finish
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem unpack {h l v q : Form F}
    (rh : formulaRank h ≤ k) (rl : formulaRank l ≤ k) (rv : formulaRank v ≤ k)
    (rq : formulaRank q ≤ k)
    (body : Deduction (v :: l :: h :: h.conj (l.conj v) :: Γ) q k d) :
    Deduction (h.conj (l.conj v) :: Γ) q (k+4) (d+8) := by
  let p := h.conj (l.conj v)
  have a := (Deduction.hyp (Γ := p :: Γ) (p := h.conj (l.conj v)) .here).left
  have b := (Deduction.hyp (Γ := h :: p :: Γ) (p := h.conj (l.conj v)) (.there .here)).right.left
  have c := (Deduction.hyp (Γ := l :: h :: p :: Γ) (p := h.conj (l.conj v))
    (.there (.there .here))).right.right
  apply (a.cut (b.cut (c.cut body))).enlarge
  · simp only [formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · omega

end Q5Bounds.Frontend.CodeInduction.Finish
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFinish
