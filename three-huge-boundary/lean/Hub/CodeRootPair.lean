import Hub.CodeRootPairOrder
import Hub.CodeChild
import Q5Bounds.Q5.Lower.Frontend.CodeChecks
import Hub.Domain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootPair
section


/-! # Every numerical code splits into two fields

The square-shell proof supplies a side, an offset and a remainder.
In the first half we put the offset first. In the second half we
put the side first. This yields a proof for the verifier's actual
two-implication pairing relation.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open private Eqn seq1 inst N U V S A M from Hub.CodeSetBlock
open Shell (lower upper slot covers)

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

/-- Both variables are ordinary numerical binders. The outer one is
the first component of the ordered pair. -/
def decomposition (z : Num F) : Form F :=
  ((pair (.fvar (.there .here)) (.fvar .here)
    ((z.weakenFree Kind.num).weakenFree Kind.num)).existsFreeTop Kind.num).existsFreeTop Kind.num

private abbrev v (i : Variable F Kind.num) : Num F := .fvar i

private theorem introduce (i j n : Variable F Kind.num)
    (hit : Deduction Γ (pair (v i) (v j) (v n)) 16 d) :
    Deduction Γ (decomposition (v n)) 16 (d+2) := by
  let p := pair (.fvar (.there .here)) (.fvar .here)
    (v (F := .num :: .num :: F) (.there (.there n)))
  let q := pair (v (.there i)) (.fvar .here) (v (F := .num :: F) (.there n))
  obtain ⟨a,ar,ah⟩ := hit
  let u : Proof Γ (q.existsFreeTop Kind.num) := .exI q (v j) a
  refine ⟨.exI (p.existsFreeTop Kind.num) (v i) u,?_,?_⟩
  · erw [rank_exI]
    unfold u
    erw [rank_exI]
    change max (max a.rank 4) 4 ≤ 16
    omega
  · erw [height_exI]
    unfold u
    erw [height_exI]
    exact Nat.add_le_add_right ah 2

private theorem firstArm (f : Eqn Γ (plus (times y y) x) z d)
    (less : Deduction Γ (lt x y) 16 e) :
    Deduction Γ (pair x y z) 16 (max d e + 10) := by
  obtain ⟨p,pr,ph⟩ := f
  obtain ⟨u,ur,uh⟩ := less
  let a : Proof Γ ((lt x y).imp (.equal (plus (times y y) x) z)) := .intro (p.weaken _)
  let b : Proof Γ ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z)) :=
    .intro (.falseE (.contradiction (u.weaken _) (.hyp .here)))
  refine ⟨a.andI b,?_,?_⟩
  · simp only [rank_andI,a,b,falseE,rank_contradiction,rank,formulaRank,pair,lt]
    change max (max (max (max 0 (max u.rank 4)) 2) 2) (max (max p.rank 2) 6) ≤ 16
    omega
  · erw [height_andI]
    simp only [a,b,falseE,height_contradiction,height]
    omega

private theorem secondArm (f : Eqn Γ (plus (plus (times x x) x) y) z d)
    (less : Deduction Γ (lt x y).neg 16 e) :
    Deduction Γ (pair x y z) 16 (max d e + 10) := by
  obtain ⟨p,pr,ph⟩ := f
  obtain ⟨u,ur,uh⟩ := less
  let a : Proof Γ ((lt x y).imp (.equal (plus (times y y) x) z)) :=
    .intro (.falseE (.contradiction (.hyp .here) (u.weaken _)))
  let b : Proof Γ ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z)) :=
    .intro (p.weaken _)
  refine ⟨a.andI b,?_,?_⟩
  · simp only [rank_andI,a,b,falseE,rank_contradiction,rank,formulaRank,pair,lt]
    change max (max p.rank 2) (max (max (max (max u.rank (max 0 4)) 2) 2) 6) ≤ 16
    omega
  · erw [height_andI]
    simp only [a,b,falseE,height_contradiction,height]
    omega

private theorem leftField (n k i j : Variable F Kind.num)
    (s : Ref Γ (lower (v n) (v k) (v i) (v j))) :
    Deduction Γ (decomposition (v n)) 16 (Γ.length + 110) := by
  have a := Deduction.hyp s
  have b : Eqn Γ (plus (times (v k) (v k)) (v i)) (v n) 1 :=
    a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
  have c : Eqn Γ (plus (v i) (succ (v j))) (v k) 1 :=
    a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
  have l : Deduction Γ (lt (v i) (v k)) 16 2 := by
    unfold lt
    apply Deduction.exIBound (k := 16) _ (v j)
    exact c
  exact (introduce i k n (firstArm b l)).enlarge le_rfl (by omega)

private theorem rightField (n k i j : Variable F Kind.num)
    (s : Ref Γ (upper (v n) (v k) (v i) (v j))) :
    Deduction Γ (decomposition (v n)) 16 (Γ.length + 110) := by
  have a := Deduction.hyp s
  have b : Eqn Γ (plus (plus (times (v k) (v k)) (v k)) (v i)) (v n) 1 :=
    a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
  have c : Eqn Γ (plus (v i) (v j)) (v k) 1 :=
    a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
  exact (introduce k i n (secondArm b (noReverse c))).enlarge le_rfl (by omega)

private theorem releaseFields (n k i j : Variable F Kind.num)
    (s : Ref Γ (slot (v n) (v k) (v i) (v j))) (heightBound : Γ.length + 120 ≤ d) :
    Deduction Γ (decomposition (v n)) 16 d := by
  have l := leftField (Γ := lower (v n) (v k) (v i) (v j) :: Γ) n k i j .here
  have u := rightField (Γ := upper (v n) (v k) (v i) (v j) :: Γ) n k i j .here
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨(Proof.hyp s).orE a b,?_,?_⟩
  · simp only [orE,rank]
    change max 0 (max (max b.rank 4) (max (max a.rank 4) 8)) ≤ 16
    omega
  · rw [List.length_cons] at ah bh
    simp only [orE,height]
    omega

private theorem openField {b : Formula language [.num] F} {q : Form F}
    (small : formulaRank b = 0) (out : formulaRank q = 2)
    (body : Deduction (b.openBoundTop Kind.num :: liftHyps .num (.existsE .num b :: Γ))
      (q.weakenFree Kind.num) 16 d) :
    Deduction (.existsE .num b :: Γ) q 16 (d + 4) := by
  obtain ⟨p,r,h⟩ := body
  let t : Proof (.existsE .num b :: Γ) (.existsE .num b) := .hyp .here
  refine ⟨t.exEBound p,?_,?_⟩
  · rw [rank_exEBound,small,out]; change max 0 (max p.rank 7) ≤ 16; omega
  · rw [height_exEBound]; change max 0 (p.height+3) + 1 ≤ _; omega

private theorem readShell (n : Variable F Kind.num) :
    Deduction (covers (v n) :: Γ) (decomposition (v n)) 16 (Γ.length + 140) := by
  refine openField (d := Γ.length+136) ?_ ?_ ?_
  · rfl
  · rfl
  refine openField (d := Γ.length+132) ?_ ?_ ?_
  · rfl
  · rfl
  refine openField (d := Γ.length+128) ?_ ?_ ?_
  · rfl
  · rfl
  refine releaseFields (.there (.there (.there n))) (.there (.there .here))
    (.there .here) .here .here ?_
  simp only [List.length_cons,liftHyps,List.length_map]
  omega

private def inserted {s : Kind} (n : FirstOrder.Term language [] F s) :
    FirstOrder.Term language [.num,.num] F s :=
  let t : FirstOrder.Term language [.num] (.num :: F) s :=
    ((n.weakenFree Kind.num).weakenFree Kind.num).substituteMapped
      (VariableSubstitution.abstractBound (σ := language) Kind.num) (VariableSubstitution.abstractFreeTop (σ := language))
  t.substituteMapped (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.abstractBound (σ := language) Kind.num))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.abstractFreeTop (σ := language)))

private theorem insertedEq {s : Kind} (n : FirstOrder.Term language [] F s) :
    inserted n = (n.weakenBound Kind.num).weakenBound Kind.num := by
  match n with
  | .fvar _ => rfl
  | .bvar j => nomatch j
  | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil |
    .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.numeralName (.cons a .nil) =>
    exact congrArg (fun x : N [.num,.num] F => nu x) (insertedEq a)
  | .app CutoffCompactness.Func.succ (.cons a .nil) =>
    exact congrArg (fun x : N [.num,.num] F => S x) (insertedEq a)
  | .app CutoffCompactness.Func.add (.cons a (.cons b .nil)) =>
    exact congrArg₂ (fun x y : N [.num,.num] F => A x y) (insertedEq a) (insertedEq b)
  | .app CutoffCompactness.Func.mul (.cons a (.cons b .nil)) =>
    exact congrArg₂ (fun x y : N [.num,.num] F => M x y) (insertedEq a) (insertedEq b)
termination_by n.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private def body (n : N [.num,.num] F) : Form F :=
  let l : Formula language [.num,.num] F :=
    .existsE .num (.equal (A (.bvar (.there (.there .here))) (S U)) V)
  .existsE .num (.existsE .num
    ((l.imp (.equal (A (M U U) V) n)).conj (l.neg.imp (.equal (A (A (M V V) V) U) n))))

private theorem bodyEq (n : Num F) :
    decomposition n = body ((n.weakenBound Kind.num).weakenBound Kind.num) := by
  rw [← insertedEq]
  rfl

/-- A numerical proof, so the assignment of the free parameters is
unrestricted. No heredity hypotheses enter the argument. -/
theorem pairExists (n : Num F) : Deduction Γ (decomposition n) 16 (Γ.length + 302) := by
  let i : Variable [.num] Kind.num := .here
  have c : Deduction [] (decomposition (v i)) 16 301 := by
    exact (Shell.all (v i)).cut (readShell i)
  have r := inst (Γ := Γ) (seq1 n) c
  rw [bodyEq]
  exact r.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRootOpen
section



/-! # Decoding a pair in the current proof context

The first and second components occupy the two new numerical slots.
All older hypotheses and the final conclusion are lifted through both. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

theorem lift_pair (B : Ctx) (x t z : Variable F Kind.num) :
    Telescope.lift (pair (number x) (number t) (number z)) B =
      pair (number (GraphKit.after B x)) (number (GraphKit.after B t))
        (number (GraphKit.after B z)) := by
  induction B with
  | nil => rfl
  | cons s B ih =>
    rw [Telescope.lift,ih]
    rfl

theorem openPair (z : Variable F Kind.num) (q : Form F) (room : 16 ≤ k)
    (rank : formulaRank q + 1 ≤ k)
    (body : Deduction
      (pair (number (.there .here)) (number .here) (number (.there (.there z))) ::
        Telescope.extend Γ [.num,.num])
      (Telescope.lift q [.num,.num]) k d) :
    Deduction Γ q (k+4) (max (Γ.length+302) d + 6) := by
  let p : Form (.num :: .num :: F) :=
    pair (number (.there .here)) (number .here) (number (.there (.there z)))
  have small : formulaRank p ≤ k := le_trans (show 2 ≤ 16 by decide) room
  have fields : Deduction Γ (Telescope.witnesses F [.num,.num] p)
      k (max (Γ.length+302) d) :=
    (pairExists (number z)).enlarge room (le_max_left ..)
  exact Telescope.consume q rank [.num,.num] p small fields
    (body.enlarge le_rfl (le_max_right ..))

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRootOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeReadout
section




/-! # Returning an arithmetic witness after opening the graph and proof code

Use the bound variable layout of the actual evaluation test. The output and
search bound are supplied after the free assignment to the input context.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeReadout
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open MatrixEval (P)
open private underSetup atOutput result from Hub.MatrixEvalTable
open private rank_atOutput rank_instantiate from Hub.ContextProof

variable {F G B : Ctx} {Γ : Assumptions F} {k d : Nat}
abbrev Num (F : Ctx) := Expr F .num

/-- Plug numerical terms for the bound variables of a closed template. -/
def plug (p : Formula language B []) (a : Actual B F) : Form F :=
  p.substituteMapped a VariableSubstitution.empty

theorem rank_plug (p : Formula language B []) (a : Actual B F) :
    formulaRank (plug p a) = formulaRank p := formulaRank_subst p (.map a VariableSubstitution.empty)

private theorem erase {s : Kind} (x : Expr F s) (y : Num F) :
    (x.weakenBound Kind.num).substituteMapped
      (VariableSubstitution.instantiateTop y) VariableSubstitution.freeId = x := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenBound Kind.num).substituteMapped
      (VariableSubstitution.instantiateTop y) VariableSubstitution.freeId = a) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem dropNames (b : Uniform.Table) (a : Actual [.num,.num,.num] F)
    (σ : Actual G F) : (underSetup b G).substituteMapped a σ = plug b a := by
  induction G with
  | nil =>
    have g : (σ : Actual [] F) = (VariableSubstitution.empty : Actual [] F) := by funext i x; cases x
    rw [g]; rfl
  | cons i G ih =>
    have r : (VariableRenaming.lift (VariableRenaming.lift
        (VariableRenaming.lift VariableRenaming.id)) :
        VariableRenaming ([.num,.num,.num] : Ctx) [.num,.num,.num]) =
        (VariableRenaming.id : VariableRenaming ([.num,.num,.num] : Ctx) [.num,.num,.num]) := by
      funext s x
      cases x with
      | here => rfl
      | there x => cases x with
        | here => rfl
        | there x => cases x with
          | here => rfl
          | there x => cases x
    rw [underSetup,r,← Formula.substituteMapped_of_renaming,Formula.substituteMapped_comp]
    exact ih (fun x => σ (.there x))

def args (L n z : Num F) : Actual [.num,.num,.num] F :=
  VariableSubstitution.cons L (VariableSubstitution.cons n
    (VariableSubstitution.cons z VariableSubstitution.empty))

private def requested (b : Uniform.Table) (σ : Actual inputScope F) :
    Formula language [.num,.num] F :=
  (Uniform.atInput b).substituteFree (VariableSubstitution.weakenBound (σ:=language) Kind.num
    (VariableSubstitution.weakenBound (σ:=language) Kind.num σ))

private theorem price (b : Uniform.Table) (σ : Actual inputScope F) :
    formulaRank (requested b σ) = formulaRank b :=
  (formulaRank_subst (Uniform.atInput b) (.free_map (VariableSubstitution.weakenBound (σ:=language) Kind.num (VariableSubstitution.weakenBound (σ:=language) Kind.num σ)))).trans (Uniform.rank_atInput b)

private theorem actual (b : Uniform.Table) (σ : Actual inputScope F) (n L : Num F) :
    (atOutput (requested b σ) n).instantiateTop L = plug b (args L n (σ .here)) := by
  simp only [Formula.instantiateTop,Substitution.instantiateTop,Formula.substitute,
    atOutput,requested,Uniform.atInput,Formula.substituteFree,Substitution.free_map,
    Formula.substituteMapped_comp,dropNames]
  congr 1
  funext i x
  cases x with
  | here => rfl
  | there x => cases x with
    | here => exact erase n L
    | there x => cases x with
      | here =>
        change ((((σ .here).weakenBound Kind.num).weakenBound Kind.num).substituteMapped
          (VariableSubstitution.liftBound (σ := language) Kind.num (VariableSubstitution.instantiateTop n))
          (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.freeId)).substituteMapped
          (VariableSubstitution.instantiateTop L) VariableSubstitution.freeId = σ .here
        rw [Term.substituteMapped_weakenBound, erase, erase]
      | there x => cases x

private def restriction (σ : Actual inputScope F) : Formula language [.num] F :=
  Uniform.guard.substituteFree (VariableSubstitution.weakenBound (σ:=language) Kind.num σ)

private theorem hereditary (σ : Actual inputScope F) (n : Num F) :
    (restriction σ).instantiateTop n = RawAccessibleNames.guard (nu n) := by
  let a : Actual [.num] F := VariableSubstitution.cons n VariableSubstitution.empty
  exact subst_guard (nu (.fvar (.here : Variable [Kind.num] Kind.num))) a

private theorem read {b : Uniform.Table} (h : formulaRank b ≤ 28)
    (σ : Actual inputScope F) (n L : Num F)
    (guard : Deduction Γ (RawAccessibleNames.guard (nu n)) k d)
    (cert : Deduction Γ (plug b (args L n (σ .here))) k d) :
    Deduction Γ ((Uniform.accepted b).substituteFree σ) (max k 32) (d+3) := by
  rw [← actual b σ n L] at cert
  rw [← hereditary σ n] at guard
  have value := Deduction.exIBound (atOutput (requested b σ) n) L cert
  have body := guard.andI value
  let q := (restriction σ).conj (.existsE .num (requested b σ))
  have out := Deduction.exIBound q n body
  have eq : (Uniform.accepted b).substituteFree σ = .existsE .num q := by
    simp only [Uniform.accepted,result,Formula.substituteFree,Substitution.free_map,
      Formula.substitute,Formula.substituteMapped,VariableSubstitution.liftBound_boundId,
      q,restriction,requested]
  rw [eq]
  apply out.enlarge
  · have rg : formulaRank (restriction σ) = 11 := rfl
    have rs : sortRank Kind.num = 0 := rfl
    simp only [q,formulaRank,rank_instantiate,rank_atOutput,rg,rs,price,Nat.zero_max]
    omega
  · omega

/-- No bound on the rank, depth or length of the later context is needed.
The two terms are chosen in that context, after the input substitution. -/
theorem direct (σ : Actual inputScope F) (n L : Num F)
    (guard : Deduction Γ (RawAccessibleNames.guard (nu n)) k d)
    (cert : Deduction Γ (plug (Uniform.table MatrixEval.check) (args L n (σ .here))) k d) :
    Deduction Γ (Critical.conclusion.substituteFree σ) (max k 32) (d+3) :=
  read Uniform.check_rank σ n L guard cert

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeReadout
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeReadout

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeReturnCheck
section



/-! # Returning a numerical search result without decoding its table

The checked arithmetic formula has three numerical slots, for the
limit, output and request. Only the output must be in the hereditary
cut. The proof is independent of any particular factorisation of
the request into matrix and proof codes.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ReturnCheck
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open Uniform (inputScope)
open private Answer.bound from Hub.CodeRootPairOrder

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

abbrev choices : Ctx := [.num,.num]
abbrev output : Variable (choices ++ F) Kind.num := .there .here

/-- The literal arithmetic check in the open environment. -/
def test (z : Variable F Kind.num) : Form (choices ++ F) :=
  CodeReadout.plug (Uniform.table MatrixEval.check)
    (CodeReadout.args top (number output) (number (GraphKit.after choices z)))

def guarded (z : Variable F Kind.num) : Form F :=
  Telescope.witnesses F choices ((RawAccessibleNames.guard (name output)).conj (test z))

theorem test_rank (z : Variable F Kind.num) : formulaRank (test z) ≤ 28 := by
  rw [test,CodeReadout.rank_plug]
  exact Uniform.check_rank

theorem guarded_rank (z : Variable F Kind.num) : formulaRank (guarded z) ≤ 28 :=
  Answer.bound choices _ (max_le (by change 11 ≤ 28; decide) (test_rank z))

theorem applyOutput (B : Ctx) {Δ : Assumptions (B ++ inputScope)}
    (room : 32 ≤ k)
    (producer : Deduction Δ (guarded (GraphKit.after B .here)) k d) :
    Deduction Δ (Telescope.lift conclusion B) (k+4) (max d 4+6) := by
  let z : Variable (B ++ inputScope) Kind.num := GraphKit.after B .here
  let p := (RawAccessibleNames.guard (name (F:=choices ++ (B ++ inputScope)) output)).conj (test z)
  let Θ := p :: Telescope.extend Δ choices
  have h : formulaRank p ≤ 28 := max_le (by change 11 ≤ 28; decide) (test_rank z)
  have q : formulaRank (Telescope.lift conclusion B) + 1 ≤ k := by
    rw [Telescope.rank_lift]
    have := Answer.answer_rank
    omega
  apply Telescope.consume _ q choices p (h.trans (by omega)) (producer.enlarge le_rfl (le_max_left ..))
  let ρ : Actual inputScope (B ++ inputScope) := VariableSubstitution.of_renaming (GraphKit.after B)
  let σ : Actual inputScope (choices ++ (B ++ inputScope)) :=
    fun i => .fvar (GraphKit.after choices (GraphKit.after B i))
  rw [Answer.afterLift B, Answer.afterLift choices]
  change Deduction Θ ((inst conclusion ρ).substituteFree _) _ _
  rw [inst_subst]
  have a : Deduction Θ p 0 0 := .hyp .here
  have g := test_rank z
  have u := CodeReadout.direct (Γ:=Θ) (k:=32) (d:=1) σ (number output) top
    (a.left.enlarge (by simp only [formulaRank,rank_guard]; omega) le_rfl)
    (a.right.enlarge (by simp only [formulaRank,rank_guard]; omega) le_rfl)
  exact u.enlarge room (le_max_right ..)

end Q5Bounds.Frontend.CodeInduction.ReturnCheck
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeReturnCheck
