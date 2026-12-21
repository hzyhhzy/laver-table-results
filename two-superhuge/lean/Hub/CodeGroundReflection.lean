import Hub.CodeGroundGuard
import Hub.CodeRowTheory
import Hub.CodeOwnerNames
import Hub.CodeSiteTagRank
import Hub.CodeSetOrderPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
section



/-! # Irreflexivity of quotient membership and reflection of numerical equality

The minimal-counterexample argument uses hereditary induction on raw
names. The numerical comparison uses PA with one numerical parameter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat}

abbrev noSelf : HF.Formula 0 := .all (.imp (.mem 0 0) .bot)

section
open CodeInduction.Quot
private abbrev U := Kind.raw :: base
private abbrev V := Kind.raw :: U
private abbrev X : CodeInduction.Quot.R U := .here
private abbrev Y : CodeInduction.Quot.R V := .there .here
private abbrev Z : CodeInduction.Quot.R V := .here
private abbrev two := liftHyps .raw (liftHyps .raw start)
private def safe (F : Ctx) : Form (.raw :: F) := (mem .here .here).imp .falsum
private abbrev setup := children (safe base) :: liftHyps .raw start
private abbrev inside := mem X X :: setup
private abbrev branch := pick X X :: liftHyps .raw inside

private theorem safeRank (F : Ctx) : formulaRank (safe F) ≤ 32 := by
  have r := memRank (F:=.raw::F) .here .here
  simp only [safe,formulaRank]
  omega

private theorem moved : Deduction two ((mem Z Y).imp ((ep Y Z).imp (mem Z Z))) 16000 14102 := by
  let Δ := ep Y Z :: mem Z Y :: two
  have ps : Compose.Pairs Δ 130 :=
    ((Compose.liftPairs .raw (Compose.liftPairs .raw Positive.NumeralSet.pairsStart)).weaken _).weaken _
  have h := Move.container (Γ:=Δ) (x:=Y) (y:=Z) (u:=Z) ps
    (by decide) (by decide +kernel) .here (.there .here)
  unfold Δ at h
  apply h.intro.intro.enlarge _ le_rfl
  have a := memRank Z Y
  have b := memRank Z Z
  have c := epRank Y Z
  simp only [formulaRank]
  omega

private theorem safeChild : underParam .raw (safe base) = safe U := by
  let ρ : VariableRenaming U V := VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let σ : Actual U V := fun i => .fvar (ρ i)
  change ((quotientMember (nm X) (nm X)).renameFree ρ).imp .falsum = _
  rw [show (quotientMember (nm X) (nm X)).renameFree ρ =
    inst (quotientMember (nm X) (nm X)) σ from (@Formula.substituteMapped_of_renaming language [] U V (@ρ)
      (quotientMember (nm X) (nm X))).symm,
    subst_quotientMember]
  rfl

private theorem descend : Deduction (liftHyps .raw inside)
    ((lit Z Y).imp (safe U)) 16000 2 := by
  have h : Deduction inside (children (safe base)) 0 0 := .hyp (.there .here)
  unfold children at h
  have z := Local.Owner.opened h
  rw [safeChild] at z
  apply z.enlarge _ le_rfl
  have r := safeRank U
  change max 0 (formulaRank ((lit Z Y).imp (safe U)) + 3) ≤ _
  have q : formulaRank (lit Z Y) = 0 := rfl
  rw [formulaRank,q]
  omega

private theorem contradictionAtChild : Deduction branch .falsum 16000 14112 := by
  have t : Deduction branch ((lit Z Y).conj (ep Y Z)) 0 0 := .hyp .here
  have h : Deduction branch (lit Z Y) 16000 1 := by
    apply t.left.enlarge _ le_rfl
    have r : formulaRank (lit Z Y) = 0 := rfl
    have s := epRank Y Z
    simp only [formulaRank,r]
    omega
  have g : Deduction branch (ep Y Z) 16000 1 := by
    apply t.right.enlarge _ le_rfl
    have r : formulaRank (lit Z Y) = 0 := rfl
    have s := epRank Y Z
    simp only [formulaRank,r]
    omega
  have ps : Compose.Pairs branch 131 :=
    (((Compose.liftPairs .raw (Compose.liftPairs .raw Positive.NumeralSet.pairsStart)).weaken _).weaken _).weaken _
  have diag := Diagonal.reflexive Z (by decide) (by decide +kernel)
    (ps.enlarge le_rfl (by decide))
  have memZ := CodeInduction.Quot.put (h.enlarge le_rfl (show 1 ≤ 14000 by decide)) diag
  have m : Deduction branch ((mem Z Y).imp ((ep Y Z).imp (mem Z Z))) 16000 14105 :=
    ((moved.weaken _).weaken _).weaken _
  have neg := (descend.weaken (pick X X)).mp h
  unfold safe at neg
  exact (neg.mp ((m.mp memZ).mp g)).enlarge (by decide) (by decide)

private theorem progressiveSafe : Deduction start (progressive (safe base)) 16000 14120 := by
  have m : Deduction inside (mem X X) 0 0 := .hyp .here
  rw [memOpen] at m
  have n : Deduction inside .falsum 16000 14116 := by
    apply (Deduction.exE (b:=pick X X) (q:=.falsum) m contradictionAtChild).enlarge _ le_rfl
    have r := pickRank X X
    rw [formulaRank]
    omega
  unfold inside setup at n
  have z : Deduction (children (safe base) :: liftHyps .raw start) (safe base) 16000 14117 := by
    apply n.intro.enlarge _ le_rfl
    exact max_le le_rfl ((safeRank base).trans (by decide))
  apply z.intro.allI.enlarge _ (by decide)
  have r := safeRank base
  simp only [formulaRank,rank_children]
  omega

theorem irreflexive : Deduction start (Line.read noSelf Fin.elim0) 16000 14200 := by
  have law : Deduction start ((progressive (safe base)).imp (hereditary (safe base))) 16000 62 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have r := safeRank base
      have l : base.length ≤ 32 := by decide +kernel
      omega
    · rw [height_hereditaryInduction]
      decide +kernel
  rw [Line.read_ambient]
  exact (law.mp progressiveSafe).enlarge (by decide) (by decide)
end

section
open Root (Num zero succ plus lt)
open private Root.Eqn Root.inst Root.seq2 Root.lessOfAdd Root.zeroAdd Root.succAdd
  Root.addZero Root.trans Root.liftSucc Root.sym from Hub.CodeSetBlock
open private Calibrate.upTo from Hub.CodeRootPairOrder

private def relation (x y : Num F) := (lt x (succ y)).disj (lt y x)
private def casesAt (x y : Num F) := ((lt x y).disj (.equal y x)).disj (lt y x)

private theorem ltNext (i j : Variable F Kind.num) (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (lt (succ (number i)) (succ (number j))) 16 (Γ.length+34) := by
  let x : Num (.num :: F) := number (.there i)
  let y : Num (.num :: F) := number (.there j)
  let b := Formula.equal (plus x (succ top)) y
  let Δ := b :: liftHyps .num Γ
  have a : Root.Eqn Δ (plus x (succ top)) y 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have t := Root.trans (Root.succAdd x (succ top)) (Root.liftSucc a)
  have f : Deduction Δ (lt (succ x) (succ y)) 16 (Γ.length+30) := by
    unfold lt
    refine Deduction.exIBound (k:=16) _ (number .here) ?_
    apply t.enlarge le_rfl
    simp only [Δ,liftHyps,List.length_map,List.length_cons]
    omega
  apply (Deduction.exE (b:=b) (q:=lt (succ (number i)) (succ (number j)))
    (Deduction.hyp h) f).enlarge _ le_rfl
  change 16 ≤ 16
  decide

private theorem ltMore (i j : Variable F Kind.num) (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (lt (number i) (succ (number j))) 16 10 := by
  let x : Num (.num :: F) := number (.there i)
  let y : Num (.num :: F) := number (.there j)
  let b := Formula.equal (plus x (succ top)) y
  have a : Root.Eqn (b :: liftHyps .num Γ) (plus x (succ top)) y 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  exact Deduction.exE (b:=b) (q:=lt (number i) (succ (number j)))
    (Deduction.hyp h) (Root.lessOfAdd (succ top) a)

private theorem ltEqual (i j : Variable F Kind.num)
    (h : Ref Γ (.equal (number i) (number j))) :
    Deduction Γ (lt (number i) (succ (number j))) 16 9 := by
  have a : Root.Eqn Γ (number i) (number j) 0 := (Deduction.hyp h).enlarge (by decide) le_rfl
  have z := Root.trans (Root.addZero (number i)) a
  exact (Root.lessOfAdd zero z).enlarge le_rfl (by decide)

private abbrev A : Ctx := [.num,.num]
private abbrev i : Variable A Kind.num := .here
private abbrev j : Variable A Kind.num := .there .here
private abbrev P := relation (number i) (number j)

private theorem initial : Deduction [] (P.instantiateFreeTop numZero) 16 100 := by
  have p := Root.lessOfAdd (number (F:=[.num]) .here)
    (Root.zeroAdd (Γ:=[]) (number .here))
  obtain ⟨t,r,h⟩ := p
  change Deduction [] (relation zero (number .here)) 16 100
  refine ⟨.orL t,?_,?_⟩
  · simp only [orL,rank]; exact max_le r (by decide)
  · simp only [orL,height]
    simp only [List.length_nil] at h
    exact Nat.succ_le_succ (max_le (h.trans (by decide)) (by decide))

private theorem increment : Deduction [P] (atSuccessor P) 16 100 := by
  let a := lt (number i) (succ (number j))
  let b := lt (number j) (number i)
  let c := lt (number i) (number j)
  let e := Formula.equal (number j) (number i)
  let h : Proof [P] (a.disj b) := .hyp .here
  obtain ⟨f,fr,fh⟩ := Calibrate.upTo (Γ:=[a,P]) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  obtain ⟨l,lr,lh⟩ := ltNext (Γ:=[c,a,P]) i j .here
  obtain ⟨r,rr,rh⟩ := ltEqual (Γ:=[e,a,P]) j i .here
  obtain ⟨v,vr,vh⟩ := ltMore (Γ:=[b,P]) j i .here
  change Deduction [P] (relation (succ (number i)) (number j)) 16 100
  refine ⟨h.orE (f.orE l.orL r.orR) v.orR,?_,?_⟩
  · simp only [orE,orL,orR,rank,h,relation,a,b,c,e,lt,numLess,formulaRank,
      sortRank,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals first | exact fr | exact lr | exact rr | exact vr | decide
  · have hh : h.height = 0 := rfl
    simp only [List.length_cons,List.length_nil] at fh lh
    simp only [orE,orL,orR,height,hh,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals
      repeat' apply Nat.succ_le_succ
      first
      | exact fh.trans (by decide)
      | exact lh.trans (by decide)
      | exact rh.trans (by decide)
      | exact vh.trans (by decide)
      | exact max_le (rh.trans (by decide)) (show 0 ≤ 92 by decide)
      | exact max_le (lh.trans (by decide)) (show 0 ≤ 91 by decide)
      | decide

private theorem comparison : Deduction [] P 16 110 := by
  obtain ⟨u,ur,uh⟩ := initial
  obtain ⟨v,vr,vh⟩ := increment
  have ar : Arithmetic P := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  let h := Proof.paInduction (Γ:=[]) P (by simp) ar u v
  refine ⟨Proof.allEHere (p:=P) (h.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    exact max_le ((rank_paInduction _ _ _ _ _).trans
      (max_le (max_le ur vr) (by decide))) (by decide)
  · erw [height_allEHere,height_lift,height_paInduction]
    apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
    · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right vh 2) (Nat.add_le_add_right uh 1)).trans (by decide))
    · decide

private theorem trichotomyVar : Deduction [] (casesAt (number i) (number j)) 16 120 := by
  let a := lt (number i) (succ (number j))
  obtain ⟨x,r,h⟩ := comparison
  obtain ⟨t,s,g⟩ := Calibrate.upTo (Γ:=[a]) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  refine ⟨x.orE t.orL (Proof.orR (.hyp .here)),?_,?_⟩
  · simp only [orE,orL,orR,rank]
    exact max_le r (max_le (by decide) (max_le (max_le (max_le s (by decide)) (by decide)) (by decide)))
  · simp only [List.length_cons,List.length_nil] at g
    simp only [orE,orL,orR,height]
    exact Nat.succ_le_succ (max_le (h.trans (by decide)) (Nat.succ_le_succ (max_le
      (by decide) (Nat.succ_le_succ (max_le (Nat.succ_le_succ (Nat.succ_le_succ (max_le
        (g.trans (by decide)) (by decide)))) (by decide))))))

theorem trichotomy (x y : Num F) : Deduction Γ
    (((lt x y).disj (.equal y x)).disj (lt y x)) 16 (121+Γ.length) := by
  exact Root.inst (Γ:=Γ) (Root.seq2 x y) trichotomyVar

end

section
open Root (Num lt)
open private Root.Eqn Root.sym from Hub.CodeSetBlock
open private Equality.liftClosed from Hub.CodeCheckChild
open private Numeric.shift from Hub.CodeChild

private theorem literal (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (member (name i) (name j)) 16 12 := by
  have law : Deduction Γ ((member (name i) (name j)).iff
      (numeralMembers (name i) (number j))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (number j)
  have eq : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have hit : Deduction Γ (numeralMembers (name i) (number j)) 4 3 :=
    Deduction.exIBound (k:=4) _ (number i) (eq.andI (Deduction.hyp h))
  exact (law.backward.mp hit).enlarge (by change 7 ≤ 16; decide) (by decide)

private theorem strict (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (p : CodeInduction.Quot.Compose.Pairs Γ 148)
    (small : F.length ≤ 96) (short : Γ.length ≤ 96)
    (laws : Equality.Laws Γ 16000 14220)
    (reg : Deduction Γ (Line.read noSelf Fin.elim0) 16000 14220)
    (a : Ref Γ (guard (name i))) (b : Ref Γ (guard (name j)))
    (eq : Deduction Γ (nameEquality (name i) (name j)) 16000 14221)
    (less : Ref Γ (lt (number i) (number j))) :
    Deduction Γ .falsum 16000 16032 := by
  have h := Positive.NumeralSet.quotient p small short (literal i j N less)
  have g : Deduction Γ (guard (name i)) 16000 14220 :=
    (Deduction.hyp a).enlarge (by decide) (by decide)
  have k : Deduction Γ (guard (name j)) 16000 14220 :=
    (Deduction.hyp b).enlarge (by decide) (by decide)
  have rev := (laws.reverse g k).mp eq
  have self := (((laws.changeMember g g k g).mp (laws.identity g)).mp rev).mp h
  have v := Line.CheckChild.applyAll (by decide) reg g
  rw [Line.read_ambient] at v
  change Deduction Γ ((quotientMember (name i) (name i)).imp .falsum) _ _ at v
  exact (v.mp self).enlarge (by decide) (by decide)

def reflects (x y : Num F) :=
  (Guards.I x).imp ((Guards.I y).imp ((nameEquality (nu x) (nu y)).imp (.equal x y)))

def statement (F : Ctx) : Form F :=
  ((reflects (number (F:=.num :: .num :: F) (.there .here))
    (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num

private abbrev Scope := Kind.num :: Kind.num :: base
private abbrev a : Variable Scope Kind.num := .there .here
private abbrev b : Variable Scope Kind.num := .here

private abbrev openNames :=
  nameEquality (name a) (name b) :: guard (name b) :: guard (name a) ::
    liftHyps .num (liftHyps .num start)

private theorem unequalCases : Deduction openNames (.equal (number a) (number b)) 16000 16048 := by
  let x := number a
  let y := number b
  let le := (lt x y).disj (.equal y x)
  let left := le :: openNames
  let ltCase := lt x y :: left
  let gtCase := lt y x :: openNames
  have ps : CodeInduction.Quot.Compose.Pairs openNames 131 :=
    ((((CodeInduction.Quot.Compose.liftPairs .num
      (CodeInduction.Quot.Compose.liftPairs .num Positive.NumeralSet.pairsStart)).weaken _).weaken _).weaken _)
  have reg : Deduction openNames (Line.read noSelf Fin.elim0) 16000 14205 :=
    (((Equality.liftClosed .num (Equality.liftClosed .num irreflexive)).weaken _).weaken _).weaken _
  have laws : Equality.Laws openNames 16000 14155 :=
    (((((Equality.startLaws.lift .num).lift .num).weaken _).weaken _).weaken _)
  have n : Ref openNames (numeralLaw Scope) :=
    .there (.there (.there (Numeric.shift .num (Numeric.shift .num Link.Accept.law))))
  have same : Deduction openNames (nameEquality (name a) (name b)) 16000 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have rev := (laws.reverse (x:=name a) (y:=name b)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))).mp same
  have l := strict (Γ:=ltCase) a b (.there (.there n))
    (((ps.weaken _).weaken _).enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
    (((laws.weaken _).weaken _).enlarge le_rfl (by decide))
    (((reg.weaken _).weaken _).enlarge le_rfl (by decide))
    (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
    (((same.weaken _).weaken _).enlarge le_rfl (by decide)) .here
  have g := strict (Γ:=gtCase) b a (.there n)
    ((ps.weaken _).enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
    ((laws.weaken _).enlarge le_rfl (by decide)) ((reg.weaken _).enlarge le_rfl (by decide))
    (.there (.there .here)) (.there (.there (.there .here)))
    ((rev.weaken _).enlarge (by decide) (by decide)) .here
  have ok : Root.Eqn (.equal y x :: left) x y 2 :=
    Root.sym ((Deduction.hyp .here).enlarge (by decide) le_rfl :
      Root.Eqn (.equal y x :: left) y x 0)
  obtain ⟨u,ur,uh⟩ := l
  obtain ⟨v,vr,vh⟩ := g
  obtain ⟨w,wr,wh⟩ := ok
  have t : Deduction openNames (le.disj (lt y x)) 16 160 := by
    apply (trichotomy x y).enlarge le_rfl
    decide +kernel
  obtain ⟨q,qr,qh⟩ := t
  let r : Proof left le := .hyp .here
  refine ⟨q.orE (r.orE u.falseE w) v.falseE,?_,?_⟩
  · simp only [orE,falseE,rank,r,le,lt,formulaRank,sortRank,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals
      first
      | exact ur
      | exact vr
      | exact wr.trans (by decide)
      | exact qr.trans (by decide)
      | exact max_le vr (by decide)
      | exact max_le (by decide) (max_le (max_le (wr.trans (by decide)) (by decide))
          (max_le (max_le (max_le ur (by decide)) (by decide)) (by decide)))
      | decide
  · have rh : r.height = 0 := rfl
    simp only [orE,falseE,height,rh,← Nat.add_max_add_right,Nat.max_le]
    omega

theorem atStart : Deduction start (statement base) 16000 16056 := by
  have h := unequalCases
  unfold openNames at h
  apply h.intro.intro.intro.allI.allI.enlarge _ (by decide)
  have e := Link.Accept.Rep.erank (name a) (name b)
  simp only [formulaRank,formulaRank_all,rank_guard,← Nat.add_max_add_right,Nat.max_le]
  omega

variable {G : Ctx} {s : Kind}

private theorem abstractNum (x : Expr F s) :
    (x.weakenFree Kind.num).substituteMapped (VariableSubstitution.abstractBound (σ:=language) Kind.num)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.num := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.num).substituteMapped (VariableSubstitution.abstractBound (σ:=language) Kind.num)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.num) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem substAll (p : Form (.num :: F)) (σ : Actual F G) :
    inst (p.forallFreeTop Kind.num) σ =
      (inst p (VariableSubstitution.liftFree Kind.num σ)).forallFreeTop Kind.num := by
  simp only [inst,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (abstractNum (σ v)).symm

private theorem substReflects (x y : Num F) (σ : Actual F G) :
    inst (reflects x y) σ = reflects (x.substituteMapped VariableSubstitution.boundId σ)
      (y.substituteMapped VariableSubstitution.boundId σ) :=
  congrArg₂ Formula.imp (subst_guard (nu x) σ)
    (congrArg₂ Formula.imp (subst_guard (nu y) σ)
      (congrArg₂ Formula.imp (subst_nameEquality (nu x) (nu y) σ) rfl))

theorem stable (σ : Actual F G) : inst (statement F) σ = statement G := by
  unfold statement
  rw [substAll,substAll,substReflects]
  rfl

theorem carry (i : Kind) (h : Deduction Γ (statement F) k d) :
    Deduction (liftHyps i Γ) (statement _) k (d+1) := by
  have z := h.lift i
  rw [show (statement F).weakenFree i =
      inst (statement F) (VariableSubstitution.of_renaming (VariableRenaming.weaken i)) from
      (Formula.substituteMapped_of_renaming _ _).symm,stable] at z
  exact z

private theorem erase (x y : Num F) :
    (x.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop y) = x := by
  simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
  rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
  exact Term.substituteMapped_id x

private theorem price (x y : Num F) : formulaRank (reflects x y) ≤ 64 := by
  have e := Link.Accept.Rep.erank (nu x) (nu y)
  simp only [reflects,Guards.rankI,formulaRank,← Nat.add_max_add_right,Nat.max_le]
  omega

theorem applyAt (h : Deduction Γ (statement F) k d) (room : 256 ≤ k) (x y : Num F) :
    Deduction Γ (reflects x y) k (d+2) := by
  let u := reflects (number (F:=.num :: .num :: F) (.there .here)) (number .here)
  let t := reflects (x.weakenFree Kind.num) (number .here)
  have a : Deduction Γ (t.forallFreeTop Kind.num) k (d+1) := by
    have e : inst (u.forallFreeTop Kind.num) (VariableSubstitution.instantiateFreeTop x) =
        t.forallFreeTop Kind.num := by
      unfold u
      rw [substAll,substReflects]
      rfl
    rw [← e]
    unfold statement at h
    apply (h.allE x).enlarge _ le_rfl
    have m := price (number (F:=.num :: .num :: F) (.there .here)) (number .here)
    rw [formulaRank_all]
    omega
  have e : inst t (VariableSubstitution.instantiateFreeTop y) = reflects x y := by
    unfold t
    rw [substReflects,erase]
    rfl
  rw [← e]
  apply (a.allE y).enlarge _ le_rfl
  have r : formulaRank t ≤ 64 := price _ _
  omega

end
end Q5Bounds.Frontend.SetProof.GroundMatrix.Reflection
end

/-! # Equality using a shared output of two arithmetic term graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open SetArithmetic (Slots three)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Gen.wk Line.Gen.wkGuard Line.Gen.wkTerm from Hub.CodeForcedFinish
open private Line.CheckChild.consume from Hub.CodeCheckChild
open private Line.Ground.readAll from Hub.CodeForcedFinish
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}

theorem Extension.reflect (h : Extension Γ d) : Deduction Γ (Reflection.statement F) budget d := by
  induction h with
  | initial => exact Reflection.atStart.enlarge (by decide) (by decide)
  | lift _ i ih => exact Reflection.carry i ih
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Match.weaken (m : Match Γ s w σ d) (p : Form F) :
    Match (p::Γ) s w σ (d+1) :=
  ⟨m.context.weaken p,fun i => (m.hereditary i).weaken p,fun i => (m.numerical i).weaken p,
    fun i => (m.equal i).weaken p⟩

theorem Match.raise (m : Match Γ s w σ d) (r : d ≤ e) : Match Γ s w σ e :=
  ⟨m.context.raise r,fun i => (m.hereditary i).enlarge le_rfl r,
    fun i => (m.numerical i).enlarge le_rfl r,fun i => (m.equal i).enlarge le_rfl r⟩

def raised (k : Kind) (σ : Sub B F) : Sub B (k::F) := fun i => (σ i).weakenFree k

theorem Match.lift (m : Match Γ s w σ d) (k : Kind) :
    Match (liftHyps k Γ) s (fun i => (w i).weakenFree k) (raised k σ) (d+1) := by
  refine ⟨m.context.lift k,?_,?_,?_⟩
  · intro i
    rw [← Line.Gen.wkGuard]
    exact (m.hereditary i).lift k
  · intro i
    have h := (m.numerical i).lift k
    unfold Guards.I at h
    rw [Line.Gen.wkGuard] at h
    exact h
  · intro i
    have h := (m.equal i).lift k
    rw [Line.Gen.wk,subst_nameEquality] at h
    exact (congrArg₂ nameEquality (Line.Gen.wkTerm k (w (s.bound i)))
      (Line.Gen.wkTerm k (nu (atVar σ i)))) ▸ h

theorem numericLift (k : Kind) (σ : Sub B F) (p : FormB B) :
    (numeric σ p).weakenFree k = numeric (raised k σ) p := by
  rw [Line.Gen.wk]
  simp only [numeric,CodeReadout.plug,inst,Formula.substituteFree,Substitution.free_map,
    Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    exact Term.substituteMapped_of_renaming (VariableRenaming.weaken k) (σ i)
  · funext s i
    cases i

abbrev graph (s : Slots B [] n) (t : Arg B) := SetArithmetic.graph S s.up 0 t

def TermAgreement (t : Arg B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F} {u : Raw F},
    Match Γ s w σ d → 1024 + 4 * depth (graph s t) ≤ budget →
    Deduction Γ (guard u) budget d →
    Compare Γ (Line.read (graph s t) (Fin.cases u w)) (nameEquality u (nu (value σ t)))
      budget (d+16*depth (graph s t)+8192)

variable {a b : Arg B}

private theorem amount (s : Slots B [] n) (a b : Arg B) :
    size s (.equal a b) = max (depth (graph s a)) (depth (graph s b)+1) + 5 := by
  rw [size,SetArithmetic.formula]
  change depth (ex (andF _ _)) = _
  rw [depth_ex,depth_and]

private theorem atOutput (s : Slots B [] n) (w : Fin n → Raw F) (a b : Arg B) :
    raw s w (.equal a b) = Link.quantified (Link.both
      (Line.read (graph s a) (Line.CheckChild.push w))
      (Line.read (graph s b) (Line.CheckChild.push w))) := by
  rw [raw,SetArithmetic.formula]
  change (Line.read (.all (.imp (andF (graph s a) (graph s b)) .bot)) w).imp .falsum = _
  rw [Line.Ground.readAll]
  rfl

private theorem extracted (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b)
    {u : Raw F} (g : Deduction Γ (guard u) budget d)
    (x : Deduction Γ (Line.read (graph s a) (Fin.cases u w)) budget 0)
    (y : Deduction Γ (Line.read (graph s b) (Fin.cases u w)) budget 0) :
    Deduction Γ (numeric σ (.equal a b)) budget (d + charge s (.equal a b) - 64) := by
  unfold Small at h
  have l := amount s a b
  let e := d + 16 * size s (.equal a b) + 8192
  have de : d ≤ e := by unfold e; omega
  have la : 1024 + 4 * depth (graph s a) ≤ budget := by omega
  have lb : 1024 + 4 * depth (graph s b) ≤ budget := by omega
  have ca := t m la g
  have cb := v m lb g
  have i := (ca.read.mp x).enlarge (max_le le_rfl le_rfl) (show _ ≤ e by unfold e; omega)
  have j := (cb.read.mp y).enlarge (max_le le_rfl le_rfl) (show _ ≤ e by unfold e; omega)
  have p := (m.guards.term s.up 0 a).enlarge le_rfl (show _ ≤ e by unfold graph at l; unfold e; omega)
  have q := (m.guards.term s.up 0 b).enlarge le_rfl (show _ ≤ e by unfold graph at l; unfold e; omega)
  have r := (m.context.raise de).equality
  have flip := (r.reverse (g.enlarge le_rfl de) p).mp i
  have eq := ((r.chain p (g.enlarge le_rfl de) q).mp flip).mp j
  have read := Reflection.applyAt m.context.reflect (by decide) (value σ a) (value σ b)
  change Deduction _ (.equal (value σ a) (value σ b)) _ _
  apply (((read.mp p).mp q).mp eq).enlarge
  · simp
  · unfold e charge
    omega

private theorem readEquality (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b) :
    Deduction Γ ((raw s w (.equal a b)).imp (numeric σ (.equal a b)))
      budget (d + charge s (.equal a b)) := by
  let p := raw s w (.equal a b)
  let q := numeric σ (.equal a b)
  have hp : formulaRank p + 32 ≤ budget := h.left w
  have hq : formulaRank q + 32 ≤ budget := h.right σ
  let A := Line.read (graph s a) (Line.CheckChild.push w)
  let C := Line.read (graph s b) (Line.CheckChild.push w)
  have next := ((((m.weaken p).lift .raw).weaken (guard top)).weaken A).weaken C
  have g := extracted (a:=a) (b:=b) (u:=top) next h t v
    (Line.CheckChild.assume (.there (.there .here)))
    (Line.CheckChild.assume (.there .here)) (Line.CheckChild.assume .here)
  have step : Deduction (p :: Γ) p budget 0 := Line.CheckChild.assume .here
  have form : p = Link.quantified (Link.both A C) := atOutput s w a b
  have step' : Deduction (p :: Γ) (Link.quantified (Link.both A C)) budget 0 :=
    Eq.mp (congrArg (fun u => Deduction (p::Γ) u budget 0) form) step
  have u := Line.CheckChild.consume (q:=q) (by rw [← form]; omega) (by omega)
    step' (by unfold q; rw [numericLift]; exact g)
  change Deduction Γ (p.imp q) _ _
  apply u.intro.enlarge
  · simp only [formulaRank]; omega
  · unfold charge
    omega

private theorem native (x y : Root.Num F) (e : Ref Γ (.equal x y))
    (z : Deduction Γ (nameEquality (nu x) (nu x)) budget (d+2)) :
    Deduction Γ (nameEquality (nu x) (nu y)) budget (d+4) := by
  let p : Form (.num :: F) := nameEquality ((nu x).weakenFree Kind.num) (name .here)
  have atTerm (t : Root.Num F) : p.instantiateFreeTop t = nameEquality (nu x) (nu t) := by
    change inst p (VariableSubstitution.instantiateFreeTop t) = _
    unfold p
    rw [subst_nameEquality]
    have r : ((nu x).weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.instantiateFreeTop t) = nu x := by
      simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
      rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
      exact Term.substituteMapped_id _
    rw [r]
    rfl
  rw [← atTerm y]
  rw [← atTerm x] at z
  obtain ⟨f,fr,fh⟩ := z
  let g : Proof Γ (.equal x y) := .hyp e
  refine ⟨g.eqSubst p f,?_,?_⟩
  · rw [rank_eqSubst]
    have a : formulaRank p ≤ 18 := Link.Accept.Rep.erank _ _
    have b : g.rank = 0 := rfl
    unfold budget at *
    omega
  · rw [height_eqSubst]
    have b : g.height = 0 := rfl
    omega

private theorem build (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b)
    (e : Ref Γ (.equal (value σ a) (value σ b)))
    (ga : Deduction Γ (Guards.I (value σ a)) budget d) :
    Deduction Γ (raw s w (.equal a b)) budget (d+16*size s (.equal a b)+8204) := by
  unfold Small at h
  have l := amount s a b
  have p := m.context.equality.identity ga
  have q := native _ _ e p
  have x := (t m (by omega) ga).write.mp p
  have y := (v m (by omega) ga).write.mp q
  have z := Line.CheckChild.pairI (p:=graph s a) (q:=graph s b)
    (ρ:=Fin.cases (nu (value σ a)) w) (k:=budget)
    (by rw [depth_and]; omega)
    (x.enlarge (max_le le_rfl le_rfl) le_rfl) (y.enlarge (max_le le_rfl le_rfl) le_rfl)
  rw [raw,SetArithmetic.formula]
  apply (Line.CheckChild.exI (p:=andF (graph s a) (graph s b)) (ρ:=w)
    (by rw [depth_ex,depth_and]; omega) ga z).enlarge le_rfl
  omega

private theorem writeEquality (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b) :
    Deduction Γ ((numeric σ (.equal a b)).imp (raw s w (.equal a b)))
      budget (d + charge s (.equal a b)) := by
  let p := numeric σ (.equal a b)
  let q := Guards.I (value σ a)
  have first : Deduction (p :: Γ) q budget (d + 1 + depth (graph s a)) :=
    (m.weaken p).guards.term s.up 0 a
  have next := build (a:=a) (b:=b) ((m.weaken p).weaken q) h t v
    (.there .here) (Line.CheckChild.assume .here)
  have hp : formulaRank p + 32 ≤ budget := h.right σ
  have hq : formulaRank q = 11 := Guards.rankI _
  have hr := h.left w
  change Deduction Γ (p.imp _) _ _
  apply (first.cut next).intro.enlarge
  · simp only [formulaRank]; omega
  · have l := amount s a b
    unfold charge
    omega

theorem equality (t : TermAgreement a) (v : TermAgreement b) : Agreement (.equal a b) := by
  intro F Γ d n s w σ m h
  exact ⟨h.left w,h.right σ,readEquality m h t v,writeEquality m h t v⟩

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceDense
section


/-! # Eliminating double negation at a condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

/-- Any implication which works at every stronger condition sends
double negations to double negations. The input and output may use
different lists of name slots. -/
theorem mapNN {b : HF.Formula s} {τ : Fin s → Fin n}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (ha : depth a ≤ B+1) (hb : depth b ≤ B+1)
    (h : Pf Γ (tr w p σ (N (N a))) e)
    (transform : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x, Pf Δ (valid (w.map f) x) T →
      Pf Δ (edge (w.map f) x (f p)) (T+5) →
      Pf Δ (tr (w.map f) x (f ∘ σ) a) T →
      Pf Δ (tr (w.map f) x (f ∘ τ) b) d) :
    Pf Γ (tr w p τ (N (N b))) (max (max d T) e + 35) := by
  have ra : depth (N a) ≤ B+2 := by simp only [depth]; omega
  have rb : depth (N b) ≤ B+2 := by simp only [depth]; omega
  have ra' : depth (N (N a)) ≤ B+3 := by simp only [depth] at *; omega
  have rb' : depth (N (N b)) ≤ B+4 := by simp only [depth] at *; omega
  let w' := w.map Fin.succ
  let Γ' := below Γ w p τ (N b)
  have ι := intoBelow Γ w p τ (N b)
  have j := intoBelow Γ' w' 0 (Fin.succ ∘ σ) a
  have v := topValid Γ' w' 0 (Fin.succ ∘ σ) a
  have older := carryValid j (topValid Γ w p τ (N b))
  have before := carryEdge j (topEdge Γ w p τ (N b))
  have link := join (laws.map (comp ι j)) (carryValid (comp ι j) live)
    older v
    (topEdge Γ' w' 0 (Fin.succ ∘ σ) a) before
  have hit := transform (comp ι j) _ v link (topForced Γ' w' 0 (Fin.succ ∘ σ) a)
  have clash := mp (a:=b) (b:=.bot) (show depth (N b) ≤ B+4 by omega)
    (carryTr j (topForced Γ w p τ (N b))) (pad v (le_max_right d T))
    (pad (topEdge Γ' w' 0 (Fin.succ ∘ σ) a) (le_max_right d T))
    (pad hit (le_max_left d T))
  have deny := impI (a:=a) (b:=.bot) (σ:=Fin.succ ∘ σ) (p:=0) (w:=w') (Γ:=Γ')
    (show depth (N a) ≤ B+4 by omega) clash
  have contradiction := mp (a:=N a) (b:=.bot) (show depth (N (N a)) ≤ B+4 by omega)
    (carryTr ι h) (pad (topValid Γ w p τ (N b)) (by omega : T ≤ max T (max d T)+5+10))
    (pad (topEdge Γ w p τ (N b)) (by omega)) deny
  exact pad (impI (a:=N b) (b:=.bot) (σ:=τ) (p:=p) (w:=w) (Γ:=Γ) rb' contradiction)
    (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceCases
section


/-! # Distributing double negation over universal elimination and application -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

theorem allNN {u : HF.Formula (r+1)}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth (.all u) ≤ B)
    (h : Pf Γ (tr w p σ (N (N (.all u)))) T) :
    Pf (binder Γ w)
      (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) (N (N u))) (T+38) := by
  have ι := intoBinder Γ w
  have hu : depth u ≤ B+1 := by rw [depth] at small; omega
  refine pad (mapNN (d:=T+3) (laws.map ι) (carryValid ι live)
    (a:=.all u) (b:=u) (τ:=Fin.cases 0 (Fin.succ ∘ σ)) (by omega) hu (carryTr ι h) ?_)
    (by omega)
  intro m Δ f j x _ _ hx
  have E : f ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases (f 0) (f ∘ Fin.succ ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [E]
  have member := carry j (topName Γ w)
  exact pad (allE (x:=f 0) (by omega) hx member) (by omega)

/-- At a fresh condition forcing the antecedent, pull that antecedent
further down before applying the implication. -/
theorem impNN (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth (.imp a b) ≤ B)
    (h : Pf Γ (tr w p σ (N (N (.imp a b)))) T) :
    Pf (below Γ w p σ a)
      (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) (N (N b))) (T+9*depth (.imp a b)+80) := by
  have ι := intoBelow Γ w p σ a
  have v := topValid Γ w p σ a
  have hb : depth b ≤ B+1 := by rw [depth] at small; omega
  have ha : depth a ≤ B+3 := by rw [depth] at small; omega
  have nn : depth (N (N (.imp a b))) ≤ B+3 := by simp only [depth] at small ⊢; omega
  have atQ := down (laws.map ι) nn (carryValid ι live) v
    (pad (topEdge Γ w p σ a) (by omega)) (carryTr ι h)
  refine pad (mapNN (d:=T+9*depth a+25) (laws.map ι) v (a:=.imp a b) (b:=b)
    (τ:=Fin.succ ∘ σ) (by omega) hb atQ ?_) (by simp only [depth] at *; omega)
  intro m Δ f j x vx link funX
  have premise := carryTr j (topForced Γ w p σ a)
  have v' := carryValid j v
  have ante := down (laws.map (comp ι j)) ha v' vx link premise
  have refl := self (laws.map (comp ι j)) vx
  exact pad (mp (by omega) funX (pad vx (by omega : T ≤ max T T + 9*depth a + 20))
    (pad refl (by omega)) ante) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceInput
section


/-! # A single use of an expensive forced premise -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

open private renameId from Hub.CodeSetBlock
open private Line.Ground.depth_bound from Hub.ClassCost

/-- Once a forcing fact is proved the recursive argument can use it as
a hypothesis. The cost of the proof itself is paid only at this cut. -/
theorem feed {u : HF.Formula s} {τ : Fin s → Fin n} {x : Fin n}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (hu : depth u ≤ B+4) (ha : depth a ≤ B+4)
    (h : Pf Γ (tr w x τ u) e)
    (body : let Δ := tr w x τ u :: Γ
            Laws Δ w → Pf Δ (valid w p) T →
            Pf Δ (tr w x τ u) T → Pf Δ (tr w p σ a) d) :
    Pf Γ (tr w p σ a) (max d e+3) := by
  have ι : extend id Γ (tr w x τ u :: Γ) := by
    intro j hj
    rw [renameId]
    exact .tail _ hj
  have t := body (laws.map ι) (live.weaken (fun _ i => .tail _ i)) (get List.mem_cons_self)
  apply (h.cut t).enlarge _ (by omega)
  have h₁ : depth (tr w x τ u) ≤ 86+4*depth u := Line.Ground.depth_bound ..
  have h₂ : depth (tr w p σ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  rw [price,depth]
  unfold B at ha hu
  unfold K
  omega

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceStable
section



/-! # Stability of the forcing translation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

set_option maxHeartbeats 650000 in
theorem stable (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth a ≤ B) (h : Pf Γ (tr w p σ (N (N a))) T) :
    Pf Γ (tr w p σ a) (T+80*depth a+80) := by
  induction a generalizing n with
  | bot =>
    have yes := impI (w:=w) (p:=p) (σ:=σ) (a:=.bot) (b:=.bot)
      (by simp only [depth]; omega) (topForced Γ w p σ .bot)
    have step := mp (a:=N .bot) (b:=.bot) (by simp only [depth]; omega)
      h (pad live (Nat.le_add_right T 10)) (pad (self laws live) (by omega)) yes
    exact pad step (by omega)
  | eq i j =>
    exact pad (ap (ap (laws.here.regular (.eq i j) p σ) live) h) (by omega)
  | mem i j =>
    exact pad (ap (ap (laws.here.regular (.mem i j) p σ) live) h) (by omega)
  | all u ih =>
    have ι := intoBinder Γ w
    have hu : depth u ≤ B := by rw [depth] at small; omega
    have hd : depth (N (N u)) ≤ B+4 := by simp only [depth]; omega
    have step := feed (σ:=Fin.cases 0 (Fin.succ ∘ σ)) (a:=u) (d:=T+80*depth u+80)
      (laws.map ι) (carryValid ι live) hd (by omega) (allNN laws live small h)
      (fun l v i => ih l v hu i)
    exact pad (allI (by omega) step) (by rw [depth]; omega)
  | imp u v _ ih =>
    have ι := intoBelow Γ w p σ u
    have hv : depth v ≤ B := by rw [depth] at small; omega
    have hd : depth (N (N v)) ≤ B+4 := by simp only [depth]; omega
    have step := feed (σ:=Fin.succ ∘ σ) (a:=v) (d:=T+80*depth v+80)
      (laws.map ι) (topValid Γ w p σ u) hd (by omega) (impNN laws live small h)
      (fun l valid i => ih l valid hv i)
    exact pad (impI (by omega) step) (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceStable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic
section



/-! # Classical forcing of an open, bounded derivation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

/-- Cut the incoming proof in once, so its height is never charged at every binder. -/
theorem persistBound {base cap : Nat} (size : cap ≤ B)
    (enough : T+9*cap+20 ≤ base) : PersistAt base cap := by
  intro r n Γ w p q σ a h laws small hp hq link large premise
  have room : depth a ≤ B+3 := (small.trans size).trans (Nat.le_add_right B 3)
  have step := feed (a:=a) (σ:=σ) (d:=max T T + 9*depth a+20)
    laws hq (room.trans (by omega)) (room.trans (by omega)) premise
    (fun l v i => down l room (hp.weaken (fun _ hu => .tail _ hu)) v
      (pad (link.weaken (fun _ hu => .tail _ hu)) (by omega)) i)
  exact pad step (by omega)

theorem dneBound {base cap : Nat} (size : cap ≤ B)
    (enough : T+80*cap+80 ≤ base) : DNEAt base cap := by
  intro r n Γ w p σ a h laws small hp large premise
  have room : depth a ≤ B := small.trans size
  have nn : depth (N (N a)) ≤ B+4 := by simp only [depth]; omega
  have step := feed (a:=a) (σ:=σ) (d:=T+80*depth a+80)
    laws hp nn (by omega) premise (fun l v i => stable l v room i)
  exact pad step (by omega)

theorem persistAt {base : Nat} (enough : logicMin ≤ base) : PersistAt base :=
  persistBound (cap:=2^246) (by decide) (le_trans (by decide) enough)

theorem dneAt {base : Nat} (enough : logicMin ≤ base) : DNEAt base :=
  dneBound (cap:=2^246) (by decide) (le_trans (by decide) enough)

/-- Every operation on a compound formula follows from the atomic site laws. -/
theorem logic : Logic :=
  ⟨persistAt (by decide), dneAt (by decide)⟩

/-- Fixed arithmetic tests can start at twice the height of the site laws. -/
theorem forceEquation {h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {σ : Fin m → Fin n} (a : Deriv Δ φ k d) (room : k ≤ 4*2^220)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^220) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2*T ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromBound (cap:=2^220) (base:=2*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    a room hyps laws validity names facts large

theorem forceEquationBudget {h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {σ : Fin m → Fin n} (a : Deriv Δ φ k d) (room : k ≤ 4*2^220) (ht : d ≤ 2^220)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^220) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2*T ≤ h) :
    Pf Γ (tr w p σ φ) (h+T) :=
  pad (forceEquation a room hyps laws validity names facts large) (by unfold T; omega)

/-- A decoder deduction of height at most 2^245 leaves 5*2^246 for the
remaining work inside the local fact budget, including witness elimination. -/
theorem forceDecoder {Δ : List (HF.Formula m)} {φ : HF.Formula m} {σ : Fin m → Fin n}
    (a : Deriv Δ φ k d) (room : k ≤ 4*2^246) (ht : d ≤ 2^245)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) logicMin) :
    Pf Γ (tr w p σ φ) (91*2^246) := by
  apply pad (forceFromAt (base:=logicMin) (by decide) (persistAt le_rfl) (dneAt le_rfl)
    a room hyps laws validity names facts le_rfl)
  unfold logicMin
  omega

/-- Reuse a bounded open deduction with headroom for the outer witness
block. Neither assumptions nor live names need to be closed. -/
theorem forceBudget {Δ : List (HF.Formula m)} {φ : HF.Formula m} {σ : Fin m → Fin n}
    (a : Deriv Δ φ k d) (room : k ≤ 4*2^246) (ht : d ≤ 2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) floorHeight) :
    Pf Γ (tr w p σ φ) (116*2^246) := by
  apply pad (forceFrom logic a room hyps laws validity names facts le_rfl)
  unfold floorHeight
  omega

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetProgress
section




/-! # Forcing the progress field of the verifier

The five free names occupy slots four through eight. Four come from
the data conjunction and the fifth is the supplied proof row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth)
open Line.Ground (progressiveF invariantF)
open private Prepare.Paid Prepare.Paid.mk Prepare.Paid.split Prepare.Paid.pf
  from Hub.CodeOwnerNames
open private renameId from Hub.CodeSetBlock

def progressSite : Site 12 := ⟨1,2,3⟩

def progressSlots : Fin 5 → Fin 12 :=
  Link.fixedFields Fin.castSucc ∘ Restricted.slots

private theorem writeTest (φ : HF.Formula 5) :
    rename (Link.fixedFields Fin.castSucc) (Restricted.test atomic φ) =
      tr progressSite 0 progressSlots φ := by
  rw [Restricted.test,Line.Ground.renameTranslate]
  rfl

theorem progressEq :
    progressF = tr progressSite 0 progressSlots (progressiveF (invariantF Line.acceptable)) :=
  writeTest _

private theorem projected {Γ : List (HF.Formula 12)} {o x : HF.Formula 12}
    (h : depth (andF o (andF x Prepare.fixedNames)) ≤ 760)
    (data : Pf Γ (andF o (andF x Prepare.fixedNames)) 0)
    (extra : Pf Γ (.mem 8 3) T) :
    Pf Γ o 24 ∧ ∀ i, Pf Γ (named progressSite (progressSlots i)) T := by
  have row := Prepare.Paid.mk data
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨ord,t⟩ := Prepare.Paid.split row
  obtain ⟨_,t⟩ := Prepare.Paid.split t
  obtain ⟨a,t⟩ := Prepare.Paid.split t
  obtain ⟨b,t⟩ := Prepare.Paid.split t
  obtain ⟨c,d⟩ := Prepare.Paid.split t
  refine ⟨Prepare.Paid.pf ord,?_⟩
  intro i
  repeat' first | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  · exact pad (Prepare.Paid.pf a) (by decide)
  · exact pad (Prepare.Paid.pf b) (by decide)
  · exact pad (Prepare.Paid.pf c) (by decide)
  · exact pad (Prepare.Paid.pf d) (by decide)
  · exact extra

theorem progressData (Ω : List (HF.Formula 1)) :
    Pf (common ++ raised Ω) Prepare.site 24 ∧
    Pf (common ++ raised Ω) (valid progressSite 0) T ∧
    ∀ i, Pf (common ++ raised Ω) (named progressSite (progressSlots i)) T := by
  have row : Pf (common ++ raised Ω) Link.dataF 0 :=
    get (List.mem_append.mpr (.inl List.mem_cons_self))
  have extra : Pf (common ++ raised Ω) (.mem 8 3) T :=
    get (List.mem_append.mpr (.inl (.tail _ (.tail _ List.mem_cons_self))))
  have t := projected (o := Prepare.site) (x := Prepare.checked) Link.data_depth row extra
  exact ⟨t.1,get (List.mem_append.mpr (.inl (.tail _ List.mem_cons_self))),t.2⟩

variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}
    {Γ : List (HF.Formula 12)}

private theorem derive (logic : Logic) (laws : Laws Γ progressSite)
    (inc : ∀ u ∈ common ++ raised Ω, u ∈ Γ)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Pf Γ progressF (2^253 + 20 * 2^247) := by
  obtain ⟨_,v,names⟩ := progressData Ω
  rw [progressEq]
  exact force logic a le_rfl hyps laws (v.weaken inc) (fun i => (names i).weaken inc)
    (fun u hu => (facts u hu).weaken inc) le_rfl

/-- This is the exact progress obligation of `SetProof.Three`. -/
theorem progress (logic : Logic) (laws : Laws (common ++ raised Ω) progressSite)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Deriv (common ++ raised Ω) progressF (2^256) (2^254) :=
  pad (derive logic laws (fun _ i => i) a hyps facts) (by decide)

/-- Order laws can instead be supplied using only the order field
and the lifted background. The projected site fills the additional hypothesis in the open proof. -/
theorem progressOfOrder (logic : Logic) (laws : Laws (Prepare.site :: raised Ω) progressSite)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Deriv (common ++ raised Ω) progressF (2^256) (2^254) := by
  have inc : extend id (Prepare.site :: raised Ω) (Prepare.site :: (common ++ raised Ω)) := by
    intro u hu
    rw [renameId]
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append.mpr (.inr h))
  have l : Laws (Prepare.site :: (common ++ raised Ω)) progressSite := laws.map inc
  have h := derive logic l (fun _ i => .tail _ i) a hyps facts
  exact pad (h.inlineProof (progressData Ω).1) (by decide)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetProgress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEq
section


/-! # The equality equation on the four fresh atomic slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Hub.ClassCost
open private extension from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

def eqAt (w : Site n) (p x y : Fin n) := tr w p (two x y) (.eq 0 1)
def memAt (w : Site n) (p x y : Fin n) := tr w p (two x y) (.mem 0 1)
def active (w : Site n) (p x y : Fin n) := Certificate.activeF p x y w.carrier w.order

def children (w : Site n) (q x y : Fin n) :=
  HF.Formula.all (.imp (active (w.map Fin.succ) q.succ 0 x.succ)
    (memAt (w.map Fin.succ) q.succ 0 y.succ))

/-- Every active child on the left is forced to belong to the right
at the same stronger condition. -/
def included (w : Site n) (p x y : Fin n) :=
  HF.Formula.all (.imp (valid (w.map Fin.succ) 0)
    (.imp (edge (w.map Fin.succ) 0 p.succ) (children (w.map Fin.succ) 0 x.succ y.succ)))

def bothSides (w : Site n) (p x y : Fin n) :=
  andF (included w p x y) (included w p y x)

def equation (w : Site n) (p x y : Fin n) :=
  (valid w p).imp (andF ((eqAt w p x y).imp (bothSides w p x y))
    ((bothSides w p x y).imp (eqAt w p x y)))

theorem renEq (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (eqAt w p x y) = eqAt (w.map f) (f p) (f x) (f y) := by
  rw [eqAt,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]; rfl

theorem renMem (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (memAt w p x y) = memAt (w.map f) (f p) (f x) (f y) := by
  rw [memAt,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]; rfl

theorem renChildren (f : Fin n → Fin m) (w : Site n) (q x y : Fin n) :
    rename f (children w q x y) = children (w.map f) (f q) (f x) (f y) := by
  rw [children,rename,rename,renMem]; rfl

theorem renIncl (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (included w p x y) = included (w.map f) (f p) (f x) (f y) := by
  rw [included,rename,rename,rename,renChildren]; rfl

theorem renEquation (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (equation w p x y) = equation (w.map f) (f p) (f x) (f y) := by
  simp only [equation,bothSides,Line.rename_and,rename,renIncl,renEq]
  rfl

theorem carryEq (i : Force.extend f Γ Δ) (h : Pf Γ (eqAt w p x y) d) :
    Pf Δ (eqAt (w.map f) (f p) (f x) (f y)) d := by
  rw [← renEq]; exact carry i h

theorem carryIncl (i : Force.extend f Γ Δ) (h : Pf Γ (included w p x y) d) :
    Pf Δ (included (w.map f) (f p) (f x) (f y)) d := by
  rw [← renIncl]; exact carry i h

theorem carryActive (i : Force.extend f Γ Δ) (h : Pf Γ (active w p x y) d) :
    Pf Δ (active (w.map f) (f p) (f x) (f y)) d := carry i h

def Expansion (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (equation (w.map f) p x y) (2^240)

theorem Expansion.map (h : Expansion Γ w) (i : Force.extend f Γ Δ) : Expansion Δ (w.map f) :=
  fun j => h (comp i j)

end EqLogic
open EqLogic

/-- Only the equation at slots 0, 2, 3 is needed in the original context. -/
def EqLaw (Ω : List (HF.Formula 1)) : Prop :=
  Pf (context Ω) (equation site 0 2 3) (2^240)

theorem EqLaw.expand {Ω : List (HF.Formula 1)} (h : EqLaw Ω) :
    Expansion (context Ω) site := by
  intro m Δ f i p x y
  have j : Force.extend (f ∘ old) (Prepare.site :: raised Ω) Δ :=
    comp (fun _ hu => List.mem_map_of_mem hu) i
  have t := carry (extension j p p x y) h
  rw [renEquation] at t
  exact t

end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEq

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetBase
section


/-! # Order and membership laws that may be used before equality is available -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}

variable {w : Site n}

structure OrderAt (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p : Fin n) : Pf Γ ((valid w p).imp (edge w p p)) (2^238)
  trans (p q u : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((valid w u).imp
    ((edge w u q).imp ((edge w q p).imp (edge w u p)))))) (2^238)

structure Preorder (Γ : List (HF.Formula n)) (w : Site n) : Prop extends OrderAt Γ w where
  later : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
    OrderAt Δ (w.map f)

theorem Preorder.map {f : Fin n → Fin m} (h : Preorder Γ w) (ι : extend f Γ Δ) :
    Preorder Δ (w.map f) :=
  ⟨h.later ι, fun j => h.later (comp ι j)⟩

def regMem (w : Site n) (p x y : Fin n) :=
  (valid w p).imp ((tr w p (two x y) (N (N (.mem 0 1)))).imp (tr w p (two x y) (.mem 0 1)))

structure MemberLaw (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  regular (p x y : Fin n) : Pf Γ (regMem w p x y) (2^240)
  later : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
    ∀ p x y, Pf Δ (regMem (w.map f) p x y) (2^240)

theorem MemberLaw.map {f : Fin n → Fin m} (h : MemberLaw Γ w) (ι : extend f Γ Δ) :
    MemberLaw Δ (w.map f) :=
  ⟨h.later ι, fun j => h.later (comp ι j)⟩

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEqApply
section



/-! # Eliminating and introducing the two inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Hub.ClassCost
open private extension from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

open private renameId from Hub.CodeSetBlock
open private Line.Ground.depth_bound from Hub.ClassCost

theorem keep {Δ : List (HF.Formula n)} (h : ∀ u ∈ Γ, u ∈ Δ) : Force.extend id Γ Δ := by
  intro u i
  rw [renameId]
  exact h u i

theorem Expansion.here (h : Expansion Γ w) (p x y : Fin n) :
    Pf Γ (equation w p x y) (2^240) := h (keep fun _ i => i) p x y

theorem edgeDepth (w : Site n) (p q : Fin n) : depth (edge w p q) = 24 := rfl

theorem eqDepth (w : Site n) (p x y : Fin n) : depth (eqAt w p x y) ≤ 86 :=
  Line.Ground.depth_bound (.eq 0 1 : HF.Formula 2) p w.carrier w.order w.names (two x y)

theorem activeDepth (w : Site n) (p x y : Fin n) : depth (active w p x y) ≤ 86 :=
  of_decide_eq_true rfl

theorem childDepth (w : Site n) (p x y : Fin n) : depth (children w p x y) ≤ 88 := by
  have h : depth (memAt (w.map Fin.succ) p.succ 0 y.succ) ≤ 86 :=
    Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p.succ w.carrier.succ w.order.succ w.names.succ (two 0 y.succ)
  exact Nat.succ_le_succ (Nat.succ_le_succ (max_le (activeDepth _ _ _ _) h))

theorem inclDepth (w : Site n) (p x y : Fin n) : depth (included w p x y) ≤ 91 := by
  have h := childDepth (w.map Fin.succ) 0 x.succ y.succ
  simp only [included,valid,depth,edgeDepth]
  omega

private theorem bothCap (w : Site n) (p x y : Fin n) : price (bothSides w p x y) ≤ K := by
  have a := inclDepth w p x y
  have b := inclDepth w p y x
  rw [price,bothSides,depth_and]
  unfold K
  omega

private theorem lawCap (w : Site n) (p x y : Fin n) :
    price (andF ((eqAt w p x y).imp (bothSides w p x y))
      ((bothSides w p x y).imp (eqAt w p x y))) ≤ K := by
  have a := inclDepth w p x y
  have b := inclDepth w p y x
  have c := eqDepth w p x y
  simp only [price,bothSides,depth_and,depth,K]
  omega

abbrev H := 2^240+100

theorem split (law : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (included w p x y) H ∧ Pf Γ (included w p y x) H := by
  have s := ap ((ap (law.here p x y) v).left (lawCap _ _ _ _)) h
  exact ⟨pad (s.left (bothCap _ _ _ _)) (by decide),pad (s.right (bothCap _ _ _ _)) (by decide)⟩

theorem merge (law : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (l : Pf Γ (included w p x y) (2^241))
    (r : Pf Γ (included w p y x) (2^241)) : Pf Γ (eqAt w p x y) (2^241+30) :=
  pad (ap ((ap (law.here p x y) v).right (lawCap _ _ _ _))
    (l.andI r (bothCap _ _ _ _))) (by decide)

theorem atLower (h : Pf Γ (included w p x y) H)
    (v : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) (2^239)) :
    Pf Γ (children w q x y) (H+4) := by
  have r : price (included w p x y) ≤ K := by
    have b := inclDepth w p x y
    rw [price,K]
    omega
  have a := (h.allE q).enlarge (max_le le_rfl r) le_rfl
  rw [rename,rename,renChildren] at a
  exact pad (ap (ap a v) qp) (by decide)

theorem atChild (h : Pf Γ (children w q x y) (H+4))
    (act : Pf Γ (active w q z x) (2^240)) : Pf Γ (memAt w q z y) (H+7) := by
  have r : price (children w q x y) ≤ K := by
    have b := childDepth w q x y
    rw [price,K]
    omega
  have a := (h.allE z).enlarge (max_le le_rfl r) le_rfl
  rw [rename,renMem] at a
  exact pad (ap a act) (by decide)

def lower (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) :=
  edge (w.map Fin.succ) 0 p.succ :: valid (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

theorem liftLower (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) :
    Force.extend Fin.succ Γ (lower Γ w p) :=
  fun _ hu => .tail _ (.tail _ (List.mem_map_of_mem hu))

theorem introLower (h : Pf (lower Γ w p)
    (children (w.map Fin.succ) 0 x.succ y.succ) d) :
    Pf Γ (included w p x y) (d+8) := by
  have b := childDepth (w.map Fin.succ) 0 x.succ y.succ
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,edgeDepth,valid,K]
  omega

def selectChild (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :=
  active (w.map Fin.succ) p.succ 0 x.succ :: Γ.map (rename Fin.succ)

theorem liftChild (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :
    Force.extend Fin.succ Γ (selectChild Γ w p x) :=
  fun _ hu => .tail _ (List.mem_map_of_mem hu)

theorem introChild (h : Pf (selectChild Γ w q x)
    (memAt (w.map Fin.succ) q.succ 0 y.succ) d) :
    Pf Γ (children w q x y) (d+6) := by
  have b := childDepth w q x y
  apply h.impI.allI.enlarge _ le_rfl
  simp only [children,price,depth,K] at b ⊢
  omega

end EqLogic
end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEqApply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEqDown
section


/-! # A stronger condition preserves mutual inclusion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Hub.ClassCost
open private extension from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {u : Fin n}

theorem transAt (o : Force.Preorder Γ w)
    (hp : Pf Γ (valid w p) 512) (hq : Pf Γ (valid w q) 512)
    (hu : Pf Γ (valid w u) 512) (uq : Pf Γ (edge w u q) 512)
    (qp : Pf Γ (edge w q p) 512) : Pf Γ (edge w u p) (2^239) :=
  pad (ap (ap (ap (ap (ap (o.trans p q u) hp) hq) hu) uq) qp) (by decide)

theorem downIncl (o : Force.Preorder Γ w)
    (hp : Pf Γ (valid w p) 512) (hq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (h : Pf Γ (included w p x y) H) :
    Pf Γ (included w q x y) (2^241) := by
  have i := liftLower Γ w q
  have u : Pf (lower Γ w q) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have v : Pf (lower Γ w q) (edge (w.map Fin.succ) 0 q.succ) 512 :=
    get List.mem_cons_self
  have k := transAt (o.map i) (carryValid i hp) (carryValid i hq) u v (carryEdge i qp)
  exact pad (introLower (atLower (carryIncl i h) u k)) (by decide)

def four (Γ : List (HF.Formula n)) (w : Site n) (p q x y : Fin n) :=
  eqAt w p x y :: edge w q p :: valid w q :: valid w p :: Γ

theorem persist (o : Force.Preorder Γ w) (law : Expansion Γ w)
    (p q x y : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((eqAt w p x y).imp (eqAt w q x y))))) (2^242) := by
  let Δ := four Γ w p q x y
  have i : Force.extend id Γ Δ := keep fun _ hu => .tail _ (.tail _ (.tail _ (.tail _ hu)))
  have o' : Force.Preorder Δ w := o.map i
  have law' : Expansion Δ w := law.map i
  have hp : Pf Δ (valid w p) 512 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have hq : Pf Δ (valid w q) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have qp : Pf Δ (edge w q p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf Δ (eqAt w p x y) 512 := get List.mem_cons_self
  obtain ⟨a,b⟩ := split law' hp h
  have g := merge law' hq (downIncl o' hp hq qp a) (downIncl o' hp hq qp b)
  apply g.impI.impI.impI.impI.enlarge _ (by decide)
  have h₁ := eqDepth w p x y
  have h₂ := eqDepth w q x y
  simp only [price,depth,edgeDepth,valid,K]
  omega

end EqLogic

theorem eqDown {Ω : List (HF.Formula 1)}
    (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) :
    Pf (context Ω) (descent (.eq 0 1)) (2^242) :=
  EqLogic.persist o h.expand 0 1 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEqDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetActiveMap
section


/-! # Changing the final condition in a tag without changing either witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

namespace Tag
variable {a b c : HF.Formula n}

theorem underAnd (a : HF.Formula n) (f : Prepare.MapProof Γ b c K d) :
    Prepare.MapProof Γ (andF a b) (andF a c) K (d+52) := by
  intro hab hac
  have small (u v : HF.Formula n) (h : price (andF u v) + 64 ≤ K) :
      price v + 64 ≤ K := by
    rw [price,depth_and] at h
    unfold price
    omega
  have bc := (f (small _ _ hab) (small _ _ hac)).impI
  have hi : price (b.imp c) ≤ K := by
    simp only [price,depth_and,depth] at hab hac ⊢
    omega
  have src : Pf (andF a b :: Γ) (andF a b) 0 := get List.mem_cons_self
  have u : price (andF a b) ≤ K := by omega
  have rhs := (bc.weaken (Θ:=andF a b :: Γ) (fun _ i => .tail _ i)).mp (src.right u)
  exact ((src.left u).andI (rhs.enlarge (by omega : _ ≤ K) le_rfl) (by omega)).enlarge
    le_rfl (by omega)

theorem underOr (a : HF.Formula n) (f : Prepare.MapProof Γ b c K d) :
    Prepare.MapProof Γ (orF a b) (orF a c) K (d+6) := by
  intro hab hac
  have small (u v : HF.Formula n) (h : price (orF u v) + 64 ≤ K) :
      price v + 64 ≤ K := by
    rw [price,orF,depth] at h
    unfold price
    omega
  have bc := (f (small _ _ hab) (small _ _ hac)).impI
  have hi : price (b.imp c) ≤ K := by
    simp only [price,orF,depth] at hab hac ⊢
    omega
  let Δ := (a.imp .bot) :: (orF a b) :: Γ
  have src : Pf Δ ((a.imp .bot).imp b) 0 := get (.tail _ List.mem_cons_self)
  have arg : Pf Δ (a.imp .bot) 0 := get List.mem_cons_self
  have h := (bc.weaken (Θ:=Δ) (fun _ i => .tail _ (.tail _ i))).mp (src.mp arg)
  have cap : price (orF a c) ≤ K := by omega
  change price ((a.imp .bot).imp c) ≤ K at cap
  exact h.impI.enlarge (by omega) (by omega)

end Tag

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetActiveMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetActiveTag
section


/-! # Transitivity on a singleton condition tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

namespace Tag

abbrev attached (w : Site n) (q x : Fin n) :=
  andF (valid w x) (Certificate.belowF q x w.carrier w.order)

theorem changeTag (o : Preorder Γ w) (v : Pf Γ (valid w r) 512)
    (link : Pf Γ (edge w r q) (2^239)) (x : Fin n) :
    Prepare.MapProof Γ (attached w q x) (attached w r x) K (2^239+100) := by
  intro a b
  let Δ := attached w q x :: Γ
  have ab : Pf Δ (attached w q x) 0 := get List.mem_cons_self
  have room : price (attached w q x) ≤ K := by omega
  have small : price (andF (valid w q) (edge w q x)) ≤ K := by
    rw [attached,price,depth_and] at a
    change price (Certificate.belowF q x w.carrier w.order) ≤ K
    unfold price
    omega
  have small' : price (andF (valid w r) (edge w r x)) ≤ K := by
    rw [attached,price,depth_and] at b
    change price (Certificate.belowF r x w.carrier w.order) ≤ K
    unfold price
    omega
  have vx := ab.left room
  have h : Pf Δ (andF (valid w q) (edge w q x)) 24 := ab.right room
  have vr := v.weaken (Θ:=Δ) fun _ i => .tail _ i
  have t := (o.trans x q r).weaken (Θ:=Δ) fun _ i => .tail _ i
  have u := link.weaken (Θ:=Δ) fun _ i => .tail _ i
  have out := ap (ap (ap (ap (ap t vx) (h.left small)) vr) u) (h.right small)
  have final := vr.andI out small'
  have cap : price (attached w r x) ≤ K := by omega
  exact (vx.andI final cap).enlarge le_rfl (by decide)

end Tag

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetActiveTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetActive
section


/-! # Active membership is preserved when the condition is strengthened

The empty tag works unchanged. For a singleton tag the old condition
is retained as a witness. Only the edge to it needs to be extended.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

private theorem tagPrice (q x y c d : Fin n) :
    price (Certificate.activeF q x y c d) + 64 ≤ K := by
  have h : depth (Certificate.activeF q x y c d) ≤ 1000 := of_decide_eq_true rfl
  unfold price K
  omega

private theorem tagChange (o : Preorder Γ w) (v : Pf Γ (valid w r) 512)
    (link : Pf Γ (edge w r q) (2^239)) (x y : Fin n) :
    Prepare.MapProof Γ (Certificate.activeF q x y w.carrier w.order)
      (Certificate.activeF r x y w.carrier w.order) K (2^239+330) := by
  have i : extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have j : extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have h := Tag.changeTag (o.map (comp i j)) (carryValid (comp i j) v)
    (carryEdge (comp i j) link) 0
  exact Prepare.closeOne (Tag.underAnd (entry y.succ x.succ 0)
    (Tag.underOr (empty 0) (Prepare.closeOne (Tag.underAnd (doubleton 0 0 1) h))))

theorem active_down (o : Preorder Γ w) (_vq : Pf Γ (valid w q) 512)
    (vr : Pf Γ (valid w r) 512) (link : Pf Γ (edge w r q) (2^239))
    (a : Pf Γ (Certificate.activeF q x y w.carrier w.order) 512) :
    Pf Γ (Certificate.activeF r x y w.carrier w.order) (2^240) := by
  have b := tagChange o vr link x y (tagPrice ..) (tagPrice ..)
  have l := tagPrice q x y w.carrier w.order
  have h := tagPrice r x y w.carrier w.order
  apply (a.cut b).enlarge _ (by decide)
  rw [price,depth]
  unfold price at l h
  omega

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetEqDeny
section



/-! # A forced failure of membership rules out equality below it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Hub.ClassCost
open private extension from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {r s a b : Fin n} {u : HF.Formula 2}

/-- A single proof will treat the two directions of the equation. -/
def Side (x y a b : Fin n) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem Side.map (side : Side x y a b) (f : Fin n → Fin m) : Side (f x) (f y) (f a) (f b) := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem carryTwo (i : Force.extend f Γ Δ) (h : Pf Γ (tr w p (two x y) u) d) :
    Pf Δ (tr (w.map f) (f p) (two (f x) (f y)) u) d := by
  have t := carryTr i h
  rw [SetArithmetic.two_map] at t
  exact t

private theorem selected (law : Expansion Γ w) (side : Side x y a b)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (included w p a b) H := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (split law v h).1
  · exact (split law v h).2

theorem useEq (o : Force.Preorder Γ w) (law : Expansion Γ w) (side : Side x y a b)
    (v : Pf Γ (valid w q) 512) (t : Pf Γ (valid w s) 512)
    (sq : Pf Γ (edge w s q) (2^239)) (act : Pf Γ (active w q z a) 512)
    (eq : Pf Γ (eqAt w s x y) 512) :
    Pf Γ (memAt w s z b) (H+7) := by
  have h := selected law side t eq
  have l := pad (ap (o.refl s) t) (show max (2^238) 512 + 1 ≤ 2^239 by decide)
  exact atChild (atLower h t l) (active_down o v t sq act)

theorem denyEq (o : Force.Preorder Γ w) (law : Expansion Γ w) (side : Side x y a b)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (act : Pf Γ (active w q z a) 512)
    (no : Pf Γ (tr w r (two z b) (N (.mem 0 1))) 512) :
    Pf Γ (tr w r (two x y) (N (.eq 0 1))) (H+22) := by
  let Λ := below Γ w r (two x y) (.eq 0 1)
  have i := intoBelow Γ w r (two x y) (.eq 0 1)
  have s : Pf Λ (valid (w.map Fin.succ) 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have sr : Pf Λ (edge (w.map Fin.succ) 0 r.succ) 512 := get (.tail _ List.mem_cons_self)
  have eq : Pf Λ (eqAt (w.map Fin.succ) 0 x.succ y.succ) 512 := by
    unfold eqAt
    rw [← SetArithmetic.two_map Fin.succ]
    exact get List.mem_cons_self
  have link := transAt (o.map i) (carryValid i vq) (carryValid i vr) s sr (carryEdge i rq)
  have m := useEq (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vq) s link (carryActive i act) eq
  have bad := Force.mp (a:=.mem 0 1) (b:=.bot) (by decide)
    (carryTwo i no) (pad s (by decide : 512 ≤ H+7)) (pad sr (by decide)) m
  exact Force.impI (a:=.eq 0 1) (b:=.bot) (σ:=two x y) (w:=w) (p:=r) (Γ:=Γ)
    (by decide) bad

end EqLogic
end Q5Bounds.Frontend.SetProof.Atoms
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetEqDeny
