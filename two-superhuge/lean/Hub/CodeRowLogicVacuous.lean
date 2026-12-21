import Hub.CodeRowReportAssemble
import Hub.CodeDecoderMonotoneRows
import Hub.TermVector
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowShiftRead
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowBinderAlignPush
import Hub.CodeRowShiftValue
import Hub.CodeRowDecoderWitness
import Hub.CodeRowUnaryLookupBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacuous
section


/-! # Successful vacuity checks at the two relevant quantifier axioms

The ordinary logical selector allows two different subformulas.  The
vacuity test instead selects the pattern with the repeated variable.
The branch receives its successful test at the scanner's own bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badVacuity badLine Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open MP.Witness.Mismatch (index indexMap short)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num from Hub.ClassCost
open private replayHeader finishReport from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport

def pattern (j : Nat) : Pattern := if j = 22 then Pattern.vacuous else Pattern.eliminate

def Case (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (j d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L Z l D M c, AddSeed.Pf Δ (number L) 0 → Parts Δ c (g (f 10)) (g (f 6)) →
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) (pattern j).accept) 0 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) (pattern j).accept) ≤ 2^245 →
    Pf Δ .bot d

private def label (j : Nat) : P := .eq (.var 7) (.lit j)
private def checks : P :=
  .both (.imp (label 22) Pattern.vacuous.accept) (.imp (label 24) Pattern.eliminate.accept)
private def rest : P := .both header (.neg checks)

private theorem failureShape : badVacuity = P.ex 9 (.ex 10 rest) := rfl
private theorem vacLocal : Trail.Local badVacuity := by unfold Trail.Local; decide +kernel

private theorem replay (A : Base Γ) (nk : AddSeed.Pf Γ (number (f 5)) 0)
    (hj : j ≤ 31) (tag : Pf Γ (numeralF (f 5) j) 0) :
    Fits Γ (stage.view (slots f L Z l D M c) (label j)) (2^230) := by
  let T := numeralF (f 5) j
  have nk' := AddSeed.pad (e:=512) (AddSeed.extra T nk) (by decide)
  have t : Calc.Tree (T::Γ) stage.slots (slots f L Z l D M c) stage.reg (.lit j) (f 5) 0 :=
    .lit nk' hj (AddSeed.pad (d:=0) (AddSeed.get List.mem_cons_self) (by decide))
  have r := Calc.Tree.checkVar (t:=stage) (j:=7) (A.map (Force.addContext Γ T))
    (read7 ..) nk' t (by decide)
  intro sm
  exact (r sm).inlineProof tag

private theorem vacTemplate (C : P) (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) C).imp .bot) (2^237+2^231)) :
    Fits Γ (bad (.ex 9 (.ex 10 (.both header (.neg C)))) L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) := by
  let tail : P := .both header (.neg C)
  let τ := slots f L Z l D M c
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have sizes := a.below A b.nl (AddSeed.pad r.head (by decide)) b.head
  have left := smallOf A b.nl a.left sizes.1 (by decide)
  have right := smallOf A b.nl a.right sizes.2 (by decide)
  have equality : Fits Γ (stage.view τ header) (2^230) := replayHeader A r.head a
  have denied : Fits Γ (stage.view τ (.neg C)) (2^237+2^231) := no
  have test := Stage.both equality denied
  have u := Stage.pick (j:=10) (p:=tail) (lim.push c 9) right test
  have v := Stage.pick (j:=9) (p:=.ex 10 tail) lim left u
  exact v.pad (by decide)

private theorem report (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) checks).imp .bot) (2^237+2^231)) :
    Pf Γ (bad badVacuity L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) :=
  finishReport (p:=badVacuity) (f:=f) (vacTemplate checks (f:=f) A b r a no) vacLocal

private theorem inhibit {p q r w : HF.Formula n}
    (choose : p = r.imp w ∨ q = r.imp w)
    (run : Fits Γ r (2^230))
    (h : depth w ≤ 2^245 → Pf (w :: Γ) .bot (2^237)) :
    Fits Γ ((andF p q).imp .bot) (2^237+2^231) := by
  let T := andF p q
  intro sm
  have s : depth T ≤ 2^245 := by
    rw [depth] at sm
    unfold T; omega
  have cost : price T ≤ Strong.K := by unfold price Strong.K; omega
  have both : Pf (T :: Γ) T 0 := get List.mem_cons_self
  have pick : Pf (T :: Γ) (r.imp w) 24 := by
    rcases choose with eq|eq
    · rw [← eq]; exact pad (both.left cost) (by decide)
    · rw [← eq]; exact pad (both.right cost) (by decide)
  unfold T at s
  rw [depth_and] at s
  have sr : depth (r.imp w) ≤ 2^245 := by rcases choose with eq|eq <;> rw [← eq] <;> omega
  rw [depth] at sr
  have fired := Strong.ap pick (extra T (run (by omega)))
  have v : Pf (w :: T :: Γ) .bot (2^237) := by
    apply (h (by omega)).weaken
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact List.mem_cons_self
    exact .tail _ (.tail _ u)
  exact (v.inlineProof fired).impI.enlarge (max_le le_rfl (by unfold price Strong.K T; omega)) (by decide)

private theorem Case.localize (B : Case Γ f j (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    {L Z l D M c : Fin m} (head : Parts Δ c (g (f 10)) (g (f 6)))
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (A : Base Δ) (nk : AddSeed.Pf Δ (number (g (f 5))) 0)
    (hj : j = 22 ∨ j = 24) (tag : Pf Δ (numeralF (g (f 5)) j) 0) :
    Fits Δ ((stage.view (slots (g ∘ f) L Z l D M c) checks).imp .bot) (2^237+2^231) := by
  let τ := slots (g ∘ f) L Z l D M c
  let p := (stage.view τ (label 22)).imp (stage.view τ Pattern.vacuous.accept)
  let q := (stage.view τ (label 24)).imp (stage.view τ Pattern.eliminate.accept)
  let w := stage.view τ (pattern j).accept
  let i := Force.addContext Δ w
  refine inhibit (p:=p) (q:=q) (w:=w) (r:=stage.view τ (label j)) ?_
    (replay A nk (by omega) tag) ?_
  · rcases hj with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  intro hw
  exact B (Force.comp e i) L Z l D M c (b.map i).nl (head.map i) (b.map i)
    (get List.mem_cons_self) hw

private theorem atHeader (hf : Force.extend f seeded Γ) (hj : j = 22 ∨ j = 24)
    (tag : Pf Γ (numeralF (f 5) j) 0) (B : Case Γ f j (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    (L Z l D M : Fin m)
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (r : LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Pf Δ (bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
      (2^239) := by
  let U := andF (number 0) (pairF 0 (g (f 10)).succ (g (f 6)).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (g (f 10)).succ
  have k := Strong.bind Δ U
  have u := Force.comp k (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (g (f 10)).succ (g (f 6)).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have v := Force.comp e u
  have A := lookupBase.map (Force.comp hf v)
  have t := carry v tag
  rw [Line.rename_num] at t
  have denied : Pf (N :: Θ) (rename Fin.succ
      (bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))) (2^238) := by
    rw [badMap]
    exact report (f:=((Fin.succ ∘ g) ∘ f)) (Z:=Z.succ) (l:=l.succ) (L:=L.succ) (D:=D.succ) (M:=M.succ) A (b.map u) (r.map u) a
      (B.localize (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) v a (b.map u) A (r.map u).label hj t)
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) k) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6))
      (g (f 5)) (g (f 4))) h
    (Strong.room ((short ..).trans (by decide))) (localPrice vacLocal ..)) (by decide)

theorem eliminate (scan : Shared) (hf : Force.extend f seeded Γ) (hj : j = 22 ∨ j = 24)
    (tag : Pf Γ (numeralF (f 5) j) 0) (body : Case Γ f j (2^237)) :
    Pf Γ .bot (2^242) :=
  contradictLocal scan vacLocal (Expand.right badLine badVacuity) (by decide) hf (atHeader hf hj tag body)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacuous

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacCase
section




/-! # Reading the repeated slots of a vacuity test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open private Line.rename_comp from Hub.ClassCost
variable {ps : List (HF.Formula 5)} {q : HF.Formula 10}

private theorem PatternCase.vacRun (body : PatternCase ps q (Vac.pattern j) j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0) :
    Vac.Case Γ f j (2^237) := by
  intro m Δ g e L Z l D M c _ _ _ matched sm
  have h := carry e deny
  rw [rename,rename,Line.rename_comp] at h
  exact PatternCase.opened body (f:=g ∘ f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
    (Force.comp hf e) (paid.map e) (test.map e) (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) h (pad matched (by decide)) sm

theorem fromVacPattern (scan : Shared) {q : HF.Formula 10} (sm : depth q ≤ 2000)
    {j : Nat} (hj : j = 22 ∨ j = 24) (body : PatternCase ps q (Vac.pattern j) j) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  refine closePattern sm ?_
  intro n Γ f e payment test tag no
  exact Vac.eliminate scan e hj tag (PatternCase.vacRun body e payment test tag no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacCase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacClose
section





/-! # The two vacuity matrices from invariance at the original line

The forward test in tag 22 reads the antecedent before the stack grows.
The reverse test in tag 24 reads the final consequent after it grows.
The same two addresses are used below the quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Quantified (ambient atLine atExtension allBelow someBelow)
open Distribution (witnesses inherited impLaw allLaw lineAt allAt underImp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open DecoderArithmetic (Build done)
open Children (up bindSlots)

private theorem someAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (someBelow (atExtension i)) =
      Gate.atSomeStack (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Children.answer,Line.rename_ex,Line.rename_and,rename,MP.satMap,MP.satAt,
    Order.renameOrdered]
  rfl

private theorem vacLine (f : Fin 17 → Fin n) (x b : Fin n) :
    let U := f (site 2)
    let D := f (site 3)
    let σ := f 9
    rename (witnesses f x x x b x x x) (Quantified.matrix 2) =
      Quantified.single (sat U D (f 10) σ) (sat U D x σ) (sat U D b σ)
        ((onStacks U D x σ).imp (sat U D b σ)) (each 2 U D σ x) := by
  dsimp only
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,allAt]
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    Quantified.old,atLine,atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

private theorem elimLine (f : Fin 17 → Fin n) (x y i l r b : Fin n) :
    let U := f (site 2)
    let D := f (site 3)
    let σ := f 9
    rename (witnesses f x y i l r b y) (Quantified.matrix 4) =
      Quantified.double (sat U D (f 10) σ) (sat U D l σ) (sat U D r σ) (sat U D b σ) (sat U D y σ)
        ((sat U D l σ).imp (onStacks U D i σ))
        ((sat U D b σ).imp (Gate.atSomeStack U D x σ))
        (Gate.allImp U D i x y σ) (each 4 U D σ y) := by
  dsimp only
  rw [Quantified.matrix,Quantified.double]
  simp only [Line.rename_and,rename,lineAt,allAt,someAt,underImp]
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    Quantified.old,atLine,atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

private theorem someOut (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : UnaryAt Γ 10 a x) :
    Pf Γ ((sat U D a σ).imp (Gate.atSomeStack U D x σ)) (2^233+24) := by
  obtain ⟨_,nt,nx,tag,outer⟩ := h
  have w := Gate.existential (D:=D) A G live na (pad nt (by decide)) (pad nx (by decide)) tag outer
  apply w.left
  apply fit
  have s := Gate.atSomeStackSize U D x σ
  simp only [depth_and,depth,satDepth]
  omega

private theorem finishMatrix (hk : k < 7) {i l r : Fin n}
    (h : Build Γ (rename (witnesses f x y i l r b c) (Quantified.matrix k))
      Strong.K (2^234+8700)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix k))) (2^235) := by
  have bound := (Quantified.checkedMatrix k hk).bound
  have cost : price (rename (witnesses f x y i l r b c) (Quantified.matrix k)) ≤ Strong.K := by
    rw [price,GraphKit.depth_rename]
    unfold Strong.K
    omega
  have last := Quantified.introMatrix k hk _ (h cost)
  rw [inherited] at last
  exact pad last (by decide)

theorem matrix22 (s : Stable ps 2) :
    Tagged ps (bindSlots 8 (Quantified.matrix 2)) 22 (pattern 22) := by
  intro n Γ f e paid test tag X Y Z W h
  change Read Γ X Y Z W (.node (.lit 7) (.node .x (.node (.lit 9) .x))) (f 10) at h
  obtain ⟨x,b,root,left,right⟩ := h.impOut
  obtain ⟨u,allX,hx⟩ := right.unaryOut
  rw [left.xEq] at root
  rw [hx.xEq] at allX
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live := carry e liveAssignment
  let D := f (site 3)
  have node := impLaw (D:=D) A G live (MP.numMap e rootNum) root
  have give := (allLaw (D:=D) A G live root.right allX).2
  have hold := s.every (x:=X) e paid test tag ⟨b,root⟩
  refine finishMatrix (f:=f) (x:=X) (y:=X) (i:=X) (l:=b) (r:=X) (b:=X) (c:=X)
    (k:=2) (by decide) ?_
  rw [vacLine]
  intro cost
  exact pad (((done node).and ((done give).and (done hold))) cost) (by decide)

theorem matrix24 (s : Stable ps 4) :
    Tagged ps (bindSlots 8 (Quantified.matrix 4)) 24 (pattern 24) := by
  intro n Γ f e paid test tag X Y Z W h
  change Read Γ X Y Z W (.node (.lit 7) (.node
    (.node (.lit 9) (.node (.lit 7) (.node .x .y)))
    (.node (.lit 7) (.node (.node (.lit 10) .x) .y)))) (f 10) at h
  obtain ⟨l,r,root,left,right⟩ := h.impOut
  obtain ⟨i,first,inner⟩ := left.unaryOut
  obtain ⟨b,c,second,someX,hc⟩ := right.impOut
  obtain ⟨x,y,m,hx,hy⟩ := inner.impOut
  obtain ⟨u,someB,hu⟩ := someX.unaryOut
  rw [hu.xEq] at someB
  rw [hc.yEq] at second
  rw [hx.xEq,hy.yEq] at m
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live := carry e liveAssignment
  let D := f (site 3)
  have node := impLaw (D:=D) A G live (MP.numMap e rootNum) root
  have branch := impLaw (D:=D) A G live root.right second
  have intro := (allLaw (D:=D) A G live root.left first).1
  have take := someOut (D:=D) A G live second.left someB
  have fire : Pf Γ (Gate.allImp (f (site 2)) D i X Y (f 9)) (2^234) := by
    obtain ⟨_,_,nx,ny,tag,outer,body⟩ := m
    exact Gate.stackImp A G live first.child (pad nx (by decide)) (pad ny (by decide))
      tag outer body
  have hold := s.every (x:=Y) e paid test tag ⟨l,r,b,root,second⟩
  refine finishMatrix (f:=f) (x:=X) (y:=Y) (i:=i) (l:=l) (r:=r) (b:=b) (c:=Y)
    (k:=4) (by decide) ?_
  rw [elimLine]
  intro cost
  exact pad (((done node).and ((done branch).and ((done intro).and
    ((done take).and ((done fire).and (done hold)))))) cost) (by decide)

theorem close22 (scan : Shared) (s : Stable ps 2) :
    Pf (numeralF 5 22 :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 2))) Recognize.budget := by
  have sm := matrixDepth (i:=2) (by decide)
  exact pad (fromVacPattern scan sm (Or.inl rfl)
    (Tagged.finish sm (by decide +kernel) (matrix22 s))) (by decide)

theorem close24 (scan : Shared) (s : Stable ps 4) :
    Pf (numeralF 5 24 :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 4))) Recognize.budget := by
  have sm := matrixDepth (i:=4) (by decide)
  exact pad (fromVacPattern scan sm (Or.inr rfl)
    (Tagged.finish sm (by decide +kernel) (matrix24 s))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacRows
section




/-! # Vacuity from a substitution test at the whole formula

Only the formula's root is requested. A failed comparison at the
designated implication child must therefore give a countertable
omitting the root. The comparator and its stack alignment here are
the same ones used for ordinary instances.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special (Query Missing transferCost)
open Special.Alignment (row rowUse rowSize freeBy zeroAlign rowCost)
open MatrixEval.RejectPath
open private stepMap from Hub.CodeRowUnaryLookupBase

def DeletedCountertables (ps : List (HF.Formula 5)) (k : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ {z x : Fin n}, Position Γ k (f 10) x → Pf Γ (number (f 10)) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) 1 (g z) (g (f 10)) (g (f 10)) s →
      Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^223)

theorem projected (fail : DeletedCountertables ps k)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (q : Query Γ f 1 z (f 10) (f 10)) (ix : Position Γ k (f 10) x)
    (nz : Pf Γ (number z) 0) (ez : Pf Γ (empty z) 0) :
    Pf Γ (row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x) rowCost := by
  let R := row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x
  let N := R.imp .bot
  have i := Force.addContext Γ N
  have bot : Pf (N::Γ) .bot (transferCost - 2^223) := by
    have e' := Force.comp e i
    refine fail e' (paid.map i) (test.map i) (ix.map i) (MP.numMap e' rootNum)
      (extra N nz) (extra N ez) (get List.mem_cons_self) ?_
    intro m Δ g j s ns h
    have w := Force.comp i j
    exact (q.map w).reject (Force.comp e w) (test.map w) ns h
  apply bot.impI.classical.enlarge _ (by decide)
  have s : depth R ≤ 197 := rowSize ..
  change max (max Strong.K (price (N.imp .bot))) (price R) ≤ Strong.K
  simp only [N,price,depth,Strong.K]
  omega

variable {T h τ : Fin n}

theorem inserted (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (stack : Pf Γ (ordered h (f 9) τ) 0) (live : Pf Γ (.mem τ (f (site 2))) 0)
    (zero : Pf Γ (empty z) 0)
    (record : Pf Γ (row false true (f (site 2)) (f (site 4)) (f (site 3)) z z x x) rowCost) :
    Pf Γ (step k (sat (f (site 2)) (f (site 3)) x (f 9))
      (sat (f (site 2)) (f (site 3)) x τ)) (rowCost+34) := by
  let U := f (site 2)
  let T := f (site 4)
  let D := f (site 3)
  have A := lookupBase.map e
  have G := decoderGround.map e
  have l : Pf Γ (.mem τ U) 8192 := pad live (by decide)
  have r : Pf Γ (.mem (f 9) U) 8192 := carry e liveAssignment
  have u : Pf Γ (Special.Alignment.free T τ (f 9)) (2^231+74) := by
    refine freeBy A G (Refl.terms e) l r ?_
    intro m Δ g i w a nw tag
    have c := carry i stack
    rw [Order.renameOrdered] at c
    intro k Θ j ext y
    exact explicitTail (A.map i) (G.map i) (pad c (by decide))
      (DecoderArithmetic.Values.closedMap i paid.adjoin) nw tag ext y
  have b : Pf Γ (Special.Alignment.hole false T τ (f 9) z z) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have w : Pf Γ (law (sat U D x τ) (sat U D x (f 9))) (rowCost+10) :=
    pad (rowUse record (zeroAlign zero l r u b)) (by decide)
  have sm : price (law (sat U D x τ) (sat U D x (f 9))) ≤ Strong.K := by
    apply fit
    simp only [law,depth_and,depth,satDepth]
    decide
  unfold step
  split
  · exact w.right sm
  · exact w.left sm

theorem fromDeleted (hk : k = 2 ∨ k = 4) (fail : DeletedCountertables ps k) : Stable ps k := by
  intro n Γ f e paid test tag x ix h τ _ stack live
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  let E := empty (0 : Fin (n+1))
  let N := number (0 : Fin (n+1))
  let Δ := N :: E :: Θ
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Θ E)
    (Force.addContext (E::Θ) N))
  have nz : Pf Δ N 0 := get List.mem_cons_self
  have ez : Pf Δ E 0 := get (.tail _ List.mem_cons_self)
  have q := wholeQuery (f:=Fin.succ ∘ f) (z:=0) (k:=20+k) (by omega) (by omega)
    (MP.Tag.mapLit (f:=((id ∘ id) ∘ Fin.succ)) (x:=f 5) j tag) nz ez
  have recd := projected fail (f:=Fin.succ ∘ f) (Force.comp e j) (paid.map j)
    (test.map j) q (ix.map j) nz ez
  have st := carry j stack
  rw [Order.renameOrdered] at st
  let Q := step k (sat (f (site 2)) (f (site 3)) x (f 9)) (sat (f (site 2)) (f (site 3)) x τ)
  have t : Pf Δ (rename Fin.succ Q) (rowCost+34) := by
    unfold Q; rw [stepMap]
    exact inserted (f:=Fin.succ ∘ f) (z:=0) (Force.comp e j) (paid.map j) st
      (carry j live) ez recd
  have b : Pf Θ P 0 := get List.mem_cons_self
  have p : price P ≤ Strong.K := of_decide_eq_true rfl
  have sq : price Q + 64 ≤ Strong.K := by
    unfold Q step
    split <;> apply Strong.room <;> rw [depth,satDepth,satDepth] <;> decide
  have use := (t.inlineProof (extra E (b.left p))).inlineProof (b.right p)
  have z := (DecoderArithmetic.Values.zero (lookupBase.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (z.exE (p:=P) (q:=Q) use (of_decide_eq_true rfl) sq) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacData
section




/-! # A filtered table before and after the scanner chooses its registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet Span withSpan priceLimit absent)
open Special (Room querySlots transferCost Missing)
open DecoderArithmetic.Values (num)
open MatrixEval.RejectPath
open Trail (Fits Small)
variable {L Z w₀ h₀ : Fin n}

structure FilterData (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (e i x c r l M v b : Fin n) : Prop where
  active : Force.extend f seeded Γ
  fees : Paid Γ additional
  nz : AddSeed.Pf Γ (number e) 0
  zero : AddSeed.Pf Γ (empty e) 0
  span : Span Γ r e i x (f 10) (f 10)
  table : Filtered Γ (f (site 2)) (f (site 4)) (f (site 3)) e (f 10) c l M v
  path : Deleted Γ e (f 10) c (f (site 2)) (f (site 4)) (f (site 3))
  nr : AddSeed.Pf Γ (number r) 0
  nl : AddSeed.Pf Γ (number l) 0
  nm : AddSeed.Pf Γ (number M) 0
  nv : AddSeed.Pf Γ (number v) 0
  nb : AddSeed.Pf Γ (number b) 0
  step : AddSeed.Pf Γ (successor v b) 0

theorem FilterData.map (a : FilterData Γ f e i x c r l M v b)
    (j : Force.extend g Γ Δ) :
    FilterData Δ (g ∘ f) (g e) (g i) (g x) (g c) (g r) (g l) (g M) (g v) (g b) := by
  have eq := DecoderArithmetic.Values.carry j a.zero
  have s := DecoderArithmetic.Values.carry j a.step
  exact ⟨Force.comp a.active j,a.fees.map j,num j a.nz,eq,a.span.map j,a.table.map j,a.path.map j,
    num j a.nr,num j a.nl,num j a.nm,num j a.nv,num j a.nb,s⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScan
section



/-! # The two scanner tests left after construction of the vacuity countertable

Both projections run at the scanner's own numerical assignments.  Each
field of the packet is available at these assignments before any test
of a relational row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet Span withSpan priceLimit absent)
open Special (Room querySlots transferCost Missing)
open DecoderArithmetic.Values (num)
open MatrixEval.RejectPath
open Trail (Fits Small)
variable {L Z w₀ h₀ : Fin n}

open Special.Counter (Length withLength)

def Scans (Γ : List (HF.Formula n)) (ρ : Fin 20 → Fin n) (r l b M : Fin n) : Prop :=
  Fits Γ (Special.Counter.stage.view (Special.Counter.slots ρ r l b M) Inst.closeCheck) priceLimit ∧
  Fits Γ (Special.Counter.stage.view (Special.Counter.slots ρ r l b M) (absent 1)) priceLimit

def Scan : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
      {e i x c r l M v b : Fin n},
    FilterData Γ f e i x c r l M v b → Length Γ r l → Base Γ →
    ∀ L Z l₀ D M₀ h o a b₀ z w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) → AddSeed.Pf Γ (number o) 0 →
    AddSeed.Pf Γ (numeralF o 1) 0 →
    Room Γ L e o (f 10) (f 10) a b₀ z w →
    Small Γ L r (2^230) → Small Γ L l (2^230) →
    Small Γ L b (2^230) → Small Γ L M (2^230) →
    Scans Γ (querySlots f L Z l₀ D M₀ h e o (f 10) (f 10) a b₀ z w) r l b M

theorem FilterData.missing (data : FilterData Γ f e i x c r l M v b)
    (len : Length Γ r l) (pack : Packet Γ s r l b M) (run : Scan) :
    Missing Γ f 1 e (f 10) (f 10) s := by
  apply pack.missing
  intro m Δ g j A L Z l₀ D M₀ h o a b₀ z w bounds head ss no lit room
  have rr := pack.radius.access j A pack.index bounds.nl ss
  have ll := pack.length.access j A pack.index bounds.nl ss
  have bb := pack.value.access j A pack.index bounds.nl ss
  have mm := pack.modulus.access j A pack.index bounds.nl ss
  have t := run (data.map j) (len.map j) A L Z l₀ D M₀ h o a b₀ z w
    bounds head no lit room rr ll bb mm
  exact ⟨(data.span.map j).check (f:=g ∘ f) A,t⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScanned
section


/-! # Constructing the negative comparison table for the two vacuity rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Hub.ClassCost
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet Span withSpan priceLimit absent)
open Special (Room querySlots transferCost Missing)
open DecoderArithmetic.Values (num)
open MatrixEval.RejectPath
open Trail (Fits Small)
variable {L Z w₀ h₀ : Fin n}

open Special.Counter (Length withLength)

private theorem assemble (run : Scan)
    (active : Force.extend f seeded Γ) (fees : Paid Γ additional)
    (path : Deleted Γ e (f 10) c (f (site 2)) (f (site 4)) (f (site 3)))
    (root : AddSeed.Pf Γ (number (f 10)) 0)
    (nz : AddSeed.Pf Γ (number e) 0) (zero : AddSeed.Pf Γ (empty e) 0)
    (reject : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) 1 (g e) (g (f 10)) (g (f 10)) s →
      Pf Δ .bot (transferCost - 2^224)) :
    Pf Γ .bot (transferCost - 2^224+60000) := by
  have rn := AddSeed.pad root (show 0 ≤ 512 by decide)
  have z : AddSeed.Pf Γ (numeralF e 0) 24 := by
    rw [numeralF]
    exact AddSeed.pad zero (by decide)
  refine pad (withSpan (d:=transferCost - 2^224+50000) (lookupBase.map active)
    (AddSeed.pad nz (by decide)) z rn rn ?_) (by decide)
  intro m Δ g j r i x nr span
  have t := Force.comp active j
  refine pad (withLength (d:=transferCost - 2^224+38000) t nr ?_) (by decide)
  intro m' Θ u k l nl length
  have a := Force.comp t k
  have w := Force.comp j k
  refine pad (Vac.filter (q:=.bot) (d:=transferCost - 2^224)
    (lookupBase.map a) (decoderGround.map a) (fees.map w) (num k nr) nl
    ((u ∘ (g ∘ f)) (site 4)) ((u ∘ (g ∘ f)) (site 3)) (u (g e)) (u (g (f 10)))
    (u (g c)) (of_decide_eq_true rfl) ?_) (by unfold transferCost; decide)
  intro m'' Ξ v step s M V b packet nm nv nb sc table
  have h := Force.comp w step
  have h' := Force.comp k step
  have nr' := num h' nr
  have nz' := num h nz
  have data : FilterData Ξ (v ∘ (u ∘ (g ∘ f))) (v (u (g e))) (v (u i)) (v (u x))
      (v (u (g c))) (v (u r)) (v l) M V b :=
    ⟨Force.comp a step,fees.map h,nz',DecoderArithmetic.Values.carry h zero,
      span.map h',table,path.map h,nr',num step nl,nm,nv,nb,sc⟩
  exact reject h s packet.index (data.missing (length.map step) packet run)

theorem scanned (run : Scan) : DeletedCountertables additional k := by
  intro n Γ f active fees _ z x pos root nz ez no reject
  obtain ⟨c,path⟩ := pos.deletions no
  let X := number (f 10)
  let N := number z
  let E := empty z
  let Δ := E :: N :: X :: Γ
  have i := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X::Γ) N)
    (Force.addContext (N::X::Γ) E))
  have a : Pf Δ .bot (transferCost - 2^224+60000) := by
    refine assemble run (Force.comp active i) (fees.map i) (path.map i)
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self) ?_
    intro m Θ g h s ns miss
    exact reject (Force.comp i h) s ns miss
  exact pad (((a.inlineProof (extra N (extra X ez))).inlineProof (extra X nz)).inlineProof root)
    (by unfold transferCost; decide)

theorem stableOfScan (run : Scan) (hk : k = 2 ∨ k = 4) : Stable additional k :=
  fromDeleted hk (scanned run)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScanned

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingClose
section





/-! # The ordinary and deleted tables both fail the requested lookup

For ordinary substitution a hit would give the comparison denied at the
start of the branch. For vacuity a hit would read back the one deleted
pair. Only closure of the table under the scanner rules is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open Strong (Pf)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Fits Small)
open MatrixEval.RejectPath

namespace Special.Counter
open Alignment (Directory entry)
variable {n k : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {erase insert form : Bool} {U T D x p₀ p₁ l M v c o r z i y a b : Fin n}

theorem target {L Z j D₀ M₀ h t u w p q : Fin n}
    (A : Base Γ) (dir : Directory Γ erase insert U T D x p₀ p₁ l M v)
    (succ : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (no : AddSeed.Pf Γ (number o) 0)
    (lit : AddSeed.Pf Γ (numeralF o k) 0)
    (hk : (if form then 1 else 0) = k)
    (sp : Span Γ r z i y a b)
    (deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ →
      Pf Δ (entry erase insert form (g U) (g T) (g D) (g x) (g p₀) (g p₁)
        (g z) (g a) (g b)) (2^232) → Pf Δ .bot (2^232+200)) :
    Fits Γ (stage.view (slots (querySlots f L Z j D₀ M₀ h t o a b p q u w) r l c M)
      (absent k)) priceLimit := by
  subst k
  refine refuteLookup A dir succ nm no lit sp ?_ ?_ ?_ ?_ ?_ deny
  · exact ⟨.there (.there .here),rfl,rfl⟩
  · exact ⟨.there .here,rfl,rfl⟩
  · exact ⟨.here,rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 24 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {k : Nat} {x z a b r l c M v : Fin n},
    Record Γ k f x z a b r l c M v →
    ∀ L Z l₀ D M₀ h o p q u w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) →
    AddSeed.Pf Γ (number o) 0 → AddSeed.Pf Γ (numeralF o k) 0 →
    Room Γ L (if k = 0 then o else x) o a b p q u w →
    Small Γ L r (2^230) → Small Γ L l (2^230) → Small Γ L c (2^230) → Small Γ L M (2^230) →
    let σ := slots (querySlots f L Z l₀ D M₀ h (if k = 0 then o else x)
      o a b p q u w) r l c M
    test Γ L σ

def Closure : Prop := Need fun Γ _ σ => Fits Γ (stage.view σ Inst.closeCheck) priceLimit

theorem ofClosure (cls : Closure) : Checks := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm
  refine ⟨cls data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm, ?_⟩
  have hk : (if (k == 1) then 1 else 0) = k := by
    have h := data.kind
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  obtain ⟨i,j,hsp⟩ := data.span
  refine target (form:=(k == 1)) (lookupBase.map data.scope) (Alignment.Directory.plain data.table a b)
    data.succ data.factor no lit hk hsp ?_
  intro m Δ g e got
  have h := Strong.carry e data.denied
  rw [rename,Alignment.rowMap,rename] at h
  exact Strong.pad (Strong.ap h got) (by decide)

end Special.Counter

namespace Vac
open Special.Counter (Length priceLimit)
open Special (Room querySlots)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 24 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
      {e i x c r l M v b : Fin n},
    FilterData Γ f e i x c r l M v b → Length Γ r l → Base Γ →
    ∀ L Z l₀ D M₀ h o a b₀ z w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) → AddSeed.Pf Γ (number o) 0 →
    AddSeed.Pf Γ (numeralF o 1) 0 →
    Room Γ L e o (f 10) (f 10) a b₀ z w →
    Small Γ L r (2^230) → Small Γ L l (2^230) →
    Small Γ L b (2^230) → Small Γ L M (2^230) →
    test Γ L (Special.Counter.slots (querySlots f L Z l₀ D M₀ h e o (f 10) (f 10) a b₀ z w) r l b M)

def Closure : Prop := Need fun Γ _ σ =>
  Fits Γ (Special.Counter.stage.view σ Inst.closeCheck) priceLimit

theorem ofClosure (cls : Closure) : Scan := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm
  refine ⟨cls data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm, ?_⟩
  refine Special.Counter.target (form:=true) A (Special.Alignment.Directory.filtered data.table data.path)
    data.step data.nm no lit rfl data.span ?_
  intro m Δ g j got
  exact Strong.pad (Special.Alignment.entryDeny (A.map j).eq got) (by decide)

end Vac
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase
section





/-! # The common interface of the three comparison tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

/-- A single choice fixes the semantic test for a row. -/
inductive Contents (Γ : List (HF.Formula n)) (U T D l M v : Fin n) : Prop
  | one {head N} : Compressed Γ head U T D N l M v → Contents Γ U T D l M v
  | inst {erase insert x p q} : Directory Γ erase insert U T D x p q l M v →
      Contents Γ U T D l M v
  | subst {N V} : Row.Unary.Subst.Finite.Compressed Γ U T D N V l M v →
      Contents Γ U T D l M v

structure Surface (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (L R z : Fin n) : Prop where
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  data : ∃ l M c v U T D, Output Γ t f L R l M c v ∧ MP.Context Γ U ∧
    Ground Γ U ∧ Contents Γ U T D l M v

theorem Contents.map (src : Contents Γ U T D l M v) (i : Force.extend g Γ Δ) :
    Contents Δ (g U) (g T) (g D) (g l) (g M) (g v) := by
  cases src with
  | one data => exact .one (data.map i)
  | inst data => exact .inst (data.map i)
  | subst data => exact .subst (data.map i)

theorem Surface.map (src : Surface Γ t f L R z) (i : Force.extend g Γ Δ) :
    Surface Δ t (g ∘ f) (g L) (g R) (g z) := by
  obtain ⟨l,M,c,v,U,T,D,out,C,G,data⟩ := src.data
  exact ⟨src.pos.map i,src.radius.map i,g l,g M,g c,g v,g U,g T,g D,
    out.map i,C.map i,G.map i,data.map i⟩

def remainingPrice := 2^232 + 2^224 + 2^222

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableSix
section


/-! # Keeping the output table and radius through a six-variable scan

The scanner introduces the row position in register 15. The following five
registers do not shadow it or the radius. The output table needs only the
limit and the values in registers 2, 3, and 4.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Trail (Stage)
open Calc (Tree)
open HistoryAgreement.Graph (Ground)

variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R l M c v U T D : Fin n}

private theorem pushOutput (out : Output Γ t f L R l M c v)
    (x : Fin n) (j : Nat) (hj : 4 < j) :
    Output Γ (t.push j) (Fin.cases x f) L R l M c v :=
  ⟨out.A, out.lim.push x j, out.len.push x (by omega), out.val.push x (by omega),
    out.factor.push x (by omega), out.nlen, out.nfactor, out.nval, out.nlim,
    out.small, out.succ, out.capacity⟩

theorem Output.six (out : Output Γ t f L R l M c v) (z a b x y k : Fin n) :
    Output Γ t.six (Stage.args6 f z a b x y k) L R l M c v := by
  have o := pushOutput out z 15 (by decide)
  have o := pushOutput o a 16 (by decide)
  have o := pushOutput o b 17 (by decide)
  have o := pushOutput o x 18 (by decide)
  have o := pushOutput o y 19 (by decide)
  exact pushOutput o k 20 (by decide)

theorem atSix (out : Output Γ t f L R l M c v)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (C : MP.Context Γ U) (G : Ground Γ U) (src : Contents Γ U T D l M v)
    (z a b x y k : Fin n) (hz : Trail.Small Γ L z 0) :
    Surface Γ t.six (Stage.args6 f z a b x y k) L R z := by
  have p : Tree Γ (t.push 15).slots (Fin.cases z f) (t.push 15).reg (.var 15) z 3 :=
    .reg ⟨.here,rfl,rfl⟩ hz.num.arithmetic
  refine ⟨?_,?_,l,M,c,v,U,T,D,?_,C,G,src⟩
  · exact p.install (j:=16) a (by rw [Calc.avoids]; decide) |>.install (j:=17) b (by rw [Calc.avoids]; decide)
      |>.install (j:=18) x (by rw [Calc.avoids]; decide) |>.install (j:=19) y (by rw [Calc.avoids]; decide)
      |>.install (j:=20) k (by rw [Calc.avoids]; decide)
  · exact radius.install (j:=15) z (by rw [Calc.avoids]; decide) |>.install (j:=16) a (by rw [Calc.avoids]; decide)
      |>.install (j:=17) b (by rw [Calc.avoids]; decide) |>.install (j:=18) x (by rw [Calc.avoids]; decide)
      |>.install (j:=19) y (by rw [Calc.avoids]; decide) |>.install (j:=20) k (by rw [Calc.avoids]; decide)
  · exact out.six z a b x y k

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableSix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
section





/-! # Recovering a strict inequality from a checked pair of arithmetic trees -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_plus Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Unpair.plusDepth from Hub.CodeAddSeedMul

private theorem shiftSum (A : Base Γ) (p : Pf Γ (plus x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e)
    (t : Pf Γ (.eq z w) j) :
    Pf Γ (plus u v w) (max (max d e) j + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (max (max d e) j+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    exact ⟨pad t (by omega),pad (Order.AtRank.symm (by decide) A.eq t) (by omega)⟩
  have h := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [Unpair.plusDepth]; decide) _ _ a (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at h
  exact pad (ap h p) (by omega)

private theorem identify (A : Base Γ) (u : Pf Γ (plus x y z) d)
    (v : Pf Γ (plus x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := plus x y z
  let Q := plus x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := Unpair.LeftProof.sameAdd (x:=x) (y:=y) (u:=z) (v:=w)
    (A.map a).facts.data (A.map a).facts.compare (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((t.inlineProof (extra P v)).inlineProof u) (by omega)

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

private theorem knownAdd (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (plus x y z) 24) :
    Known Γ s f ρ (.bin .add α β) z (max d e + 2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300027+2^226) := by
    refine Calc.openAdd (s:=u) (f:=v) (ρ:=τ) (a:=α) (b:=β) (z:=w) (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_plus] at t'
    have E := identify (A.map ext) (shiftSum (A.map ext) pair X Y (Order.AtRank.refl (by decide) (A.map ext).eq _)) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

private theorem knownNumeral (r : AddSeed.Pf Γ (numeralF x j) 24) (small : j ≤ 31) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let T := numeralF z j
  let a := Force.addContext Δ T
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j small H
  have rhs := Values.carry e r
  rw [Line.rename_num] at rhs
  have b := literalIdentity (x:=z) (A.map a) small (AddSeed.get List.mem_cons_self)
    (AddSeed.extra T rhs)
  exact pad ((b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lhs) (by omega)

private theorem liftKnown (p : HF.Formula n) (h : Known Γ s f ρ α x d) :
    Known (p::Γ) s f ρ α x d := by
  intro m' Δ g a
  exact h (Force.comp (Force.addContext Γ p) a)

private theorem cutKnown (q : AddSeed.Pf Γ p 48) (h : Known (p::Γ) s f ρ α x d) :
    Known Γ s f ρ α x (48+d) := by
  intro m' Δ g e A C n' u v τ z keep H sm
  let T := rename g p
  have k : Force.extend g (p::Γ) (T::Δ) := by
    intro a r
    rcases List.mem_cons.mp r with rfl|w
    · exact List.mem_cons_self
    exact .tail _ (e _ w)
  have w := h k (A.map (Force.addContext Δ T)) u v τ z keep (extra T H) sm
  exact w.inlineProof ((Values.carry e q).enlarge (by decide) le_rfl)

private def amount (k : Nat) := 2^226 + (2^228+48) * k

private theorem knownTree (h : Calc.Tree Γ s f ρ α x k) :
    Known Γ s f ρ α x (amount k) := by
  induction h with
  | @reg x j k r _ =>
    intro _ _ _ ext
    exact Known.pad (e:=amount k) (Known.reg r) (by unfold amount;omega) ext
  | @lit x j k nx hj r =>
    intro _ _ _ ext
    exact Known.pad (e:=amount k) (knownNumeral r hj) (by unfold amount;omega) ext
  | @binary x y z a b k o nz eq l r il ir =>
    let t := Calc.equation o x y z
    have h : Pf (t::Γ) t 24 := get List.mem_cons_self
    have left : Known (t::Γ) s f ρ a x (amount k) := liftKnown t il
    have right : Known (t::Γ) s f ρ b y (amount k) := liftKnown t ir
    have next : Known (t::Γ) s f ρ (.bin o a b) z (amount k+2^228) := by
      have h₁ : max (amount k) (amount k) + 2^228 ≤ amount k + 2^228 := by omega
      have h₂ : max (amount k) (amount k) + 2^227 ≤ amount k + 2^228 := by omega
      cases o
      · intro _ _ _ ext
        exact Known.pad (knownAdd left right h) h₁ ext
      · intro _ _ _ ext
        exact Known.pad (Known.mul left right h) h₁ ext
      · intro _ _ _ ext
        exact Known.pad (Known.pair left right h) h₂ ext
    intro _ _ _ ext
    exact Known.pad (e:=amount (k+1)) (cutKnown eq next)
      (by unfold amount; rw [Nat.mul_succ];omega) ext

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open Logic.Special.Counter (knownTree amount)
variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage B m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

/-- Each operand may be a five-level tree. Specialising the proof of the
right operand uses the extra slot introduced by the left operand. -/
theorem Tree.readLessLong (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 5)
    (r : Tree Γ t.slots f t.reg b y 5)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^231) := by
  let N := (HF.Formula.mem x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (6*2^228+500) := by
    have v := extra N u
    change Pf _ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) 0 at v
    change depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=6*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=6*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
    have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
    have lx := knownTree l (Force.comp e j₁) (A.map (Force.comp e j₁)) t.slots
      (g ∘ f) t.reg x' (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (amount 5) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
    have no : Pf Θ ((HF.Formula.mem (k (g x)) (k (g y))).imp .bot) 0 :=
      carry j (get List.mem_cons_self)
    exact pad (ap no direct) (by unfold amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Tree.readLess (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 3)
    (r : Tree Γ t.slots f t.reg b y 3)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^231) :=
  Tree.readLessLong A (l.raise (by decide)) (r.raise (by decide)) u sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableHit
section





/-! # Writing the guarded conclusion of a comparison clause

The guard and the row use the same three values. After evaluating
both additions, cut in the strict inequality so that its derivation
and the arithmetic table writer contribute by their maximum height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

open MatrixEval.Table (row)

private def guard (β γ : E) : P :=
  .lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.var 15) β) γ) (.var 14)

theorem Issue.map (p : Issue Γ j z a b h l M v e) (i : Force.extend g Γ Δ) :
    Issue Δ j (g z) (g a) (g b) (g h) (g l) (g M) (g v) e := by
  intro _ _ _ k y r w s u B addr md lt
  exact p (Force.comp i k) y r w s u B addr md lt

private theorem Output.afterSum (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg (.var 15) z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fa : avoids 11 β) (fb : avoids 11 γ)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (issue : Issue Γ j z a b h l M v e)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (first : Pf Γ (plus z a x) 48) (last : Pf Γ (plus x b y) 48)
    (test : Strong.Pf Γ (t.view f (guard β γ)) 0)
    (bound : depth (t.view f (guard β γ)) ≤ 2^245) :
    Fits Γ (t.view f (row j (.var 15) β γ)) (max e (2^231)+2^224+17100) := by
  have total := Tree.add ny last (Tree.add nx first az aa) (ab.raise (by decide : 3 ≤ 4))
  have less := Tree.readLessLong (t:=t) a₀.A total (radius.raise (by decide)) test bound
  let H := HF.Formula.mem y R
  have i := Force.addContext Γ H
  have out := (a₀.map i).atSum hj (AddSeed.extra H nh) (AddSeed.extra H tag) (az.map i) (aa.map i) (ab.map i)
    (by rw [avoids]; decide) fa fb (AddSeed.extra H nx) (AddSeed.extra H ny) (AddSeed.extra H radius.numeric)
    (AddSeed.extra H first) (AddSeed.extra H last) (get List.mem_cons_self) (Issue.map issue i)
  intro size
  refine (less.cut (out size)).enlarge ?_ (by omega)
  change max (max Strong.K (price (H.imp (t.view f (row j (.var 15) β γ))))) Strong.K ≤ Strong.K
  simp only [H,price,Strong.K,depth]
  omega

theorem Output.hit (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg (.var 15) z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fa : avoids 11 β) (fb : avoids 11 γ)
    (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (Trail.Stage.Clause.hit j β γ)) (max e (2^231)+2^224+2^220) := by
  intro size
  let P := t.view f (guard β γ)
  let Q := t.view f (row j (.var 15) β γ)
  let N := Q.imp .bot
  change depth (P.imp Q) ≤ 2^245 at size
  rw [depth] at size
  let cost := max e (2^231)+2^224
  suffices bad : Strong.Pf (N::P::Γ) .bot (cost+24000) by
    have src : Strong.Pf (P::Γ) Q (cost+24100) := by
      refine bad.impI.classical.enlarge ?_ (by omega)
      simp only [price,N,Strong.K,depth]
      omega
    change Strong.Pf Γ (P.imp Q) _
    refine src.impI.enlarge ?_ (by unfold cost; omega)
    simp only [price,Strong.K,depth]
    omega
  have s := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  refine Strong.pad (add (d:=cost+20500) (a₀.A.map s)
    (Values.num s az.numeric) (Values.num s aa.numeric) ?_) (by omega)
  intro Δ i nx first
  have u := Force.comp s i
  refine Strong.pad (add (d:=cost+17101) (a₀.A.map u) (pad nx (by decide))
    (Values.num u ab.numeric) ?_) (by omega)
  intro Θ k ny last
  have twice := Force.comp i k
  have ext := Force.comp u k
  have test := Strong.carry twice (Strong.get (Γ:=N::P::Γ) (p:=P) (d:=0)
    (.tail _ List.mem_cons_self))
  have no := Strong.carry twice (Strong.get (Γ:=N::P::Γ) (p:=N) (d:=0) List.mem_cons_self)
  change Strong.Pf Θ (rename (Fin.succ ∘ Fin.succ) (t.view f (guard β γ))) 0 at test
  rw [Stage.view,Line.rename_comp] at test
  change Strong.Pf Θ (rename (Fin.succ ∘ Fin.succ) ((t.view f (row j (.var 15) β γ)).imp .bot)) 0 at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have label := Values.carry ext tag
  rw [Line.rename_num] at label
  have out := (a₀.map ext).afterSum hj (Values.num ext nh) label
    (az.map ext) (aa.map ext) (ab.map ext) fa fb (radius.map ext) (Issue.map issue ext)
    (pad (Values.num k nx) (by decide)) (pad ny (by decide))
    (pad (Unpair.plusMap k first) (by decide)) (pad last (by decide)) test
    (by have aux : depth (t.view f (guard β γ)) ≤ 2^245 := by change depth P ≤ 2^245; omega
        rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  have answer := out (by
    have aux : depth (t.view f (row j (.var 15) β γ)) ≤ 2^245 := by change depth Q ≤ 2^245; omega
    rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  exact Strong.pad (Strong.ap no answer) (by unfold cost; omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableHit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstUse
section


/-! # Universal introduction and elimination for substitution rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad get carry fit ap room bind)
open Rejection.Probe.Logic.Special.Alignment (payload payloadMap)
open private Line.rename_comp Line.rename_and from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U V T D N v i a w t s x y z g : Fin n} {formula : Bool}

theorem compareUse (h : Pf Γ (compare formula U T D N v z x y) d)
    (w : Pf Γ (aligned U T N v z s t) e) :
    Pf Γ (payload formula U T D s t x y) (max d e+10) := by
  have sz := compareSize formula U T D N v z x y
  have p := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at p
  rw [compare,depth] at sz
  have k := (p.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,GraphKit.depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,alignedMap,payloadMap] at k
  exact pad (ap k w) (by omega)

theorem compareIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (aligned (f U) (f T) (f N) (f v) (f z) s t) 0 →
    Pf Δ (payload formula (f U) (f T) (f D) s t (f x) (f y)) d) :
    Pf Γ (compare formula U T D N v z x y) (d+10) := by
  let R := aligned U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := compareSize formula U T D N v z x y
  apply p.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [compare,depth] at size
  simp only [depth,R,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

theorem validAt (h : Pf Γ (valid U T N v) d) (live : Pf Γ (.mem t U) e) :
    Pf Γ (assign U T N v t) (max d e+8) := by
  have a := (h.allE t).enlarge
    (max_le le_rfl (fit ((validSize ..).trans (by decide)))) le_rfl
  rw [rename,rename,assignMap] at a
  exact pad (ap a live) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstBase
section




/-! # Bound variables and logical constants in simultaneous substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Row.Rejection Rejection.Probe Rejection.Probe.Logic.Special
open Rejection.Probe.Logic.Special.Alignment (bound atBound payload Application same sameMap sameIntro sameUse
  Atomic paired linkage)
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {N V h w j' i' : Fin n}

open private Alignment.constantTo from Hub.CodeRowBinderAlignPush

theorem partsOf (a : Pf Γ (aligned U T N V z s t) 0) :
    Pf Γ (.mem s U) 48 ∧ Pf Γ (.mem t U) 72 ∧ Pf Γ (bound T s t z) 72 := by
  have p := MP.parts a ((alignedSize ..).trans (by decide))
  have q := MP.parts p.2.1 p.2.2.2
  have r := MP.parts q.2.1 q.2.2.2
  exact ⟨q.1,r.1,r.2.1⟩

theorem stepBound (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (compare false U T D N V z a a) 180 := by
  refine compareIntro (d:=170) ?_
  intro m Δ g e s t h
  exact pad (atBound (partsOf h).2.2 (carry e lt) (MP.numMap e na) (MP.Tag.mapTag e tag)) (by decide)

theorem stepConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (compare true U T D N V z a a) (2^232+2400) := by
  refine compareIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((Alignment.constantTo p q).andI (Alignment.constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftReverse
section





/-! # Reversing variable comparisons on two live stacks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)
open private Shifted.valueMap from Hub.CodeRowShiftValue
variable {j k : Nat} {u v w y : Fin n}

private theorem reverseAtValue (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (r : Pf Γ (.mem t U) 8192) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) (given : Pf Γ (tripleF T b t y) 0)
    (first : Pf Γ (tripleF T a s x) 0) : Pf Γ (tripleF T a s y) (max d (2^231)+512) := by
  let R := tripleF T b t x
  have e := Force.addContext Γ R
  have p := Rejection.Term.variableUnique (A.map e) (G.map e)
    (extra R terms) (extra R r) (extra R nb) (extra R tb) hk
    (extra R given) (x:=x) (get List.mem_cons_self)
  have q := pad (ap (p.impI.enlarge
    (max_le le_rfl (fit (by simp only [depth,R,tripleDepth];decide))) le_rfl)
      (equalUse fwd first)) (show _ ≤ max d (2^231)+8 by omega)
  have h := Shifted.valueMap (A.eq.push (.eq y x)) (T:=T) (b:=a) (t:=s)
    (y:=y) (h:=x) (extra _ first) (get List.mem_cons_self)
  exact pad (h.inlineProof q) (by omega)

private theorem reverseAt (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) (given : Pf Γ (tripleF T b t y) 0) :
    Pf Γ (tripleF T a s y) (max d (2^232)+600) := by
  have q := totality A G paid terms l na
  let P := tripleF T.succ a.succ s.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have eq := carry e fwd
  rw [equalMap] at eq
  have b₀ := carry e given
  rw [tripleMap] at b₀
  have w := reverseAtValue (A.map e) (G.map e) h (carry e r) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hk eq b₀ (x:=0) (get List.mem_cons_self)
  refine pad (q.exE (e:=max d (2^231)+512) (p:=P) (q:=tripleF T a s y) ?_
    (room ((totalSize ..).le.trans (by decide))) (room ((tripleDepth ..).le.trans (by decide)))) (by omega)
  rw [tripleMap]
  exact w

/-- Source totality provides a value before target uniqueness identifies
that value with the actual output supplied by the reverse direction. -/
theorem reverseVariable (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) :
    Pf Γ (equalAt T t s b a) (max d (2^232)+608) := by
  let P := tripleF T.succ b.succ t.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have eq := carry e fwd
  rw [equalMap] at eq
  have w := reverseAt (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    h (carry e l) (carry e r) (MP.numMap e na) (MP.numMap e nb) (MP.Tag.mapTag e tb) hk
    eq (y:=0) (get List.mem_cons_self)
  apply w.impI.allI.enlarge _ (by omega)
  simp only [Strong.K,price,depth,P,tripleDepth]
  decide

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBoth
section



/-! # Simultaneous forward and reverse transfer on a given pair of stacks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)

variable {j k : Nat} {u v w y : Fin n}

def pairedTerms (head : Bool) (U T D N z a b : Fin n) :=
  andF (matching head false U T D N z a b) (reverseMatch head U T D N z a b)

theorem pairedTermsMap (f : Fin n → Fin m) :
    rename f (pairedTerms head U T D N z a b) =
      pairedTerms head (f U) (f T) (f D) (f N) (f z) (f a) (f b) := by
  rw [pairedTerms,Line.rename_and,matchingMap,reverseMatchMap]
  rfl

theorem pairedTermsSize (head : Bool) (U T D N z a b : Fin n) :
    depth (pairedTerms head U T D N z a b) ≤ 201 := by
  cases head
  · exact scannedBothSize false U T D N z b a
  exact scannedBothSize true U T D N z a b

theorem pairedUse (h : Pf Γ (pairedTerms head U T D N z a b) d)
    (u : Pf Γ (matchingAt head U T N z s t) 0) :
    Pf Γ (equalAt T s t a b) (d+34) ∧ Pf Γ (equalAt T t s b a) (d+34) := by
  have k := fit ((pairedTermsSize head U T D N z a b).trans (by decide))
  refine ⟨pad (matchingUse (h.left k) u) (by omega),?_⟩
  have v := h.right k
  unfold reverseMatch at v
  refine pad (rowUse (e:=0) (s:=t) (t:=s) v ((matchingSize ..).trans (by decide)) ?_) (by omega)
  rw [matchingAtMap]
  exact u

private theorem reverseIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (equalAt (f T) t s (f b) (f a)) d) :
    Pf Γ (reverseMatch head U T D N z a b) (d+10) := by
  let R := matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H R)
  have p := body j 0 1 (get List.mem_cons_self)
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  have h := matchingSize head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  simp only [Strong.K,price,max_le_iff,depth,R,Function.comp_apply,equalSize]
  omega

theorem pairedIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (equalAt (f T) s t (f a) (f b)) d ∧ Pf Δ (equalAt (f T) t s (f b) (f a)) d) :
    Pf Γ (pairedTerms head U T D N z a b) (d+34) := by
  have h : Pf Γ (matching head false U T D N z a b) (d+10) :=
    matchingIntro (fun e s t u => (body e s t u).1)
  exact pad (h.andI (reverseIntro (fun e s t u => (body e s t u).2))
    (fit ((pairedTermsSize ..).trans (by decide)))) (by omega)

theorem pairedVariables (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (matching head false U T D N z a b) d) :
    Pf Γ (pairedTerms head U T D N z a b) (max d (2^232)+700) := by
  refine pad (pairedIntro (d:=max d (2^232)+650) ?_) (by omega)
  intro m Δ f e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have p := carry e fwd
  rw [matchingMap] at p
  have q : Pf Δ (equalAt (f T) s t (f a) (f b)) (max d 0+10) := matchingUse p c
  have bck := reverseVariable (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid) h
    (pad l (by decide)) (pad r (by decide)) (MP.numMap e na) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hk q
  exact ⟨pad q (by omega),pad bck (by omega)⟩

theorem scannedVariables (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged j a u) 0) (tb : Pf Γ (tagged k b v) 0) (hj : j ≤ 1) (hk : k ≤ 1)
    (fwd : Pf Γ (scanned head false U T D N z a b) d) :
    Pf Γ (scannedBoth head U T D N z a b) (max d (2^232)+700) := by
  cases head
  · exact pairedVariables (head:=false) A G paid terms nb na ta hj fwd
  exact pairedVariables (head:=true) A G paid terms na nb tb hk fwd

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBoth
