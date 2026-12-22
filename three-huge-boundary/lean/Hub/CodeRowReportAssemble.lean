import Hub.CodeRowLogicOpen
import Hub.CodeRowFlagLow
import Hub.CodeRowFlagCompare
import Hub.CodeRowGateRejectKey
import Hub.CodeRowMPTagInjective
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowTrailEnter
import Hub.TermVector
import Hub.CodeRowMPReachModulusOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicReflMatrix
import Hub.CodeSetExtractInput
import Hub.CodeJointLocalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssemble
section


/-! # Building the bounded rejection test from three local comparisons

The test for a matching context index is immaterial if even the
implication comparison on the right fails. We use conjunction
elimination under a refutation and introduce all seven witnesses
under one search limit, in their actual register order.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.RejectPath (badMP)
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Small Stage)
open Trail.Loaded (loaded tag)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v U A J B p G q H r s : Fin n}

open private Line.rename_and Line.rename_num from Hub.ClassCost
namespace Assembly

theorem rejectSecond {a b : HF.Formula n} (h : Fits Γ (b.imp .bot) d) :
    Fits Γ ((andF a b).imp .bot) (max d 24+3) := by
  intro s
  have t : depth (andF a b) ≤ 2^245 := by rw [depth] at s; omega
  have r : price (andF a b) ≤ Strong.K := by unfold price Strong.K; omega
  have v : Strong.Pf (andF a b :: Γ) (andF a b) 0 := Strong.get List.mem_cons_self
  have x := h (by rw [depth,depth];rw [depth_and] at t;omega)
  exact (Strong.ap (Strong.extra _ x) (v.right r)).impI.enlarge
    (max_le le_rfl (by unfold price Strong.K;omega)) le_rfl

theorem compare {f : Fin 17 → Fin n}
    (a : Fits Γ (stage.view f header) d)
    (b : Fits Γ (stage.view f payload) d)
    (r : Fits Γ ((stage.view f implication).imp .bot) d) :
    Fits Γ (stage.view f checks) (max d 24 + 51) := by
  have neg : Fits Γ (stage.view f (.neg (.both sameIndex implication))) (max d 24+3) :=
    rejectSecond (a:=stage.view f sameIndex) r
  exact (Stage.both a (Stage.both b neg)).pad (by omega)

theorem sevenAt {f : Fin 10 → Fin n} {t : P}
    (lim : loaded.Limit f L) (w : Limits Γ L U A J B p G q)
    (body : Fits Γ (stage.view (pushSeven f U A J B p G q) t) d) :
    Fits Γ (loaded.view f (seven t)) (max (2^230) d+420) := by
  have a := lim.push U 9
  have b := a.push A 10
  have c := b.push J 11
  have g := c.push B 12
  have h := g.push p 13
  have k := h.push G 14
  have p₇ := Stage.pick (j:=15) (p:=t) k w.rightPayload body
  have p₆ := Stage.pick (j:=14) (p:=.ex 15 t) h w.rightHead p₇
  have p₅ := Stage.pick (j:=13) (p:=.ex 14 (.ex 15 t)) g w.leftPayload p₆
  have p₄ := Stage.pick (j:=12) (p:=.ex 13 (.ex 14 (.ex 15 t))) c w.hypothesis p₅
  have p₃ := Stage.pick (j:=11) (p:=.ex 12 (.ex 13 (.ex 14 (.ex 15 t)))) b w.leftIndex p₄
  have p₂ := Stage.pick (j:=10) (p:=.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 t))))) a w.result p₃
  have p₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 t))))))
    lim w.index p₂
  exact p₁.pad (by omega)

theorem label (C : Base Γ) (g : AddSeed.Pf Γ (numeralF k 28) 20000) :
    Strong.Pf Γ (bad (Trail.Loaded.tag 28) L Z X l D M i h k v) (2^221) := by
  let T := Trail.Native.tag k 28
  have w : DecoderArithmetic.Build Γ T AddSeed.K 20036 := by
    apply DecoderArithmetic.Build.one (d:=20024) k
    rw [Line.rename_and,Line.rename_num]
    exact (DecoderArithmetic.done (C.facts.data.basis.env.refl k)).and (DecoderArithmetic.done g)
  have y : AddSeed.Pf Γ T 20036 := w (by
    unfold T Trail.Native.tag
    rw [price,depth_ex,depth_and,depth]
    have := literalSizeAll (0 : Fin (n+1)) 28
    unfold AddSeed.K GroundMatrix.Terms.Addition.cap
    omega)
  have a := Trail.Loaded.tagBefore (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i)
    (h:=h) (k:=k) (v:=v) (j:=28) (C.map (Force.addContext Γ T)) (by decide)
    (Strong.get List.mem_cons_self)
  exact Strong.pad (a.inlineProof (y.enlarge (by decide) le_rfl)) (by decide)

end Assembly

theorem MPAtoms.localMP (a : MPAtoms) : LocalMP := by
  intro n Γ L Z X l D M i h k v U A J B p G q H r s r'₁ r'₂ C f b g t w no
  let σ := pack v k h i M D l L Z X
  let τ := Assembly.slots L Z X l D M i h k v U A J B p G q
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have z : Fits Γ (Assembly.stage.view τ Assembly.checks) (max (2^237) 24+51) :=
    Assembly.compare (f:=τ) (a.header C f.head t.head)
      (a.payload C f.payload t.top t.left t.first t.right) (a.reject C b.nl w no)
  have m := Assembly.sevenAt (t:=Assembly.checks) lim w z
  have g' : Fits Γ (loaded.view σ (Trail.Loaded.tag 28)) (2^221) :=
    Trail.done (Assembly.label (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i)
      (h:=h) (v:=v) C g)
  have test : Fits Γ (bad badMP L Z X l D M i h k v) (2^238) := by
    rw [Assembly.mpShape]
    exact (Stage.both g' m).pad (by decide)
  apply test
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have small := Trail.mpLocal
  unfold Trail.Local at small
  exact (ready.bound σ badMP).trans (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields
section



/-! # The eight witness registers of a generalisation test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower.MatrixEval (P)
open LaverWA0 VonNeumannArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail.Loaded (loaded)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {L h v c a t y u d j b r s p w : Fin n}

def stage := ((((((((loaded.push 9).push 10).push 11).push 12).push 13).push 14).push 15).push 16)

def pushEight (f : Fin 10 → Fin n) (c t u d j b p w : Fin n) : Fin 18 → Fin n :=
  Fin.cases w (Fin.cases p (Fin.cases b (Fin.cases j
    (Fin.cases d (Fin.cases u (Fin.cases t (Fin.cases c f)))))))

def slots (L Z X l D M i h k v c t u d j b p w : Fin n) : Fin 18 → Fin n :=
  pushEight (pack v k h i M D l L Z X) c t u d j b p w

structure Fields (Γ : List (HF.Formula n)) (h v c a t y u d j b r s p w : Fin n) : Prop where
  header : Parts Γ c a h
  outer : Parts Γ t y a
  body : Parts Γ u d y
  child : Parts Γ j r s
  inner : Parts Γ b p r
  payload : Parts Γ s w v

structure Limits (Γ : List (HF.Formula n)) (L c t u d j b p w : Fin n) : Prop where
  c : Trail.Small Γ L c (2^230)
  t : Trail.Small Γ L t (2^230)
  u : Trail.Small Γ L u (2^230)
  d : Trail.Small Γ L d (2^230)
  j : Trail.Small Γ L j (2^230)
  b : Trail.Small Γ L b (2^230)
  p : Trail.Small Γ L p (2^230)
  w : Trail.Small Γ L w (2^230)

def eight (q : P) :=
  P.ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))))))

theorem Fields.map (f : Fields Γ h v c a t y u d j b r s p w) (e : Force.extend g Γ Δ) :
    Fields Δ (g h) (g v) (g c) (g a) (g t) (g y) (g u) (g d) (g j) (g b) (g r) (g s) (g p) (g w) :=
  ⟨f.header.map e, f.outer.map e, f.body.map e, f.child.map e, f.inner.map e, f.payload.map e⟩

theorem Fields.limits (f : Fields Γ h v c a t y u d j b r s p w)
    (A : Base Γ) (nl : Pf Γ (number L) 0)
    (nh : Pf Γ (number h) 48) (nv : Pf Γ (number v) 48)
    (hh : Pf Γ (.mem h L) 0) (vv : Pf Γ (.mem v L) 0) :
    Limits Γ L c t u d j b p w := by
  have hd := f.header.below A nl nh hh
  have ot := f.outer.below A nl f.header.right hd.2
  have bd := f.body.below A nl f.outer.right ot.2
  have pl := f.payload.below A nl nv vv
  have ch := f.child.below A nl f.payload.left pl.1
  have inn := f.inner.below A nl f.child.right ch.2
  exact ⟨smallOf A nl f.header.left hd.1 (by decide),
    smallOf A nl f.outer.left ot.1 (by decide),
    smallOf A nl f.body.left bd.1 (by decide),
    smallOf A nl f.body.right bd.2 (by decide),
    smallOf A nl f.child.left ch.1 (by decide),
    smallOf A nl f.inner.left inn.1 (by decide),
    smallOf A nl f.inner.right inn.2 (by decide),
    smallOf A nl f.payload.right pl.2 (by decide)⟩

open Trail (Stage Fits)

theorem eightAt {f : Fin 10 → Fin n} {q : P} {e : Nat}
    (lim : loaded.Limit f L) (z : Limits Γ L c t u d j b p w)
    (body : Fits Γ (stage.view (pushEight f c t u d j b p w) q) e) :
    Fits Γ (loaded.view f (eight q)) (max (2^230) e+480) := by
  have l₁ := lim.push c 9
  have l₂ := l₁.push t 10
  have l₃ := l₂.push u 11
  have l₄ := l₃.push d 12
  have l₅ := l₄.push j 13
  have l₆ := l₅.push b 14
  have l₇ := l₆.push p 15
  have p₈ := Stage.pick (j:=16) (p:=q) l₇ z.w body
  have p₇ := Stage.pick (j:=15) (p:=.ex 16 q) l₆ z.p p₈
  have p₆ := Stage.pick (j:=14) (p:=.ex 15 (.ex 16 q)) l₅ z.b p₇
  have p₅ := Stage.pick (j:=13) (p:=.ex 14 (.ex 15 (.ex 16 q))) l₄ z.j p₆
  have p₄ := Stage.pick (j:=12) (p:=.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))) l₃ z.d p₅
  have p₃ := Stage.pick (j:=11) (p:=.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q))))) l₂ z.u p₄
  have p₂ := Stage.pick (j:=10) (p:=.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q))))))
    l₁ z.t p₃
  have p₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16 q)))))))
    lim z.c p₂
  exact p₁.pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderTags
section



/-! # The two labels in the universal rule

The outer proof label is 29. The test for a malformed formula
also asks whether its head differs from 9. For this negative test,
read the literal in the bounded expression and move it along the
equality to the head register.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open SetArithmetic (rename)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Strong (Pf get pad ap)
open Trail (Fits)
open Calc (Tree)
open GraphKit (depth)
open private Line.rename_num from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {s : Trail.Stage B m} {f : Fin m → Fin n}
  {L Z X l D M i h k v c t u d j b p w z : Fin n}

private theorem nine (A : Base Γ) (eq : Pf Γ (.eq z t) 0)
    (lit : Pf Γ (numeralF z 9) (2^225)) : Pf Γ (numeralF t 9) (2^226) := by
  have a : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => z) (fun _ => t) 5 :=
    fun _ => ⟨pad eq (by decide), Order.AtRank.symm (by decide) A.eq eq⟩
  have b := literalSizeAll (0 : Fin 1) 9
  have u := Order.AtRank.congr A.eq (numeralF 0 9) (by unfold Strong.K; omega)
    _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u lit) (by omega)

private theorem negative (A : Base Γ) (reg : Flag.Register s f 10 t)
    (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Fits Γ ((s.view f (.eq (.var 10) (.lit 9))).imp .bot) (2^237) := by
  let T := s.view f (.eq (.var 10) (.lit 9))
  intro size
  change depth (T.imp .bot) ≤ _ at size
  rw [depth] at size
  have sm : depth T ≤ 2^245 := by omega
  have e := Force.addContext Γ T
  obtain ⟨i,hi,ht⟩ := reg
  have bad : Pf (T :: Γ) .bot (2^226+1+2^230) := by
    refine Calc.readTest (s:=s) (f:=f) (a:=.lit 9) (A.map e) 10 i hi ht
      (get List.mem_cons_self) sm le_rfl ?_
    intro m Δ g inc x y eq right _
    have ext := Force.comp e inc
    have A' := A.map ext
    have q := Calc.openLiteral A' 9 (by decide) right
    have neg := Strong.carry ext no
    rw [rename,Line.rename_num,rename] at neg
    exact ap neg (nine A' eq q)
  apply bad.impI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

theorem labels (A : Base Γ) (nk : AddSeed.Pf Γ (number k) 0)
    (t29 : Pf Γ (numeralF k 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w)
      (Trail.Loaded.tag 29)) (2^237) ∧
    Fits Γ ((stage.view (slots L Z X l D M i h k v c t u d j b p w)
      (.eq (.var 10) (.lit 9))).imp .bot) (2^237) := by
  let f := slots L Z X l D M i h k v c t u d j b p w
  have outer : Flag.Register stage f 7 k :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
  have inner : Flag.Register stage f 10 t :=
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  have h29 : Tree Γ stage.slots f stage.reg (.lit 29) k 0 :=
    .lit (AddSeed.pad nk (by decide)) (by decide) t29.arithmetic
  exact ⟨(Tree.checkVar (t:=stage) (f:=f) (j:=7) A outer
    (AddSeed.pad nk (by decide)) h29 (by decide)).pad (by decide),negative A inner no⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderTags

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicCompare
section






/-! # Eliminating an empty selector and excluding a wrong literal

Both proofs open the actual bounded graphs in the search. An
inequality with right side zero is impossible. An equality with
a wrong tag contradicts the current row's numeral.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open MatrixEval.Limited (compareAt wks graph top prev)
open Calc (test openBound openLiteral)

theorem emptyCase (A : Base Γ) (t : Pf Γ (s.view f (.lt (.lit 0) (.lit 0))) 0)
    (ht : depth (s.view f (.lt (.lit 0) (.lit 0))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  change Pf Γ (test s.slots f (compareAt s.reg (.lit 0) (.lit 0) true)) 0 at t
  change depth (test s.slots f (compareAt s.reg (.lit 0) (.lit 0) true)) ≤ _ at ht
  rw [compareAt] at t ht
  refine pad (openBound (d:=2^227+240) t ht le_rfl ?_) (by decide)
  intro n₁ Δ g w x _ _ q _ sq
  refine openBound q sq le_rfl ?_
  intro n₂ Θ r h z _ right lt _ _
  have F := A.map (Force.comp w h)
  rw [show r ∘ Fin.cases x (g ∘ f) = Fin.cases (r x) (r ∘ g ∘ f) from
    funext (Fin.cases rfl fun _ => rfl)] at right lt
  have zero := openLiteral F 0 (by decide) right
  rw [numeralF] at zero
  have no : Pf Θ ((HF.Formula.mem (r x) z).imp .bot) (2^225+2) :=
    (zero.allE (r x)).enlarge (of_decide_eq_true rfl) le_rfl
  change Pf Θ (test _ _ (RawEndpoint.lt prev MatrixEval.Limited.top)) 0 at lt
  rw [test,prev,MatrixEval.Limited.top,less,ltAtMap] at lt
  let L := ltAt (r x) z
  have a := ltTo (x:=r x) (y:=z) (F.facts.map (Force.addContext Θ L))
    (AddSeed.get List.mem_cons_self)
  have b : Pf Θ (.mem (r x) z) (2^220) := (a.enlarge (by decide) le_rfl).inlineProof lt
  exact pad (ap no b) (by decide)

theorem wrongCase (A : Base Γ) (C : MP.Context Γ U)
    (reg : Flag.Register s f 7 k) (hi : i < 27) (hj : j < 27) (ne : i ≠ j)
    (tag : Pf Γ (numeralF k j) 0)
    (t : Pf Γ (s.view f (.eq (.var 7) (.lit i))) 0)
    (ht : depth (s.view f (.eq (.var 7) (.lit i))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  obtain ⟨a,ha,hk⟩ := reg
  refine pad (Calc.readTest (s:=s) (f:=f) (a:=.lit i) (d:=2^226) A 7 a ha hk t ht le_rfl ?_)
    (by decide)
  intro m Δ g e x y eq right _
  have num := openLiteral (A.map e) i (by omega) right
  have tag' := carry e tag
  rw [Line.rename_num] at tag'
  let V := numeralF y i
  have bad := MP.Tag.conflict ((C.map e).map (Force.addContext Δ V)) ne (by omega) (by omega)
    (extra V eq) (get List.mem_cons_self) (pad (extra V tag') (by decide))
  exact pad (bad.inlineProof num) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicLow
section


/-! # The tag guard for a logical axiom

Construct the numeral at the top of the finite tag interval by
successor steps from the actual tag. This supplies its number proof,
literal graph and strict inequality together, with no input for 27.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get extra ap pad)
open SetArithmetic (rename)
open Values (fit room carry)
open GraphKit (depth depth_and depth_ex depth_rename)
open MP.Witness.Reach (Base)
open Calc (Tree)
open Trail.Loaded (loaded)
open private Line.rename_ex Line.rename_and Line.rename_num
  from Hub.ClassCost
open private AddSeed.orLeft from Hub.CodeAddSeedBase
variable {n m j r : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v y : Fin n}

private def high (k : Fin n) (r : Nat) :=
  ex (andF (numeralF 0 r) (.mem k.succ 0))

private theorem highSize (k : Fin n) (hr : r ≤ 31) : depth (high k r) ≤ 500 := by
  have a := literalSizeAll (0 : Fin (n+1)) r
  rw [high,depth_ex,depth_and,depth]
  omega

private theorem highMap (f : Fin n → Fin m) (k : Fin n) (r : Nat) :
    rename f (high k r) = high (f k) r := by
  rw [high,Line.rename_ex,Line.rename_and,Line.rename_num]
  rfl

private theorem advance (A : Base Γ) (hr : r < 31)
    (u : Pf Γ (numeralF y r) 24) (old : k = y ∨ Pf Γ (.mem k y) 24) :
    Pf Γ (high k (r+1)) 26000 := by
  let Y := number y
  have j := Force.addContext Γ Y
  have out : Pf (Y :: Γ) (high k (r+1)) 1048 := by
    refine Values.pickSucc (x:=y) (e:=1000) (A.map j).facts.data (get List.mem_cons_self)
      ((highSize k (by omega)).trans (by decide)) ?_
    intro m Δ f e z _ s
    rw [highMap]
    have b := Force.comp j e
    have g := carry b u
    rw [Line.rename_num] at g
    have mem : Pf Δ (.mem (f k) z) 512 := by
      rcases old with rfl|old
      · exact AddAdvance.selfMember (A.map b).facts.data.basis.env (pad s (by decide))
      have h : Pf Δ (.mem (f k) (f y)) 24 := carry b old
      exact pad (ap (AddAdvance.successorTest (pad s (by decide)) _).2
        (AddSeed.orLeft h (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)
    have lit : Build Δ (numeralF z (r+1)) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f y)
      rw [Line.rename_and,Line.rename_num]
      exact (DecoderArithmetic.done g).and (DecoderArithmetic.done s)
    have c : Build Δ (high (f k) (r+1)) AddSeed.K 548 := by
      apply Build.one (d:=536) z
      rw [Line.rename_and,Line.rename_num]
      exact lit.and (DecoderArithmetic.done mem)
    exact pad (c (fit ((highSize _ (by omega)).trans (by decide)))) (by decide)
  exact pad (out.inlineProof (literalNumber A.facts (by omega) u)) (by omega)

private theorem highAt (A : Base Γ) (hj : j < r) (hr : r ≤ 31)
    (tag : Pf Γ (numeralF k j) 0) : Pf Γ (high k r) (27000*r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : j = r
    · subst j
      exact pad (advance A (by omega) (pad tag (by decide)) (.inl rfl)) (by omega)
    let P := andF (numeralF 0 r) (.mem k.succ 0)
    have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
    have sm := highSize k (show r ≤ 31 by omega)
    rw [high,depth_ex] at sm
    have g : price P ≤ AddSeed.K := fit (by unfold P; omega)
    have out := advance (A.map (Values.bind Γ P)) (by omega) (m.left g) (.inr (m.right g))
    have w : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ (high k (r+1))) 26000 := by
      rw [highMap]
      exact out
    exact pad ((ih (by omega) (by omega)).exE w
      (room ((highSize _ (by omega)).trans (by decide)))
      (room ((highSize _ (by omega)).trans (by decide)))) (by omega)

theorem logicLow (A : Base Γ) (nk : Pf Γ (number k) 0) {j : Nat}
    (hj : j < 27) (tag : Strong.Pf Γ (numeralF k j) 0) :
    Trail.Fits Γ (bad (.lt (.var 7) (.lit 27)) L Z X l D M i h k v) (2^232) := by
  intro sm
  let W := numeralF k j
  have high27 : Strong.Pf Γ (high k 27) (27000*27) := by
    have t := highAt (k:=k) (A.map (Force.addContext Γ W)) hj (by decide)
      (get List.mem_cons_self)
    exact (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof tag
  let P := andF (numeralF 0 27) (.mem k.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have m : Pf Δ P 0 := get List.mem_cons_self
  have g : price P ≤ AddSeed.K := fit (by
    have h := highSize k (by decide : 27 ≤ 31)
    rw [high,depth_ex] at h
    unfold P
    omega)
  have u := Values.bind Γ P
  let Q := number (0 : Fin (n+1))
  have c := Force.addContext Δ Q
  let f := pack v.succ k.succ h.succ i.succ M.succ D.succ l.succ L.succ Z.succ X.succ
  have left : Tree (Q :: Δ) loaded.slots f loaded.reg (.var 7) k.succ 0 :=
    .reg ⟨.there .here,rfl,rfl⟩ (extra Q (pad (Values.num u nk) (by decide)))
  have right : Tree (Q :: Δ) loaded.slots f loaded.reg (.lit 27) 0 0 :=
    .lit (get List.mem_cons_self) (by decide) (extra Q (m.left g))
  let T := bad (.lt (.var 7) (.lit 27)) L Z X l D M i h k v
  have seen : Strong.Pf (Q :: Δ) (rename Fin.succ T) (2^230) := by
    have st : depth (rename Fin.succ T) ≤ 2^245 := by rw [depth_rename]; exact sm
    unfold T at st ⊢
    rw [badMap] at st ⊢
    exact Tree.checkLess (t:=loaded) (A.map (Force.comp u c)) left right
      (extra Q (pad (m.right g) (by decide))) (by decide) (by decide) st
  have num := literalNumber (A.map u).facts (by decide : 27 ≤ 31) (m.left g)
  have b := seen.inlineProof (num.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  exact Strong.pad (high27.exE (p:=P) (q:=T) b
    (Strong.room ((highSize _ (by decide : 27 ≤ 31)).trans (by decide)))
    (by unfold price Strong.K; unfold T; omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBase
section


/-! # Unary proof rows

The tags for universal introduction and weakening carry their child
directly. The substitution tag carries the substitution paired with the
child. In each case the two inner pairs of the child encode its formula.
Only the transfer of truth between assignments depends on that formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Hub.ClassCost
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape child oneChild)
open Children (answer)
open MP (numMap)
open Row.Rejection (lookupLaws)
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

open private Input.liftClosed from Hub.CodeRowInputBook
open private DecoderArithmetic.eliminate DecoderArithmetic.Closed.map
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Hub.CodeSetBlock
open Q5Bounds.Choice.SetForcing

abbrev branch (tag : Fin 17) := HF.Formula.eq 5 tag :: Rejection.tableOf Rejection.registered
abbrev initial (tag : Fin 17) := Order.closed 17 NumberSetup.seed :: branch tag
abbrev Ξ := Rejection.rowOf Rejection.registered

theorem paySeed {p : HF.Formula 17} (h : Pf (initial tag) p d) : Pf (branch tag) p (288+d) :=
  h.inlineProof (extra _ (Input.seedFromBook (f:=Atomic.five (site 1) (site 2)
    (site 3) (site 4) (site 5)) (Rejection.atRow Ξ).valid))

theorem data (tag : Fin 17) : Base (initial tag) ∧ Closed (initial tag) unpair := by
  have k : Force.extend id Rejection.seeded (initial tag) := by
    intro p h
    rw [renameId]
    rcases List.mem_cons.mp h with rfl | i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  exact ⟨Rejection.lookupBase.map k, DecoderArithmetic.Closed.map Rejection.lookupData.2 k⟩

def target (ρ : Fin 17 → Fin n) := rename ρ (oneChild site 10 9 8 7)
theorem size (ρ : Fin 17 → Fin n) : depth (target ρ) ≤ 1000 := by
  rw [target,depth_rename]
  exact (Recognize.shiftMap site 10 9 8 7).input.trans (by decide)

theorem peel (ρ : Fin 17 → Fin n) (a : Closed Γ unpair) (h : Pf Γ (number z) 512)
    (t : Pf (fork Γ z) (target (shiftSlots n 2 ∘ ρ)) (2^244+d)) :
    Pf Γ (target ρ) (2^244+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) (pad h (by decide))
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  have m : Pf Γ (telescope n 2 u) (2^244+3) := l
  have c : Pf (fork Γ z) (rename g (target ρ)) (2^244+d) := by
    rwa [target,Line.rename_comp]
  have b : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock m c b (room ((size ρ).trans (by decide)))) (by omega)

def transfer (ρ : Fin 17 → Fin n) (b τ : Fin n) :=
  andF (.mem τ (ρ 8)) ((answer (ρ ∘ site) b τ).imp (answer (ρ ∘ site) (ρ 10) (ρ 9)))

def assignment (ρ : Fin 17 → Fin n) (b : Fin n) :=
  ex (transfer (Fin.succ ∘ ρ) b.succ 0)

theorem transferSize (ρ : Fin 17 → Fin n) (b τ : Fin n) : depth (transfer ρ b τ) ≤ 950 := by
  have r := Children.answerDepth (ρ ∘ site) b τ
  have s := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
  simp only [transfer,depth_and,depth]
  omega

theorem renameChild (f : Fin n → Fin m) (s : Fin 6 → Fin n) (v y b : Fin n) :
    rename f (child s v y b) = child (f ∘ s) (f v) (f y) (f b) := by
  simp only [Recognize.child,Line.rename_and,rename,Line.rename_number,Children.renamePairAt]
  rfl

theorem renameAnswer (f : Fin n → Fin m) (s : Fin 6 → Fin n) (b τ : Fin n) :
    rename f (answer s b τ) = answer (f ∘ s) (f b) (f τ) := by
  simp only [Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

private theorem deliver (ch : Pf Γ (child (ρ ∘ site) (ρ 7) y b) (2^242))
    (a : Pf Γ (transfer ρ b x) 0) : Pf Γ (target ρ) (2^242+60) := by
  let w := Recognize.shiftFacts (Children.up 3 ∘ site) (Children.up 3 10)
    (Children.up 3 9) (Children.up 3 8) (Children.up 3 7) (2 : Fin 20) 1 0
  let f : Fin 20 → Fin n := Fin.cases x (Fin.cases b (Fin.cases y ρ))
  have h : depth (telescope 17 3 w) ≤ 1000 := by
    have t := size (id : Fin 17 → Fin 17)
    rw [target,depth_rename] at t
    exact t
  have s : price (rename f w) ≤ Strong.K := fit (by
    rw [depth_rename]
    rw [Prepared.telescopeDepth] at h
    omega)
  have z : Pf Γ (rename f w) (2^242+24) := by
    simp only [w,Recognize.shiftFacts,Line.rename_and,renameChild,renameAnswer,rename] at s ⊢
    exact ch.andI a s
  exact Prepared.closeBlock (r:=17) (m:=3) (u:=w) (f:=f) z (fit (h.trans (by decide)))

theorem assemble (ch : Pf Γ (child (ρ ∘ site) (ρ 7) y b) (2^242))
    (a : Pf Γ (assignment ρ b) (2^244)) : Pf Γ (target ρ) (2^244+48) := by
  let P := transfer (Fin.succ ∘ ρ) b.succ 0
  have c := Strong.raise P ch
  rw [renameChild] at c
  have d := deliver (ρ:=Fin.succ ∘ ρ) (x:=0) c (get List.mem_cons_self)
  have h : depth (assignment ρ b) ≤ 4000 := by
    rw [assignment,depth_ex]
    have t := transferSize (Fin.succ ∘ ρ) b.succ 0
    omega
  refine a.exE (p:=P) (e:=2^242+60) (q:=target ρ) ?_ (room h) (room ((size ρ).trans (by decide)))
  rw [target,Line.rename_comp]
  exact d

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader
section



/-! # Reading the header in a binder row

The header and node shape occur in every row. The numeral for
universal introduction needs the extra equality in that branch.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open MP.Witness.Mismatch (index short indexMap)
open private MP.Witness.Mismatch.fromHeader
  from Hub.CodeRowMPReachModulusOpen

open AddSeed (Pf pad) in
open DecoderArithmetic.Values (carry) in
private theorem headerFromFields {Γ : List (HF.Formula 17)} (A : Base Γ)
    (l : Pf Γ (Recognize.shape 11 6 5 4) 0) (h : Pf Γ (pairAt head 11 10) 0) :
    Pf Γ (index 6 10) (2^227) := by
  let p : HF.Formula 22 := andF (.eq 1 10) (andF (.eq 0 9) (pairF 1 0 2))
  let q : HF.Formula 20 := andF (.eq 1 9) (andF (ex (ex p)) (pairF 1 0 2))
  change Pf Γ (ex (andF (.eq 0 12) (ex (ex q)))) 0 at l
  refine pad (Probe.read (T:=index 6 10) (e:=2^226+200) l (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f eq w
  rw [indexMap]
  refine pad (openTwo (T:=index 7 11) (e:=2^226) w (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω i le _ t
  have k := Force.comp f i
  have H := carry k h
  rw [Children.renamePairAt] at H
  have B := A.map k
  have S := pairChange (x:=1) (y:=0) (z:=2) (i:=9) (j:=0) (w:=14) B le
    (pad (B.facts.data.basis.env.refl 0) (by decide)) (carry i eq) t
  rw [indexMap]
  exact MP.Witness.Mismatch.fromHeader B (pad S (by decide)) H

open Strong (Pf get extra pad carry)

theorem decoderHeader : Pf seeded (index 6 10) (2^229) := by
  let Ξ := rowOf lookupLaws
  let S : HF.Formula 17 := Recognize.shape 11 6 5 4
  let H : HF.Formula 17 := pairAt head 11 10
  have e := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry e (Row.details Ξ).header
  rw [Children.renamePairAt] at h
  let u := Force.comp (Force.addContext seeded S) (Force.addContext (S :: seeded) H)
  have p := headerFromFields (lookupBase.map u) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have b := p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have s : Pf seeded S 96 := extra _ (Recognize.numbers Ξ).node
  exact pad ((b.inlineProof (extra S (extra _ h))).inlineProof s) (by decide)

theorem tagAt29 : Pf (Unary.initial 2) (numeralF 5 29) (2^224) := by
  have w := Recognize.numbers (rowOf registered)
  have j := Recognize.nextNumeral (by decide) w.base w.ab
  have m := Input.membership (Unary.data 2).1.eq
  have e : Pf (Unary.initial 2) (.eq 5 2) 132 := get (.tail _ List.mem_cons_self)
  exact pad (Recognize.moveNumber (i:=29) (by decide) (pad m (by decide)) e
    (extra _ (extra _ j))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicAccept
section






/-! # A scanner-approved logical line passes both tests

To refute a proposed counterexample, first receive the actual bound from
the scanner. Open the index witness of the decoded header. The two
positive tests are now ordinary hypotheses of the same continuation,
with the same limit and the same two extra registers.
-/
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

open MP.Witness.Mismatch (index indexMap short)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num from Hub.ClassCost

private theorem inhibit {p q : HF.Formula n}
    (h : depth p ≤ 2^245 → depth q ≤ 2^245 → Pf (q :: p :: Γ) .bot (2^237)) :
    Fits Γ ((andF p q).imp .bot) (2^237+64) := by
  let T := andF p q
  intro sm
  have s : depth T ≤ 2^245 := by
    rw [depth] at sm
    unfold T; omega
  have cost : price T ≤ Strong.K := by unfold price Strong.K; omega
  have both : Pf (T :: Γ) T 0 := get List.mem_cons_self
  unfold T at s
  rw [depth_and] at s
  have b := h (by omega) (by omega)
  have w : Pf (q :: p :: T :: Γ) .bot (2^237) := by
    apply b.weaken
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact List.mem_cons_self
    rcases List.mem_cons.mp u with rfl|u
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ u))
  have z := (w.inlineProof (extra p (both.right cost))).inlineProof (both.left cost)
  exact z.impI.enlarge (max_le le_rfl (by unfold price Strong.K T; omega)) (by decide)

private theorem Case.localize (B : Case Γ f (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    {L Z l D M c : Fin m} (head : Parts Δ c (g (f 10)) (g (f 6)))
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Fits Δ ((stage.view (slots (g ∘ f) L Z l D M c) checks).imp .bot) (2^237+64) := by
  let τ := slots (g ∘ f) L Z l D M c
  let p := stage.view τ (Pattern.select Pattern.logical 27)
  let q := stage.view τ annotationCheck
  let i := Force.comp (Force.addContext Δ p) (Force.addContext (p::Δ) q)
  refine inhibit (p:=p) (q:=q) ?_
  intro hp hq
  exact B (Force.comp e i) L Z l D M c (b.map i).nl (head.map i) (b.map i)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) hp hq

private theorem atHeader (hf : Force.extend f seeded Γ) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0) (B : Case Γ f (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    (L Z l D M : Fin m)
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (r : LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Pf Δ (bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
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
      (bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))) (2^238) := by
    rw [badMap]
    exact report (f:=((Fin.succ ∘ g) ∘ f)) (Z:=Z.succ) (l:=l.succ) (L:=L.succ) (D:=D.succ) (M:=M.succ) A (b.map u) (r.map u) a
      (logicLow A (r.map u).label hj t) (B.localize (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) v a (b.map u))
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) k) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6))
      (g (f 5)) (g (f 4))) h
    (Strong.room ((short ..).trans (by decide))) (localPrice Trail.logicLocal ..)) (by decide)

theorem eliminate (scan : Shared) (hf : Force.extend f seeded Γ) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0) (body : Case Γ f (2^237)) :
    Pf Γ .bot (2^242) :=
  contradictLogic scan hf (atHeader hf hj tag body)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicAccept

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSelect
section




/-! # Selecting the pattern at the row's logical tag

Scan the finite disjunction in descending order. A different
numeral refutes its whole branch. At the right numeral the pattern
test itself is available, with the same search limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

private theorem split {a b c : HF.Formula n}
    (sz : depth (orF (andF a b) c) ≤ 2^245) :
    depth (andF a b) ≤ 2^245 ∧ depth a ≤ 2^245 ∧ depth b ≤ 2^245 ∧ depth c ≤ 2^245 := by
  simp only [DecoderLookup.orDepth,depth_and] at sz ⊢
  omega

private theorem boundAccept (s : Stage B m) (f : Fin m → Fin n)
    (hj : j < i) (sm : depth (s.view f (Pattern.select Pattern.logical i)) ≤ 2^245) :
    depth (s.view f (Pattern.logical j).accept) ≤ 2^245 := by
  induction i with
  | zero => omega
  | succ i ih =>
    change depth (orF (andF (s.view f (.eq (.var 7) (.lit i)))
      (s.view f (Pattern.logical i).accept)) (s.view f (Pattern.select Pattern.logical i))) ≤ _ at sm
    obtain ⟨_,_,hb,hc⟩ := split sm
    by_cases h : j = i
    · subst j; exact hb
    exact ih (by omega) hc

private theorem exclude (A : Base Γ) (C : MP.Context Γ U)
    (reg : Flag.Register s f 7 k) (hi : i ≤ 27) (hj : j < 27)
    (tag : Pf Γ (numeralF k j) 0)
    (no : Pf Γ ((s.view f (Pattern.logical j).accept).imp .bot) 0)
    (t : Pf Γ (s.view f (Pattern.select Pattern.logical i)) 0)
    (sm : depth (s.view f (Pattern.select Pattern.logical i)) ≤ 2^245) :
    Pf Γ .bot (2^231 + 100*i) := by
  induction i generalizing Γ with
  | zero => exact emptyCase A t sm
  | succ i ih =>
    let p := s.view f (.eq (.var 7) (.lit i))
    let q := s.view f (Pattern.logical i).accept
    let r := s.view f (Pattern.select Pattern.logical i)
    let a := andF p q
    change Pf Γ (orF (andF p q) r) 0 at t
    change depth (orF (andF p q) r) ≤ _ at sm
    obtain ⟨ha,hp,_,_⟩ := split sm
    have h : price a ≤ Strong.K := by unfold a price Strong.K; omega
    have b : Pf (a :: Γ) a 0 := get List.mem_cons_self
    have fail : Pf (a :: Γ) .bot (2^231 + 24) := by
      by_cases e : i = j
      · subst j
        exact pad (ap (extra a no) (b.right h)) (by decide)
      have g := Force.comp (Force.addContext Γ a) (Force.addContext (a :: Γ) p)
      have v := wrongCase (A.map g) (C.map g) reg (by omega : i < 27) hj e
        (extra p (extra a tag)) (get List.mem_cons_self) hp
      exact pad (v.inlineProof (b.left h)) (by decide)
    have ref : Pf Γ (a.imp .bot) (2^231+26) := by
      apply fail.impI.enlarge _ le_rfl
      simp only [price,depth,Strong.K,a]
      omega
    have g := Force.addContext Γ r
    have w := ih (A.map g) (C.map g) (by omega) (extra r tag) (extra r no)
      (get List.mem_cons_self) (split sm).2.2.2
    have u : Pf Γ (r.imp .bot) (2^231+100*i+2) := by
      apply w.impI.enlarge _ le_rfl
      have ss : depth r ≤ 2^245 := (split sm).2.2.2
      simp only [price,Strong.K,depth]
      omega
    exact pad (ap u (ap t ref)) (by omega)

theorem select (A : Base Γ) (C : MP.Context Γ U) (reg : Flag.Register s f 7 k)
    (hj : j < 27) (tag : Pf Γ (numeralF k j) 0)
    (t : Pf Γ (s.view f (Pattern.select Pattern.logical 27)) 0)
    (sm : depth (s.view f (Pattern.select Pattern.logical 27)) ≤ 2^245) :
    Pf Γ (s.view f (Pattern.logical j).accept) (2^232) ∧
      depth (s.view f (Pattern.logical j).accept) ≤ 2^245 := by
  have sz := boundAccept s f hj sm
  let R := (s.view f (Pattern.logical j).accept).imp .bot
  have g := Force.addContext Γ R
  have bad := exclude (A.map g) (C.map g) reg le_rfl hj (extra R tag)
    (get List.mem_cons_self) (extra R t) sm
  refine ⟨?_,sz⟩
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth,R]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFromPattern
section





/-! # Exporting the result of a successful pattern match

Start with a proposed refutation of the row conclusion. The scanner
makes the selected pattern available. Opening its four witnesses
and its equality supplies the premises of the local deduction.
Its conclusion contradicts the transported refutation at that same
extension, so the row can close all the search witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf get extra carry pad ap)
open Trail (Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Item1SchemaChallenge (sig)
open Recognize (site)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n j : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {q : HF.Formula 10}

variable {ps : List (HF.Formula 5)}

def PatternCase (ps : List (HF.Formula 5)) (q : HF.Formula 10) (u : Pattern) (j : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 → ∀ {B : SortContext sig} {m : Nat}
      (s : Stage B m) (v : Fin m → Fin n) (x y z w b r : Fin n),
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number y) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (number w) 0 →
    Pf Γ (.eq r (f 10)) 0 →
    Pf Γ (patternGraph s v u x y z w b r) 0 →
    depth (patternGraph s v u x y z w b r) ≤ 2^245 →
    Pf Γ (rename (f ∘ Children.up 7) q) (2^236)

theorem PatternCase.opened {u : Pattern} (body : PatternCase ps q u j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0)
    {L Z l D M c : Fin n}
    (a : Pf Γ (stage.view (slots f L Z l D M c) u.accept) (2^232))
    (size : depth (stage.view (slots f L Z l D M c) u.accept) ≤ 2^245) :
    Pf Γ .bot (2^237) := by
  let p := stage.view (slots f L Z l D M c) u.accept
  have add := Force.addContext Γ p
  have t : Pf (p :: Γ) .bot (2^236+1+2^231) := by
    refine openPattern (s:=stage) (f:=slots f L Z l D M c) (p:=u)
      (lookupBase.map (Force.comp hf add)) (read10 f L Z l D M c)
      (get List.mem_cons_self) size ?_
    intro n' Δ g e x y z w b r nx ny nz nw eq right sm
    have i := Force.comp add e
    have num := carry i tag
    rw [Line.rename_num] at num
    have res := body (f:=g ∘ f) (Force.comp hf i) (paid.map i) (test.map i) num stage (g ∘ slots f L Z l D M c)
      x y z w b r nx ny nz nw eq right sm
    have h := carry i deny
    rw [rename,rename,Line.rename_comp] at h
    exact ap h res
  exact pad (t.inlineProof a) (by decide)

private theorem PatternCase.run (body : PatternCase ps q (Pattern.logical j) j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0) :
    Case Γ f (2^237) := by
  intro m Δ g e L Z l D M c _ _ _ selected _ sm _
  have i := Force.comp hf e
  have A := lookupBase.map i
  have C := Gate.baseContext A (decoderGround.map i)
  have t := carry e tag
  rw [Line.rename_num] at t
  have h := carry e deny
  rw [rename,rename,Line.rename_comp] at h
  obtain ⟨a,r⟩ := select (s:=stage) (f:=slots (g ∘ f) L Z l D M c)
    A C (read7 (g ∘ f) L Z l D M c) hj t selected sm
  exact PatternCase.opened body (f:=g ∘ f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c) i (paid.map e) (test.map e) t h a r

theorem closePattern (sm : depth q ≤ 2000) {j : Nat}
    (refute : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
      Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 →
      Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0 → Pf Γ .bot (2^242)) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  let T := numeralF (5 : Fin 17) j
  let B := (Recognize.move q).imp .bot
  let R := Order.closed 17 NumberSetup.seed
  let Δ := R :: T :: tableOf (laws ps)
  have i : Force.extend id seeded Δ := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (retains _ h))
  have g : Force.extend id seeded (B :: Δ) := Force.comp i (Force.addContext Δ B)
  have t : Pf (B :: Δ) T 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have paid : Paid (B :: Δ) ps :=
    ⟨.tail _ (.tail _ (.tail _ (paidAt ps).adjoin)),
      fun p h => .tail _ (.tail _ (.tail _ ((paidAt ps).tests p h)))⟩
  have no := TestLaw.withInstance g (by
    intro Θ ex test
    exact refute (Force.comp g ex) (paid.map ex) test
      (t.weaken (fun p h => by rw [← renameId p]; exact ex p h))
      (get (Γ:=B :: Δ) (p:=B) (d:=0) List.mem_cons_self |>.weaken
        (fun p h => by rw [← renameId p]; exact ex p h)))
  have yes : Pf Δ (Recognize.move q) (2^242+3000) := by
    apply no.impI.classical.enlarge _ (by decide)
    simp only [B,Recognize.move,price,Strong.K,depth,depth_rename]
    omega
  have seed := Input.seedFromBook (f:=Atomic.five (site 1) (site 2)
    (site 3) (site 4) (site 5)) (atRow (rowOf (laws ps))).valid
  exact pad (yes.inlineProof (extra T seed)) (by decide)

theorem fromPattern (scan : Shared) {q : HF.Formula 10} (sm : depth q ≤ 2000)
    {j : Nat} (hj : j < 27) (body : PatternCase ps q (Pattern.logical j) j) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  refine closePattern sm ?_
  intro n Γ f e payment test tag no
  exact eliminate scan e hj tag (PatternCase.run body e payment test hj tag no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFromPattern

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUse
section



/-! # Discharging a logical test from its parsed formula

The address of the conclusion is retained as the root register. All
descendants of the parse tree live in the same extended assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost

def Tagged (ps : List (HF.Formula 5)) (q : HF.Formula 10) (j : Nat) (u : Pattern) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 → ∀ X Y Z W,
    Read Γ X Y Z W u (f 10) → Pf Γ (rename (f ∘ Children.up 7) q) (2^235)

theorem Tagged.finish {ps : List (HF.Formula 5)} {q : HF.Formula 10} {u : Pattern}
    (sm : depth q ≤ 2000) (small : valid u = true ∧ compound u = true ∧ cost u ≤ 128)
    (body : Tagged ps q j u) : PatternCase ps q u j := by
  intro n Γ f e paid test tag B m s v x y z w b r nx ny nz nw eq right size
  rw [patternOutput] at right size
  obtain ⟨rx,ry,rz,rw⟩ := patternRegisters s v x y z w b
  have slots : Args Γ (patternStage s).slots.bind (Fin.cases b (bindFour v x y z w))
      (MatrixEval.Limited.wks (patternStage s).reg) x y z w :=
    ⟨rx,ry,rz,rw,nx.enlarge (by decide) le_rfl,ny.enlarge (by decide) le_rfl,
      nz.enlarge (by decide) le_rfl,nw.enlarge (by decide) le_rfl⟩
  let T := rename (f ∘ Children.up 7) q
  let R := T.imp .bot
  let N := number (f 10)
  let Δ := N :: R :: Γ
  have ext := Force.comp (Force.addContext Γ R) (Force.addContext (R::Γ) N)
  have hf := Force.comp e ext
  have bad : Pf Δ .bot (2^235+1+2^226*cost u) := by
    refine decode u small.1 (d:=2^235+1) (a:=f 10) (r:=r)
      (lookupBase.map hf) (slots.map ext) (get List.mem_cons_self)
      (pad (extra N (extra R eq)) (by decide)) (extra N (extra R right)) size ?_
    intro m Θ g i c nc ec read same
    have hc := same small.2.1
    subst c
    have hi := Force.comp e (Force.comp ext i)
    have num := carry (Force.comp ext i) tag
    rw [Line.rename_num] at num
    have h := body (f:=g ∘ f) hi (paid.map (Force.comp ext i)) (test.map (Force.comp ext i)) num _ _ _ _ read
    have no := carry i (get (Γ:=Δ) (d:=0) (p:=R) (.tail _ List.mem_cons_self))
    unfold R T at no
    rw [rename,rename,Line.rename_comp] at no
    exact ap no h
  have k := bad.inlineProof (extra R (MP.numMap e rootNum))
  apply k.impI.classical.enlarge _ (by have := small.2.2; omega)
  simp only [price,depth,Strong.K,T,R,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicWire
section



/-! # Assigning decoded propositional occurrences to their actual slots

Each non-variable occurrence in the twenty schemata has its own pattern.
Variables may repeat and always read their original registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)

open Source.Forcing.Arithmetic.Test (pairF)
open Propositional (Tree schema)
open private Propositional.nodes Propositional.comparePatterns
  from Hub.CodeSetExtractInput

variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W a : Fin n} {k : Nat}

def Wired (Γ : List (HF.Formula n)) (ρ : Pattern → Fin n) : Tree → Prop
  | .x | .y | .z => True
  | .const v => ∃ t r, Pf Γ (number t) 0 ∧ Pf Γ (number r) 0 ∧
      Pf Γ (numeralF t (if v then 1 else 0)) 0 ∧ Pf Γ (numeralF r 0) 0 ∧
      Pf Γ (pairF t r (ρ (Tree.const v).code)) 0
  | .neg u => ∃ t, Pf Γ (number t) 0 ∧ Pf Γ (number (ρ u.code)) 0 ∧
      Pf Γ (numeralF t 4) 0 ∧ Pf Γ (pairF t (ρ u.code) (ρ (Tree.neg u).code)) 0 ∧
      Wired Γ ρ u
  | .bin op u v => ∃ t r, Pf Γ (number (ρ u.code)) 0 ∧ Pf Γ (number (ρ v.code)) 0 ∧
      Pf Γ (numeralF t op) 0 ∧ Pf Γ (pairF t r (ρ (Tree.bin op u v).code)) 0 ∧
      Pf Γ (pairF (ρ u.code) (ρ v.code) r) 0 ∧ Wired Γ ρ u ∧ Wired Γ ρ v

local instance : DecidableEq Pattern := Propositional.comparePatterns

private theorem distinct : ∀ i : Fin 20, (Propositional.nodes (schema i)).Nodup := by
  decide +kernel

private theorem nonvariables (t : Tree) :
    Pattern.x ∉ Propositional.nodes t ∧ Pattern.y ∉ Propositional.nodes t ∧
    Pattern.z ∉ Propositional.nodes t := by
  induction t with
  | x | y | z => simp [Propositional.nodes]
  | const v => cases v <;> simp [Propositional.nodes,Tree.code]
  | neg t ih => simpa [Propositional.nodes,Tree.code] using ih
  | bin op p q a b =>
    simp [Propositional.nodes,Tree.code]
    exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,⟨a.2.2,b.2.2⟩⟩

/-- Only the non-variable occurrences constrain the temporary slot map.
This permits either subtree to be embedded in the eventual full map. -/
private theorem assign (t : Tree) (hn : (Propositional.nodes t).Nodup)
    (h : Read Γ X Y Z W t.code a) :
    ∃ σ : Pattern → Fin n, ∀ ρ : Pattern → Fin n,
      ρ .x = X → ρ .y = Y → ρ .z = Z →
      (∀ p ∈ Propositional.nodes t, ρ p = σ p) →
      ρ t.code = a ∧ Wired Γ ρ t := by
  induction t generalizing a with
  | x =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => X,fun _ hx _ _ _ => ⟨hx,trivial⟩⟩
  | y =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => Y,fun _ _ hy _ _ => ⟨hy,trivial⟩⟩
  | z =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => Z,fun _ _ _ hz _ => ⟨hz,trivial⟩⟩
  | const v =>
    refine ⟨fun _ => a,?_⟩
    intro ρ _ _ _ g
    have atRoot : ρ (Tree.const v).code = a := g _ List.mem_cons_self
    refine ⟨atRoot,?_⟩
    rw [Wired,atRoot]
    rw [show (Tree.const v).code = .node (.lit (if v then 1 else 0)) (.lit 0)
      by cases v <;> rfl] at h
    cases h with
    | pair nt nr p left right =>
      cases left with
      | lit tag =>
        cases right with
        | lit zero => exact ⟨_,_,nt,nr,tag,zero,p⟩
  | neg u ih =>
    rw [Propositional.nodes,List.nodup_cons] at hn
    rw [Tree.code] at h
    cases h with
    | pair nt nu p left right =>
      cases left with
      | lit tag =>
        obtain ⟨σ,child⟩ := ih hn.2 right
        let root := (Tree.neg u).code
        refine ⟨fun i => if i = root then a else σ i,?_⟩
        intro ρ hx hy hz g
        have atRoot : ρ root = a := (g root List.mem_cons_self).trans (if_pos rfl)
        have w := child ρ hx hy hz (fun i hi =>
          (g i (.tail _ hi)).trans (if_neg (show i ≠ root by intro e; subst i; exact hn.1 hi)))
        refine ⟨atRoot,?_⟩
        unfold root at atRoot
        rw [Wired,atRoot,w.1]
        exact ⟨_,nt,nu,tag,p,w.2⟩
  | bin op u v l r =>
    rw [Propositional.nodes,List.nodup_cons,List.nodup_append] at hn
    rw [Tree.code] at h
    cases h with
    | pair _ _ p left right =>
      cases left with
      | lit tag =>
        cases right with
        | pair nu nv q a₁ a₂ =>
          obtain ⟨σ,lc⟩ := l hn.2.1 a₁
          obtain ⟨τ,rc⟩ := r hn.2.2.1 a₂
          let root := (Tree.bin op u v).code
          refine ⟨fun i => if i = root then a else if i ∈ Propositional.nodes u then σ i else τ i,?_⟩
          intro ρ hx hy hz g
          have atRoot : ρ root = a := (g root List.mem_cons_self).trans (if_pos rfl)
          have left := lc ρ hx hy hz (by
            intro i hi
            have m := List.mem_append_left (Propositional.nodes v) hi
            have ne : i ≠ root := by intro e; subst i; exact hn.1 m
            exact (g i (.tail _ m)).trans ((if_neg ne).trans (if_pos hi)))
          have right := rc ρ hx hy hz (by
            intro i hi
            have m := List.mem_append_right (Propositional.nodes u) hi
            have ne : i ≠ root := by intro e; subst i; exact hn.1 m
            have miss : i ∉ Propositional.nodes u := fun e => hn.2.2.2 i e i hi rfl
            exact (g i (.tail _ m)).trans ((if_neg ne).trans (if_neg miss)))
          refine ⟨atRoot,?_⟩
          unfold root at atRoot
          rw [Wired,atRoot,left.1,right.1]
          exact ⟨_,_,nu,nv,tag,p,q,left.2,right.2⟩

theorem wire (hk : k < 20) (h : Read Γ X Y Z W (schema k).code a) :
    ∃ ρ : Pattern → Fin n, ρ (schema k).code = a ∧ Wired Γ ρ (schema k) := by
  obtain ⟨σ,matchAll⟩ := assign (schema k) (distinct ⟨k,hk⟩) h
  let init : Pattern → Fin n := fun p => match p with
    | .x => X | .y => Y | .z => Z | _ => W
  let ρ := fun p => if p ∈ Propositional.nodes (schema k) then σ p else init p
  obtain ⟨nx,ny,nz⟩ := nonvariables (schema k)
  exact ⟨ρ,matchAll ρ (if_neg nx) (if_neg ny) (if_neg nz) (fun _ i => if_pos i)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicWire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicEvaluate
section




/-! # Propositional equations at the decoded occurrences

The finite check only inspects the tags of the twenty syntactic
templates. At an actual assignment each node uses the two equations
for its own operands from the given wiring. The satisfaction proofs
for the two subtrees can be combined in parallel.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open MP (sat satDepth)
open HistoryAgreement.Graph (Ground)
open Strong (Pf get pad fit)
open Propositional (Tree schema equations eqnSize)
open GraphKit (depth depth_and)

variable {n k : Nat} {Γ : List (HF.Formula n)} {U D σ : Fin n} {ρ : Pattern → Fin n}

private def opcodes : Tree → Bool
  | .neg u => opcodes u
  | .bin op u v => decide (op ∈ [5,6,7,8]) && (opcodes u && opcodes v)
  | _ => true

private theorem allowed : ∀ k : Fin 20, opcodes (schema k) = true := by
  decide +kernel

private theorem variableCase : Pf Γ Propositional.tick (2^233) := by
  have h : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
  exact h.impI.enlarge (of_decide_eq_true rfl) (by decide)

private def Result (Γ : List (HF.Formula n)) (ρ : Pattern → Fin n) (U D σ : Fin n) (u : Tree) :=
  u.height ≤ 4 → opcodes u = true → Pf Γ (number (ρ u.code)) 512 → Wired Γ ρ u →
    Pf Γ (equations (fun p => sat U D (ρ p) σ) u) (2^233+48*u.height)

private theorem atConst (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (v : Bool) : Result Γ ρ U D σ (.const v) := by
  intro _ _ num w
  rw [Wired] at w
  obtain ⟨t,r,nt,nr,tag,zero,outer⟩ := w
  have z := Gate.constant (D:=D) v A G live num (pad nt (by decide)) (pad nr (by decide)) tag outer zero
  rw [equations]
  exact pad z (Nat.le_add_right _ _)

private theorem atNeg (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (u : Tree) (ih : Result Γ ρ U D σ u) : Result Γ ρ U D σ (.neg u) := by
  intro ht ok num w
  rw [Wired] at w
  obtain ⟨t,nt,nu,tag,outer,child⟩ := w
  have h := pad (e:=512) nu (by decide)
  have l := Gate.neg (D:=D) A G live num (pad nt (by decide)) h tag outer
  let f := fun p => sat U D (ρ p) σ
  have low : Propositional.Small f := fun _ => (satDepth ..).le.trans (by decide)
  have sz := eqnSize low (.neg u)
  rw [Tree.height] at ht
  rw [opcodes] at ok
  have r := ih (by omega) ok h child
  rw [equations,Tree.height] at sz ⊢
  exact pad (l.andI r (fit (sz.trans (by omega)))) (by omega)

private theorem atBin (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (op : Nat) (u v : Tree) (left : Result Γ ρ U D σ u) (right : Result Γ ρ U D σ v) :
    Result Γ ρ U D σ (.bin op u v) := by
  intro ht ok num w
  let f := fun p => sat U D (ρ p) σ
  have low : Propositional.Small f := fun _ => (satDepth ..).le.trans (by decide)
  rw [Wired] at w
  obtain ⟨t,r,nu,nv,tag,outer,inner,wu,wv⟩ := w
  rw [opcodes,Bool.and_eq_true,Bool.and_eq_true] at ok
  have hu := pad (e:=512) nu (by decide)
  have hv := pad (e:=512) nv (by decide)
  have parent := Gate.binary (D:=D) op (of_decide_eq_true ok.1) A G live num
    hu hv tag outer inner
  rw [Tree.height] at ht
  have l := left (by omega) ok.2.1 hu wu
  have h := right (by omega) ok.2.2 hv wv
  have sz := eqnSize low (.bin op u v)
  rw [equations,Tree.height] at sz ⊢
  have children := l.andI h (fit (by
    have a := eqnSize low u
    have b := eqnSize low v
    rw [depth_and]
    change max (depth (equations f u)) (depth (equations f v)+1) + _ ≤ _
    omega))
  exact pad (parent.andI children (fit (sz.trans (by omega)))) (by omega)

private theorem atTree (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (u : Tree) : Result Γ ρ U D σ u := by
  induction u with
  | x | y | z =>
    intro _ _ _ _
    simp only [equations,Tree.height,Nat.mul_zero,Nat.add_zero]
    exact variableCase
  | const v => exact atConst A G live v
  | neg u ih => exact atNeg A G live u ih
  | bin op u v l r => exact atBin A G live op u v l r

theorem evaluate (hk : k < 20) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (num : Pf Γ (number (ρ (schema k).code)) 512) (w : Wired Γ ρ (schema k)) :
    Pf Γ (equations (fun p => MP.sat U D (ρ p) σ) (schema k)) (2^234) := by
  have ht : (schema k).height ≤ 4 := (Propositional.checked ⟨k,hk⟩).1
  exact pad (atTree A G live (schema k) ht (allowed ⟨k,hk⟩) num w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicEvaluate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSlots
section




/-! # Placing a decoded propositional circuit in the verifier slots

The ten inherited slots are shared by the two presentations. They
start at position 12 in the circuit and position 7 in the packet.
The root reads the inherited conclusion. For every other occurrence
the canonical layout indexes the list of proper names, so the same
assignment works for all the gate equations at once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Source.Forcing (Decoder)
open SetArithmetic (rename)
open Propositional (Tree schema schema_code names Layout atCode equations law signed)
open private Propositional.nodes from Hub.CodeSetExtractInput
open private Line.rename_and Line.rename_comp from Hub.ClassCost
variable {n m k : Nat}

private def assignSlots (k : Nat) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (i : Fin 22) : Fin n :=
  if h : 12 ≤ i.val then f ⟨i.val-5,by omega⟩ else ρ ((names k)[i.val]?.getD .x)

private theorem inherited (k : Nat) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n) (i : Fin 10) :
    assignSlots k f ρ (Children.up 12 i) = f (Children.up 7 i) := by
  rw [assignSlots,dif_pos (by simp only [Children.up,Fin.val_succ]; omega)]
  apply congrArg f
  apply Fin.ext
  simp only [Children.up,Fin.val_succ]
  omega

private theorem proper {t : Tree} {p : Pattern} (h : p ∈ Propositional.nodes t)
    (ne : p ≠ t.code) : p ∈ (Propositional.nodes t).tail := by
  cases t <;> simp_all [Propositional.nodes]

private theorem atOccurrence (hk : k < 20) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (he : ρ (schema k).code = f 10) (p : Pattern)
    (hp : p ∈ names k ∨ p ∈ Propositional.nodes (schema k)) :
    rename (assignSlots k f ρ) (atCode Layout.canonical k p) =
      MP.sat (f (Recognize.site 2)) (f (Recognize.site 3)) (ρ p) (f 9) := by
  have key : assignSlots k f ρ (Layout.canonical.slot k p) = ρ p := by
    by_cases h : p = Pattern.logical k
    · rw [h,Layout.canonical.root k hk,inherited,← schema_code hk,he]
      rfl
    have occ : p ∈ names k := hp.elim id fun h' =>
      .tail _ (.tail _ (.tail _ (proper h' (by rwa [schema_code hk]))))
    have bound := Layout.freshSlot h
    rw [assignSlots,dif_neg (by omega),Layout.recovers hk occ h]
    rfl
  rw [atCode,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]
  simp only [Function.comp_apply,inherited,key]
  rfl

private theorem rewire (σ : Fin m → Fin n) (u : Tree)
    (a : Pattern → HF.Formula m) (b : Pattern → HF.Formula n)
    (hx : rename σ (a .x) = b .x) (hy : rename σ (a .y) = b .y)
    (hz : rename σ (a .z) = b .z)
    (h : ∀ p ∈ Propositional.nodes u, rename σ (a p) = b p) :
    rename σ (a u.code) = b u.code ∧
      rename σ (equations a u) = equations b u := by
  induction u with
  | x => exact ⟨hx,rfl⟩
  | y => exact ⟨hy,rfl⟩
  | z => exact ⟨hz,rfl⟩
  | const v =>
    have w := h _ List.mem_cons_self
    refine ⟨w,?_⟩
    rw [equations,equations]
    unfold signed
    split <;> simp only [rename,w]
  | neg p ih =>
    have w := h _ List.mem_cons_self
    obtain ⟨wp,ep⟩ := ih fun i hi => h i (.tail _ hi)
    refine ⟨w,?_⟩
    simp only [equations,law,Line.rename_and,rename,w,wp,ep]
  | bin op p q ih jh =>
    have w := h _ List.mem_cons_self
    obtain ⟨wp,ep⟩ := ih fun i hi => h i (.tail _ (List.mem_append_left _ hi))
    obtain ⟨wq,eq⟩ := jh fun i hi => h i (.tail _ (List.mem_append_right _ hi))
    refine ⟨w,?_⟩
    simp only [equations,law,Line.rename_and,rename,Gate.combineMap,w,wp,wq,ep,eq]

theorem reslot (hk : k < 20) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (he : ρ (schema k).code = f 10) :
    ∃ σ : Fin 22 → Fin n, σ ∘ Children.up 12 = f ∘ Children.up 7 ∧
      rename σ (equations (atCode Layout.canonical k) (schema k)) =
        equations (fun p => MP.sat (f (Recognize.site 2)) (f (Recognize.site 3))
          (ρ p) (f 9)) (schema k) := by
  have p := atOccurrence hk f ρ he
  refine ⟨assignSlots k f ρ, funext (inherited k f ρ), ?_⟩
  exact (rewire _ _ _ _ (p .x (.inl List.mem_cons_self))
    (p .y (.inl (.tail _ List.mem_cons_self)))
    (p .z (.inl (.tail _ (.tail _ List.mem_cons_self))))
    (fun t ht => p t (.inr ht))).2

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistribution
section


/-! # Distribution of universal quantification over implication

The left premise is read at its original address under every new
stack. Both occurrences of each abstracted variable read the same
register. Thus all six deductions use one assignment of witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Propositional (law combine)
variable {n d k : Nat} {Γ : List (HF.Formula n)} {X Y Z W U D x y t z a b c σ : Fin n}
    {p q : Pattern}

open Distribution (test witnesses matrixMap inherited impLaw allLaw)
open MP.Witness.Reach (Base)
open DecoderArithmetic (Build done)
open Children (up bindSlots)

private theorem six {p q u v w r : HF.Formula n}
    (hp : Pf Γ p (2^233+24)) (hq : Pf Γ q (2^233+24)) (hu : Pf Γ u (2^233+24))
    (hv : Pf Γ v (2^233+24)) (hw : Pf Γ w (2^233+24)) (hr : Pf Γ r (2^234)) :
    Build Γ (andF p (andF q (andF u (andF v (andF w r))))) Strong.K (2^234+120) :=
  (done hp).and ((done hq).and ((done hu).and ((done hv).and ((done hw).and (done hr)))))

theorem distribution {f : Fin 17 → Fin n}
    (h : Read Γ X Y Z W (Pattern.logical 21) (f 10)) (A : Base Γ)
    (G : Ground Γ (f (Recognize.site 2))) (live : Pf Γ (.mem (f 9) (f (Recognize.site 2))) 8192)
    (num : Pf Γ (number (f 10)) 512) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 1))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node
    (.node (.lit 9) (.node (.lit 7) (.node .x .y)))
    (.node (.lit 7) (.node (.node (.lit 9) .x) (.node (.lit 9) .y))))) (f 10) at h
  obtain ⟨l,r,root,left,right⟩ := h.impOut
  obtain ⟨i,first,inner⟩ := left.unaryOut
  obtain ⟨b,c,second,allX,allY⟩ := right.impOut
  obtain ⟨x,y,m,hx,hy⟩ := inner.impOut
  obtain ⟨u,allB,hu⟩ := allX.unaryOut
  obtain ⟨v,allC,hv⟩ := allY.unaryOut
  rw [hu.xEq] at allB
  rw [hv.yEq] at allC
  rw [hx.xEq,hy.yEq] at m
  let D := f (Recognize.site 3)
  let ρ := witnesses f X Y i l r b c
  have node := impLaw (D:=D) A G live num root
  have branch := impLaw (D:=D) A G live root.right second
  have intro := (allLaw (D:=D) A G live root.left first).1
  have take := (allLaw (D:=D) A G live second.left allB).1
  have give := (allLaw (D:=D) A G live second.right allC).2
  have step : Pf Γ (Gate.allImp (f (Recognize.site 2)) D i X Y (f 9)) (2^234) := by
    obtain ⟨_,_,nx,ny,tag,outer,body⟩ := m
    exact Gate.stackImp A G live first.child (pad nx (by decide)) (pad ny (by decide))
      tag outer body
  have matrix : Build Γ (rename ρ (Quantified.matrix 1)) Strong.K (2^234+120) := by
    rw [matrixMap]
    exact six node branch intro take give step
  have bound := (Quantified.checkedMatrix 1 (by decide)).bound
  have cost : price (rename ρ (Quantified.matrix 1)) ≤ Strong.K := by
    rw [price,GraphKit.depth_rename]
    unfold Strong.K
    omega
  have last := Quantified.introMatrix 1 (by decide) ρ (matrix cost)
  rw [Distribution.inherited] at last
  exact pad last (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistribution

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicChecked
section





/-! # Scanner deductions for propositional logic and distribution

The scanner supplies a parse at the actual line address. Rewire that
tree to the fixed circuit and existentially close its auxiliary addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Children (bindSlots)
open Propositional (Layout atCode schema circuit)
open GraphKit (depth_ex)

private theorem slotsDepth (j : Nat) (p : HF.Formula (n+j)) :
    depth (bindSlots (n:=n) j p) = depth p + 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bindSlots,ih,depth_ex]
    omega

theorem checkedCircuit (scan : Shared) (ps : List (HF.Formula 5)) {i : Nat} (hi : i < 20) :
    Pf (numeralF 5 i :: tableOf (laws ps)) (Recognize.move (circuit Layout.canonical i))
      (Recognize.budget-1356) := by
  have hj : i < 27 := by omega
  have sm : depth (circuit Layout.canonical i) ≤ 2000 := by
    rw [circuit,slotsDepth]
    have low : Propositional.Small (atCode Layout.canonical i) := fun _ => Children.answerDepth ..
    have bound := Propositional.eqnSize low (schema i)
    have ht : (schema i).height ≤ 4 := (Propositional.checked ⟨i,hi⟩).1
    omega
  refine pad (fromPattern scan sm hj (Tagged.finish sm (schemaSmall ⟨i,hj⟩) ?_)) (by decide)
  intro n Γ f e paid test tag X Y Z W h
  rw [← Propositional.schema_code hi] at h
  obtain ⟨ρ,he,w⟩ := wire hi h
  obtain ⟨σ,hs,ht⟩ := reslot hi f ρ he
  have num := MP.numMap e rootNum
  rw [← he] at num
  have z := evaluate (D:=f (Recognize.site 3)) hi (lookupBase.map e) (decoderGround.map e)
    (carry e liveAssignment) num w
  rw [← ht] at z
  have k := Propositional.introCircuit Layout.canonical i hi σ z
  rw [hs] at k
  exact pad k (by decide)

theorem matrixDepth {i : Nat} (hi : i < 7) :
    depth (bindSlots 8 (Quantified.matrix i)) ≤ 2000 := by
  rw [slotsDepth]
  have := (Quantified.checkedMatrix i hi).bound
  omega

theorem checkedTagged (scan : Shared) {ps : List (HF.Formula 5)} {i : Nat} (hi : i < 7)
    (b : Tagged ps (bindSlots 8 (Quantified.matrix i)) (20+i) (Pattern.logical (20+i))) :
    Pf (numeralF 5 (20+i) :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix i))) Recognize.budget := by
  have hj : 20+i < 27 := by omega
  have sm := matrixDepth hi
  exact pad (fromPattern scan sm hj (Tagged.finish sm (schemaSmall ⟨20+i,hj⟩) b)) (by decide)

theorem checkedDistribution (scan : Shared) (ps : List (HF.Formula 5)) :
    Pf (numeralF 5 (20+1) :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 1))) Recognize.budget := by
  refine checkedTagged scan (i:=1) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W h
  exact distribution (f:=f) h (lookupBase.map e) (decoderGround.map e)
    (carry e liveAssignment) (MP.numMap e rootNum)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicChecked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMatrix
section



/-! # Closing the two matrices from a substitution comparison

The original witness registers x and y occupy slots 0 and 1. Slot 3
holds the quantified subformula, on the left for specialisation and
on the right for existential introduction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

private theorem someLaw (A : MP.Witness.Reach.Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number l) 512)
    (h : UnaryAt Γ 10 l y) :
    Pf Γ ((Gate.atSomeStack U D y σ).imp (sat U D l σ)) (2^233+24) := by
  obtain ⟨_,nt,ny,tag,outer⟩ := h
  have w := Gate.existential (D:=D) A G live na (pad nt (by decide)) (pad ny (by decide))
    tag outer
  have b : price (Propositional.law (sat U D l σ) (Gate.atSomeStack U D y σ)) ≤ Strong.K := by
    have s := Gate.atSomeStackSize U D y σ
    apply fit
    simp only [Propositional.law,depth_and,depth,satDepth]
    omega
  exact w.right b

private theorem bind {i : Nat} (hi : i < 7)
    (matrix : Build Γ (rename (witnesses f x y l) (Quantified.matrix i))
      Strong.K (2^234+48)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix i))) (2^235) := by
  have bound := (Quantified.checkedMatrix i hi).bound
  have cost : price (rename (witnesses f x y l) (Quantified.matrix i)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have g := Quantified.introMatrix i hi _ (matrix cost)
  rw [inherited] at g
  exact pad g (by decide)

variable {ps : List (HF.Formula 5)} {X Y Z W : Fin n}

theorem at20 (h : Transfer ps 20) (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 20) 0)
    (p : Read Γ X Y Z W (Pattern.logical 20) (f 10))
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 0))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 9) .x) .y)) (f 10) at p
  obtain ⟨l,y,outer,left,right⟩ := p.impOut
  obtain ⟨x,inner,node⟩ := left.unaryOut
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have a := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) outer
  have b := (Distribution.allLaw (D:=f (site 3)) A G live outer.left inner).1
  rw [node.xEq] at b
  rw [right.yEq] at a
  have c := fromTerm h e paid test tag (x:=X) (y:=Y) ⟨Z,W,p⟩ val
  apply bind (x:=X) (y:=Y) (l:=l) (by decide)
  rw [leftMatrix]
  exact (done a).and ((done b).and (done c))

theorem at23 (h : Transfer ps 23) (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 23) 0)
    (p : Read Γ X Y Z W (Pattern.logical 23) (f 10))
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 3))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node .x (.node (.lit 10) .y))) (f 10) at p
  obtain ⟨x,l,outer,left,right⟩ := p.impOut
  obtain ⟨y,inner,node⟩ := right.unaryOut
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have a := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) outer
  have b := someLaw (D:=f (site 3)) A G live outer.right inner
  rw [left.xEq] at a
  rw [node.yEq] at b
  have c := fromTerm h e paid test tag (x:=X) (y:=Y) ⟨Z,W,p⟩ val
  apply bind (x:=X) (y:=Y) (l:=l) (by decide)
  rw [rightMatrix]
  exact (done a).and ((done b).and (done c))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMatrix
