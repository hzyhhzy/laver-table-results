import Hub.CodeRowDecoderWitness
import Hub.CodeRowGateRejectKey
import Hub.CodeRowFlagCompare
import Hub.CodeRowReportRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatrix
section


/-! # Witnesses for the substitution matrix after proving its conclusion

The matrix asks for a sufficient set of implications, and its auxiliary
slots may coincide. With the conclusion already proved, use its code in
all auxiliary formula slots. Use one actual term row twice. The remaining
comparisons are reflexivities of the formula and of the value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Refl.termMap from Hub.CodeRowDecoderWitness

def witnesses (f : Fin 17 → Fin n) (x v : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases x (Fin.cases (f 10) (Fin.cases (f 10) (Fin.cases (f 10)
    (Fin.cases (f 10) (Fin.cases v (Fin.cases v (f ∘ up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x v : Fin n) :
    witnesses f x v ∘ up 8 = f ∘ up 7 := by
  funext i
  rfl

private theorem lineMap (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (Quantified.atLine i) =
      sat (ρ (Quantified.ambient 2)) (ρ (Quantified.ambient 3)) (ρ i) (ρ 10) := by
  rw [Quantified.atLine,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]

def repeated (p q : HF.Formula n) (v : Fin n) :=
  Quantified.substTest p p p p p q q (.eq v v)

theorem matrixMap (f : Fin 17 → Fin n) (x v : Fin n) :
    rename (witnesses f x v) (Quantified.matrix 5) =
      repeated (sat (f (site 2)) (f (site 3)) (f 10) (f 9))
        (tripleF (f (site 4)) x (f 9) v) v := by
  simp only [Quantified.matrix,Quantified.substTest,Quantified.double,Line.rename_and,
    rename,lineMap,Refl.termMap,repeated]
  rfl

private theorem fill (hp : depth p ≤ 200) (hq : depth q ≤ 200)
    (u : Pf Γ p (2^233+160)) (w : Pf Γ q 0) (rv : Pf Γ (.eq v v) 2) :
    Build Γ (repeated p q v) Strong.K (2^233+210) := by
  have i : Pf Γ ((p.imp p).imp p) (2^233+162) :=
    Recognize.close (by rw [depth];omega) (by omega) (extra _ u)
  have j : Pf Γ (q.imp (q.imp (p.imp (.eq v v)))) 8 := by
    apply (extra p (extra q (extra q rv))).impI.impI.impI.enlarge
    · simp only [price,depth,Strong.K]
      omega
    · decide
  have k : Pf Γ ((HF.Formula.eq v v).imp (p.imp p)) 4 := by
    have idt : Pf (p :: HF.Formula.eq v v :: Γ) p 0 := get List.mem_cons_self
    apply idt.impI.impI.enlarge
    · simp only [price,depth,Strong.K]
      omega
    · decide
  exact (done i).and ((done i).and ((done w).and ((done w).and ((done j).and (done k)))))

theorem atValue (e : Force.extend f seeded Γ)
    (root : Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160))
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^234) := by
  let ρ := witnesses f x v
  have out : Build Γ (rename ρ (Quantified.matrix 5)) Strong.K (2^233+210) := by
    rw [matrixMap]
    exact fill (by rw [satDepth];decide) (of_decide_eq_true rfl) root val
      (Order.AtRank.refl (by decide) (lookupBase.map e).eq v)
  have bound := (Quantified.checkedMatrix 5 (by decide)).bound
  have c : price (rename ρ (Quantified.matrix 5)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have h := Quantified.introMatrix 5 (by decide) ρ (out c)
  rw [inherited] at h
  exact pad h (by decide)

theorem fromTotal (e : Force.extend f seeded Γ)
    (root : Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160))
    (val : Pf Γ (ex (tripleF (f (site 4)).succ X.succ (f 9).succ 0)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^235) := by
  let P := tripleF (f (site 4)).succ X.succ (f 9).succ 0
  let q := rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))
  let i := Strong.bind Γ P
  have body : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^234) := by
    unfold q
    rw [Line.rename_comp]
    have t := carry i root
    rw [MP.satMap] at t
    exact atValue (f:=Fin.succ ∘ f) (x:=X.succ) (v:=0) (Force.comp e i) t
      (get List.mem_cons_self)
  have sm : price q + 64 ≤ Strong.K := by
    have b := (Children.Solves.bindSlotsAt (s:=placement) (a:=3) (σ:=2) (b:=950) (d:=600) 8
      (Quantified.checkedMatrix 5 (by decide)) (by decide)).bound
    unfold q
    rw [price,depth_rename]
    unfold Strong.K
    omega
  exact pad (val.exE (p:=P) (q:=q) body (of_decide_eq_true rfl) sm) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatrix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflShape
section


/-! # Distinguishing equality from membership in the atomic diagram

The actual equality code is a pair with tag three. A candidate
membership parse would assign tag two to the same pair. A candidate
equality parse has the same two operand addresses, by two applications
of pair cancellation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows

structure Shape (Γ : List (HF.Formula n)) (U a x y : Fin n) : Prop where
  ctx : MP.Context Γ U
  code : ∃ t r, Pf Γ (numeralF t 3) 0 ∧ Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF x y r) 0

theorem Shape.map (A : Shape Γ U a x y) (h : Force.extend g Γ Δ) :
    Shape Δ (g U) (g a) (g x) (g y) := by
  obtain ⟨t,r,num,outer,inner⟩ := A.code
  exact ⟨A.ctx.map h,g t,g r,mapLit h num,mapPair h outer,mapPair h inner⟩

theorem Shape.fresh (A : Shape Γ U a x y) :
    Shape (Γ.map (rename Fin.succ)) U.succ a.succ x.succ y.succ :=
  A.map (g:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

theorem Shape.label (A : Shape Γ U a x y) : Gate.Label Γ U a 3 := by
  obtain ⟨_,_,num,outer,_⟩ := A.code
  exact Gate.Label.ofPair A.ctx (pad num (by decide)) (pad outer (by decide)) (by decide)

theorem Shape.identify (A : Shape Γ U a x y)
    (h : Pf Γ (MP.Tag.binary 3 a i j) d) (hd : d ≤ 512) :
    Pf Γ (.eq i x) (2^225) ∧ Pf Γ (.eq j y) (2^225) := by
  obtain ⟨_,_,_,outer,inner⟩ := A.code
  have both : Pf Γ (andF (.eq i x) (.eq j y)) (2^225-32) := by
    refine pad (openCode (e:=2^224+5000) (p:=andF (.eq i x) (.eq j y)) (by decide)
      h (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f b _ _ _ ov iv
    have C := A.ctx.map b
    have eq := (cancel injective C ov (mapPair b outer)).2
    have w := MP.Tag.changeOutput C eq iv
    obtain ⟨left,right⟩ := cancel injective C w (mapPair b inner)
    rw [Line.rename_and,rename,rename]
    exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)
  exact ⟨pad (both.left (of_decide_eq_true rfl)) (by decide),
    pad (both.right (of_decide_eq_true rfl)) (by decide)⟩

private theorem rejectInner (A : Gate.Label Γ U a 3) :
    Move Γ (andF p (andF q (MP.Tag.binary 2 a i j))) .bot (2^225+12) := by
  intro s t
  apply Move.reject _ s t
  let P := andF p (andF q (MP.Tag.binary 2 a i j))
  obtain ⟨_,w,_,sm⟩ := MP.parts (get (Γ:=P::Γ) (d:=0) List.mem_cons_self) s
  have r := (MP.parts w sm).2.1
  rw [← MP.Tag.binaryEq a] at r
  exact (A.map (Force.addContext _ _)).binary (D:=a) (x:=i) (y:=j)
    2 (by decide) (by decide) (pad r (by decide))

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost

theorem rejectMembership (A : Gate.Label Γ U a 3) :
    Move Γ (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt a i j) .bot
      (2^225+12+54+54) :=
  Move.eliminate (Move.eliminate (rejectInner A.fresh.fresh))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflShape

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon
section


/-! # A true equality yields one value for both operands

The diagram names its own two terms and its own two values. Inverting
the tag identifies the term indices. Its equality conjunct identifies
the values, so both rows can be transported to a single value. No
functionality assumption on the term table is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost

def common (T x y σ : Fin n) := ex (andF (tripleF T.succ x.succ σ.succ 0)
  (tripleF T.succ y.succ σ.succ 0))

theorem commonDepth (T x y σ : Fin n) : depth (common T x y σ) ≤ 100 := of_decide_eq_true rfl

theorem commonMap (g : Fin n → Fin m) (T x y σ : Fin n) :
    rename g (common T x y σ) = common (g T) (g x) (g y) (g σ) := rfl

theorem moveRow (E : Order.EqEnv Γ) (l : Pf Γ (.eq i x) (2^226+200))
    (r : Pf Γ (.eq u v) (2^226+200)) (h : Pf Γ (tripleF T i σ u) 144) :
    Pf Γ (tripleF T x σ v) (2^227) := by
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^226+200+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have a : Order.AtRank.Agree Strong.K Γ (Decoder.four T i σ u) (Decoder.four T x σ v)
      (2^226+200+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨idt T,idt T⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨idt σ,idt σ⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have z := Order.AtRank.congr E (tripleF 0 1 2 3)
    (of_decide_eq_true rfl) _ _ a (by decide)
  change Pf Γ ((tripleF T i σ u).imp (tripleF T x σ v)) (2^226+200+5+64+12*30) at z
  exact pad (ap z h) (by decide)

private theorem dropFirst (h : Move Γ p .bot d) : Move Γ (andF p q) .bot (max d 24+3) := by
  intro sp sq
  let F := andF p q
  have r : Pf (F :: Γ) F 0 := get List.mem_cons_self
  obtain ⟨z,_,s,_⟩ := MP.parts r sp
  exact pad (Recognize.close sp sq (ap (extra F (h s sq)) z)) (by omega)

private def branches (a i j u v : Fin n) :=
  orF (andF (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt a i j) (.mem u v))
    (andF (MP.Tag.binary 3 a i j) (.eq u v))

private theorem compare (A : Shape Γ U a x y)
    (h : Pf Γ (branches a i j u v) 96)
    (small : depth (branches a i j u v) ≤ 2000) :
    Pf Γ (.eq i x) (2^226+200) ∧ Pf Γ (.eq j y) (2^226+200) ∧ Pf Γ (.eq u v) (2^226+200) := by
  unfold branches at h small
  rw [DecoderLookup.orDepth] at small
  have notMem := dropFirst (q:=HF.Formula.mem u v)
    (rejectMembership (i:=i) (j:=j) A.label) (by omega) (of_decide_eq_true rfl)
  have right := ap h notMem
  have sm : depth (andF (MP.Tag.binary 3 a i j) (.eq u v)) ≤ 2000 := by omega
  obtain ⟨read,eq,_⟩ := MP.parts right sm
  let P := MP.Tag.binary 3 a i j
  obtain ⟨l,r⟩ := (A.map (Force.addContext Γ P)).identify (i:=i) (j:=j)
    (get (d:=0) List.mem_cons_self) (by decide)
  exact ⟨pad (l.inlineProof read) (by decide),pad (r.inlineProof read) (by decide),
    pad eq (by decide)⟩

private def row (T σ a i j u v : Fin n) :=
  andF (number i) (andF (number j) (andF (tripleF T i σ u)
    (andF (tripleF T j σ v) (branches a i j u v))))

private theorem capture (A : Shape Γ U a x y) :
    Move Γ (row T σ a i j u v) (common T x y σ) (2^227+38) := by
  intro s t
  let P := row T σ a i j u v
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨_,w,_,r⟩ := MP.parts h s
  obtain ⟨_,b,_,s'⟩ := MP.parts w r
  obtain ⟨l,c,_,w'⟩ := MP.parts b s'
  obtain ⟨right,br,_,sb⟩ := MP.parts c w'
  have C := A.map (Force.addContext _ P)
  obtain ⟨lx,ry,eq⟩ := compare C br sb
  have E := C.ctx.env
  have left := moveRow E lx eq (pad l (by decide))
  have rr := moveRow E ry (pad (Order.AtRank.refl (by decide) E v) (by decide)) (pad right (by decide))
  have out : Build (P :: Γ) (common T x y σ) Strong.K (2^227+36) := by
    apply Build.one v
    rw [Line.rename_and]
    exact (done left).and (done rr)
  exact Recognize.close s t (out (fit (by omega)))

open private Line.rename_num Line.rename_pair from Hub.ClassCost

private theorem rowMap (g : Fin n → Fin m) :
    rename g (row T σ a i j u v) = row (g T) (g σ) (g a) (g i) (g j) (g u) (g v) := by
  simp only [row,branches,Line.rename_and,Line.rename_number,Line.rename_or,rename,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,
    MP.Tag.binary,Source.Forcing.Arithmetic.Test.tagged,Line.rename_ex,Line.rename_num,
    Line.rename_pair]
  rfl

theorem Shape.opened (A : Shape Γ U a x y) :
    Move Γ (rename (three σ a T) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms)
      (common T x y σ) (2^227+38+54+54+54+54) := by
  change Move Γ (rename (three σ a T) (ex (ex (ex (ex (row 6 4 5 3 2 1 0)))))) _ _
  simp only [Line.rename_ex,rowMap]
  refine Move.eliminate (Move.eliminate (Move.eliminate (Move.eliminate ?_)))
  simp only [commonMap]
  exact capture (T:=T.succ.succ.succ.succ) (σ:=σ.succ.succ.succ.succ)
    (i:=3) (j:=2) (u:=1) (v:=0) A.fresh.fresh.fresh.fresh

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDiagram
section


/-! # Reading a common value from satisfaction of equality

Use the term diagram in the direction from a true atomic entry to
its witnesses. Inversion of the two parses then gives one common
value for the exact terms of the equality hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Hub.ClassCost
open private Quantified.takeGuard from Hub.CodeComposeCut
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost

private theorem forwardAt {p q : HF.Formula m} {ρ : Fin m → Fin n}
    (f : Pf Γ (rename ρ (Line.both p q)) d) (b : depth (Line.both p q) ≤ 900) :
    Pf Γ ((rename ρ p).imp (rename ρ q)) (d+24) := by
  have i := (depth_rename ρ _).le.trans b
  rw [Line.both,Line.rename_and] at f i
  exact f.left (fit (i.trans (by decide)))

theorem readDiagram {s : Fin 6 → Fin n} (B : Children.Frame Γ s)
    (live : Pf Γ (.mem σ (s 2)) 8192) (na : Pf Γ (number a) 512) :
    Pf Γ ((entry (s 3) a σ).imp (Quantified.atomicAt s a σ)) 8500 := by
  have h := Quantified.diagram B
  have b := Line.diagram_depth
  unfold Line.diagramF at h b
  obtain ⟨u,r⟩ := Quantified.takeGuard h σ live b
  obtain ⟨v,t⟩ := Quantified.takeGuard (e:=512) u a (by rw [Line.rename_number]; exact na) r
  have z := forwardAt v t
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact pad z (by decide)

theorem ofEquality (e : Force.extend f seeded Γ)
    (num : Pf Γ (number a) 512) (tag : Pf Γ (numeralF t 3) 0)
    (out : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF x y r) 0)
    (trueEq : Pf Γ (sat (f (site 2)) (f (site 3)) a (f 9)) 0) :
    Pf Γ (common (f (site 4)) x y (f 9)) (2^233+32) := by
  have A := lookupBase.map e
  have G := decoderGround.map e
  have S : Shape Γ (f (site 2)) a x y := ⟨Gate.baseContext A G,t,r,tag,out,inner⟩
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have truth := Gate.atom (D:=f (site 3)) A G live num (Or.inr rfl) tag out
  have value := ap (truth.left (fit (by
    simp only [depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide))) trueEq
  have B := (atRow (rowOf lookupLaws)).map (ι:=f) (Δ:=Γ) (fun _ h => e _ (.tail _ h))
  have data := ap (readDiagram (σ:=f 9) B live num) value
  have m := S.opened (T:=f (site 4)) (σ:=f 9)
    (by rw [depth_rename]; decide +kernel) ((commonDepth ..).trans (by decide))
  exact pad (ap m data) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDiagram

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
section



/-! # The binary satisfaction equation at every live assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Strong (Pf get extra)
open MP (sat)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Propositional (law combine)

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a x y t r σ : Fin n}

theorem binaryShort (op : Nat) (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (law (sat U D a σ) (combine op (sat U D x σ) (sat U D y σ))) (2^232+2048) := by
  let p := combine op (sat U D x σ) (sat U D y σ)
  have K := key (D:=D) A G op hop na nx ny tag outer inner
  exact lawOfViewShort G na ((satCombineSize ..).trans (by decide)) (decode K σ)
    (positive (d:=0) (K.map (Force.addContext Γ p)) (extra p live) (get List.mem_cons_self))

theorem binary (op : Nat) (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (law (sat U D a σ) (combine op (sat U D x σ) (sat U D y σ))) (2^233) :=
  Strong.pad (binaryShort op hop A G live na nx ny tag outer inner) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll
section





/-! # The universal clause on the internal assignment stack

The child is determined by the outer pairing. This identification is
made before either of the object and stack binders is specialised.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open Propositional (law)

theorem fromAll (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 9) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) (onStacks U D x σ) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  have branch : Move Γ (allCase U D a σ) (onStacks U D x σ) (2^225+6400+54) := by
    unfold allCase
    apply Move.eliminate
    rw [onStacksMap]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    have b := matchOne (k:=9) (C.map h) (MP.Tag.mapPair h outer) (by decide)
      (onStacks 0 1 2 3) (onStacksSize ..) D.succ 0 σ.succ
    rw [onStacksMap,onStacksMap] at b
    exact b
  unfold formulaView
  exact selectMoves (L.atomCase (by decide))
    (Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide)))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by decide))))
    branch (Move.eliminate (L.fresh.oneCase 10 (by decide) (by decide))) (by decide)

theorem universalShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 9) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (onStacks U D x σ)) (2^232+2048) := by
  let Q := onStacks U D x σ
  refine lawOfViewShort G na ((onStacksSize ..).trans (by decide))
    (fromAll (baseContext A G) tag outer) ?_
  have h := tagNine A D nt nx tag outer
  have q : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have z := introduceAll (extra Q h.1) (extra Q h.2) q
  exact pad (universalView (extra Q live) z) (by decide)

theorem universal (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 9) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (onStacks U D x σ)) (2^233) :=
  Strong.pad (universalShort A G live na nt nx tag outer) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionRead
section




/-! # Outer implication and quantifier slots of a logical pattern

Opening a connective records both the syntax of its children and
the numerical equations needed to invoke the decoder at that slot.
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

def Imp (Γ : List (HF.Formula n)) (a x y : Fin n) : Prop :=
  ∃ t r, Pf Γ (number x) 0 ∧ Pf Γ (number y) 0 ∧
    Pf Γ (numeralF t 7) 0 ∧ Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF x y r) 0

def UnaryAt (Γ : List (HF.Formula n)) (k : Nat) (a x : Fin n) : Prop :=
  ∃ t, Pf Γ (number t) 0 ∧ Pf Γ (number x) 0 ∧
    Pf Γ (numeralF t k) 0 ∧ Pf Γ (pairF t x a) 0

theorem Read.impOut (h : Read Γ X Y Z W (.node (.lit 7) (.node p q)) a) :
    ∃ u v, Imp Γ a u v ∧ Read Γ X Y Z W p u ∧ Read Γ X Y Z W q v := by
  cases h with
  | pair _ _ outer hl hr =>
    cases hl with
    | lit t =>
      cases hr with
      | pair nu nv inner hu hv => exact ⟨_,_,⟨_,_,nu,nv,t,outer,inner⟩,hu,hv⟩

theorem Read.unaryOut (h : Read Γ X Y Z W (.node (.lit k) p) a) :
    ∃ u, UnaryAt Γ k a u ∧ Read Γ X Y Z W p u := by
  cases h with
  | pair nt nu outer hl hr =>
    cases hl with
    | lit t => exact ⟨_,⟨_,nt,nu,t,outer⟩,hr⟩

theorem Read.xEq (h : Read Γ X Y Z W .x a) : a = X := by cases h; rfl
theorem Read.yEq (h : Read Γ X Y Z W .y a) : a = Y := by cases h; rfl
theorem Read.zEq (h : Read Γ X Y Z W .z a) : a = Z := by cases h; rfl
theorem Read.wEq (h : Read Γ X Y Z W .w a) : a = W := by cases h; rfl

theorem Imp.left (h : Imp Γ a x y) : Pf Γ (number x) 512 := by
  obtain ⟨_,_,u,_⟩ := h
  exact pad u (by decide)

theorem Imp.right (h : Imp Γ a x y) : Pf Γ (number y) 512 := by
  obtain ⟨_,_,_,u,_⟩ := h
  exact pad u (by decide)

theorem UnaryAt.child (h : UnaryAt Γ k a x) : Pf Γ (number x) 512 := by
  obtain ⟨_,_,u,_⟩ := h
  exact pad u (by decide)

namespace Distribution

theorem impLaw (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : Imp Γ a x y) :
    Pf Γ (((sat U D x σ).imp (sat U D y σ)).imp (sat U D a σ)) (2^233 + 24) := by
  have nx := h.left
  have ny := h.right
  obtain ⟨_,_,_,_,tag,outer,inner⟩ := h
  have w := Gate.binary (D:=D) 7 (by decide) A G live na nx ny tag outer inner
  exact w.right (fit (by simp only [combine,depth_and,depth,satDepth]; decide))

theorem allLaw (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : UnaryAt Γ 9 a x) :
    Pf Γ ((sat U D a σ).imp (onStacks U D x σ)) (2^233 + 24) ∧
    Pf Γ ((onStacks U D x σ).imp (sat U D a σ)) (2^233 + 24) := by
  obtain ⟨_,nt,nx,tag,outer⟩ := h
  have w := Gate.universal (D:=D) A G live na (pad nt (by decide)) (pad nx (by decide)) tag outer
  have b : price (law (sat U D a σ) (onStacks U D x σ)) ≤ Strong.K := by
    have s := onStacksSize U D x σ
    apply fit
    simp only [law,depth_and,depth,satDepth]
    omega
  exact ⟨w.left b,w.right b⟩

end Distribution

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees
section


/-! # Carrying additional registered Separation tests through the scanner -/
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

open Search.Reflection.Operation.Forward.Joint.Mono (whereIncl)
open private Input.liftClosed from Hub.CodeRowInputBook
variable {ps : List (HF.Formula 5)}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
abbrev laws (ps : List (HF.Formula 5)) := adjoinF :: (ps.map RawSeparate.sepF ++ lookupLaws)

structure Paid (Γ : List (HF.Formula n)) (ps : List (HF.Formula 5)) : Prop where
  adjoin : Order.closed n adjoinF ∈ Γ
  tests : ∀ p ∈ ps, Order.closed n (RawSeparate.sepF p) ∈ Γ

theorem Paid.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (h : Paid Γ ps) (i : Force.extend g Γ Δ) : Paid Δ ps :=
  ⟨DecoderArithmetic.Values.closedMap i h.adjoin,
    fun p hp => DecoderArithmetic.Values.closedMap i (h.tests p hp)⟩

theorem closedAt {A : List (HF.Formula 0)} {p : HF.Formula 0} (hp : p ∈ A) :
    Order.closed 17 p ∈ tableOf A := by
  have h := Input.openedAt (rowOf A) _ (List.mem_map_of_mem hp)
  rw [Input.liftClosed] at h
  have g := Recognize.into (Row.opened (rowOf A)) 7 Recognize.fields _ h
  rw [Input.liftClosed] at g
  exact g

theorem paidAt (ps : List (HF.Formula 5)) : Paid (tableOf (laws ps)) ps :=
  ⟨closedAt List.mem_cons_self,fun _ hp => closedAt (.tail _
    (List.mem_append_left lookupLaws (List.mem_map_of_mem (f:=RawSeparate.sepF) hp)))⟩

theorem retains {ps : List (HF.Formula 5)} :
    ∀ p ∈ tableOf lookupLaws, p ∈ tableOf (laws ps) := by
  apply whereIncl
  intro p hp
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map_of_mem (.tail _ (List.mem_append_right _ l))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflTransfer
section





/-! # The substitution transfer needed by the equality axiom

The proof-code pattern alone leaves Z and W independent. The required
substitution test is used only after the equality diagram has returned
a single value shared by X and Y. Each row is available as a hypothesis
at that point, as is the original tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

variable {ps : List (HF.Formula 5)}

def Transfer (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f →
    Pf Γ (numeralF (f 5) 25) 0 →
    ∀ X Y Z W, Read Γ X Y Z W (Pattern.logical 25) (f 10) →
    ∀ v, Pf Γ (tripleF (f (site 4)) X (f 9) v) 0 →
      Pf Γ (tripleF (f (site 4)) Y (f 9) v) 0 →
      Pf Γ ((sat (f (site 2)) (f (site 3)) Z (f 9)).imp
            (sat (f (site 2)) (f (site 3)) W (f 9))) (2^233)

theorem Transfer.use (run : Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (eq : Pf Γ (common (f (site 4)) X Y (f 9)) (2^233+32)) :
    Pf Γ ((sat (f (site 2)) (f (site 3)) Z (f 9)).imp
            (sat (f (site 2)) (f (site 3)) W (f 9))) (2^233+128) := by
  let T := f (site 4)
  let L := tripleF T.succ X.succ (f 9).succ 0
  let R := tripleF T.succ Y.succ (f 9).succ 0
  let P := andF L R
  let Δ := P :: Γ.map (rename Fin.succ)
  let q := (sat (f (site 2)) (f (site 3)) Z (f 9)).imp (sat (f (site 2)) (f (site 3)) W (f 9))
  have i := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ L) (Force.addContext (L :: Δ) R))
  have p : Pf Δ P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := by
    change price (andF L R) ≤ Strong.K
    have sl : depth L = 30 := rfl
    have sr : depth R = 30 := rfl
    rw [price,depth_and,sl,sr]
    decide
  have named := mapLit i tag
  have ie := Force.comp e i
  have step := run (f:=Fin.succ ∘ f) ie (paid.map i) (test.map i) named
    _ _ _ _ (h.map i) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have val : Pf Δ (rename Fin.succ q) (2^233+48) := by
    simp only [q,rename,MP.satMap]
    have t := step.inlineProof (extra L (p.right c))
    have u := t.inlineProof (p.left c)
    exact pad u (by decide)
  exact pad (eq.exE (p:=P) (q:=q) val (Strong.room (by rw [GraphKit.depth_ex]; have := commonDepth T X Y (f 9); rw [common,GraphKit.depth_ex] at this; unfold P L R; omega))
    (Strong.room (by simp only [q,depth,satDepth];decide))) (by decide)

def Equality (Γ : List (HF.Formula n)) (a X Y : Fin n) :=
  ∃ t r, Pf Γ (number X) 0 ∧ Pf Γ (number Y) 0 ∧ Pf Γ (numeralF t 3) 0 ∧
    Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF X Y r) 0

theorem parse (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    ∃ a b, Imp Γ (f 10) a b ∧ Equality Γ a X Y ∧ Imp Γ b Z W := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 3) (.node .x .y))
    (.node (.lit 7) (.node .z .w)))) (f 10) at h
  obtain ⟨a,b,root,l,r⟩ := h.impOut
  obtain ⟨z,w,p,hz,hw⟩ := r.impOut
  rw [hz.zEq,hw.wEq] at p
  refine ⟨a,b,root,?_,p⟩
  cases l with
  | pair _ _ out ht hh =>
    cases ht with
    | lit tag =>
      cases hh with
      | pair nx ny inner l r =>
        rw [l.xEq] at nx inner
        rw [r.yEq] at ny inner
        exact ⟨_,_,nx,ny,tag,out,inner⟩

theorem Transfer.truth (run : Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    Pf Γ (sat (f (site 2)) (f (site 3)) (f 10) (f 9)) (2^233+160) := by
  obtain ⟨a,b,root,⟨_,_,_,_,m,out,inner⟩,right⟩ := parse h
  let A := lookupBase.map e
  let G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have l := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) root
  have r := Distribution.impLaw (D:=f (site 3)) A G live root.right right
  let Q := sat (f (site 2)) (f (site 3)) a (f 9)
  let i := Force.addContext Γ Q
  have ie := Force.comp e i
  have v := ofEquality (f:=f) ie (extra Q root.left)
    (extra Q m) (extra Q out) (extra Q inner) (get List.mem_cons_self)
  have step := Transfer.use (f:=f) run ie (paid.map i) (test.map i) (extra Q tag) (h.map i) v
  have u := ap (extra Q r) step
  have g := Recognize.close (p:=Q) (by rw [satDepth]; decide) (by rw [satDepth];decide) u
  exact pad (ap l g) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflSubstitution
section




/-! # Substitution at the term and formula addresses of tag 25 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad carry)
open SetArithmetic (rename)
open Children (up bindSlots)
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W : Fin n} {f : Fin 17 → Fin n}
    {ps : List (HF.Formula 5)}

theorem substitution (ht : Term.test ∈ ps) (run : Equal.Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^235) := by
  obtain ⟨_,_,_,⟨_,_,nx,_⟩,_⟩ := Equal.parse h
  have t := Equal.Transfer.truth run e paid test tag h
  have u := Term.totality (lookupBase.map e) (decoderGround.map e) (paid.tests _ ht)
    (Refl.terms e) (σ:=f 9) (carry e liveAssignment) (pad nx (by decide))
  exact Equal.fromTotal (X:=X) e t u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflSubstitution

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUnder
section



/-! # Evaluating an implication under a quantifier

Bind a new member of the universe, then bind any stack representing
that extension. The stack is live by pair closure and uniqueness. Cut
this fact into the context before applying the decoder equation, so
the local rule uses the same guard as it does at the parent assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf get pad extra fit bind carry)
open MP (sat satDepth)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Propositional (law combine lawSize)

variable {n m : Nat} {Γ : List (HF.Formula n)} {U D a x y t r σ : Fin n}

def allImp (U D a x y σ : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (ordered 1 σ.succ.succ 0)
      (.imp (sat U.succ.succ D.succ.succ a.succ.succ 0)
        (.imp (sat U.succ.succ D.succ.succ x.succ.succ 0)
          (sat U.succ.succ D.succ.succ y.succ.succ 0))))))

theorem allImpMap (f : Fin n → Fin m) (U D a x y σ : Fin n) :
    rename f (allImp U D a x y σ) = allImp (f U) (f D) (f a) (f x) (f y) (f σ) := by
  simp only [allImp,rename,MP.satMap,Order.renameOrdered]
  rfl

private theorem impAt (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 7) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ ((sat U D a σ).imp ((sat U D x σ).imp (sat U D y σ))) (2^233+24) := by
  have e := binary (D:=D) 7 (by decide) A G live na nx ny tag outer inner
  exact e.left (fit ((lawSize (by rw [satDepth]; decide) ((satCombineSize ..).trans (by decide))).trans (by decide)))

theorem stackImp (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 7) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (allImp U D a x y σ) (2^234) := by
  let p := HF.Formula.mem 0 U.succ
  let q := ordered 1 σ.succ.succ 0
  let s := HF.Formula.mem 0 U.succ.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have i := Force.comp (bind Γ p) (bind Δ q)
  have head : Pf Δ p 0 := get List.mem_cons_self
  have added : Pf Θ s 8448 := liveStack (h:=1) (x:=σ.succ.succ) (τ:=0)
    (G.map i) (carry i live) (Strong.raise q head) (get List.mem_cons_self)
  have j := Force.comp i (Force.addContext Θ s)
  have h := impAt (D:=D.succ.succ) (σ:=0) (A.map j) (G.map j)
    (get List.mem_cons_self) (MP.numMap j na) (MP.numMap j nx) (MP.numMap j ny)
    (MP.Tag.mapLit j tag) (MP.Tag.mapPair j outer) (MP.Tag.mapPair j inner)
  have out := h.inlineProof added
  apply out.impI.allI.impI.allI.enlarge
  · simp only [price,p,q,Strong.K,Function.comp_apply,id_eq,depth,satDepth,DecoderLookup.orderedDepth]
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUnder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionMap
section



/-! # Interpreting the distribution matrix at the chosen witnesses

Slots 0 through 2 hold the two operands and the implication under
the quantifier. Slots 3 through 6 hold the two outer operands and
the two universals on the right. Slot 7 is unused.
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

open Source.Forcing (Decoder)
open Quantified (ambient atLine atExtension allBelow)
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost
namespace Distribution

def witnesses (f : Fin 17 → Fin n) (x y i l r b c : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases i (Fin.cases l (Fin.cases r (Fin.cases b
    (Fin.cases c (Fin.cases x (f ∘ Children.up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x y i l r b c : Fin n) :
    witnesses f x y i l r b c ∘ Children.up 8 = f ∘ Children.up 7 := by
  funext j
  rfl

theorem lineAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (atLine i) = sat (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  rw [atLine,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]

theorem allAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (allBelow (atExtension i)) =
      onStacks (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

theorem underImp (ρ : Fin 18 → Fin n) (i j k : Fin 18) :
    rename ρ (allBelow ((atExtension i).imp ((atExtension j).imp (atExtension k)))) =
      Gate.allImp (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ j) (ρ k) (ρ 10) := by
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

def test (U D σ a x y i l r b c : Fin n) :=
  Quantified.double (sat U D a σ) (sat U D l σ) (sat U D r σ) (sat U D b σ) (sat U D c σ)
    ((sat U D l σ).imp (onStacks U D i σ))
    ((sat U D b σ).imp (onStacks U D x σ))
    ((onStacks U D y σ).imp (sat U D c σ))
    (Gate.allImp U D i x y σ)

theorem matrixMap (f : Fin 17 → Fin n) (x y i l r b c : Fin n) :
    rename (witnesses f x y i l r b c) (Quantified.matrix 1) =
      test (f (Recognize.site 2)) (f (Recognize.site 3)) (f 9) (f 10) x y i l r b c := by
  rw [Quantified.matrix,Quantified.double]
  simp only [Line.rename_and,rename,lineAt,allAt,underImp]
  rfl

end Distribution

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome
section


/-! # The existential clause on the internal assignment stack

The two inner witnesses are the selected object and its actual stack
extension. The formula code is determined before these are chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open private Rejection.guarded Rejection.skip Rejection.select
  from Hub.CodeRowGateRejectKey
open Propositional (law)
open DecoderArithmetic (Build done)

def atSomeStack (U D x σ : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ)
    (ex (andF (VonNeumannArithmetic.ordered 1 σ.succ.succ 0)
      (sat U.succ.succ D.succ.succ x.succ.succ 0))))

theorem atSomeStackMap (f : Fin n → Fin m) (U D x σ : Fin n) :
    rename f (atSomeStack U D x σ) = atSomeStack (f U) (f D) (f x) (f σ) := by
  simp only [atSomeStack,Line.rename_ex,Line.rename_and,rename,satMap,Order.renameOrdered]
  rfl

theorem atSomeStackSize (U D x σ : Fin n) : depth (atSomeStack U D x σ) ≤ 500 := by
  simp only [atSomeStack,depth_ex,depth_and,satDepth,DecoderLookup.orderedDepth,depth]
  decide

def someCase (U D a σ : Fin n) :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.some))
    (atSomeStack U.succ D.succ 0 σ.succ))

theorem fromSome (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 10) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) (atSomeStack U D x σ) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  have branch : Move Γ (someCase U D a σ) (atSomeStack U D x σ) (2^225+6400+54) := by
    unfold someCase
    apply Move.eliminate
    rw [atSomeStackMap]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    have b := matchOne (k:=10) (C.map h) (MP.Tag.mapPair h outer) (by decide)
      (atSomeStack 0 1 2 3) (atSomeStackSize ..) D.succ 0 σ.succ
    rw [atSomeStackMap,atSomeStackMap] at b
    exact b
  unfold formulaView
  exact selectMoves (L.atomCase (by decide))
    (Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide)))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by decide))))
    (Move.eliminate (L.fresh.oneCase 9 (by decide) (by decide))) branch (by decide)

theorem someInto (A : Base Γ) (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 10) 0)
    (outer : Pf Γ (pairF t x a) 0) (body : Pf Γ (atSomeStack U D x σ) 0) :
    Pf Γ (formulaView U D a σ) (2^229) := by
  have b := belowTagged A 9 (by decide) nx tag outer
  have h : Pf Γ (rename (three D a x) decoder.some) 36 := by
    change Pf Γ (rename (three D a x) (unaryF 10)) 36
    rw [MP.Tag.unaryEq]
    exact taggedAt (by decide) tag outer
  have w : Build Γ (someCase U D a σ) K (max (max (2^228) 36+24) 0+24+12) := by
    unfold someCase
    apply Build.one x
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,atSomeStackMap]
    exact ((done b).and (done h)).and (done body)
  have r : depth (someCase U D a σ) ≤ 4000 := by
    have m : depth decoder.some ≤ 500 := by decide +kernel
    have j := atSomeStackSize U.succ D.succ 0 σ.succ
    simp only [someCase,depth_ex,depth_and,depth_rename,depth]
    omega
  have u : Pf Γ (someCase U D a σ) (2^228+72) := pad (w (fit r)) (by decide)
  refine pad (Rejection.guarded (d:=2^228+72+112) live ?_ (formulaViewDepth U D a σ))
    (by decide)
  exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip
    (Rejection.skip (Rejection.skip (Rejection.skip (fun _ => u)))))))

theorem existentialShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 10) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (atSomeStack U D x σ)) (2^232+2048) := by
  let Q := atSomeStack U D x σ
  refine lawOfViewShort G na ((atSomeStackSize ..).trans (by decide))
    (fromSome (baseContext A G) tag outer) ?_
  exact pad (someInto (D:=D) (A.map (Force.addContext Γ Q)) (extra Q live)
    (extra Q nx) (extra Q tag) (extra Q outer) (get List.mem_cons_self)) (by decide)

theorem existential (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 10) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (atSomeStack U D x σ)) (2^233) :=
  Strong.pad (existentialShort A G live na _nt nx tag outer) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMap
section




/-! # A common assignment extension for tags 20 and 23

The two original registers are kept in their parsed order. In tag 20
the first register is the body under the quantifier. In tag 23 the
second register is the body. Only that register uses the new stack.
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
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

def transfer (j : Nat) (U D σ x y τ : Fin n) : HF.Formula n :=
  if j = 20 then .imp (sat U D x τ) (sat U D y σ)
  else .imp (sat U D x σ) (sat U D y τ)

def across (j : Nat) (U D σ x y : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ)
    (ex (andF (ordered 1 σ.succ.succ 0)
      (transfer j U.succ.succ D.succ.succ σ.succ.succ x.succ.succ y.succ.succ 0))))

theorem transferMap (g : Fin n → Fin m) :
    rename g (transfer j U D σ x y τ) =
      transfer j (g U) (g D) (g σ) (g x) (g y) (g τ) := by
  by_cases h : j = 20 <;> simp only [transfer,h,↓reduceIte,rename,satMap]

theorem acrossMap (g : Fin n → Fin m) :
    rename g (across j U D σ x y) =
      across j (g U) (g D) (g σ) (g x) (g y) := by
  simp only [across,Line.rename_ex,Line.rename_and,rename,Order.renameOrdered,transferMap]
  rfl

theorem acrossSize (j : Nat) (U D σ x y : Fin n) : depth (across j U D σ x y) ≤ 1000 := by
  by_cases h : j = 20 <;>
    simp only [across,transfer,h,↓reduceIte,depth_and,depth_ex,DecoderLookup.orderedDepth,
      depth,satDepth] <;> decide

theorem extend (head : Pf Γ (.mem v U) 0) (pair : Pf Γ (ordered v σ τ) 24)
    (step : Pf Γ (transfer j U D σ x y τ) (2^233)) :
    Pf Γ (across j U D σ x y) (2^233 + 72) := by
  have z : Build Γ (across j U D σ x y) Strong.K (2^233+72) := by
    unfold across
    apply Build.one v
    rw [Line.rename_and,rename,Line.rename_ex,Line.rename_and,
      Order.renameOrdered,transferMap]
    refine (done head).and ?_
    apply Build.one τ
    rw [Line.rename_and,Order.renameOrdered,transferMap]
    exact (done pair).and (done step)
  exact z (fit ((acrossSize ..).trans (by decide)))

open Quantified (ambient atLine atExtension someBelow)
open Distribution (lineAt allAt)

theorem someAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (someBelow (atExtension i)) =
      Gate.atSomeStack (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Children.answer,Line.rename_ex,Line.rename_and,rename,MP.satMap,MP.satAt,
    Order.renameOrdered]
  rfl

theorem leftAt (ρ : Fin 18 → Fin n) :
    rename ρ (someBelow ((atExtension 0).imp (Quantified.old (atLine 1)))) =
      across 20 (ρ (ambient 2)) (ρ (ambient 3)) (ρ 10) (ρ 0) (ρ 1) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Quantified.old,atLine,Children.answer,Line.rename_ex,Line.rename_and,
    rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

theorem rightAt (ρ : Fin 18 → Fin n) :
    rename ρ (someBelow ((Quantified.old (atLine 0)).imp (atExtension 1))) =
      across 23 (ρ (ambient 2)) (ρ (ambient 3)) (ρ 10) (ρ 0) (ρ 1) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Quantified.old,atLine,Children.answer,Line.rename_ex,Line.rename_and,
    rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

def witnesses (f : Fin 17 → Fin n) (x y l : Fin n) :=
  Distribution.witnesses f x y x l x x x

theorem inherited (f : Fin 17 → Fin n) (x y l : Fin n) :
    witnesses f x y l ∘ up 8 = f ∘ up 7 := by funext i; rfl

def test (j : Nat) (U D σ a x y l : Fin n) :=
  if j = 20 then Quantified.single (sat U D a σ) (sat U D l σ) (sat U D y σ)
    ((sat U D l σ).imp (onStacks U D x σ)) (across j U D σ x y)
  else Quantified.single (sat U D a σ) (sat U D x σ) (sat U D l σ)
    ((Gate.atSomeStack U D y σ).imp (sat U D l σ)) (across j U D σ x y)

theorem leftMatrix (f : Fin 17 → Fin n) (x y l : Fin n) :
    rename (witnesses f x y l) (Quantified.matrix 0) =
      test 20 (f (site 2)) (f (site 3)) (f 9) (f 10) x y l := by
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,allAt,leftAt]
  rfl

theorem rightMatrix (f : Fin 17 → Fin n) (x y l : Fin n) :
    rename (witnesses f x y l) (Quantified.matrix 3) =
      test 23 (f (site 2)) (f (site 3)) (f 9) (f 10) x y l := by
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,someAt,rightAt]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBridge
section






/-! # Specialise the substitution comparison at the actual term value

The comparison is required only for the annotation of this very row,
once its syntax, the value of its annotation and a live stack extending
the old assignment with that value are in the context together.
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

def Shape (Γ : List (HF.Formula n)) (a x y : Fin n) (j : Nat) : Prop :=
  ∃ z w, Read Γ x y z w (Pattern.logical j) a

theorem Shape.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (h : Shape Γ a x y j) (e : Force.extend g Γ Δ) : Shape Δ (g a) (g x) (g y) j := by
  obtain ⟨z,w,r⟩ := h
  exact ⟨g z,g w,r.map e⟩

/-- The two specialisation queries use the same substitution test.
Tag 20 compares the body x to its instance y. Tag 23 compares the
instance x to its body y. The annotation in slot 4 is the substituend. -/
def Transfer (ps : List (HF.Formula 5)) (j : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 →
    ∀ x y v τ, Shape Γ (f 10) x y j →
    Pf Γ (tripleF (f (site 4)) (f 4) (f 9) v) 0 →
    Pf Γ (.mem v (f (site 2))) 0 → Pf Γ (ordered v (f 9) τ) 24 →
    Pf Γ (.mem τ (f (site 2))) 24 →
    Pf Γ (transfer j (f (site 2)) (f (site 3)) (f 9) x y τ) (2^233)

variable {ps : List (HF.Formula 5)}

theorem annotation (e : Force.extend f seeded Γ) : Pf Γ (number (f 4)) 512 :=
  MP.numMap e (pad (extra _ (Recognize.numbers (rowOf lookupLaws)).payload) (by decide))

private theorem atValue (h : Transfer ps j)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0) (shape : Shape Γ (f 10) x y j)
    (val : Pf Γ (tripleF (f (site 4)) (f 4) (f 9) v) 0) :
    Pf Γ (across j (f (site 2)) (f (site 3)) (f 9) x y) (2^233+10000) := by
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have l := Term.outputLive (Refl.terms e) live (annotation e) val
  refine pad (Term.atExtension (d:=2^233+72) (decoderGround.map e) live l
    ((acrossSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ g ext τ b pair t
  rw [acrossMap]
  have v' := carry ext val
  rw [Term.tripleMap] at v'
  have t1 := MP.Tag.mapLit ext tag
  have t2 := shape.map ext
  exact extend b pair (h (f:=g ∘ f) (Force.comp e ext) (paid.map ext) (test.map ext)
    t1 _ _ _ τ t2 v' b pair t)

theorem fromTerm (h : Transfer ps j)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) j) 0) (shape : Shape Γ (f 10) x y j)
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (across j (f (site 2)) (f (site 3)) (f 9) x y) (2^234) := by
  let P := tripleF (f (site 4)).succ (f 4).succ (f 9).succ 0
  let q := across j (f (site 2)) (f (site 3)) (f 9) x y
  have i := Strong.bind Γ P
  have k : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^233+10000) := by
    unfold q
    rw [acrossMap]
    have t1 := MP.Tag.mapLit i tag
    have t2 := shape.map i
    exact atValue (f:=Fin.succ ∘ f) (v:=0) h (Force.comp e i)
      (paid.map i) (test.map i) t1 t2 (get List.mem_cons_self)
  exact pad (val.exE (p:=P) (q:=q) k (of_decide_eq_true rfl)
    (room ((acrossSize ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBridge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialShape
section



/-! # Reading the substitution query off the parsed implication

The request orders its two operands as body and instance. This reverses
the register order in the existential introduction case.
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
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}

structure Spine (Γ : List (HF.Formula n)) (j : Nat) (a x y t r l u : Fin n) : Prop where
  outer : Parts Γ t r a
  tag : AddSeed.Pf Γ (numeralF t 7) 24
  mid : Parts Γ (if j = 20 then l else y) (if j = 20 then y else l) r
  inner : Parts Γ u x l
  binder : AddSeed.Pf Γ (numeralF u (if j = 20 then 9 else 10)) 24

def Request (Γ : List (HF.Formula n)) (j : Nat) (a x y : Fin n) :=
  ∃ t r l u, Spine Γ j a x y t r l u

theorem Shape.allQuery (s : Shape Γ a x y 20) : Request Γ 20 a x y := by
  obtain ⟨z,w,b⟩ := s
  change Read Γ x y z w (.node (.lit 7) (.node (.node (.lit 9) .x) .y)) a at b
  cases b with
  | pair nt nr outer h k =>
    cases h with
    | lit t =>
      cases k with
      | pair nl ny mid m q =>
        cases q
        cases m with
        | pair nu nx inner i b =>
          cases b
          cases i with
          | lit u =>
            exact ⟨_,_,_,_,⟨nt.arithmetic,nr.arithmetic,outer.arithmetic⟩,
              t.arithmetic,⟨nl.arithmetic,ny.arithmetic,mid.arithmetic⟩,
              ⟨nu.arithmetic,nx.arithmetic,inner.arithmetic⟩,u.arithmetic⟩

theorem Shape.someQuery (s : Shape Γ a x y 23) : Request Γ 23 a y x := by
  obtain ⟨z,w,b⟩ := s
  change Read Γ x y z w (.node (.lit 7) (.node .x (.node (.lit 10) .y))) a at b
  cases b with
  | pair nt nr outer h k =>
    cases h with
    | lit t =>
      cases k with
      | pair nx nl mid q m =>
        cases q
        cases m with
        | pair nu ny inner i b =>
          cases b
          cases i with
          | lit u =>
            exact ⟨_,_,_,_,⟨nt.arithmetic,nr.arithmetic,outer.arithmetic⟩,
              t.arithmetic,⟨nx.arithmetic,nl.arithmetic,mid.arithmetic⟩,
              ⟨nu.arithmetic,ny.arithmetic,inner.arithmetic⟩,u.arithmetic⟩

theorem Spine.bounds (A : Base Γ) (nl : AddSeed.Pf Γ (number L) 0)
    (s : Spine Γ j a x y t r l u) (na : AddSeed.Pf Γ (number a) 48)
    (la : AddSeed.Pf Γ (.mem a L) (2^224)) :
    Small Γ L x (2^230) ∧ Small Γ L y (2^230) := by
  have b := s.mid.below A nl s.outer.right (s.outer.below A nl na la).2
  by_cases h : j = 20
  · have c := s.mid
    simp only [h,↓reduceIte] at b c
    exact ⟨smallOf A nl s.inner.right (s.inner.below A nl c.left b.1).2 (by decide),
      smallOf A nl c.right b.2 (by decide)⟩
  · have c := s.mid
    simp only [h,↓reduceIte] at b c
    exact ⟨smallOf A nl s.inner.right (s.inner.below A nl c.right b.2).2 (by decide),
      smallOf A nl c.left b.1 (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialShape
