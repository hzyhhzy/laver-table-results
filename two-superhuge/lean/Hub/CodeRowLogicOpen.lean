import Hub.CodeRowFlagCompare
import Hub.CodeRowTrailProof
import Two.Theory
import Hub.CodeSiteTagRank
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPReachSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOpen
section




/-! # Opening the four arguments of a logical pattern

The existential search assigns registers 11 through 14. Read the
equality with register 10 only after these assignments. The result of
the right graph is retained together with its equality to the root.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open MatrixEval (P E shift)
open MatrixEval.Limited (wks graph top)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra pad)
open Trail (Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Item1SchemaChallenge (sig)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {a : Fin n} {p : Pattern}

def patternStage (s : Stage B m) := (((s.push 11).push 12).push 13).push 14

def bindFour (f : Fin m → Fin n) (x y z w : Fin n) : Fin (m+4) → Fin n :=
  Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x f)))

def patternGraph (s : Stage B m) (f : Fin m → Fin n) (p : Pattern) (x y z w b r : Fin n) :=
  Calc.test (patternStage s).slots.bind.bind
    (Fin.cases r (Fin.cases b (bindFour f x y z w)))
    (graph (wks (wks (patternStage s).reg)) MatrixEval.Limited.top
      (p.read (E.var 11) (.var 12) (.var 13) (.var 14)))

private def extendSlots (f : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private theorem openOne {u : P} (h : Pf Γ (s.view f (.ex j u)) 0)
    (sm : depth (s.view f (.ex j u)) ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ ((s.push j).view (extendSlots f) u) 0 →
      depth ((s.push j).view (extendSlots f) u) ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+160) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical s.slots.bind
    (RawEndpoint.lt MatrixEval.Limited.top (shift s.lim))
  let t := compiled (s.push j).slots (s.push j).lim (s.push j).reg u
  let Q := (s.push j).view (extendSlots f) u
  let N := number (0 : Fin (n+1))
  let T := andF N (andF (rename (extendSlots f) g) Q)
  have eq : s.view f (.ex j u) = ex T := by
    change rename f (ex (andF (number 0) (andF g t))) = _
    rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
    rfl
  rw [eq] at h sm
  have w : price (ex T)+64 ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_ex] at sm
  let Δ := T :: Γ.map (rename Fin.succ)
  have v : Pf Δ T 0 := get List.mem_cons_self
  have low : price T ≤ Strong.K := by unfold price Strong.K; omega
  have num := v.left low
  have tail := v.right low
  unfold T at sm
  rw [depth_and] at sm
  have b := tail.right (by unfold price Strong.K; omega)
  rw [depth_and] at sm
  have i := Force.comp (Strong.bind Γ T)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) Q))
  have out := body i (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (by change depth Q ≤ _; omega)
  have r := (out.inlineProof (extra N b)).inlineProof num
  exact pad (h.exE (q:=.bot) r w (of_decide_eq_true rfl)) (by omega)

theorem bindFourMap {n' : Nat} (g : Fin n → Fin n') (f : Fin m → Fin n) (x y z w : Fin n) :
    g ∘ bindFour f x y z w = bindFour (g ∘ f) (g x) (g y) (g z) (g w) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl

private def liftFour (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ

private theorem fourSlots (f : Fin m → Fin n) :
    extendSlots (extendSlots (extendSlots (extendSlots f))) =
    bindFour (liftFour ∘ f) 3 2 1 0 := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl

theorem openPattern (A : Base Γ) (reg : Flag.Read.Reg s.slots f s.reg 10 a)
    (h : Pf Γ (s.view f p.accept) 0) (sm : depth (s.view f p.accept) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y z w b r,
      AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (number w) 0 →
      Pf Δ (.eq r (g a)) 0 → Pf Δ (patternGraph s (g ∘ f) p x y z w b r) 0 →
      depth (patternGraph s (g ∘ f) p x y z w b r) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^231) := by
  unfold Pattern.accept at h sm
  refine pad (openOne (d:=d+2^230+160+160+160) h sm ?_) (by omega)
  intro Δ i₁ nx h₁ s₁
  refine openOne h₁ s₁ ?_
  intro Θ i₂ ny h₂ s₂
  refine openOne h₂ s₂ ?_
  intro Λ i₃ nz h₃ s₃
  refine openOne h₃ s₃ ?_
  intro Ξ i₄ nw h₄ s₄
  have i := Force.comp i₁ (Force.comp i₂ (Force.comp i₃ i₄))
  have q : Flag.Register s (liftFour ∘ f) 10 (liftFour a) :=
    Flag.Register.map liftFour reg
  have t := (((q.push 3 (by decide : 10 ≠ 11)).push 2
    (by decide : 10 ≠ 12)).push 1 (by decide : 10 ≠ 13)).push 0 (by decide : 10 ≠ 14)
  obtain ⟨j,hj,v⟩ := t
  rw [fourSlots] at h₄ s₄
  refine Calc.readTest (f:=bindFour (liftFour ∘ f) 3 2 1 0) (s:=patternStage s) (G:=liftFour a)
    (A.map i) 10 j hj v h₄ s₄ le_rfl ?_
  intro n' Ω k e b r eq read size
  rw [bindFourMap] at read size
  have x := Values.num (Force.comp i₂ (Force.comp i₃ (Force.comp i₄ e))) nx
  have y := Values.num (Force.comp i₃ (Force.comp i₄ e)) ny
  have z := Values.num (Force.comp i₄ e) nz
  exact body (g:=k ∘ liftFour) (Force.comp i e) (k 3) (k 2) (k 1) (k 0) b r
    x y z (Values.num e nw) eq read size

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportLocalMP
section


/-! # The exact witnesses for the seven bounded MP quantifiers

A badMP comparison quantifies the two components of the main header,
the context, conclusion and payload of the left child, and the head
and payload of the right child. All seven come from the already
decoded row. The right header cannot satisfy the last equality.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Hub.ClassCost

variable {H J G R U A B : Fin n}

structure Trees (Γ : List (HF.Formula n)) (h v U A J B p G q H r s : Fin n) : Prop where
  head : Parts Γ U A h
  top : Parts Γ r s v
  left : Parts Γ H p r
  first : Parts Γ J B H
  right : Parts Γ G q s

structure Limits (Γ : List (HF.Formula n)) (L U A J B p G q : Fin n) : Prop where
  index : Small Γ L U (2^230)
  result : Small Γ L A (2^230)
  leftIndex : Small Γ L J (2^230)
  hypothesis : Small Γ L B (2^230)
  leftPayload : Small Γ L p (2^230)
  rightHead : Small Γ L G (2^230)
  rightPayload : Small Γ L q (2^230)

theorem Trees.limits (a : Trees Γ h v U A J B p G q H r s)
    (c : Base Γ) (nl : Pf Γ (number L) 0)
    (nh : Pf Γ (number h) 48) (nv : Pf Γ (number v) 48)
    (lh : Pf Γ (.mem h L) 0) (lv : Pf Γ (.mem v L) 0) :
    Limits Γ L U A J B p G q := by
  have t := a.head.below c nl nh lh
  have o := a.top.below c nl nv lv
  have l := a.left.below c nl a.top.left o.1
  have d := a.first.below c nl a.left.left l.1
  have w := a.right.below c nl a.top.right o.2
  exact ⟨smallOf c nl a.head.left t.1 (by decide),smallOf c nl a.head.right t.2 (by decide),
    smallOf c nl a.first.left d.1 (by decide),smallOf c nl a.first.right d.2 (by decide),
    smallOf c nl a.left.right l.2 (by decide),smallOf c nl a.right.left w.1 (by decide),
    smallOf c nl a.right.right w.2 (by decide)⟩

/-- The scanner, number guards, all witnesses, and impossible comparison
have been separated from compiling the local expression. -/
def LocalMP :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q H r s r'₁ r'₂ : Fin n},
    Base Γ → LineData Γ X r'₁ r'₂ i h k v →
    Bounded Γ L X i h k v → Pf Γ (numeralF k 28) 20000 →
    Trees Γ h v U A J B p G q H r s → Limits Γ L U A J B p G q →
    MP.Witness.Mismatch.Failure Γ G B A →
    Strong.Pf Γ (bad badMP L Z X l D M i h k v) (2^238)

namespace Decoded
open MP.Witness (base into one twoL threeL fourR allRows lastMap)
open MP.Witness.Mismatch (index)

theorem basis : Base base := ⟨MP.Witness.arithmetic.1, fun _ h => MP.Witness.closedIn h⟩

theorem line : LineData base 12 16 7 11 6 5 4 := by
  constructor
  · exact get (List.mem_cons_self)
  · exact get (.tail _ (List.mem_cons_self))
  · exact get (.tail _ (.tail _ (List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))

theorem travel : Force.extend lastMap base denied := by
  have h := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4)
      (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))))))
  exact h

theorem mpLine : LineData denied 22 26 17 21 16 15 14 := line.map travel

theorem mpBase : Base denied := basis.map travel

theorem mpTag : Pf denied (numeralF 15 28) 20000 := by
  have a : Pf base (numeralF 3 28) 0 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self)))))))))))
  have b : Pf base (.eq 5 3) 0 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self))))))))))))
  have c := carry travel (tag28 basis a b)
  rw [Line.rename_num] at c
  exact c

theorem mpIndex : Pf denied (index 16 20) (2^227) := by
  have a := carry travel MP.Witness.Mismatch.header
  rw [MP.Witness.Mismatch.indexMap] at a
  exact a

theorem mpConclusion : Pf denied (number 20) 48 := by
  have a : Pf base (number 10) 48 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self)))))))))))))
  exact Values.num travel a

theorem top : Parts denied 9 8 14 := by
  have i := Force.comp (into one 1) (Force.comp (into twoL 1)
    (Force.comp (into threeL 4) (Force.comp (into fourR 1)
      (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot)))))
  exact (Parts.atFork base 4).map i

theorem left : Parts denied 7 6 9 := by
  have i := Force.comp (into twoL 1) (Force.comp (into threeL 4)
    (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))))
  exact (Parts.atFork one 1).map i

theorem first : Parts denied 5 4 7 := by
  have i := Force.comp (into threeL 4)
    (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot)))
  exact (Parts.atFork twoL 1).map i

theorem right : Parts denied 3 2 8 := by
  have i := Force.comp (into fourR 1)
    (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))
  exact (Parts.atFork threeL 4).map i

end Decoded

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportLocalMP

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP
section


/-! # Invoking both local failures from a single scanner contract

The MP failure introduces the index of the current header only after
the scanner has fixed its limit. Pair projection recovers all seven
strict bounds in that extended context. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Hub.ClassCost

open MP.Witness.Mismatch (index indexMap)
open Decoded (mpLine mpBase mpTag mpIndex mpConclusion)

theorem localPrice {p : P} (s : Trail.Local p) (L Z X l D M i h k v : Fin n) :
    price (bad p L Z X l D M i h k v) + 64 ≤ Strong.K := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad p L Z X l D M i h k v) ≤ 1000 + 400 * Line.ScreenDepth.cost p :=
    b.bound (pack v k h i M D l L Z X) p
  unfold Trail.Local at s
  unfold price Strong.K
  omega

theorem decodedMP (loc : LocalMP) {g : Fin 27 → Fin n}
    (e : Force.extend g denied Γ)
    (b : Bounded Γ L (g 22) (g 21) (g 16) (g 15) (g 14))
    (head : Parts Γ u (g 20) (g 16)) (Z l D M : Fin n) :
    Strong.Pf Γ (bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14)) (2^238) := by
  have A := mpBase.map e
  have line := mpLine.map e
  have t : Trees Γ (g 16) (g 14) u (g 20) (g 5) (g 4) (g 6) (g 3) (g 2)
      (g 7) (g 9) (g 8) :=
    ⟨head, Decoded.top.map e, Decoded.left.map e, Decoded.first.map e, Decoded.right.map e⟩
  have w := t.limits A b.nl (pad line.head (by decide)) (pad line.payload (by decide))
    b.head b.payload
  have a := carry e mpTag
  rw [Line.rename_num] at a
  exact loc A line b a t w (MP.Witness.Mismatch.atLine.map e)

theorem fromLocal (loc : LocalMP) : BoundedFailure badMP denied 22 21 16 15 14 := by
  intro n Γ g e L Z l D M b
  have h := carry e mpIndex
  rw [indexMap] at h
  let F := andF (number 0) (pairF 0 (g 20).succ (g 16).succ)
  let Δ := F :: Γ.map (rename Fin.succ)
  have v : Pf Δ F 0 := get List.mem_cons_self
  have j := Values.bind Γ F
  have r : price F ≤ AddSeed.K := by
    rw [price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have d : Parts Δ 0 (g 20).succ (g 16).succ :=
    ⟨pad (v.left r) (by decide),Values.num j (Values.num e mpConclusion),
      pad (v.right r) (by decide)⟩
  have t : Strong.Pf Δ (rename Fin.succ
      (bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14))) (2^238) := by
    rw [badMap]
    exact decodedMP loc (Force.comp e j) (b.map j) d Z.succ l.succ D.succ M.succ
  have u : Strong.Pf Γ (ex F) (2^227) := h.enlarge (by decide) le_rfl
  exact Strong.pad (u.exE (q:=bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14)) t
    (Strong.room ((MP.Witness.Mismatch.short ..).trans (by decide)))
    (localPrice Trail.mpLocal ..)) (by decide)

theorem Shared.mp (scan : Shared) (loc : LocalMP) : MP.Witness.Report :=
  scan Trail.mpLocal mpBase mpLine (fromLocal loc)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleAtoms
section



/-! # Atomic comparisons at the last stage of the MP test

Register numbers 9 through 15 are the seven numerical witnesses.
All operands in the header and payload comparisons have already been
read from the concrete pair graphs. For the right header the existing
mismatch proof excludes its proposed implication decomposition. -/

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

namespace Assembly

def stage := (((((((loaded.push 9).push 10).push 11).push 12).push 13).push 14).push 15)

def pushSeven (f : Fin 10 → Fin n) (U A J B p G q : Fin n) : Fin 17 → Fin n :=
  Fin.cases q (Fin.cases G (Fin.cases p (Fin.cases B (Fin.cases J (Fin.cases A (Fin.cases U f))))))

def slots (L Z X l D M i h k v U A J B p G q : Fin n) :=
  pushSeven (pack v k h i M D l L Z X) U A J B p G q

def header : P := .eq (.var 6) (pair (E.var 9) (.var 10))
def payload : P := .eq (.var 8)
  (pair (pair (pair (E.var 11) (.var 12)) (.var 13)) (pair (E.var 14) (.var 15)))
def sameIndex : P := .eq (.var 11) (.var 9)
def implication : P :=
  .eq (.var 14) (pair (E.var 9) (pair (E.lit 7) (pair (E.var 12) (.var 10))))

def checks := P.both header (.both payload (.neg (.both sameIndex implication)))

def seven (p : P) :=
  P.ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 p))))))

theorem mpShape : badMP = P.both (Trail.Loaded.tag 28) (seven checks) := rfl

end Assembly

structure MPAtoms : Prop where
  header : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q : Fin n},
    Base Γ → AddSeed.Pf Γ (number h) 0 → Parts Γ U A h →
      Fits Γ (Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q) Assembly.header) (2^237)
  payload : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q H r s : Fin n},
    Base Γ → AddSeed.Pf Γ (number v) 0 → Parts Γ r s v → Parts Γ H p r →
    Parts Γ J B H → Parts Γ G q s →
      Fits Γ (Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q) Assembly.payload) (2^237)
  reject : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q : Fin n},
    Base Γ → AddSeed.Pf Γ (number L) 0 → Limits Γ L U A J B p G q →
    MP.Witness.Mismatch.Failure Γ G B A →
      Fits Γ ((Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q)
        Assembly.implication).imp .bot) (2^237)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleAtoms

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportNegative
section




/-! # Refuting the proposed implication in an MP report

Read the comparison from outside in. The outer pair supplies a context
index, the middle pair has literal tag seven, and the inner pair uses the
antecedent and conclusion registers. At each descent retain the opened
pairs at their actual addresses. The mismatch certificate then applies
in that very extension, with no uniqueness assumption on context indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad)
open SetArithmetic (Slots)
open MatrixEval (Arg E)
open MatrixEval.Coding (pair)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness (pairMap)
open GraphKit (depth)
open Trail (Stage Fits)
open private Line.rename_num from Hub.ClassCost
variable {C : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {s : Slots C [] m} {ρ : Nat → Arg C} {f : Fin m → Fin n}
  {x y z p q t i G B A : Fin n} {j : Nat}

namespace Unread

def Reg (s : Slots C [] m) (f : Fin m → Fin n) (ρ : Nat → Arg C)
    (j : Nat) (x : Fin n) : Prop :=
  ∃ k, ρ j = .bvar k ∧ f (s.bound k) = x

theorem Reg.map {l : Nat} (h : Reg s f ρ j x) (g : Fin n → Fin l) :
    Reg s (g ∘ f) ρ j (g x) := by
  obtain ⟨k,u,rfl⟩ := h
  exact ⟨k,u,rfl⟩

theorem Reg.push (h : Reg s f ρ j x) (y : Fin n) :
    Reg s.bind (Fin.cases y f) (wks ρ) j x := by
  obtain ⟨k,u,rfl⟩ := h
  exact ⟨.there k,by rw [wks,u]; rfl,rfl⟩

def Output (s : Slots C [] m) (f : Fin m → Fin n) (ρ : Nat → Arg C)
    (a : E) (z : Fin n) :=
  Calc.test s.bind (Fin.cases z f) (graph (wks ρ) top a)

theorem Reg.read (r : Reg s f ρ j y) (a : Base Γ)
    (h : Pf Γ (Output s f ρ (.var j) x) 0) : Pf Γ (.eq x y) (2^225) := by
  obtain ⟨k,u,v⟩ := r
  exact Calc.openRegister (s:=s) (f:=f) (ρ:=ρ) (x:=x) a j k u v h

private theorem body (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (tag : Pf Γ (numeralF t 7) (2^225))
    (node : Pf Γ (pairF t p q) 0) (parts : Pf Γ (pairF x y p) 0)
    (left : Pf Γ (Output s f ρ (.var 12) x) 0)
    (right : Pf Γ (Output s.bind (Fin.cases x f) (wks ρ) (.var 10) y) 0) :
    Pf Γ .bot (2^229) := by
  have ab := Calc.shiftPair a parts (rb.read a left) ((ra.push x).read a right)
  exact bad.deny (Force.sameContext Γ) i t p q z
    (pad eq (by decide)) (pad hdr (by decide)) (pad tag (by decide))
    (pad node (by decide)) (pad ab (by decide))

private def conclusion : E := pair (E.var 12) (.var 10)
private def marked : E := pair (E.lit 7) conclusion
private def encoded : E := pair (E.var 9) marked

private theorem inner (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (tag : Pf Γ (numeralF t 7) (2^225))
    (node : Pf Γ (pairF t p q) 0) (h : Pf Γ (Output s f ρ conclusion p) 0)
    (sm : depth (Output s f ρ conclusion p) ≤ 2^245) : Pf Γ .bot (2^231) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=p) (a:=.var 12) (b:=.var 10)
    (d:=2^229) a h sm ?_) (by decide)
  intro l Δ g u x y parts left right _
  have lit := Strong.carry u tag
  rw [Line.rename_num] at lit
  exact body (a.map u) ((rb.map g).push (g p)) ((ra.map g).push (g p)) (bad.map u)
    (Strong.carry u eq) (pairMap u hdr) lit (pairMap u node) parts left right

private theorem middle (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (h : Pf Γ (Output s f ρ marked q) 0)
    (sm : depth (Output s f ρ marked q) ≤ 2^245) : Pf Γ .bot (2^232) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=q) (a:=.lit 7) (b:=conclusion)
    (d:=2^231) a h sm ?_) (by decide)
  intro l Δ g u t p node left right small
  have tag := Calc.openLiteral (s:=s.bind) (f:=Fin.cases (g q) (g ∘ f)) (ρ:=wks ρ)
    (x:=t) (a.map u) 7 (by decide) left
  exact inner (a.map u) (((rb.map g).push (g q)).push t) (((ra.map g).push (g q)).push t)
    (bad.map u) (Strong.carry u eq) (pairMap u hdr) tag node right small

private theorem outside (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (h : Pf Γ (Output s f ρ encoded z) 0)
    (sm : depth (Output s f ρ encoded z) ≤ 2^245) : Pf Γ .bot (2^233) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=.var 9) (b:=marked)
    (d:=2^232) a h sm ?_) (by decide)
  intro l Δ g u i q hdr _ right small
  exact middle (a.map u) (((rb.map g).push (g z)).push i) (((ra.map g).push (g z)).push i)
    (bad.map u) (Strong.carry u eq) hdr right small

theorem reject {t : Stage C m} (a : Base Γ)
    (rg : Reg t.slots f t.reg 14 G) (rb : Reg t.slots f t.reg 12 B)
    (ra : Reg t.slots f t.reg 10 A) (bad : MP.Witness.Mismatch.Failure Γ G B A) :
    Fits Γ ((t.view f Assembly.implication).imp .bot) (2^237) := by
  intro room
  let H := t.view f (.eq (.var 14) encoded)
  have size : depth H ≤ 2^245 := by
    change depth (.imp H .bot) ≤ 2^245 at room
    rw [depth] at room
    omega
  have u := Force.addContext Γ H
  have no : Pf (H :: Γ) .bot (2^233+2^230) := by
    obtain ⟨k,h,v⟩ := rg
    refine Calc.readTest (s:=t) (f:=f) (a:=encoded) (A:=a.map u) 14 k h v
      (Strong.get List.mem_cons_self) size le_rfl ?_
    intro l Δ g e x z eq right small
    have w := Force.comp u e
    exact outside (a.map w) ((rb.map g).push x) ((ra.map g).push x)
      (bad.map w) eq right small
  exact ((Trail.done no).imp.pad (show 2^233+2^230+2 ≤ 2^237 by decide)) room

end Unread

theorem rejectImplication {L Z X l D M i h k v U A J B p G q : Fin n}
    (a : Base Γ) (_ : AddSeed.Pf Γ (number L) 0) (_ : Limits Γ L U A J B p G q)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) :
    Fits Γ ((Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q)
      Assembly.implication).imp .bot) (2^237) := by
  refine Unread.reject (t:=Assembly.stage) (f:=Assembly.slots L Z X l D M i h k v U A J B p G q)
    a ?_ ?_ ?_ bad
  · exact ⟨.there .here,rfl,rfl⟩
  · exact ⟨.there (.there (.there .here)),rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportNegative

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRegisters
section



/-! # Carrying the four pattern operands through the graph reader

The comparison binds its left result before opening the right graph.
Thus the slots at which the pattern starts include one extra value
beyond the four witnesses. All later renamings preserve the graph's
depth and carry its actual output address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (E Arg)
open MatrixEval.Limited (wks)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf carry)
open Trail (Stage)
open SetArithmetic (Slots rename)
open GraphKit (depth depth_rename)
open Item1SchemaChallenge (sig)
open private Line.rename_comp from Hub.ClassCost
variable {n m n' d : Nat} {B : SortContext sig}

namespace Unread.Output

variable {s : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B}
  {a : E} {z : Fin n} {g : Fin n → Fin n'}
  {Γ : List (HF.Formula n)} {Δ : List (HF.Formula n')}

theorem mapped (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (a : E) (z : Fin n) (g : Fin n → Fin n') :
    rename g (Output s f ρ a z) = Output s (g ∘ f) ρ a (g z) := by
  unfold Output Calc.test
  rw [Line.rename_comp,show g ∘ Fin.cases z f = Fin.cases (g z) (g ∘ f)
    from funext (Fin.cases rfl fun _ => rfl)]

theorem map (h : Pf Γ (Output s f ρ a z) 0) (e : Force.extend g Γ Δ) :
    Pf Δ (Output s (g ∘ f) ρ a (g z)) 0 := by
  rw [← mapped]
  exact carry e h

theorem size (sm : depth (Output s f ρ a z) ≤ d) (g : Fin n → Fin n') :
    depth (Output s (g ∘ f) ρ a (g z)) ≤ d := by
  rw [← mapped,depth_rename]
  exact sm

end Unread.Output

namespace Logic
open Unread (Reg Output)

theorem patternOutput (s : Stage B m) (f : Fin m → Fin n) (p : Pattern)
    (x y z w b r : Fin n) :
    patternGraph s f p x y z w b r =
      Output (patternStage s).slots.bind (Fin.cases b (bindFour f x y z w))
        (wks (patternStage s).reg) (p.read (E.var 11) (.var 12) (.var 13) (.var 14)) r := rfl

theorem patternRegisters (s : Stage B m) (f : Fin m → Fin n) (x y z w b : Fin n) :
    let S := (patternStage s).slots.bind
    let F := Fin.cases b (bindFour f x y z w)
    let R := wks (patternStage s).reg
    Reg S F R 11 x ∧ Reg S F R 12 y ∧ Reg S F R 13 z ∧ Reg S F R 14 w :=
  ⟨⟨.there (.there (.there (.there .here))),rfl,rfl⟩,
    ⟨.there (.there (.there .here)),rfl,rfl⟩,
    ⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩⟩

end Logic
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRegisters

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicPair
section



/-! # Reading pair expressions with both operand guards

A repeated inversion can descend into either operand. Preserve both
depth estimates and both number guards through the second opening.
The equality transport rules let the decoder identify every resulting
slot with the one in its parsed row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf extra pad get ap)
open SetArithmetic (rename Slots three)
open GraphKit (depth depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp Line.rename_num Line.rename_pair from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

open private operationProof recover twice Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc.room room'
  from Hub.CodeRowTrailProof

theorem openPairFull (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (number x) 0 → Pf Δ (number y) 0 →
      Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) ≤ 2^245 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^225+240) t small le_rfl ?_) (Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc.room d)
  intro n' Δ g j x nx l q sl sq
  refine openBound (d:=d+2^225) q sq le_rfl ?_
  intro n'' Θ u k y ny r op sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l'
  rw [Line.rename_comp,eq] at l'
  rw [eq] at r sr op
  have v := operationProof s (u x) y (u (g z)) ((u ∘ g) ∘ f) op
  have pair := recover (A.map i) (Values.num k nx) ny v
  let P := pairF (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have nx' : Pf Θ (number (u x)) 0 := (Values.num k nx).enlarge (by decide) le_rfl
  have ny' : Pf Θ (number y) 0 := ny.enlarge (by decide) le_rfl
  have w := body (g:=u ∘ g) j' (u x) y (extra P nx') (extra P ny') (get List.mem_cons_self)
    (extra P l') (extra P r) (by simpa only [test,depth_rename] using sl) sr
  exact pad (w.inlineProof pair) (room' d)

theorem movePair {u v w : Fin n} (A : Base Γ) (p : Pf Γ (pairF x y z) 0)
    (l : Pf Γ (.eq x u) (2^225)) (r : Pf Γ (.eq y v) (2^225))
    (t : Pf Γ (.eq z w) (2^225)) : Pf Γ (pairF u v w) (2^226) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) A.eq l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) A.eq r⟩
    exact ⟨pad t (by decide),Order.AtRank.symm (by decide) A.eq t⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Commutative.pairDepth]; decide) _ _ a (by decide)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at h
  exact pad (ap h p) (by decide)

theorem moveNumeral (A : Base Γ) (i : Nat) (hi : i ≤ 31)
    (p : Pf Γ (numeralF x i) (2^225)) (e : Pf Γ (.eq x y) (2^225)) :
    Pf Γ (numeralF y i) (2^226) := by
  have sm := literalSizeAll (0 : Fin 1) i
  have a : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => x) (fun _ => y) (2^225+5) :=
    fun _ => ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
  have h := Order.AtRank.congr A.eq (numeralF (0 : Fin 1) i)
    (by unfold Strong.K; omega) _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at h
  exact pad (ap h p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData
section




/-! # Registers and addresses for reading a logical pattern

At a repeated variable, use the original register address, with
a proof that the freshly evaluated value is equal to it. At a
constructor, use the address assigned to that constructor. Both
choices persist through later openings on the other side of a pair.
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

open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks)
open Unread (Reg Output)
open private Line.rename_pair from Hub.ClassCost

variable {S : Slots B [] m} {ρ : Nat → Arg B} {X Y Z W a r : Fin n}
    {l t : Pattern} {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}

theorem Read.map (h : Read Γ X Y Z W t a) (e : Force.extend g Γ Δ) :
    Read Δ (g X) (g Y) (g Z) (g W) t (g a) := by
  induction h with
  | x => exact .x
  | y => exact .y
  | z => exact .z
  | w => exact .w
  | lit k =>
    have z := carry e k
    rw [Line.rename_num] at z
    exact .lit z
  | pair nx ny eq _ _ ih jh =>
    have z := carry e eq
    rw [Line.rename_pair] at z
    exact .pair (MP.numMap e nx) (MP.numMap e ny) z ih jh

structure Args (Γ : List (HF.Formula n)) (S : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (X Y Z W : Fin n) : Prop where
  x : Reg S f ρ 11 X
  y : Reg S f ρ 12 Y
  z : Reg S f ρ 13 Z
  w : Reg S f ρ 14 W
  nx : Pf Γ (number X) 0
  ny : Pf Γ (number Y) 0
  nz : Pf Γ (number Z) 0
  nw : Pf Γ (number W) 0

theorem Args.map (h : Args Γ S f ρ X Y Z W) (e : Force.extend g Γ Δ) :
    Args Δ S (g ∘ f) ρ (g X) (g Y) (g Z) (g W) :=
  ⟨h.x.map g,h.y.map g,h.z.map g,h.w.map g,MP.numMap e h.nx,
    MP.numMap e h.ny,MP.numMap e h.nz,MP.numMap e h.nw⟩

theorem Args.push (h : Args Γ S f ρ X Y Z W) (v : Fin n) :
    Args Γ S.bind (Fin.cases v f) (wks ρ) X Y Z W :=
  ⟨h.x.push v,h.y.push v,h.z.push v,h.w.push v,h.nx,h.ny,h.nz,h.nw⟩

def expr (p : Pattern) : E := p.read (E.var 11) (.var 12) (.var 13) (.var 14)

def cost : Pattern → Nat
  | .node a b => cost a + cost b + 2
  | .lit _ => 1
  | _ => 0

def valid : Pattern → Bool
  | .node a b => valid a && valid b
  | .lit i => decide (i ≤ 31)
  | _ => true

def compound : Pattern → Bool
  | .node .. | .lit .. => true
  | _ => false

theorem schemaSmall : ∀ j : Fin 27, valid (Pattern.logical j) = true ∧
    compound (Pattern.logical j) = true ∧ cost (Pattern.logical j) ≤ 128 := by
  decide +kernel

def Visit (Γ : List (HF.Formula n)) (X Y Z W : Fin n) (t : Pattern) (r a : Fin n) (d : Nat) :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (.eq (g r) b) (2^225) →
    Read Δ (g X) (g Y) (g Z) (g W) t b → (compound t = true → b = g a) →
    Pf Δ .bot d

def Decode (t : Pattern) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig} {m : Nat}
    {S : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B} {X Y Z W r a : Fin n} {d : Nat},
    Base Γ → Args Γ S f ρ X Y Z W → Pf Γ (number a) 0 → Pf Γ (.eq r a) (2^225) →
    Pf Γ (Output S f ρ (expr t) r) 0 → depth (Output S f ρ (expr t) r) ≤ 2^245 →
    Visit Γ X Y Z W t r a d → Pf Γ .bot (d + 2^226 * cost t)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRead
section


/-! # Inverting every compiled pattern by structural induction

Open the graph left to right. The right graph must be transported
through the full opening of the left, and the left parse through the
full opening of the right. Only then are the two child addresses
available together. Charge two local costs per pair and one per literal.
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

open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks)
open Unread (Reg Output)
open private Line.rename_pair from Hub.ClassCost

variable {S : Slots B [] m} {ρ : Nat → Arg B} {X Y Z W a r : Fin n}
    {l t : Pattern} {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}

private theorem decodePair (hl : Decode l) (ht : Decode t) :
    Decode (.node l t) := by
  intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
  let u := 2^226
  refine pad (Calc.openPairFull (s:=S) (ρ:=ρ) (z:=r) (f:=f) (a:=expr l) (b:=expr t)
    (d:=d+u+u*cost t+u*cost l) A h sm ?_) (by rw [cost]; unfold u; omega)
  intro n₁ Δ g i x y nx ny pair left right sl sr
  have ax := A.map i
  have here := (slots.map i).push (g r)
  have rx := Order.AtRank.refl (k:=Strong.K) (by decide) ax.eq x
  refine hl (d:=d+u+u*cost t) ax here nx (pad rx (by decide)) left sl ?_
  intro n₂ Θ k j b nb eb hb _
  have ay := ax.map j
  have ry := Order.AtRank.refl (k:=Strong.K) (by decide) ay.eq (k y)
  have rr : Pf Δ (Output S.bind.bind (Fin.cases x (Fin.cases (g r) (g ∘ f)))
      (wks (wks ρ)) (expr t) y) 0 := right
  refine ht (d:=d+u) ay ((here.push x).map j) (MP.numMap j ny) (pad ry (by decide))
    (Output.map rr j) (Output.size (s:=S.bind.bind) (f:=Fin.cases x (Fin.cases (g r) (g ∘ f)))
      (ρ:=wks (wks ρ)) (a:=expr t) (z:=y) sr k) ?_
  intro n₃ Λ z w c nc ec hc _
  have endMap := Force.comp i (Force.comp j w)
  have p := carry (Force.comp j w) pair
  rw [Line.rename_pair] at p
  have converted := Calc.movePair (A.map endMap) p (carry w eb) ec (carry endMap eq)
  let P := pairF (z b) c (z (k (g a)))
  have v := Force.addContext Λ P
  have iw := Force.comp w v
  have ie := Force.comp endMap v
  have moved : Read (P :: Λ) (z (k (g X))) (z (k (g Y))) (z (k (g Z))) (z (k (g W)))
      (.node l t) (z (k (g a))) := Read.pair (c:=z (k (g a))) (extra P (MP.numMap w nb)) (extra P nc)
    (get List.mem_cons_self) (hb.map iw) (hc.map (g:=id) v)
  have mn := MP.numMap endMap na
  have me : Pf Λ (.eq (z (k (g r))) (z (k (g a)))) (2^225) := carry (f:=(z ∘ k) ∘ g) endMap eq
  have bad := use ie (z (k (g a)))
    (extra P mn) (extra P me) moved (fun _ => rfl)
  exact pad (bad.inlineProof converted) (by unfold u; omega)

theorem decode (t : Pattern) (good : valid t = true) : Decode t := by
  induction t with
  | x =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) X slots.nx (slots.x.read A h) .x (by simp [compound])
  | y =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) Y slots.ny (slots.y.read A h) .y (by simp [compound])
  | z =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) Z slots.nz (slots.z.read A h) .z (by simp [compound])
  | w =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    change Pf Γ .bot d
    exact use (Force.sameContext Γ) W slots.nw (slots.w.read A h) .w (by simp [compound])
  | lit i =>
    intro n Γ B m S f ρ X Y Z W r a d A slots na eq h sm use
    have hi : i ≤ 31 := of_decide_eq_true good
    have b := Calc.openLiteral (s:=S) (f:=f) (ρ:=ρ) (x:=r) A i hi h
    have w := Calc.moveNumeral A i hi b eq
    let P := numeralF a i
    have u := use (Force.addContext Γ P) a (extra P na) (extra P eq)
      (.lit (get List.mem_cons_self)) (fun _ => rfl)
    exact pad (u.inlineProof w) (by rw [cost];omega)
  | node l t left right =>
    rw [valid,Bool.and_eq_true] at good
    exact decodePair (left good.1) (right good.2)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedCost
section




/-! # Size and literal registers of the fixed axioms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open Probe.Logic (cost compound)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  from Hub.RejectPath

def pattern (p : HF.Formula 0) : Pattern :=
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (WholenessProof.pureSentence p)

def literal : Pattern → Bool
  | .node a b => literal a && literal b
  | .lit i => decide (i ≤ 31)
  | _ => false

def safe (p : HF.Formula 0) : Prop :=
  literal (pattern p) = true ∧ compound (pattern p) = true ∧ cost (pattern p) ≤ 127000

theorem coreSafe (a : PureZFCore.Axiom) : safe (PureZFCore.sentence a) := by
  unfold safe; cases a <;> decide +kernel

theorem choiceSafe : safe WholenessProof.choiceFormula := by
  unfold safe; decide +kernel

theorem hugeSafe : safe Two.unbounded := by
  unfold safe; decide +kernel

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedCost

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStripOrder
section


/-! If x = D u, z = D r and x + y = z for positive D then u ≤ r.
Use just the row's arithmetic laws. In the excluded case r < u, the
product at r+1 lies strictly above z and weakly below x. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open Unpair (plusMap before plusNumber splitAt)
open GraphKit (depth)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {x y z D o u r k t a b p j : Fin n}

private theorem crossing (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (l : Pf Γ (prodF D u x) 0)
    (h : Pf Γ (prodF D r z) 0) (sj : Pf Γ (successor r j) 24)
    (mid : Pf Γ (prodF D j p) 24) (bound : Pf Γ (before j u) 2748) :
    Pf Γ .bot (2^221) := by
  let P := prodF D j p
  have c := Force.addContext Γ P
  have m := Ring.previous (x:=D) (p:=p) (A.facts.map c) (extra P sj)
    (extra P (pad h (by decide))) (get List.mem_cons_self)
  let Q := plus z D p
  have nz' := AddAdvance.selfMember A.facts.data.basis.env (pad nz (by decide))
  have v := Strict.positive (x:=D) (y:=z) (z:=p) (A.facts.map (Force.addContext Γ Q))
    (extra Q nz') (get List.mem_cons_self)
  have zp := v.inlineProof (m.inlineProof mid)
  let R := before j u
  have B := A.map (Force.addContext Γ R)
  have w := DecoderArithmetic.Monotone.mul (x:=D) (j:=j) (i:=u) B.facts
    (Grow.laws B _ (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra R (pad mid (by decide))) (extra R (pad l (by decide)))
  have nx := Commutative.mulNumber (pad l (by decide))
  have zn := Commutative.mulNumber (pad h (by decide))
  have zx := Strict.strictWeak A.facts (Commutative.mulNumber mid) nx zp (w.inlineProof bound)
  have zz := Strict.strictWeak A.facts nx zn zx (Grow.first A (pad s (by decide)))
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp zz).mp zz).enlarge (of_decide_eq_true rfl) (by decide)

private theorem blocked (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0)
    (lt : Pf Γ (.mem r u) 24) : Pf Γ .bot (2^222) := by
  refine pad (Values.pickSucc (p:=.bot) (e:=2^221+300) A.facts.data (pad nr (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i j nj sj
  have B := A.map i
  have bound := Unpair.successorBelow B.facts.data (Grow.comparisons B) sj
    (Values.num i (pad nu (by decide))) (Values.carry i lt)
  refine pad (Values.pick (p:=.bot) (e:=2^221) Values.mulSize
    (B.facts.data.mulAt (Values.num i (Ring.input h)) (pad nj (by decide)))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g v p _ mid
  have a := Force.comp i v
  have mul : Pf Θ (prodF (g (f D)) (g j) p) 24 := mid
  have q : Pf Θ (before (g j) (g (f u))) 2748 := Values.carry v bound
  have sj' := Values.succMap v sj
  exact crossing (j:=g j) (p:=p) (A.map a) (Values.succMap a nz) (plusMap a s) (Unpair.prodMap a l) (Unpair.prodMap a h)
    sj' mul q

theorem quotientOrder (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (orF (.eq r u) (.mem u r)) (2^223) := by
  let P := HF.Formula.mem r u
  have bad := blocked (A.map (Force.addContext Γ P)) (extra P nz) (extra P s)
    (extra P nu) (extra P nr) (extra P l) (extra P h) (get List.mem_cons_self)
  have no : Pf Γ (.imp P .bot) (2^222+2) :=
    bad.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (Grow.trichotomy A (pad nr (by decide)) (pad nu (by decide))) no) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStripOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStrip
section




/-! # Divisibility of the remaining summand

With x + y = z and D u = x, D r = z, positivity gives u ≤ r.
Choose k with u + k = r (zero in case of equality). Distribute
on the right and cancel x to deduce D k = y in the row context.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open Unpair (plusMap plusNumber splitAt)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z D o u r k t : Fin n}

private theorem distRight (A : Base Γ) (v : Pf Γ (plus u k r) 24)
    (l : Pf Γ (prodF D u x) 0) (b : Pf Γ (prodF D k t) 24)
    (h : Pf Γ (prodF D r z) 0) : Pf Γ (plus x t z) (2^227) := by
  have F := A.facts
  have nd := Ring.input l
  have s : Pf Γ (plus u k r) 48 := pad v (by decide)
  have gs := Difference.guards s
  have l' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd gs.1 (pad l (by decide))
  have b' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd gs.2 (pad b (by decide))
  have h' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd
    (pad (plusNumber v) (by decide)) (pad h (by decide))
  let P := prodF u D x
  let Q := prodF k D t
  let R := prodF r D z
  have j := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have w := dist (i:=D) (p:=x) (q:=t) (w:=z) (A.map j) (extra R (extra Q (extra P s)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have q := (w.inlineProof (extra Q (extra P h'))).inlineProof (extra P b')
  exact pad (q.inlineProof l') (by decide)

private theorem stripProduct (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (v : Pf Γ (plus u k r) 24) (l : Pf Γ (prodF D u x) 0)
    (b : Pf Γ (prodF D k t) 24) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (prodF D k y) (2^227+700000) := by
  let P := plus x t z
  have B := A.map (Force.addContext Γ P)
  have eq := Tag.Sum.cancel (i:=t) ⟨B.facts,Grow.laws B⟩
    (get List.mem_cons_self) (extra P (pad s (by decide)))
  let Q := HF.Formula.eq t y
  have g := Unpair.LeftProof.moveProduct (u:=y) (A.facts.data.basis.env.push Q)
    (get List.mem_cons_self) (extra Q (pad b (by decide)))
  exact pad (g.inlineProof (eq.inlineProof (distRight A v l b h))) (by decide)

private theorem stripAt (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0)
    (v : Pf Γ (plus u k r) 24) : Pf Γ (Div D y) (2^227+800000) := by
  have nk := (Difference.guards (pad v (by decide))).2
  refine pad (Values.pick (p:=Div D y) (e:=2^227+750000) Values.mulSize
    (A.facts.data.mulAt (Ring.input l) nk) ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i t _ body
  rw [divRename]
  have b : Pf Δ (prodF (f D) (f k) t) 24 := body
  exact pad (divIntro (Values.num i nk) (stripProduct (A.map i) (plusMap i s)
    (plusMap i v) (Unpair.prodMap i l) b (Unpair.prodMap i h))) (by decide)

private theorem stripEq (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (nu : Pf Γ (number u) 0) (l : Pf Γ (prodF D u x) 0)
    (h : Pf Γ (prodF D r z) 0) (eq : Pf Γ (.eq r u) 0) :
    Pf Γ (Div D y) (2^227+900000) := by
  refine pad (Values.pickZero (p:=Div D y) (e:=2^227+870000) A.facts.data
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i k _ emp
  rw [divRename]
  have B := A.map i
  have E := B.facts.data.basis.env
  have b := Unpair.sumZero E (pad (Values.num i nu) (by decide)) emp
  have a : Pf Δ (.eq (f r) (f u)) 0 := Values.carry i eq
  let P := plus (f u) k (f u)
  let Q := plus (f u) k (f r)
  have v := Unpair.LeftProof.moveOutput (i:=f u) (j:=k) (E.push P)
    (extra P (pad (E.symm a) (by decide))) (get List.mem_cons_self)
  have t := stripAt (k:=k) (B.map (Force.addContext Δ Q)) (extra Q (plusMap i s))
    (extra Q (Unpair.prodMap i l)) (extra Q (Unpair.prodMap i h)) (get List.mem_cons_self)
  exact pad (t.inlineProof (v.inlineProof b)) (by decide)

private theorem stripLt (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) (lt : Pf Γ (.mem u r) 0) :
    Pf Γ (Div D y) (2^227+900000) := by
  have gap := Difference.forward A.facts.data A.facts.difference (pad nu (by decide))
    (pad nr (by decide)) (pad lt (by decide))
  refine pad (Difference.takeGap (p:=Div D y) (e:=2^227+800000) gap (divSizeSmall ..) ?_) (by decide)
  intro m Δ f i j k _ _ v
  rw [divRename]
  exact stripAt (A.map i) (plusMap i s) (Unpair.prodMap i l) (Unpair.prodMap i h) v

private theorem stripRows (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (Div D y) (2^228) := by
  let P := HF.Formula.eq r u
  let Q := HF.Formula.mem u r
  have a := stripEq (A.map (Force.addContext Γ P)) (extra P s) (extra P nu)
    (extra P l) (extra P h) (get List.mem_cons_self)
  have b := stripLt (A.map (Force.addContext Γ Q)) (extra Q s) (extra Q nu)
    (extra Q nr) (extra Q l) (extra Q h) (get List.mem_cons_self)
  exact pad (splitAt (quotientOrder A nz s nu nr l h) a b (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (divSizeSmall ..)) (by decide)

theorem strip (A : Base Γ) (nz : Pf Γ (successor o D) 0) (s : Pf Γ (plus x y z) 0)
    (l : Pf Γ (Div D x) 0) (r : Pf Γ (Div D z) 0) : Pf Γ (Div D y) (2^229) := by
  refine pad (divOpen (q:=Div D y) (e:=2^228+128) l ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i u nu a
  rw [divRename]
  have b := Values.carry i r
  rw [divRename] at b
  refine pad (divOpen (q:=Div (f D) (f y)) (e:=2^228) b
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m' Θ g j v nv c
  rw [divRename]
  have h := Force.comp i j
  have a' := Unpair.prodMap j a
  have nz' := Values.succMap h nz
  have s' := plusMap h s
  exact stripRows (A.map h) nz' s' (Values.num j nu) nv a' c

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStrip

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRemove
section


/-! # Cancelling a product from an internal divisibility witness

For D = M·s + 1, the two multiples D·x and s·(M·x) differ by x. Thus
divisibility of M·x by D implies divisibility of x. Repeating this
argument removes (M·t) when a witness that t divides M is available.
No step requires the input multiple to be positive. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_and)
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
variable {n m d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a b c D M x y z u v w r i s q t : Fin n}

private theorem rightNumber (p : Pf Γ (prodF x y z) 0) : Pf Γ (number y) 512 := by
  have h : Pf Γ (MulAdvance.product x y z) 0 := p
  have r := h.right (show price (MulAdvance.product x y z) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)
  exact pad (r.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)

private theorem pivot (A : Base Γ) (p : Pf Γ (prodF a x v) d)
    (g : Pf Γ (prodF b v w) e) (k : Pf Γ (prodF b x r) h) :
    Pf Γ (prodF a r w) (d+(e+(h+2^227))) := by
  let P := prodF a x v
  let G := prodF b v w
  let K := prodF b x r
  have i := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) G)
    (Force.addContext (G :: P :: Γ) K))
  have z := rotate (a:=a) (x:=x) (v:=v) (b:=b) (r:=r) (w:=w) (A.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((z.inlineProof (extra G (extra P k))).inlineProof (extra P g)).inlineProof p

/-- Reassociate the product (a · b) · x as a · (b · x). -/
private theorem groupFirst (A : Base Γ) (p : Pf Γ (prodF a b c) 0)
    (g : Pf Γ (prodF c x u) 24) (k : Pf Γ (prodF b x v) 24) :
    Pf Γ (prodF a v u) (2^228) :=
  pad (pivot A p (A.facts.mulAt (pad g (by decide)))
    (A.facts.mulAt (pad k (by decide)))) (by decide)

/-- Reassociate the same product as b · (a · x). -/
private theorem groupMiddle (A : Base Γ) (p : Pf Γ (prodF a b c) 0)
    (g : Pf Γ (prodF c x u) 24) (k : Pf Γ (prodF a x v) 24) :
    Pf Γ (prodF b v u) (2^228) :=
  pad (pivot A (A.facts.mulAt (pad p (by decide))) (A.facts.mulAt (pad g (by decide)))
    (A.facts.mulAt (pad k (by decide)))) (by decide)

theorem Div.scale (A : Base Γ) (p : Pf Γ (Div D x) 0) (g : Pf Γ (prodF q x y) 0) :
    Pf Γ (Div D y) (2^228) := by
  refine pad (divOpen (q:=Div D y) (e:=2^227+84) p
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i u nu h
  rw [divRename]
  have a := A.map i
  have r := Unpair.prodMap i g
  have t := a.facts.data.mulAt (Ring.input r) (pad nu (by decide))
  refine Values.pick (p:=Div (f D) (f y)) (e:=2^227+36) Values.mulSize t
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l Θ k j v nv k'
  rw [divRename]
  exact divIntro (pad nv (by decide)) (rotate (a.map j) (Unpair.prodMap j h) (Unpair.prodMap j r) k')

theorem divMapAt (k : Force.extend f Γ Δ) (h : Pf Γ (Div D x) d) :
    Pf Δ (Div (f D) (f x)) d := by
  have v := Values.carry k h
  rw [divRename] at v
  exact v

/-- A cut on divisibility charges the larger of the two heights. -/
private theorem divCut (h : Pf Γ (Div D x) d) (t : Pf (Div D x :: Γ) (Div a b) e) :
    Pf Γ (Div a b) (max (e+2) d+1) := by
  apply (h.cut t).enlarge _ le_rfl
  exact max_le (max_le le_rfl (Values.fit (by
    rw [depth]
    have m := divSizeSmall D x
    have n := divSizeSmall a b
    omega))) le_rfl

private theorem scaleByMiddle (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M x y) 0) (b : Pf Γ (prodF z x u) 24)
    (h : Pf Γ (Div D y) 0) : Pf Γ (Div D u) (2^229) := by
  let P := prodF s y u
  have k := Force.addContext Γ P
  have r := Div.scale (q:=s) (y:=u) (A.map k) (extra P h) (get List.mem_cons_self)
  exact r.inlineProof (groupMiddle A m.product b (pad p (by decide)))

private theorem dropSum (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF z x u) 24) (g : Pf Γ (plus u x w) 24)
    (h : Pf Γ (Div D u) (2^229)) (nx : Pf Γ (number x) 512) :
    Pf Γ (Div D x) (2^229+2^220) := by
  let P := plus u x w
  let Q := Div D u
  let R := Div D w
  have y := A.facts.left.atRow (pad m.last (by decide)) (pad p (by decide))
    (pad g (by decide))
  have right := divIntro nx y
  let k := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) Q)
    (Force.addContext (Q :: P :: Γ) R))
  have b := strip (o:=z) (D:=D) (x:=u) (y:=x) (z:=w) (A.map k)
    (extra R (extra Q (extra P m.last))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l := b.inlineProof (extra Q (extra P right))
  exact pad ((divCut (extra P h) l).inlineProof g) (by decide)

/-- Since D = M·s + 1, divisibility by D survives removal of M.
The left multiple D·x is the sum z·x + x. -/
theorem removeM (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M x y) 0) (h : Pf Γ (Div D y) 0) :
    Pf Γ (Div D x) (2^230) := by
  have nx := rightNumber p
  have nz := Commutative.mulNumber (pad m.product (by decide))
  have zx := A.facts.data.mulAt nz nx
  refine pad (Values.pick (p:=Div D x) (e:=2^229+2^220+48) Values.mulSize zx
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro l Δ f j u nu prod
  rw [divRename]
  have k := A.map j
  have left := scaleByMiddle (u:=u) k (m.map j) (Unpair.prodMap j p) prod (divMapAt j h)
  have s := k.facts.data.sum (pad nu (by decide)) (Values.num j nx)
  refine Values.pick (p:=Div (f D) (f x)) (e:=2^229+2^220) Values.addSize s
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n Θ r i w _ add
  rw [divRename]
  have nn := Values.num (Force.comp j i) nx
  exact dropSum (w:=w) (k.map i) ((m.map j).map i) (Unpair.prodMap i prod) add
    (divMapAt i left) nn

private theorem descend (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (r : Pf Γ (prodF y v w) 0)
    (h : Pf Γ (Div D w) 0) (k : Pf Γ (prodF t q M) 0)
    (tv : Pf Γ (prodF t v c) 24) (mv : Pf Γ (prodF M v b) 24) :
    Pf Γ (Div D v) (2^230 + 2^229) := by
  have f := groupFirst A p (pad r (by decide)) tv
  let P := prodF M c w
  let l := Force.addContext Γ P
  have v₁ := removeM (x:=c) (A.map l) (m.map l) (get List.mem_cons_self) (extra P h)
  have dc := v₁.inlineProof f
  have g := groupMiddle A k mv tv
  let H := Div D c
  let G := prodF q c b
  let j := Force.comp (Force.addContext Γ H) (Force.addContext (H :: Γ) G)
  have u := Div.scale (D:=D) (x:=c) (q:=q) (y:=b) (A.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have db := divCut dc (u.inlineProof (extra H g))
  let B := Div D b
  let V := prodF M v b
  let i := Force.comp (Force.addContext Γ B) (Force.addContext (B :: Γ) V)
  have final := removeM (x:=v) (y:=b) (A.map i) (m.map i)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  exact pad (divCut db (final.inlineProof (extra B mv))) (by decide)

/-- From D dividing (M·t)·v and t dividing M, remove M, scale t·v
by the given quotient of M, and remove M once more. -/
theorem removeBoth (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (r : Pf Γ (prodF y v w) 0)
    (q : Pf Γ (Div t M) 0) (h : Pf Γ (Div D w) 0) :
    Pf Γ (Div D v) (2^231) := by
  have ct := A.facts.data.mulAt (rightNumber p) (rightNumber r)
  refine pad (Values.pick (p:=Div D v) (e:=2^230+2^229+176) Values.mulSize ct
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro l Δ f j c _ tv
  rw [divRename]
  refine divOpen (q:=Div (f D) (f v)) (e:=2^230+2^229+48) (divMapAt j q)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l' Θ g a u _ k
  rw [divRename]
  let i := Force.comp j a
  have z := (A.map i).facts.data.mulAt (Values.num i (Ring.input p)) (Values.num i (rightNumber r))
  refine Values.pick (p:=Div (g (f D)) (g (f v))) (e:=2^230+2^229) Values.mulSize z
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l'' Ξ b e x _ mv
  rw [divRename]
  let all := Force.comp i e
  have k' := Unpair.prodMap e k
  have h' := divMapAt all h
  have tv' := Unpair.prodMap (Force.comp a e) tv
  have goal := descend (b:=x) (c:=b (g c)) (A.map all) (m.map all)
    (Unpair.prodMap all p) (Unpair.prodMap all r) h' k' tv' mv
  exact goal

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRemove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGap
section



/-! # The difference between two address moduli

For i < j choose a positive gap t = S(d) with i + t = j. The index d
is below the common bound, so the multiple test can later use t.
Successor on the left and distributivity show that the difference of
the two moduli is M t. All three witnesses are passed to one body.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open Values (carry)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost

variable {n m h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Q : HF.Formula n} {i j d t p l si sj r s M D B : Fin n}

private theorem gapBelow (A : Base Γ) (nj : Pf Γ (number j) 512)
    (nl : Pf Γ (number l) 512) (st : Pf Γ (successor d t) 24)
    (a : Pf Γ (plus i t j) 24) (jl : Pf Γ (.mem j l) 0) : Pf Γ (.mem d l) (2^221) := by
  have F := A.facts
  have v := pad a (show 24 ≤ 48 by decide)
  have nt := (Difference.guards v).2
  have dt := AddAdvance.selfMember F.data.basis.env (pad st (by decide))
  have tj := Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference v
  have dj := Strict.strictWeak F nt nj dt tj
  let P := HF.Formula.mem d j
  have g := F.map (Force.addContext Γ P)
  have b := Difference.trans (x:=d) g.data g.difference (extra P nj) (extra P nl)
    (get List.mem_cons_self) (pad (extra P jl) (by decide))
  exact pad (b.inlineProof dj) (by decide)

private theorem gapSum (A : Base Γ) (d₁ : Mod Γ M i si r D) (d₂ : Mod Γ M j sj s B)
    (a : Pf Γ (plus i t j) 24) (m : Pf Γ (prodF M t p) 24) :
    Pf Γ (plus D p B) (2^227) := by
  have F := A.facts
  have p₁ := F.mulAt (pad d₁.product (by decide))
  have p₂ := F.mulAt (pad m (by decide))
  have p₃ := F.mulAt (pad d₂.product (by decide))
  have l := Unpair.LeftProof.leftAddSmall F.data F.compare F.addInd
    (pad d₁.first (by decide)) (pad d₂.first (by decide)) (pad a (by decide))
  let X := plus si t sj
  let Y := prodF si M r
  let Z := prodF t M p
  let W := prodF sj M s
  let k := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X :: Γ) Y)
    (Force.comp (Force.addContext (Y :: X :: Γ) Z) (Force.addContext (Z :: Y :: X :: Γ) W)))
  have q := dist (x:=si) (y:=t) (u:=sj) (i:=M) (p:=r) (q:=p) (w:=s) (A.map k)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (((q.inlineProof (extra Z (extra Y (extra X p₃)))).inlineProof
    (extra Y (extra X p₂))).inlineProof (extra X p₁)).inlineProof l
  let L := plus r p s
  have g := F.map (Force.addContext Γ L)
  have out := Unpair.LeftProof.leftAddSmall (i:=p) g.data g.compare g.addInd
    (pad (extra L d₁.last) (by decide)) (pad (extra L d₂.last) (by decide))
    (get List.mem_cons_self)
  exact pad (out.inlineProof z) (by decide)

theorem gap (A : Base Γ) (d₁ : Mod Γ M i si r D) (d₂ : Mod Γ M j sj s B)
    (ij : Pf Γ (.mem i j) 0) (jl : Pf Γ (.mem j l) 0) (nl : Pf Γ (number l) 512)
    (size : depth Q ≤ 200)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ d t p, Pf Δ (number d) 512 → Pf Δ (.mem d (f l)) 0 →
        Pf Δ (successor d t) 0 → Pf Δ (prodF (f M) t p) 0 →
        Pf Δ (plus (f D) p (f B)) 0 → Pf Δ (rename f Q) h) : Pf Γ Q (h+2^228) := by
  have a := Difference.forward A.facts.data A.facts.difference d₁.ni d₂.ni (pad ij (by decide))
  refine pad (Difference.takeGap (p:=Q) (e:=h+2^227+2^221+96) a size ?_) (by omega)
  intro m Δ f k d t nd st sum
  have F := A.map k
  have small := gapBelow F (Values.num k d₂.ni) (Values.num k nl) st sum (carry k jl)
  have nt := (Difference.guards (pad sum (show 24 ≤ 48 by decide))).2
  have nM := Ring.input (d₁.map k).product
  have pick := F.facts.data.mulAt nM nt
  refine pad (Values.pick (p:=rename f Q) (e:=h+2^227+2^221+48) Values.mulSize pick
    (by rw [depth_rename]; omega) ?_) (by omega)
  intro n' Θ g u p _ prod
  rw [Line.rename_comp]
  have m' : Pf Θ (prodF (g (f M)) (g t) p) 24 := prod
  have final := gapSum (F.map u) ((d₁.map k).map u) ((d₂.map k).map u) (Unpair.plusMap u sum) m'
  let L := HF.Formula.mem (g d) (g (f l))
  let S := successor (g d) (g t)
  let M' := prodF (g (f M)) (g t) p
  let R := plus (g (f D)) p (g (f B))
  let e := Force.comp (Force.addContext Θ L) (Force.comp (Force.addContext (L :: Θ) S)
    (Force.comp (Force.addContext (S :: L :: Θ) M') (Force.addContext (M' :: S :: L :: Θ) R)))
  have nd' := Values.num (Force.comp u e) nd
  have z := body (Force.comp (Force.comp k u) e) (g d) (g t) p
    (pad nd' (by decide))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((((z.inlineProof (extra M' (extra S (extra L final)))).inlineProof
    (extra S (extra L m'))).inlineProof (extra L (Values.succMap u st))).inlineProof
    (carry u small)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachOther
section





/-! # Cancelling a factor belonging to a different address

Compare the two indices. Their order decides which modulus is a sum,
but the divisor and the factor to be removed stay in their original order.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get ap extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open Values (carry)
open GraphKit (depth)
open private DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen

def Cross := ∀ {n : Nat} {Γ : List (HF.Formula n)} {M i s z D B v w x t y : Fin n},
  Base Γ → Mod Γ M i s z D → Pf Γ (number x) 512 → Pf Γ (number v) 512 →
    Pf Γ (prodF D x w) 0 → Pf Γ (prodF B v w) 0 → Pf Γ (prodF M t y) 0 →
    Pf Γ (Div t M) (2^227) → (Pf Γ (plus D y B) 0 ∨ Pf Γ (plus B y D) 0) →
    Pf Γ (Div D v) (2^232)

variable {n : Nat} {Γ : List (HF.Formula n)} {M i s z D B v w x t y j a u l : Fin n}

/-- Apply the bounded multiple test to the predecessor of the difference. -/
private theorem gapDiv {Q : HF.Formula n} (A : Base Γ) (m : Mod Γ M i s z D)
    (b : Mod Γ M j a u B) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nl : Pf Γ (number l) 512) (jl : Pf Γ (.mem j l) (2^227)) (size : depth Q ≤ 200)
    (body : ∀ {n'} {Δ : List (HF.Formula n')} {f : Fin n → Fin n'}, Force.extend f Γ Δ →
      ∀ t y, Pf Δ (prodF (f M) t y) 0 → Pf Δ (Div t (f M)) (2^227) →
        Pf Δ (plus (f D) y (f B)) 0 → Pf Δ (rename f Q) (2^232)) :
    Pf (.mem i j :: Γ) Q (2^227+(2^232+2^228)) := by
  let P := HF.Formula.mem i j
  let R := HF.Formula.mem j l
  let e := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R)
  refine Deriv.inlineProof (v:=R) ?_ (extra P jl)
  refine gap (A.map e) (m.map e) (b.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (Values.num e nl) size ?_
  intro n' Δ f k d t y nd dd st prod plus
  have mult := carry (Force.comp e k) multi
  rw [DecoderArithmetic.Path.multipleMap] at mult
  have div := common ((A.map e).map k) mult nd dd (pad st (by decide))
  exact body (Force.comp e k) t y prod div plus

theorem other (C : Cross) (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0) (nl : Pf Γ (number l) 512)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512)
    (dx : Pf Γ (prodF D x w) 0) (bv : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) (2^227)) (jl : Pf Γ (.mem j l) (2^227))
    (ne : Pf Γ ((HF.Formula.eq i j).imp .bot) (2^227)) :
    Pf Γ (Div D v) (2^232+2^231) := by
  let N := (HF.Formula.mem i j).imp .bot
  have tr := Grow.trichotomy A m.ni b.ni
  have jlt := ap (ap (extra N tr) (get (d:=0) List.mem_cons_self)) (extra N ne)
  have cases : Pf Γ (orF (.mem i j) (.mem j i)) (2^227+3) :=
    jlt.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have up := gapDiv A m b multi nl jl (divSizeSmall D v) (by
    intro n' Δ f k t y prod div sum
    rw [divRename]
    exact C (A.map k) (m.map k) (Values.num k nx) (Values.num k nv)
      (Unpair.prodMap k dx) (Unpair.prodMap k bv) prod div (.inl sum))
  have down := gapDiv A b m multi nl il (divSizeSmall D v) (by
    intro n' Δ f k t y prod div sum
    rw [divRename]
    exact C (A.map k) (m.map k) (Values.num k nx) (Values.num k nv)
      (Unpair.prodMap k dx) (Unpair.prodMap k bv) prod div (.inr sum))
  exact pad (Unpair.splitAt cases up down (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall D v)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachOther

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCross
section



/-! # Cancelling a modulus by its distance from the divisor

For D x = B v, compute D v and |B-D| v. Distributivity writes the
larger multiple of D as the smaller plus the latter product. Strip
the smaller multiple and then remove the two factors of the gap.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

private theorem stripWith (A : Base Γ) (nz : Pf Γ (successor O D) 0)
    (h : Pf Γ (plus x y z) (2^226)) (l : Pf Γ (Div D x) 548)
    (r : Pf Γ (Div D z) 548) : Pf Γ (Div D y) (2^230) := by
  let P := plus x y z
  let Q := Div D x
  let R := Div D z
  have k := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have t := strip (x:=x) (y:=y) (z:=z) (A.map k) (extra R (extra Q (extra P nz)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((t.inlineProof (extra Q (extra P r))).inlineProof (extra P l)).inlineProof h)
    (by decide)

private theorem dividedGap (A : Base Γ) (nz : Pf Γ (successor O D) 0)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512)
    (dx : Pf Γ (prodF D x w) 0) (bv : Pf Γ (prodF B v w) 0)
    (dv : Pf Γ (prodF D v u) 24) (pv : Pf Γ (prodF y v r) 24)
    (g : Pf Γ (plus D y B) 0 ∨ Pf Γ (plus B y D) 0) : Pf Γ (Div D r) (2^230) := by
  have a := divIntro nx dx
  have b := divIntro nv dv
  rcases g with g | g
  · exact stripWith A nz (dist A (pad g (by decide)) (pad dv (by decide))
      (pad pv (by decide)) (pad bv (by decide))) b a
  · exact stripWith A nz (dist A (pad g (by decide)) (pad bv (by decide))
      (pad pv (by decide)) (pad dv (by decide))) a b

private theorem removeWith (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (u : Pf Γ (prodF y v r) 24)
    (q : Pf Γ (Div t M) (2^227)) (h : Pf Γ (Div D r) (2^230)) :
    Pf Γ (Div D v) (2^231+2^230+2^228) := by
  let P := prodF y v r
  let Q := Div t M
  let R := Div D r
  have k := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have c := removeBoth (v:=v) (w:=r) (A.map k) (m.map k) (extra R (extra Q (extra P p)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((c.inlineProof (extra Q (extra P h))).inlineProof (extra P q)).inlineProof u)
    (by decide)

theorem cross : Cross := by
  intro n Γ M i s z D B v w x t y A m nx nv dx bv p q g
  refine pad (Values.pick (p:=Div D v) (e:=2^231+2^230+2^228+256) Values.mulSize
    (A.facts.data.mulAt (Ring.input dx) nv) ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n₁ Δ f k u _ dv
  rw [divRename]
  have ny := Commutative.mulNumber (pad p (by decide))
  refine pad (Values.pick (p:=Div (f D) (f v)) (e:=2^231+2^230+2^228) Values.mulSize
    ((A.map k).facts.data.mulAt (Values.num k ny) (Values.num k nv))
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n₂ Θ h j r _ pv
  rw [divRename]
  have l := Force.comp k j
  have dv' := Unpair.prodMap j dv
  have g' : Pf Θ (plus (h (f D)) (h (f y)) (h (f B))) 0 ∨
      Pf Θ (plus (h (f B)) (h (f y)) (h (f D))) 0 :=
    g.elim (fun c => .inl (Unpair.plusMap j (Unpair.plusMap k c)))
      (fun c => .inr (Unpair.plusMap j (Unpair.plusMap k c)))
  have d := dividedGap (A.map l) (Values.succMap l m.last) (Values.num l nx)
    (Values.num l nv) (Unpair.prodMap l dx) (Unpair.prodMap l bv)
    dv' pv g'
  exact removeWith (A.map l) (m.map l) (Unpair.prodMap l p) pv (divMapAt l q) d

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCross
