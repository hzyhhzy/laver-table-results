import Hub.CodeRowReportAssemble
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicSpecialSlots
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowGateRejectKey
import Hub.CodeRowMPTagInjective
import Hub.CodeRowMPContext
import Hub.CodeSiteRankListing
import Hub.CodeRowMPReachSyntax
import Hub.CodeRowLogicOpen
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowTrailEnter
import Hub.CodeRowFlagCompare
import Hub.CodeRowFlagLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecial
section



/-! # Tag 20 and tag 23 from a substitution comparison

The registered term induction test yields an actual value for the
annotation of either row. No hypothesis about the existence of a
substitution value or well-foundedness of the term code is required.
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

private theorem value (e : Force.extend f seeded Γ) (paid : Paid Γ additional) :
    Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232) :=
  Term.totality (lookupBase.map e) (decoderGround.map e) (paid.tests Term.test List.mem_cons_self)
    (Refl.terms e) (carry e liveAssignment) (annotation e)

theorem checked20 (scan : Shared) (h : Transfer additional 20) :
    Pf (numeralF 5 20 :: tableOf (laws additional))
      (Recognize.move (bindSlots 8 (Quantified.matrix 0))) Recognize.budget := by
  refine checkedTagged scan (i:=0) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W b
  exact at20 h e paid test tag b (value e paid)

theorem checked23 (scan : Shared) (h : Transfer additional 23) :
    Pf (numeralF 5 23 :: tableOf (laws additional))
      (Recognize.move (bindSlots 8 (Quantified.matrix 3))) Recognize.budget := by
  refine checkedTagged scan (i:=3) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W b
  exact at23 h e paid test tag b (value e paid)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecial

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuery
section




/-! # Discharging both requests for the two quantifier rules -/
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
open private Line.rename_num from Hub.ClassCost
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

theorem termQuery (hj : j = 20 ∨ j = 23) (tag : Pf Γ (numeralF (f 5) j) 0) :
    Query Γ f 0 (f 4) (f 4) (f 4) := by
  refine ⟨by decide, ⟨j,by omega,by omega,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o r line _ no lit so
  have su := smallOf A r.nl line.payload.arithmetic r.payload (by decide)
  exact ⟨o,o,o,o,⟨so,so,su,su,so,so,so,so⟩,
    askTerm (f:=g ∘ f) A hj (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) line.label line.payload no lit⟩

theorem formQuery (hj : j = 20 ∨ j = 23) (tag : Pf Γ (numeralF (f 5) j) 0)
    (shape : Request Γ j (f 10) x y) :
    Query Γ f 1 (f 4) x y := by
  refine ⟨by decide, ⟨j,by omega,by omega,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o b line head no lit so
  obtain ⟨t,r,l',u,h⟩ := shape
  have tag' := DecoderArithmetic.Values.carry e h.tag
  have bin' := DecoderArithmetic.Values.carry e h.binder
  have s : Spine Δ j (g (f 10)) (g x) (g y) (g t) (g r) (g l') (g u) := by
    rw [Line.rename_num] at tag' bin'
    refine ⟨h.outer.map e,tag',?_,h.inner.map e,bin'⟩
    have r := h.mid.map e
    by_cases h : j = 20 <;> simp only [h,↓reduceIte] at r ⊢ <;> exact r
  have bound := (head.below A b.nl line.head.arithmetic b.head).2
  have sy := s.bounds A b.nl head.right bound
  have su := smallOf A b.nl line.payload.arithmetic b.payload (by decide)
  exact ⟨o,o,o,o,⟨su,so,sy.1,sy.2,so,so,so,so⟩,
    askForm (f:=g ∘ f) A hj (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) line.label line.payload head.right no lit s⟩

variable {ps : List (HF.Formula 5)}

theorem fromSubstitute (run : Substitute ps) (hj : j = 20 ∨ j = 23) : Transfer ps j := by
  intro n Γ f e paid test tag x y v τ h val hv pair hτ
  have a := termQuery (f:=f) hj tag
  rcases hj with rfl|rfl
  · have b := formQuery (f:=f) (.inl rfl) tag h.allQuery
    obtain ⟨_,_,_,_,s⟩ := h.allQuery
    have k := run e paid test _ x y v τ a b (annotation e)
      (s.inner.right.enlarge (by decide) (by decide))
      (s.mid.right.enlarge (by decide) (by decide)) val hv pair hτ
    exact pad k.1 (by decide)
  · have b := formQuery (f:=f) (.inr rfl) tag h.someQuery
    obtain ⟨_,_,_,_,s⟩ := h.someQuery
    have k := run e paid test _ y x v τ a b (annotation e)
      (s.inner.right.enlarge (by decide) (by decide))
      (s.mid.left.enlarge (by decide) (by decide)) val hv pair hτ
    exact pad k.2 (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuery

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermVariable
section



/-! # Evaluating a variable without invoking a recursive child

The application code has tag 2. A variable tag rules out that entire
case. Its equation depends only on the current lookup relation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private Source.Forcing.Arithmetic.Test.Terms.nextF
  from Hub.ClassCost

theorem tagConflict (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a x) 0) (a₂ : Pf Γ (tagged j a y) d)
    (hi : i ≤ 1) (hj : j ≤ 2) (ne : j ≠ i) :
    Pf Γ .bot (max d (2^225)+100) := by
  refine pad (MP.Tag.openTag (p:=.bot) (e:=max d (2^224+130000)+48)
    (by omega) a₁ (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e t num pair
  have H := Gate.Label.ofPair (C.map e) (pad num (by decide))
    (pad pair (by decide)) (by omega)
  exact MP.Tag.openTag (p:=.bot) (by omega) (MP.Tag.mapTag e a₂) (of_decide_eq_true rfl)
    (fun inc _ n q => H.deny inc ne (by omega) n q)

private theorem childConflict (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a x) 0) (hi : i ≤ 1)
    (h : Pf Γ (rename (two a b) child) 24) : Pf Γ .bot (2^226) := by
  let P := andF (empty (1 : Fin (n+2))) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))
  have H : Pf Γ (andF (.mem b a) (andF (number b) (ex (ex P)))) 24 := by
    simp only [DecoderLookup.child,Source.Forcing.Arithmetic.Test.Terms.nextF,Line.rename_and,Line.rename_ex,
      Line.rename_number,Line.rename_pair,tagged,Line.rename_num,rename] at h
    exact h
  have dP : depth P ≤ 900 := by
    have := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ 0
    simp only [P,depth_and,MP.Tag.size,show depth (empty (1 : Fin (n+2))) = 2 by rfl]
    omega
  have t := H.right (fit (by simp only [depth_and,depth,DecoderLookup.numberDepth,depth_ex]; omega))
  have r := t.right (fit (by simp only [depth_and,DecoderLookup.numberDepth,depth_ex]; omega))
  let Ω := ex P :: Γ.map (rename Fin.succ)
  let Θ := P :: Ω.map (rename Fin.succ)
  have e := Force.comp (bind Γ (ex P)) (bind Ω P)
  have z : Pf Θ P 0 := get List.mem_cons_self
  have w := z.right (fit (dP.trans (by decide)))
  have g := w.right (fit (by unfold P at dP; rw [depth_and] at dP; omega))
  have bad := tagConflict (C.map e) (MP.Tag.mapTag e a₁) g hi (by decide) (by omega)
  have v : Pf Ω (ex P) 0 := get List.mem_cons_self
  have q := v.exE (p:=P) (q:=.bot) bad (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad (r.exE (p:=ex P) (q:=.bot) q (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

theorem leaf (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a r) 0) (hi : i ≤ 1) : Pf Γ ((hasChild a).imp .bot) (2^227) := by
  let W := rename (two a.succ 0) child
  let B := hasChild a
  let Δ := W :: (B :: Γ).map (rename Fin.succ)
  have e := Force.comp (Force.addContext Γ B) (bind (B::Γ) W)
  have w : Pf Δ W 24 := get List.mem_cons_self
  have h := childConflict (C.map e) (MP.Tag.mapTag e a₁) hi w
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have d : depth B ≤ 500 := by unfold B hasChild; rw [depth_ex,depth_rename,childDepth]; decide
  exact (z.exE (p:=W) (q:=.bot) h (room (d.trans (by decide))) (of_decide_eq_true rfl)).impI.enlarge
    (max_le le_rfl (fit (by simp only [depth]; omega))) (by decide)

def choice (U σ a x : Fin n) :=
  orF (originalOnly U σ a x)
    (andF (empty x) ((ex (originalOnly U.succ σ.succ a.succ 0)).imp .bot))

theorem choiceShort (U σ a x : Fin n) : depth (choice U σ a x) ≤ 500 := by
  simp only [choice,DecoderLookup.orDepth,originalOnlyDepth,depth_and,depth,depth_ex]
  exact of_decide_eq_true rfl

theorem viewToChoice (v : Pf Γ (originalView U σ a x) (2^229+25))
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (choice U σ a x) (2^230) := by
  let W := rename (two a.succ 0) child
  let P := andF W (original.satF U.succ σ.succ 0 x.succ)
  let B := ex P
  have dp : depth P ≤ 500 := by
    simp only [P,W,depth_and,depth_rename,childDepth,originalDepth]
    decide
  have h : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have k : Pf (P :: (B::Γ).map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have no : Pf (B :: Γ) (hasChild a) 128 :=
    pad (h.exE (p:=P) (q:=hasChild a)
      ((k.left (fit (dp.trans (by decide)))).exFresh (by
        simp only [price,Strong.K,W,depth_rename,childDepth,depth_ex]; decide))
      (room (by rw [depth_ex];omega))
      (room (by rw [hasChild,depth_ex,depth_rename,childDepth];decide))) (by decide)
  have bad : Pf Γ (B.imp .bot) (2^227+3) :=
    (ap (extra B none) no).impI.enlarge (max_le le_rfl
      (fit (by simp only [B,depth,depth_ex]; omega))) (by decide)
  have w := v.right (fit ((originalViewDepth ..).trans (by decide)))
  have z := ap w bad
  have u := choiceShort U σ a x
  exact pad (z.right (fit (by
    change depth (andF ((hasChild a).imp .bot) (choice U σ a x)) ≤ _
    simp only [depth_and,depth,hasChild,depth_ex,depth_rename,childDepth]
    omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermEquation
section


/-! # The terminal term equation for a variable

The output is either the unique live lookup value, or the empty
default if there is no such unique value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private soleMap from Hub.CodeRowGateRejectKey

def terminal (U σ a x : Fin n) := andF (.mem x U) (choice U σ a x)

theorem terminalShort (U σ a x : Fin n) : depth (terminal U σ a x) ≤ 510 := by
  have := choiceShort U σ a x
  rw [terminal,depth_and,depth]
  omega

theorem terminalMap (f : Fin n → Fin m) (U σ a x : Fin n) :
    rename f (terminal U σ a x) = terminal (f U) (f σ) (f a) (f x) := by
  simp only [terminal,choice,Line.rename_and,Line.rename_or,Line.rename_ex,rename,soleMap]
  rfl

private theorem fromView (h : Pf Γ (originalView U σ a x) (2^229+25))
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (terminal U σ a x) (2^230+24) :=
  (h.left (fit ((originalViewDepth ..).trans (by decide)))).andI (viewToChoice h none)
    (fit ((terminalShort ..).trans (by decide)))

private theorem toView (h : Pf Γ (terminal U σ a x) 0)
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (originalView U σ a x) (2^228) := by
  have r := fit ((terminalShort U σ a x).trans (by decide))
  have t : Trail.Fits Γ (originalView U σ a x) (2^227+24+2+24) :=
    (Trail.done (h.left r)).and (((Trail.done none).and (Trail.done (h.right r))).right _)
  exact pad (t ((originalViewDepth ..).trans (by decide))) (by decide)

private theorem atTable (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (tb : Pf Γ (GuardRewrite.Lookup.table L U) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T a σ x) (terminal U σ a x)) (2^230+128) := by
  have eq := equation A G tb h live na x
  have sz : price (iffF (tripleF T a σ x) (originalView U σ a x)) ≤ Strong.K := by
    apply fit
    rw [iffDepth,tripleDepth]
    have := originalViewDepth U σ a x
    omega
  have nt := leaf (Gate.baseContext A G) ta hi
  let p := tripleF T a σ x
  let q := terminal U σ a x
  have c : Pf (p::Γ) q (2^230+24) :=
    fromView (ap (extra p (eq.left sz)) (get (d:=0) List.mem_cons_self)) (extra p nt)
  have d : Pf (q::Γ) p (2^229+25) :=
    ap (extra q (eq.right sz)) (toView (get (d:=0) List.mem_cons_self) (extra q nt))
  have sp : depth p = 30 := tripleDepth ..
  have sq : depth q ≤ 510 := terminalShort ..
  have v : Pf Γ (p.imp q) (2^230+26) :=
    c.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have w : Pf Γ (q.imp p) (2^229+27) :=
    d.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (v.andI w (fit (by change depth (andF (p.imp q) (q.imp p)) ≤ _; rw [depth_and,depth,depth]; omega))) (by decide)

abbrev variableCost := 2^230+128+2^227

theorem variableEquation (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (x : Fin n) :
    Pf Γ (iffF (tripleF T a σ x) (terminal U σ a x)) variableCost := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine withLookup (d:=2^230+128) w G ?_ ?_
  · rw [iffDepth,tripleDepth]
    have := terminalShort U σ a x
    omega
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [iffF,Line.rename_and,rename,rename,tripleMap,terminalMap]
  exact atTable (A.map e) (G.map e) h' (carry e live) (MP.numMap e na) (MP.Tag.mapTag e ta) hi tb (f x)

theorem variableRoom (T U σ a x : Fin n) :
    price (iffF (tripleF T a σ x) (terminal U σ a x)) ≤ Strong.K := by
  apply fit
  rw [iffDepth,tripleDepth]
  have := terminalShort U σ a x
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermEquation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderVary
section



/-! # Changing the assignment beneath a universal quantifier

The child is checked with the new head and stack still formal. To give it
the ordinary membership guard, first prove that the stack is live using
closure of the universe and then discharge that temporary hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf get pad)
open HistoryAgreement.Graph (Ground)
variable {n d : Nat} {Γ : List (HF.Formula n)} {U D x y : Fin n}

private theorem varyAt (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
    Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 →
    Pf Δ (MP.sat (f U) (f D) (f y) τ) d) : Pf Γ (onStacks U D y x) (d+12) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := VonNeumannArithmetic.ordered 1 x.succ.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Q :: Δ.map (rename Fin.succ)
  have u := Force.comp (Strong.bind Γ P) (Strong.bind Δ Q)
  have h : Pf Θ (.mem 1 U.succ.succ) 0 :=
    Strong.raise Q (get (Γ:=Δ) (p:=P) List.mem_cons_self)
  have t := step u 1 0 h (get List.mem_cons_self)
  apply t.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,Strong.K,DecoderLookup.orderedDepth,MP.satDepth]
  decide

theorem vary (G : Ground Γ U) (live : Pf Γ (.mem x U) 8192)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
      Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 → Pf Δ (.mem τ (f U)) 8192 →
      Pf Δ (MP.sat (f U) (f D) (f y) τ) d) :
    Pf Γ (onStacks U D y x) (d+9000) := by
  refine pad (varyAt (d:=8448+d) ?_) (by omega)
  intro m Δ f k h τ uh ordered
  have a := liveStack (G.map k) (Strong.carry k live) uh ordered
  let R := HF.Formula.mem τ (f U)
  have u := Force.comp k (Force.addContext Δ R)
  have v := step (f:=f) u h τ (Strong.extra R uh) (Strong.extra R ordered)
    (get List.mem_cons_self)
  exact v.inlineProof a

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderVary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySmaller
section


/-! # The payload of a nonzero-tagged line precedes the line

The predecessor of the tag belongs to the left operand of the inner
pair. This makes the right operand strictly smaller than the pair.
The outer pair bounds this intermediate value weakly. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get extra pad ap)
open Values (carry bind room fit num succMap)
open GraphKit (depth depth_ex depth_and)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_pair from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {t h k v i z b r x y : Fin n}

private theorem fromGraphs (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (tag : Pf Γ (.eq x k) 24) (value : Pf Γ (.eq y v) 48)
    (a : Pf Γ (pairF x y b) 48) (c : Pf Γ (pairF h b r) 48)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^225+2000) := by
  have E := A.facts.data.basis.env
  have w := AddAdvance.selfMember E (pad hk (by decide))
  have g := ap (E.mem (E.refl i) (E.symm (E.trans tag eq))) w
  let P := number t
  let Q := HF.Formula.mem i x
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := MP.Strict.fromGraphs (i:=i) (A.facts.map j) (get (.tail _ List.mem_cons_self))
    (extra Q (extra P out)) (extra Q (extra P value)) (get List.mem_cons_self)
    (extra Q (extra P a)) (extra Q (extra P c))
  exact pad ((l.inlineProof (extra P g)).inlineProof nt) (by decide)

private def inside (k v b : Fin n) :=
  ex (ex (andF (.eq 1 k.succ.succ) (andF (.eq 0 v.succ.succ) (pairF 1 0 b.succ.succ))))

private def outside (h k v r : Fin n) :=
  ex (ex (andF (.eq 1 h.succ.succ)
    (andF (inside k.succ.succ v.succ.succ 0) (pairF 1 0 r.succ.succ))))

private theorem insideSmaller (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (a : Pf Γ (inside k v b) 48) (c : Pf Γ (pairF h b r) 48)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^226) := by
  have sm : depth (inside k v b) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold inside at a sm
  refine pad (openTwo (T:=.mem v t) (e:=2^225+2000) a sm (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ j tag value pair
  have l := carry j c
  rw [Line.rename_pair] at l
  have o : Pf Δ (.eq r.succ.succ t.succ.succ) 24 := carry j out
  have k' : Pf Δ (.eq k.succ.succ z.succ.succ) 0 := carry j eq
  rw [rename]
  exact fromGraphs (A.map j) (num j nt) o tag value pair l (succMap j hk) k'

private theorem outsideSmaller (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (a : Pf Γ (outside h k v r) 24)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^226+100) := by
  have sm : depth (outside h k v r) ≤ 2000 := by
    simp only [outside,inside,depth_ex,depth_and,Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold outside at a sm
  refine pad (openTwo (T:=.mem v t) (e:=2^226) a sm (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ j _ insidePair pair
  have o : Pf Δ (.eq r.succ.succ t.succ.succ) 24 := carry j out
  have k' : Pf Δ (.eq k.succ.succ z.succ.succ) 0 := carry j eq
  rw [rename]
  exact insideSmaller (A.map j) (num j nt) o insidePair pair (succMap j hk) k'

theorem smallerEq (A : Base Γ) (nt : Pf Γ (number t) 512) (_nv : Pf Γ (number v) 512)
    (s : Pf Γ (Recognize.shape t h k v) 0)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^227) := by
  let P := andF (.eq 0 t.succ) (outside h.succ k.succ v.succ 0)
  have sm : depth (ex P) ≤ 800 := Recognize.shapeDepth t h k v
  have b : price P ≤ AddSeed.K := by rw [depth_ex] at sm; exact fit (by omega)
  have g : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have j := bind Γ P
  refine pad (s.exE (p:=P) (q:=.mem v t) (e:=2^226+100) ?_
    (room (sm.trans (by decide))) (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact outsideSmaller (h:=h.succ) (r:=0) (A.map j) (num j nt)
    (g.left b) (g.right b) (succMap j hk) (carry j eq)

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySmaller

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryEdge
section


/-! # Links to the premise of a unary rule

Tags 29 and 30 use the payload itself. Tag 31 first unpairs the payload,
then takes the right component. Both use the same compiled parent shape.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (two)
open GraphKit (depth depth_rename)
open Strong (Pf pad fit)
open DecoderArithmetic (Build done Trace choose)
open Definable (Formula edge pairAt follows)
open Recognize (shape)
open MP.Witness (link linkSmall)
open private MP.Witness.left MP.Witness.right from Hub.CodeRowMPContext

variable {n j : Nat} {Γ : List (HF.Formula n)} {h k v t z l r y : Fin n}

private theorem emit (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96)
    (proof : Build Γ ((edge 1 0 4).compile
      (Fin.cases v (Fin.cases k (Fin.cases h (two t y))))) Strong.K 718) : Pf Γ (link t y) 1500 := by
  let σ := two t y
  let η : Fin 3 → Fin n := Fin.cases h σ
  let τ : Fin 4 → Fin n := Fin.cases k η
  have u : Build Γ (link t y) Strong.K 850 := by
    unfold link pairAt follows
    refine choose (e:=814) σ nh
      (choose (e:=778) η nk (choose (e:=742) τ nv ?_))
    rw [Formula.compile]
    exact (done s).and proof
  exact pad (u (fit ((linkSmall t y).trans (by decide)))) (by decide)

private theorem small {m : Nat} {p : Formula m} {ρ : Fin m → Fin n}
    (h : depth (p.compile (id : Fin m → Fin m)) ≤ 2000) : depth (p.compile ρ) ≤ 2000 := by
  have t := depth_rename ρ (p.compile (id : Fin m → Fin m))
  rw [Children.renameFormula,Function.comp_id] at t
  exact t.le.trans h

theorem direct (E : Order.EqEnv Γ) (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96) (m : Pf Γ (.eq z k) 5)
    (f : Pf Γ (numeralF z j) 512) (i : j = 29 ∨ j = 30) : Pf Γ (link t v) 1500 := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases k (Fin.cases h (two t v)))
  have tag : Trace Γ σ Strong.K 512 (.var 1) z := .var 1 (pad m (by decide))
  have lit : Trace Γ σ Strong.K 512 (.lit j) z := .lit j f
  have test : Build Γ
      ((Formula.or (.eq (.var 1) (.lit 29)) (.eq (.var 1) (.lit 30))).compile σ)
      Strong.K 561 := by
    rw [Formula.compile]
    rcases i with rfl | rfl
    · exact MP.Witness.left (tag.equal lit) (small (by decide +kernel))
    exact fun sm => pad (MP.Witness.right (tag.equal lit) sm) (by decide)
  have a := pad (Order.AtRank.refl (k:=Strong.K) (by decide) E v) (show 2 ≤ 512 by decide)
  have p : Trace Γ σ Strong.K 512 (.var 0) v := .var 0 a
  have q : Trace Γ σ Strong.K 512 (.var 4) v := .var 4 a
  apply emit nh nk nv s
  unfold edge
  rw [Formula.compile]
  intro sm
  refine pad (MP.Witness.left (d:=585) ?_ ?_ sm) ?_
  · rw [Formula.compile]
    exact test.and (p.equal q)
  · exact small (by decide +kernel)
  · decide

theorem nested (E : Order.EqEnv Γ) (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96) (m : Pf Γ (.eq z k) 5)
    (f : Pf Γ (numeralF z 31) 512) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r v) 48) : Pf Γ (link t r) 1500 := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases k (Fin.cases h (two t r)))
  let η : Fin 6 → Fin n := Fin.cases l σ
  let ρ : Fin 7 → Fin n := Fin.cases r η
  have refl (x : Fin n) : Pf Γ (.eq x x) 512 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have value : Trace Γ ρ Strong.K 512 (.var 2) v := .var 2 (refl v)
  have pair : Trace Γ ρ Strong.K 512 (.pair (.var 1) (.var 0)) v :=
    .pair (.var 1 (refl l)) (.var 0 (refl r)) (pad p (by decide))
  have tag : Trace Γ ρ Strong.K 512 (.var 3) z := .var 3 (pad m (by decide))
  have lit : Trace Γ ρ Strong.K 512 (.lit 31) z := .lit 31 f
  have part : Trace Γ ρ Strong.K 512 (.var 0) r := .var 0 (refl r)
  have goal : Trace Γ ρ Strong.K 512 (.var 6) r := .var 6 (refl r)
  apply emit nh nk nv s
  unfold edge
  rw [Formula.compile]
  refine MP.Witness.right (choose (e:=680) σ a (choose (e:=644) η b ?_))
  rw [Formula.compile]
  exact (value.equal pair).and (MP.Witness.right ((tag.equal lit).and (part.equal goal)))

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChild
section




/-! # Reach and strict order of the child in each unary branch -/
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
open Row.Rejection (registered)
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

private theorem below (A : Base Γ) (nt : Pf Γ (number t) 512) (nv : Pf Γ (number v) 512)
    (s : Pf Γ (shape t h k v) 96) (hk : Pf Γ (successor i z) 96)
    (eq : Pf Γ (.eq k z) 0) : Pf Γ (.mem v t) (2^228) := by
  let P := number t
  let Q := number v
  let R := shape t h k v
  let S := successor i z
  let X := HF.Formula.eq k z
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := Force.comp (Force.addContext (Q :: P :: Γ) R)
    (Force.addContext (R :: Q :: P :: Γ) S)
  have w := Force.comp j (Force.comp l (Force.addContext (S :: R :: Q :: P :: Γ) X))
  have u := smallerEq (t:=t) (h:=h) (k:=k) (i:=i) (z:=z) (v:=v) (A.map w)
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have b := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have c := (b.inlineProof (extra S (extra R (extra Q (extra P eq))))).inlineProof
    (extra R (extra Q (extra P hk)))
  exact pad (((c.inlineProof (extra Q (extra P s))).inlineProof (extra P nv)).inlineProof nt)
    (by decide)

private theorem rightBelow (A : Base Γ) (nt : Pf Γ (number t) 512) (nv : Pf Γ (number v) 512)
    (ny : Pf Γ (number y) 48) (p : Pf Γ (pairF x y v) 48)
    (h : Pf Γ (.mem v t) (2^228)) : Pf Γ (.mem y t) (2^229) := by
  let P := number t
  let Q := number v
  let R := number y
  let S := pairF x y v
  let X := HF.Formula.mem v t
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := Force.comp (Force.addContext (Q :: P :: Γ) R)
    (Force.addContext (R :: Q :: P :: Γ) S)
  have w := Force.comp j (Force.comp l (Force.addContext (S :: R :: Q :: P :: Γ) X))
  have F := (A.map w).facts
  have yv := (DecoderArithmetic.Commutative.pair (x:=x) (y:=y) (z:=v) F
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))).2
  have yt := MP.Strict.weakStrict (z:=t) (e:=0) F
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) yv
    (AddSeed.get List.mem_cons_self)
  have b := yt.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have c := (b.inlineProof (extra S (extra R (extra Q (extra P h))))).inlineProof
    (extra R (extra Q (extra P p)))
  exact pad (((c.inlineProof (extra Q (extra P ny))).inlineProof (extra P nv)).inlineProof nt)
    (by decide)

structure Chosen (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (y : Fin n) : Prop where
  base : Base Γ
  unpairLaw : Closed Γ unpair
  guard : Pf Γ (number y) 512
  smaller : Pf Γ (.mem y (ρ 11)) (2^229)
  marked : Pf Γ (pairAt reach (ρ 7) y) (2^241)

private theorem advance (A : Base Γ) (Q : Pull)
    (nr : Pf Γ (number r) 512) (nt : Pf Γ (number t) 512) (ny : Pf Γ (number y) 512)
    (g : Pf Γ (pairAt reach r t) 96) (h : Pf Γ (.mem y t) (2^229))
    (k : Pf Γ (link t y) 1500) : Pf Γ (pairAt reach r y) (2^241) := by
  let P := pairAt reach r t
  let S := HF.Formula.mem y t
  let R := link t y
  let i := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) S)
    (Force.addContext (S :: P :: Γ) R))
  have a := MP.Witness.Reach.extendAt (r:=r) (t:=t) (y:=y)
    MP.Witness.Reach.Grow.growth MP.Witness.Reach.push Q
    ⟨A.map i,numMap i nr,numMap i nt,numMap i ny,get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩ (get (.tail _ (.tail _ List.mem_cons_self)))
  exact pad (((a.inlineProof (extra S (extra P k))).inlineProof (extra P h)).inlineProof g)
    (by decide)

open private DecoderArithmetic.Closed.map from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

theorem inheritRow {p : HF.Formula 17} (tag : Fin 17) (a : Pf (Rejection.tableOf registered) p d) :
    Pf (initial tag) p d := extra _ (extra _ a)

private theorem incoming (tag : Fin 17) :
    Pf (initial tag) (number 7) 512 ∧ Pf (initial tag) (number 11) 512 ∧
    Pf (initial tag) (pairAt reach 7 11) 96 := by
  have g := Rejection.atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have e : Pf (initial tag) (.eq 7 16) 145 := inheritRow tag (carry i (Row.header Ξ).2)
  have nt := carry i (Row.numeric Ξ).1
  have rr := carry i (Row.details Ξ).path
  rw [Line.rename_number] at nt
  rw [Children.renamePairAt] at rr
  have E := (data tag).1.eq
  have a : Order.AtRank.Agree Strong.K (initial tag) (fun _ : Fin 1 => 16) (fun _ => 7) 150 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have k := Order.AtRank.congr E (number 0) (by decide +kernel) _ _ a (by decide)
  have nr : Pf (initial tag) (number 16) 24 := inheritRow tag (Rejection.root g).1
  exact ⟨pad (ap k nr) (by decide +kernel),pad (inheritRow tag nt) (by decide),inheritRow tag rr⟩

theorem directChild (Q : Pull) {i : Fin 17} {j : Nat}
    (s : Pf (Rejection.tableOf registered) (successor i tag) 96)
    (f : Pf (Rejection.tableOf registered) (numeralF tag j) 512)
    (p : j = 29 ∨ j = 30) : Chosen (initial tag) id 4 := by
  have A := (data tag).1
  have L := Recognize.numbers Ξ
  have u : Pf (initial tag) (.eq 5 tag) 0 := get (.tail _ List.mem_cons_self)
  have a := direct A.eq (inheritRow tag L.header) (inheritRow tag L.tag)
    (inheritRow tag L.payload) (inheritRow tag L.node) (Order.AtRank.symm (by decide) A.eq u)
    (inheritRow tag f) p
  obtain ⟨r,t,g⟩ := incoming tag
  have v := pad (inheritRow tag L.payload) (show 96 ≤ 512 by decide)
  have h := pad (below A t v (inheritRow tag L.node) (inheritRow tag s) u)
    (show 2^228 ≤ 2^229 by decide)
  exact ⟨A,(data tag).2,v,h,advance A Q r t v g h a⟩

abbrev substitution := fork (initial 0) 4
abbrev subMap := shiftSlots 17 2

theorem substChild (Q : Pull) : Chosen substitution subMap 0 := by
  have k := into (initial 0) 4
  have A := (data 0).1
  have B := A.map k
  have L := Recognize.numbers Ξ
  have u : Pf (initial 0) (.eq 5 0) 0 := get (.tail _ List.mem_cons_self)
  have eq : Pf substitution (.eq 7 2) 0 := carry k u
  have w := carry k (inheritRow 0 L.node)
  have z := carry k (inheritRow 0 L.bound)
  rw [Rejection.renameShape] at w
  rw [Line.rename_num] at z
  obtain ⟨a,b,p⟩ := parts (initial 0) 4
  have ed := nested B.eq (numMap k (inheritRow 0 L.header)) (numMap k (inheritRow 0 L.tag))
    (numMap k (inheritRow 0 L.payload)) w (Order.AtRank.symm (by decide) B.eq eq)
    (pad z (by decide)) a b p
  obtain ⟨r,t,g⟩ := incoming 0
  have v := pad (inheritRow 0 L.payload) (show 96 ≤ 512 by decide)
  have h := below A t v (inheritRow 0 L.node) (inheritRow 0 L.cu) u
  have hh : Pf substitution (.mem 6 13) (2^228) := carry k h
  have h' := rightBelow B (numMap k t) (numMap k v) b p hh
  have g' := carry k g
  rw [Children.renamePairAt] at g'
  have ny := pad b (show 48 ≤ 512 by decide)
  exact ⟨B,DecoderArithmetic.Closed.map (data 0).2 k,ny,h',
    advance B Q (numMap k r) (numMap k t) ny g' h' ed⟩

open private renameId from Hub.CodeSetBlock
open private Recognize.putFive from Hub.CodeLogicRowEquality

/-- The outer split yields J(H,l) = y. The inner split yields J(n,b) = H.
Here b is the formula of the premise, and l is its proof payload. -/
abbrev opened (Γ : List (HF.Formula n)) (y : Fin n) := fork (fork Γ y) 1
abbrev shifted (ρ : Fin 17 → Fin n) := shiftSlots (n+2) 2 ∘ shiftSlots n 2 ∘ ρ

theorem Chosen.read (C : Chosen Γ ρ y) :
    Pf (opened Γ y) (child (shifted ρ ∘ site) (shifted ρ 7)
      (shiftSlots (n+2) 2 (shiftSlots n 2 y)) 0) (2^242) := by
  let i := into Γ y
  let j := into (fork Γ y) 1
  let k := Force.comp i j
  obtain ⟨_,nl,g⟩ := parts Γ y
  obtain ⟨nt,nb,h⟩ := parts (fork Γ y) 1
  let p := shiftSlots (n+2) 2 (shiftSlots n 2 y)
  have l : Pf (opened Γ y) (.mem p (shifted ρ 11)) (2^229) := carry k C.smaller
  have a := carry k C.marked
  rw [Children.renamePairAt] at a
  have header := headAt (C.base.map k).eq nt (numMap j nl) h (pairMap j g)
  have ny := numMap k C.guard
  have d := Recognize.childDepth (shifted ρ ∘ site) (shifted ρ 7) p 0
  exact pad (Recognize.putFive (d:=2^241) (pad l (by decide)) (pad ny (by decide))
    (pad nb (by decide)) a (pad header (by decide)) (d.trans (by decide))) (by decide)

theorem Chosen.close (C : Chosen Γ ρ y)
    (s : Pf (opened Γ y) (assignment (shifted ρ) 0) (2^244)) :
    Pf Γ (target ρ) (2^244+246) := by
  have i := DecoderArithmetic.Closed.map C.unpairLaw (into Γ y)
  have h := assemble (ρ:=shifted ρ) C.read s
  apply peel (d:=147) ρ C.unpairLaw C.guard
  exact peel (d:=48) (shiftSlots n 2 ∘ ρ) i (pad (parts Γ y).1 (by decide)) h

/-- The remaining unary assignment tests have the same form in all three
branches. The contexts contain the original screening hypothesis, tag,
and the two graphs witnessing the header of the selected proof child. -/
structure Assignments : Prop where
  generalize : Pf (opened (initial 2) 4) (assignment (shifted id) 0) (2^244)
  weaken : Pf (opened (initial 1) 4) (assignment (shifted id) 0) (2^244)
  substitute : Pf (opened substitution 0) (assignment (shifted subMap) 0) (2^244)

abbrev Test (tag : Fin 17) :=
  Children.D (.eq 5 tag :: Rejection.tableOf registered) (oneChild site 10 9 8 7) Recognize.budget

private theorem closeInitial (a : Pf (initial tag) (target id) d) (h : d ≤ 2^245) :
    Test tag := by
  have v := paySeed a
  rw [target,renameId] at v
  exact pad v ((Nat.add_le_add_left h 288).trans (by decide))

theorem Assignments.tests (a : Assignments) (Q : Pull) : Test 2 ∧ Test 1 ∧ Test 0 := by
  have L := Recognize.numbers Ξ
  have f := Recognize.nextNumeral (by decide) L.base L.ab
  have g := Recognize.nextNumeral (k:=29) (by decide) f (pad L.bc (by decide))
  have i := directChild (j:=29) Q L.ab (pad f (by decide)) (.inl rfl)
  have j := directChild (j:=30) Q L.bc (pad g (by decide)) (.inr rfl)
  have v := (substChild Q).close a.substitute
  have u := peel (d:=246) id (data 0).2 (pad (inheritRow 0 L.payload) (by decide)) v
  exact ⟨closeInitial (i.close a.generalize) (by decide),
    closeInitial (j.close a.weaken) (by decide),closeInitial u (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddress
section


/-! Distinct source lines have distinct addresses. Recover the second
coordinate of the outer pair and then the first coordinate of the
inner pair. Both recoveries use the checked pair projections. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem midInj (A : Base Γ) (g : Pf Γ (Grow.mid x z) 48)
    (h : Pf Γ (Grow.mid y w) 48) (eq : Pf Γ (.eq z w) (2^225)) :
    Pf Γ (.eq x y) (2^226) := by
  have s := midSize x z
  rw [Grow.midEq] at g s
  refine pad (openTwo (T:=.eq x y) (e:=2^225+2^224+11000)
    g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a _ c
  have v := carry i h
  rw [midMap] at v
  have t := midSize (Prepared.shiftSlots n 2 y) (Prepared.shiftSlots n 2 w)
  rw [Grow.midEq] at v t
  refine pad (openTwo (T:=.eq x.succ.succ y.succ.succ) (e:=2^225+2^224+10500)
    v t (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u _ r
  have f := Force.comp i j
  have B := A.map f
  have E := B.facts.data.basis.env
  have a' : Pf Θ (.eq 3 x.succ.succ.succ.succ) 24 := carry j a
  have c' := carry j c
  rw [Line.rename_pair] at c'
  have e := pairProject (x:=3) (y:=2) (i:=1) (j:=0)
    (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (carry f eq) c' r 3 1 (.inl ⟨rfl,rfl⟩)
  exact pad (E.trans (E.symm a') (E.trans e u)) (by decide)

theorem addrInj (A : Base Γ) (g : Pf Γ (address x z) 0)
    (h : Pf Γ (address y w) 0) (eq : Pf Γ (.eq z w) 0) :
    Pf Γ (.eq x y) (2^226+200) := by
  have s := addrSize x z
  rw [addressEq] at g s
  refine pad (openTwo (T:=.eq x y) (e:=2^226+100)
    g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i _ a c
  have v := carry i h
  rw [addressMap] at v
  have t := addrSize (Prepared.shiftSlots n 2 y) (Prepared.shiftSlots n 2 w)
  rw [addressEq] at v t
  refine pad (openTwo (T:=.eq x.succ.succ y.succ.succ) (e:=2^226)
    v t (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j _ u r
  have f := Force.comp i j
  have B := A.map f
  have a' := carry j a
  have c' := carry j c
  rw [midMap] at a'
  rw [Line.rename_pair] at c'
  have e := pairProject (x:=3) (y:=2) (i:=1) (j:=0)
    (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (carry f eq) c' r 2 0 (.inr ⟨rfl,rfl⟩)
  exact midInj (x:=x.succ.succ.succ.succ) (y:=y.succ.succ.succ.succ)
    (z:=2) (w:=0) B a' u (pad e (by decide))

theorem addrNe (A : Base Γ) (a₁ : Pf Γ (address a i) 0)
    (y₁ : Pf Γ (address y j) 0) (ne : Pf Γ ((HF.Formula.eq a y).imp .bot) 0) :
    Pf Γ ((HF.Formula.eq i j).imp .bot) (2^227) := by
  let P := HF.Formula.eq i j
  have B := A.map (Force.addContext Γ P)
  have e := addrInj B (extra P a₁) (extra P y₁) (get List.mem_cons_self)
  exact (ap (extra P ne) e).impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachPull
section


/-! # From arithmetic cancellation to removing an address from the path

Open both product graphs, retaining their exact modulus expressions.
Supply the resulting equations and side conditions together as hypotheses
for the arithmetic deduction. This needs just one change of rank. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open _root_.Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure (modulus modulusMap divMap divSize)
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open Strong (Pf pad get carry bind room fit)
open private Line.rename_prod from Hub.ClassCost
open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap
  from Hub.CodeDecoderReachOpen

def Cancel := ∀ {n : Nat} {Γ : List (HF.Formula n)} {a y M D B x v w l : Fin n},
    Base Γ → AddSeed.Pf Γ (modulus a M D) 0 → AddSeed.Pf Γ (modulus y M B) 0 →
    AddSeed.Pf Γ (prodF D x w) 0 → AddSeed.Pf Γ (prodF B v w) 0 →
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number v) 0 → AddSeed.Pf Γ (number l) 0 →
    AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number y) 0 → AddSeed.Pf Γ (number M) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.multiple l M) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.bound a l) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.bound y l) 0 →
    AddSeed.Pf Γ ((HF.Formula.eq a y).imp .bot) 0 →
    AddSeed.Pf Γ (DecoderArithmetic.Path.divides a M v) (2^233)

variable {n : Nat} {Γ : List (HF.Formula n)} {a y M D B x v w l : Fin n}

private theorem cancelRows (C : Cancel) (A : Base Γ)
    (ha : Pf Γ (modulus a M D) 24) (hy : Pf Γ (modulus y M B) 24)
    (h : Pf Γ (prodF D x w) 2000) (g : Pf Γ (prodF B v w) 2000)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512) (nl : Pf Γ (number l) 512)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512) (nM : Pf Γ (number M) 512)
    (common : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (ba : Pf Γ (DecoderArithmetic.Path.bound a l) 160)
    (by' : Pf Γ (DecoderArithmetic.Path.bound y l) 144)
    (neq : Pf Γ ((HF.Formula.eq a y).imp .bot) 256) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2000 + 2^233) := by
  let rows := [modulus a M D, modulus y M B, prodF D x w, prodF B v w,
    number x, number v, number l, number a, number y, number M,
    DecoderArithmetic.Path.multiple l M, DecoderArithmetic.Path.bound a l,
    DecoderArithmetic.Path.bound y l, (HF.Formula.eq a y).imp .bot]
  have i : Force.extend id Γ (rows ++ Γ) :=
    fun z hz => List.mem_append_right _ (Force.sameContext Γ z hz)
  have row (j : Fin 14) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
  have out := @C n (rows ++ Γ) a y M D B x v w l (A.map i)
    (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6)
    (row 7) (row 8) (row 9) (row 10) (row 11) (row 12) (row 13)
  refine out.supplyAll (show AddSeed.K ≤ Strong.K by decide) ?_
  simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad ha (by decide), pad hy (by decide), h, g, pad nx (by decide), pad nv (by decide),
    pad nl (by decide), pad na (by decide), pad ny (by decide), pad nM (by decide),
    pad common (by decide), pad ba (by decide), pad by' (by decide), pad neq (by decide),
    fun _ hz => get hz⟩

private theorem cancelProduct (C : Cancel) (U : Update Γ y l M v w)
    (h : Pf Γ (DecoderArithmetic.Path.product x a M w) 24)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    (ba : Pf Γ (DecoderArithmetic.Path.bound a l) 160)
    (neq : Pf Γ ((HF.Formula.eq a y).imp .bot) 256) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2400 + 2^233) := by
  refine pad (openMul (p:=DecoderArithmetic.Path.divides a M v) (e:=2200+2^233)
    U.scale.base h ((divSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i D ha m₁
  rw [divMap]
  have V := U.map i
  refine pad (openMul (p:=DecoderArithmetic.Path.divides (f a) (f M) (f v))
    (e:=2000+2^233) V.scale.base V.scale.mul ((divSize ..).trans (by decide)) ?_) (by decide)
  intro k Θ g j B hy m₂
  rw [divMap]
  have ha' := carry j ha
  rw [modulusMap] at ha'
  have m₁' := carry j m₁
  rw [Line.rename_prod] at m₁'
  have t := Force.comp i j
  have W := U.map t
  have ba' := carry t ba
  rw [DecoderArithmetic.Path.boundMap] at ba'
  have neq' : Pf Θ ((HF.Formula.eq (g (f a)) (g (f y))).imp .bot) 256 := carry t neq
  have nx' := num t nx
  have na' := num t na
  exact cancelRows C W.scale.base ha' hy m₁' m₂ nx' W.scale.nv W.nl na' W.scale.ny
    W.scale.nM W.common ba' W.low neq'

theorem pullOfCancel (C : Cancel) : Pull := by
  intro n Γ y M v w a l S nl common low na ba neq h
  let U : Update Γ y l M v w := ⟨S,nl,common,low⟩
  let q := DecoderArithmetic.Path.factor a.succ M.succ w.succ
  have s := divSize a M w
  have b : price q ≤ Strong.K := by
    change depth (ex q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  have z : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have i := bind Γ q
  have ba' := carry i ba
  rw [DecoderArithmetic.Path.boundMap] at ba'
  refine pad (h.exE (p:=q) (q:=DecoderArithmetic.Path.divides a M v) (e:=2400+2^233) ?_
    (room (s.trans (by decide))) (room ((divSize ..).trans (by decide)))) (by decide)
  rw [divMap]
  exact cancelProduct (x:=0) C (U.map i) (z.right b) (pad (z.left b) (by decide))
    (num i na) ba' (carry i neq)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachPull

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCancel
section





/-! # Removing an unrelated address from the history product

Open the two moduli and compare their address codes. The same bounds
on the two addresses supply the divisor of the common multiple. Close
the quotient at the original modulus, then discharge the row hypotheses.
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

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap
  from Hub.CodeDecoderReachOpen

theorem cancel : Cancel := by
  intro n Γ a y M D B x v w l A ha hy dx bv nx nv nl _ _ _ multi al yl ne
  apply closeDiv A ha
  refine openModulus (Q:=Div D v) (d:=2^232+2^231+10000) A ha
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n₁ Δ f k i s z ai m
  rw [divRename]
  have hy' := carry k hy
  rw [modulusMap] at hy'
  refine openModulus (Q:=Div (f D) (f v)) (d:=2^232+2^231) (A.map k) hy'
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n₂ Θ g j b t u yb m'
  rw [divRename]
  have h := Force.comp k j
  have ai' := carry j ai
  rw [addressMap] at ai'
  have al' := carry h al
  have yl' := carry h yl
  have multi' := carry h multi
  rw [DecoderArithmetic.Path.boundMap] at al' yl'
  rw [DecoderArithmetic.Path.multipleMap] at multi'
  have E := A.map h
  have low := addrBound E ai' al'
  have high := addrBound E yb yl'
  have ne' := addrNe E ai' yb (carry h ne)
  have dx' := Unpair.prodMap h dx
  have bv' := Unpair.prodMap h bv
  have nv' := Values.num h nv
  exact other cross E (m.map j) m' multi' (pad (Values.num h nl) (by decide))
    (pad (Values.num h nx) (by decide)) (pad nv' (by decide))
    dx' bv' low high ne'

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach

theorem pull : Pull := pullOfCancel Pure.cancel

theorem extendHistory : Extend := Grow.fromPull pull

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCancel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTransfer
section



/-! # Supplying the change of assignment for unary inferences

The sequent used to establish truth can take truth of the premise at
every live assignment as a hypothesis. To see this, suppose that no live
assignment witnesses the implication requested by the decoder. A live
assignment falsifying the premise would already be such a witness. Thus
the sequent supplies truth of the conclusion, and the original assignment
witnesses the implication. All this reasoning is in the object language.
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
open MP.Witness (link fork into parts pairMap headAt)
open MP.Witness.Reach (Base Pull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}
  {ρ : Fin 17 → Fin n} {tag : Fin 17}

def atAll (ρ : Fin 17 → Fin n) (b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 (ρ 8).succ) (answer ((Fin.succ ∘ ρ) ∘ site) b.succ 0))

def conclusion (ρ : Fin 17 → Fin n) := answer (ρ ∘ site) (ρ 10) (ρ 9)

theorem atAllSize (ρ : Fin 17 → Fin n) (b : Fin n) : depth (atAll ρ b) ≤ 950 := by
  have t := Children.answerDepth ((Fin.succ ∘ ρ) ∘ site) b.succ 0
  simp only [atAll,depth]
  omega

theorem assignmentSize (ρ : Fin 17 → Fin n) (b : Fin n) : depth (assignment ρ b) ≤ 1000 := by
  rw [assignment,depth_ex]
  have t := transferSize (Fin.succ ∘ ρ) b.succ 0
  omega

private theorem vacuous (x : Pf Γ (.imp p .bot) 0) (hp : depth p ≤ 800)
    (hq : depth q ≤ 800) : Pf Γ (.imp p q) 13 := by
  have a := ap (extra p x) (get (d:=0) List.mem_cons_self)
  apply (extra (q.imp .bot) a).impI.classical.impI.enlarge _ le_rfl
  simp only [price,depth,Strong.K]
  omega

theorem allOnDenial (ρ : Fin 17 → Fin n) (b : Fin n) :
    Pf ((assignment ρ b).imp .bot :: Γ) (atAll ρ b) 66 := by
  let S := (assignment ρ b).imp .bot
  let D := (S :: Γ).map (rename Fin.succ)
  let L := HF.Formula.mem (0 : Fin (n+1)) (ρ 8).succ
  let P := answer ((Fin.succ ∘ ρ) ∘ site) b.succ 0
  let X := P.imp .bot
  have r : depth P ≤ 800 := Children.answerDepth ..
  have neg : Pf D (rename Fin.succ S) 0 := get (List.mem_map_of_mem List.mem_cons_self)
  have x : Pf (X :: L :: D) X 0 := get List.mem_cons_self
  have t : Pf (X :: L :: D) L 0 := get (.tail _ List.mem_cons_self)
  have s := fit ((transferSize (Fin.succ ∘ ρ) b.succ 0).trans (by decide))
  have a : Pf (X :: L :: D) (transfer (Fin.succ ∘ ρ) b.succ 0) 37 :=
    t.andI (vacuous x r (Children.answerDepth ..)) s
  have z : Pf (X :: L :: D) (rename Fin.succ (assignment ρ b)) 49 :=
    a.exFresh (fit ((assignmentSize ρ b).trans (by decide)))
  have no : Pf (X :: L :: D) .bot 50 := ap (extra X (extra L neg)) z
  have h : Pf (L :: D) P 60 := by
    apply no.impI.classical.enlarge _ le_rfl
    simp only [X,price,depth,Strong.K]
    omega
  apply h.impI.allI.enlarge _ le_rfl
  simp only [L,price,depth,Strong.K]
  omega

theorem chooseOriginal (h : Pf Γ (conclusion ρ) d) (live : Pf Γ (.mem (ρ 9) (ρ 8)) 96)
    (b : Fin n) : Pf Γ (assignment ρ b) (max 96 (d+2)+36) := by
  let P := answer (ρ ∘ site) b (ρ 9)
  have s := Children.answerDepth (ρ ∘ site) b (ρ 9)
  have r := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
  have a : Pf Γ (P.imp (conclusion ρ)) (d+2) := by
    apply (extra P h).impI.enlarge _ le_rfl
    simp only [P,conclusion,price,depth,Strong.K]
    omega
  have u := live.andI a (fit ((transferSize ρ b (ρ 9)).trans (by decide)))
  refine Deriv.exI (p:=transfer (Fin.succ ∘ ρ) b.succ 0) (ρ 9) ?_
    (fit ((assignmentSize ρ b).trans (by decide)))
  simp only [transfer,Line.rename_and,rename,renameAnswer]
  exact u

def FromAll (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (b : Fin n) :=
  Pf (atAll ρ b :: Γ) (conclusion ρ) (2^243)

theorem FromAll.select (a : FromAll Γ ρ b) (live : Pf Γ (.mem (ρ 9) (ρ 8)) 96) :
    Pf Γ (assignment ρ b) (2^244) := by
  let S := (assignment ρ b).imp .bot
  have f : Pf Γ ((atAll ρ b).imp (conclusion ρ)) (2^243+2) := by
    apply a.impI.enlarge _ le_rfl
    have r := Children.answerDepth (ρ ∘ site) (ρ 10) (ρ 9)
    have s := atAllSize ρ b
    simp only [price,depth,conclusion,Strong.K]
    omega
  have k := ap (extra S f) (allOnDenial ρ b)
  have x := chooseOriginal k (extra S live) b
  have bot := ap (get (d:=0) (p:=S) List.mem_cons_self) x
  apply bot.impI.classical.enlarge _ (by decide)
  have t := assignmentSize ρ b
  simp only [price,S,depth,Strong.K]
  omega

theorem openLive (h : Pf Γ (.mem (ρ 9) (ρ 8)) 96) (y : Fin n) :
    Pf (opened Γ y) (.mem (shifted ρ 9) (shifted ρ 8)) 96 :=
  carry (Force.comp (into Γ y) (into (fork Γ y) 1)) h

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTransfer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderOpen
section




/-! # Exposing the witnesses of a generalisation report

The row header fixes the current formula. The parent and child decompositions
leave two numerical pair codes to open. Carry the earlier decompositions
through both openings so that all the witnesses are usable together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Strong (Pf pad get)
open GraphKit (depth depth_and)
open SetArithmetic (rename)
open MP.Witness (fork into)
open MP.Witness.Mismatch (index indexMap short)
open Prepared (shiftSlots)
variable {n h : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {a v t y s w j r z : Fin n}

theorem withParts (e : Force.extend f seeded Γ) (num : AddSeed.Pf Γ (number z) 48)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i j, Parts Δ i j (g z) → Pf Δ .bot h) :
    Pf Γ .bot (max (2^226) (h+96)+3) := by
  let u := DecoderArithmetic.components (1 : Fin (n+2)) 0 (shiftSlots n 2 z)
  have a : Pf Γ (Prepared.telescope n 2 u) (2^226) :=
    lookupSplitAt e (num.enlarge (by decide) (by decide))
  have sm : price (Prepared.telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact Prepared.openBlock (v:=.bot) a
    (use (into Γ z) 1 0 (Parts.atFork Γ z)) sm (of_decide_eq_true rfl)

/-- The right component of the header is the current formula. Its
number guard comes from the active row, independently of the header. -/
theorem withHeader (hdr : Pf Γ (index v a) (2^229)) (na : Pf Γ (number a) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ c, Parts Δ c (g a) (g v) → Pf Δ .bot h) :
    Pf Γ .bot (max (2^229) (512+h)+48) := by
  let U := andF (number 0) (pairF 0 a.succ v.succ)
  let Θ := U :: Γ.map (rename Fin.succ)
  let N := number a.succ
  have k := Strong.bind Γ U
  have t : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have c : Parts (N :: Θ) 0 a.succ v.succ :=
    ⟨AddSeed.pad (t.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (t.right sm) (by decide)⟩
  have b := use (Force.comp k (Force.addContext Θ N)) 0 c
  exact hdr.exE (p:=U) (q:=.bot) (b.inlineProof (MP.numMap k na))
    (Strong.room ((short ..).trans (by decide))) (of_decide_eq_true rfl)

theorem openFields (e : Force.extend f seeded Γ)
    (parent : Parts Γ t y (f 10)) (top : Parts Γ s w (f 4)) (child : Parts Γ j r s)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ c u d b p,
      Fields Δ (g (f 6)) (g (f 4)) c (g (f 10)) (g t) (g y) u d (g j) b
        (g r) (g s) p (g w) → Pf Δ .bot (2^242)) : Pf Γ .bot (2^242+2^231) := by
  have hd := Strong.carry e decoderHeader
  rw [indexMap] at hd
  refine pad (withHeader (h:=2^242+1000) hd (MP.numMap e rootNum) ?_) (by decide)
  intro m Δ g k c header
  refine pad (withParts (h:=2^242+500) (Force.comp e k) (parent.map k).right ?_) (by decide)
  intro l Θ i a u d body
  have j₀ := Force.comp k a
  refine pad (withParts (h:=2^242) (Force.comp e j₀) (child.map j₀).right ?_) (by decide)
  intro p Ω b q x z inner
  have all := Force.comp j₀ q
  exact use all (b (i c)) (b u) (b d) x z ⟨header.map (Force.comp a q),
    parent.map all,body.map q,child.map all,inner,top.map all⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderChecks
section


/-! # Register comparisons in the unary rejection test

The header and the payload share the same assignment of the eight
witness registers. In the generalisation branch the tag demands a
universal quantifier in the conclusion.
-/
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower.MatrixEval (E P)
open Q5Bounds.Q5.Lower.MatrixEval.Coding (pair)

def header : P :=
  .eq (.var 6) (pair (E.var 9) (pair (E.var 10) (pair (E.var 11) (.var 12))))

def child : E := pair (pair (E.var 13) (pair (E.var 14) (.var 15))) (.var 16)

def premise : P := .eq (.var 8) child

def universal : P := .eq (.var 10) (.lit 9)

def required : P :=
  .both (.eq (.var 13) (.bin .add (.var 9) (.lit 1)))
    (.both (.imp (Trail.Loaded.tag 29) (.both universal (.eq (.var 11) (.var 14))))
      (.imp (Trail.Loaded.tag 30) (.eq (.var 10) (.var 14))))

def direct : P :=
  .both premise (.both (.either (Trail.Loaded.tag 29) (Trail.Loaded.tag 30)) (.neg required))

def substitution : P :=
  let v := pair (E.var 17) (.var 18)
  .both (Trail.Loaded.tag 31) (.ex 17 (.ex 18 (.both (.eq (.var 8) (pair v child))
    (.neg (.both (.eq (.var 10) (.var 14))
      (.both (.imp (.eq (.var 13) (.lit 0)) (.eq v (.lit 0)))
        (.imp (.lt (.lit 0) (.var 13)) (.eq (.var 17) (.lit 1)))))))))

def checks : P := .both header (.either direct substitution)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAssemble
section



/-! # A failed universal tag gives a unary rejection

In the direct branch, generalisation implies that the outermost
constructor is universal. Refuting that single comparison suffices
regardless of the two context lengths or the inner constructor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval.RejectPath (badUnary)
open GraphKit (depth depth_and)
open Strong (Pf ap extra get)
open Trail (Fits Stage)

variable {n d : Nat} {Γ : List (HF.Formula n)}

theorem unaryShape : badUnary = eight checks := rfl

private theorem refute {a b u p q : HF.Formula n}
    (tag : Fits Γ a d) (bad : Fits Γ (b.imp .bot) d) :
    Fits Γ ((andF p (andF (a.imp (andF b u)) q)).imp .bot) (max 48 d+28) := by
  intro s
  let t := a.imp (andF b u)
  let w := andF t q
  let z := andF p w
  have size : price z ≤ Strong.K ∧ price w ≤ Strong.K ∧ price (andF b u) ≤ Strong.K ∧
      price (z.imp .bot) ≤ Strong.K ∧ depth a ≤ 2^245 ∧ depth (b.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,z,w,t,depth,depth_and] at s ⊢
    omega
  obtain ⟨hz,hw,hu,hb,ht,hf⟩ := size
  have h : Pf (z :: Γ) z 0 := get List.mem_cons_self
  have g := (h.right hz).left hw
  have c := (ap g (extra z (tag ht))).left hu
  have k := ap (extra z (bad hf)) c
  exact k.impI.enlarge (max_le le_rfl hb) (by omega)

theorem compare {f : Fin 18 → Fin n}
    (a : Fits Γ (stage.view f header) (2^237))
    (b : Fits Γ (stage.view f premise) (2^237))
    (t : Fits Γ (stage.view f (Trail.Loaded.tag 29)) (2^237))
    (r : Fits Γ ((stage.view f (.eq (.var 10) (.lit 9))).imp .bot) (2^237)) :
    Fits Γ (stage.view f checks) (2^238) := by
  have no : Fits Γ (stage.view f (.neg required)) (max 48 (2^237)+28) :=
    refute (p:=stage.view f (.eq (.var 13) (.bin .add (.var 9) (.lit 1))))
      (u:=stage.view f (.eq (.var 11) (.var 14)))
      (q:=stage.view f (.imp (Trail.Loaded.tag 30) (.eq (.var 10) (.var 14)))) t r
  have branch := Stage.both b (Stage.both (Stage.left (Trail.Loaded.tag 30) t) no)
  exact (Stage.both a (Stage.left substitution branch)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAssemble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderPositive
section




/-! # Positive comparisons at the eight-register binder stage

Both pair trees have height three. The header associates to the right.
The premise instead takes its last register as the outer right child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail (Fits)
open Calc (Tree)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v c a t y u d j b r s p w : Fin n}

theorem positive (A : Base Γ) (nh : Pf Γ (number h) 0) (nv : Pf Γ (number v) 0)
    (z : Fields Γ h v c a t y u d j b r s p w) :
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w) header) (2^237) ∧
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w) premise) (2^237) := by
  let f := slots L Z X l D M i h k v c t u d j b p w
  constructor
  · have cert : Tree Γ stage.slots f stage.reg
        (.bin .pair (.var 9) (.bin .pair (.var 10) (.bin .pair (.var 11) (.var 12)))) h 3 :=
      .node (pad nh (by decide)) z.header.eq
        (.reg ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad z.header.left (by decide)))
        (.node (pad z.header.right (by decide)) z.outer.eq
          (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad z.outer.left (by decide)))
          (.node (pad z.outer.right (by decide)) z.body.eq
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad z.body.left (by decide)))
            (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (pad z.body.right (by decide)))))
    exact (Tree.checkVar (t:=stage) (j:=6) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩
      (pad nh (by decide)) cert (by decide)).pad (by decide)
  · have cert : Tree Γ stage.slots f stage.reg
        (.bin .pair (.bin .pair (.var 13) (.bin .pair (.var 14) (.var 15))) (.var 16)) v 3 :=
      .node (pad nv (by decide)) z.payload.eq
        (.node (pad z.payload.left (by decide)) z.child.eq
          (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad z.child.left (by decide)))
          (.node (pad z.child.right (by decide)) z.inner.eq
            (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad z.inner.left (by decide)))
            (.reg ⟨.there (.here),rfl,rfl⟩ (pad z.inner.right (by decide)))))
        (.reg ⟨.here,rfl,rfl⟩ (pad z.payload.right (by decide)))
    exact (Tree.checkVar (t:=stage) (j:=8) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (pad nv (by decide)) cert (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderReject
section






/-! # Reading the universal constructor from an accepted generalisation

A formula with a different head would give all eight witnesses of
the unary failure test. The scanner supplies a common bound for the
two trees and excludes that report at this very proof index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval.RejectPath (badUnary)
open MP.Witness.Reach (Base)
open Strong (Pf get carry pad)
open Trail (Fits)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth)
open private Line.rename_num from Hub.ClassCost
open private unaryLocal from Hub.CodeRowFlagCompare

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v c a t y u d j b r s p w r₀ r₁ : Fin n}

theorem localFailure (A : Base Γ) (B : Bounded Γ L X i h k v)
    (data : LineData Γ X r₀ r₁ i h k v) (z : Fields Γ h v c a t y u d j b r s p w)
    (tag : Pf Γ (numeralF k 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Pf Γ (bad badUnary L Z X l D M i h k v) (2^239) := by
  let σ := pack v k h i M D l L Z X
  let τ := slots L Z X l D M i h k v c t u d j b p w
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have sizes := z.limits A B.nl (AddSeed.pad data.head (by decide))
    (AddSeed.pad data.payload (by decide)) B.head B.payload
  have a := positive (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i) (k:=k)
    A data.head data.payload z
  have b := labels (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i) (h:=h) (v:=v)
    (c:=c) (u:=u) (d:=d) (j:=j) (b:=b) (p:=p) (w:=w) A data.label tag no
  have out := compare (f:=τ) a.1 a.2 b.1 b.2
  have test : Fits Γ (bad badUnary L Z X l D M i h k v) (2^239) := by
    rw [unaryShape]
    exact (eightAt (q:=checks) lim sizes out).pad (by decide)
  apply test
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have small := unaryLocal
  unfold Trail.Local at small
  exact (ready.bound σ badUnary).trans (by omega)

variable {f : Fin 17 → Fin n}

theorem conflict (scan : Shared) (e : Force.extend f seeded Γ)
    (z : Fields Γ (f 6) (f 4) c (f 10) t y u d j b r s p w)
    (tag : Pf Γ (numeralF (f 5) 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Pf Γ .bot (2^242) := by
  refine contradictUnary scan e ?_
  intro m Δ g k L Z l D M b data
  have a := carry k tag
  have v := carry k no
  rw [Line.rename_num] at a
  rw [rename,Line.rename_num,rename] at v
  exact localFailure (lookupBase.map (Force.comp e k)) b data (z.map k) a v

theorem tagOfChild (scan : Shared) (e : Force.extend f seeded Γ)
    (parent : Parts Γ t y (f 10)) (top : Parts Γ s w (f 4)) (child : Parts Γ j r s)
    (tag : Pf Γ (numeralF (f 5) 29) (2^224)) :
    Pf Γ (numeralF t 9) (2^242+2^232) := by
  let T := numeralF (f 5) 29
  let R := (numeralF t 9).imp .bot
  have extra := Force.comp (Force.addContext Γ T) (Force.addContext (T::Γ) R)
  have bad : Pf (R::T::Γ) .bot (2^242+2^231) := by
    refine openFields (Force.comp e extra) (parent.map extra) (top.map extra) (child.map extra) ?_
    intro m Δ g i c u d b p z
    have ta : Pf (R::T::Γ) T 0 := get (.tail _ List.mem_cons_self)
    have no : Pf (R::T::Γ) R 0 := get List.mem_cons_self
    have h := carry i ta
    have v := carry i no
    unfold T at h
    unfold R at v
    rw [Line.rename_num] at h
    rw [rename,Line.rename_num,rename] at v
    exact conflict scan (Force.comp (Force.comp e extra) i) z h v
  have yes : Pf (T::Γ) (numeralF t 9) (2^242+2^231+10) := by
    apply bad.impI.classical.enlarge _ (by decide)
    have sm := Recognize.numeralSize (show 9 ≤ 30 by decide) t
    simp only [R,price,depth,Strong.K]
    omega
  exact pad (yes.inlineProof tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderReject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
section







/-! # Reading the parent of a generalisation

The child formula before generalisation and the body after generalisation
can have different codes. At an extended stack, the syntax calculation
supplies a live assignment for the old code and an implication to the new
reading. Only that calculation depends on the substitution algorithm.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry fit room)
open MP (sat satMap satDepth)
open MP.Witness (fork into parts)
open Prepared (shiftSlots)
open Recognize (site)
open Row.Rejection (decoderGround rootNum liveAssignment)
open HistoryAgreement.Graph (Ground formulaViewDepth)
open private Line.rename_and Line.rename_ex Line.rename_num from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D V a b y x z : Fin n}

def every (U D V b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 V.succ) (sat U.succ D.succ b.succ 0))

def reassign (U D V b y z : Fin n) :=
  ex (andF (.mem 0 V.succ) ((sat U.succ D.succ b.succ 0).imp
    (sat U.succ D.succ y.succ z.succ)))

theorem everyMap (f : Fin n → Fin m) (U D V b : Fin n) :
    rename f (every U D V b) = every (f U) (f D) (f V) (f b) := by
  rw [every,rename,rename,rename,satMap]
  rfl

theorem useAssignment (p : Pf Γ (every U D V b) 0)
    (q : Pf Γ (reassign U D V b y z) (2^241)) :
    Pf Γ (sat U D y z) (2^241 + 48) := by
  let R := andF (HF.Formula.mem 0 V.succ) ((sat U.succ D.succ b.succ 0).imp
    (sat U.succ D.succ y.succ z.succ))
  have sr : depth R ≤ 500 := by
    simp only [R,depth_and,depth,satDepth]
    decide
  have w : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have h := Strong.raise R p
  rw [everyMap] at h
  have se : price (every U.succ D.succ V.succ b.succ) ≤ Strong.K := by
    apply fit
    simp only [every,depth,satDepth]
    decide
  have g := (h.allE 0).enlarge (max_le le_rfl se) le_rfl
  rw [rename,rename,satMap] at g
  have c := fit (sr.trans (by decide))
  change Pf Γ (sat U D y z) (max (2^241) 100 + 48)
  refine q.exE (p:=R) (q:=sat U D y z) ?_ (room (by rw [depth_ex]; omega))
    (room (by rw [satDepth]; decide))
  rw [satMap]
  exact pad (ap (w.right c) (ap g (w.left c))) (by decide)

/-- The universal binder is interpreted by the satisfaction equation
in the current row. No external satisfaction oracle occurs here. -/
theorem parent (A : MP.Witness.Reach.Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (live : Pf Γ (.mem x U) 8192)
    {t : Fin n} (nt : Pf Γ (number t) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 9) (2^242+2^232)) (pair : Pf Γ (pairF t y a) 48)
    (w : Pf Γ (Rejection.onStacks U D y x) (2^241 + 9048)) :
    Pf Γ (sat U D a x) (2^242 + 2^241 + 2^233) := by
  let T := numeralF t 9
  let P := pairF t y a
  let i := Force.comp (Force.addContext Γ T) (Force.addContext (T :: Γ) P)
  have h := Rejection.tagNine (t:=t) (y:=y) (a:=a) (A.map i) D
    (extra P (extra T nt)) (extra P (extra T ny))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have e := Rejection.introduceAll h.1 h.2 (extra P (extra T w))
  have s := Rejection.universalView live ((e.inlineProof (extra T pair)).inlineProof tag)
  have g := G.formulaEquation na D x
  have r := formulaViewDepth U D a x
  have c : price (DecoderLookup.iffF (sat U D a x)
      (HistoryAgreement.Graph.formulaView U D a x)) ≤ Strong.K :=
    fit (by rw [DecoderLookup.iffDepth,satDepth]; omega)
  exact pad (ap (g.right c) s) (by decide)

/-- The assignment test at an actual stack extension. Both formula codes
are explicit. In particular the test does not identify them. -/
def Aligned (Γ : List (HF.Formula n)) (U D V b y x : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
    Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 → Pf Δ (.mem τ (f U)) 8192 →
    Pf Δ (reassign (f U) (f D) (f V) (f b) (f y) τ) (2^241)

theorem fromAligned (G : Ground Γ U) (live : Pf Γ (.mem x U) 8192)
    (allOld : Pf Γ (every U D V b) 0) (s : Aligned Γ U D V b y x) :
    Pf Γ (Rejection.onStacks U D y x) (2^241 + 9048) := by
  refine Rejection.vary (d:=2^241+48) G live ?_
  intro m Δ f e h τ uh ord here
  have old := carry e allOld
  rw [everyMap] at old
  exact useAssignment old (s e h τ uh ord here)

namespace Generalization

abbrev loc : Fin 17 → Fin 21 := shifted id
abbrev hypotheses := atAll loc 0 :: opened (initial 2) 4
abbrev parsed := fork hypotheses (loc 10)
abbrev packet : Fin 17 → Fin 23 := shiftSlots 21 2 ∘ loc

/-- The remaining substitution calculation relates the syntactic premise
in slot 2 to the decoded body of the quantified formula in slot 0. -/
def Checked : Prop :=
  Aligned parsed (packet (site 2)) (packet (site 3)) (packet 8) 2 0 (packet 9)

private theorem toRow : Force.extend loc Rejection.seeded hypotheses := by
  have u : Force.extend id Rejection.seeded (initial 2) := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  have e := Force.comp (Force.comp u (into (initial 2) 4))
    (into (fork (initial 2) 4) 1)
  have g := Force.comp e (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  exact g

/-- Read the head of the formula at tag 29 using the same rejection
scanner as for the implication branch. -/
theorem decodedTag (scan : Rejection.Probe.Shared) :
    Pf parsed (numeralF 1 9) (2^242+2^232) := by
  have first := into (initial 2) 4
  have second := into (fork (initial 2) 4) 1
  have ex := Force.addContext (opened (initial 2) 4) (atAll loc 0)
  have h := Force.comp ex (into hypotheses (loc 10))
  have e : Force.extend packet Rejection.seeded parsed := Force.comp toRow (into hypotheses (loc 10))
  have t := carry (Force.comp first (Force.comp second h)) Rejection.tagAt29
  rw [Line.rename_num] at t
  exact Rejection.Probe.Binder.tagOfChild scan e
    (Rejection.Probe.Parts.atFork hypotheses (loc 10))
    ((Rejection.Probe.Parts.atFork (initial 2) 4).map (Force.comp second h))
    ((Rejection.Probe.Parts.atFork (fork (initial 2) 4) 1).map h) t

private theorem antecedent :
    Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
  have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
  rw [atAll,Children.answer,MP.satAt] at h
  exact h

open Rejection.Probe (Tester)

/-- Install the comparison law outside the variation over new stack heads.
The proof of the scanner is paid once, even for a comparison that uses the
head to choose its target index. -/
def UnderTest : Prop :=
  ∀ Δ, Force.extend id parsed Δ →
    Tester MatrixEval.RejectPath.Unary.bad Δ packet →
    Aligned Δ (packet (site 2)) (packet (site 3)) (packet 8) 2 0 (packet 9)

private theorem liftHere {Δ : List (HF.Formula 23)} {p : HF.Formula 23} {d : Nat}
    (e : Force.extend id parsed Δ) (h : Pf parsed p d) : Pf Δ p d := by
  have l := carry e h
  rw [renameId] at l
  exact l

theorem UnderTest.read (s : UnderTest) (scan : Rejection.Probe.Shared) :
    FromAll (opened (initial 2) 4) (shifted id) 0 := by
  have j := into hypotheses (loc 10)
  have i : Force.extend packet Rejection.seeded parsed := Force.comp toRow j
  have live := carry i liveAssignment
  have g := decoderGround.map i
  have old := carry j antecedent
  rw [everyMap] at old
  obtain ⟨nt,ny,p⟩ := parts hypotheses (loc 10)
  have r := Rejection.lookupSplitAt toRow (MP.numMap toRow rootNum)
  let a := loc 10
  let u := DecoderArithmetic.components (1 : Fin 23) 0 (shiftSlots 21 2 a)
  have split : Pf hypotheses (Prepared.telescope 21 2 u) (2^226) := r
  have c : Pf parsed (rename (shiftSlots 21 2) (conclusion loc)) (2^242 + 2^241 + 2^233 + 3) := by
    rw [conclusion,renameAnswer,Children.answer,MP.satAt]
    refine Rejection.Probe.TestLaw.withUnary (d:=2^242 + 2^241 + 2^233)
      (q:=sat (packet (site 2)) (packet (site 3)) (packet 10) (packet 9))
      i (by rw [satDepth]; decide) ?_
    intro Δ e test
    have w := fromAligned (g.map e) (liftHere e live) (liftHere e old) (s Δ e test)
    exact parent (Rejection.lookupBase.map (Force.comp i e)) (g.map e)
      (liftHere e (MP.numMap i rootNum)) (liftHere e live)
      (pad (liftHere e nt) (by decide)) (pad (liftHere e ny) (by decide))
      (liftHere e (decodedTag scan)) (liftHere e p) w
  have sz : price (Prepared.telescope 21 2 u) + 64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit a) + 64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock split c sz
    (room ((Children.answerDepth ..).trans (by decide)))) (by decide)

theorem Checked.read (s : Checked) (scan : Rejection.Probe.Shared) :
    FromAll (opened (initial 2) 4) (shifted id) 0 := by
  refine UnderTest.read ?_ scan
  intro Δ e _ m Φ f i
  exact s (Force.comp e i)

end Generalization

structure Transfers : Prop where
  generalize : Generalization.UnderTest
  weaken : FromAll (opened (initial 1) 4) (shifted id) 0
  substitute : FromAll (opened substitution 0) (shifted subMap) 0

theorem Transfers.tests (a : Transfers) (scan : Rejection.Probe.Shared) : Test 2 ∧ Test 1 ∧ Test 0 := by
  have live (tag : Fin 17) : Pf (initial tag) (.mem 9 8) 96 :=
    inheritRow tag (Recognize.anchor Ξ).assigned
  have sub : Pf substitution (.mem (subMap 9) (subMap 8)) 96 :=
    carry (into (initial 0) 4) (live 0)
  apply Assignments.tests _ MP.Witness.Reach.pull
  exact ⟨(Generalization.UnderTest.read a.generalize scan).select (openLive (ρ:=id) (live 2) 4),
    a.weaken.select (openLive (ρ:=id) (live 1) 4),
    a.substitute.select (openLive (ρ:=subMap) sub 0)⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
