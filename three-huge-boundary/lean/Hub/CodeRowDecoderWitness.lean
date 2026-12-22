import Hub.CodeRowGateRejectKey
import Hub.CodeRowTheory
import Hub.CodeRowMPTagInjective
import Hub.CodeRowFlagCompare
import Hub.CodeComposeCut
import Hub.CodeRowLogicOpen
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderWitness
section



/-! # Choosing the child before quantifying over stacks

The formula code y is the same at every new argument and stack.
It is introduced as an existential witness outside both binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth)
open Strong (Pf pad fit)
open DecoderArithmetic (Build done)
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (decoder)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {U D a x y : Fin n}

def onStacks (U D y x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ 0)
      (MP.sat U.succ.succ D.succ.succ y.succ.succ 0))))

theorem onStacksMap (ρ : Fin n → Fin m) (U D y x : Fin n) :
    rename ρ (onStacks U D y x) = onStacks (ρ U) (ρ D) (ρ y) (ρ x) := by
  simp only [onStacks,rename,MP.satMap,Order.renameOrdered]
  rfl

theorem onStacksSize (U D y x : Fin n) : depth (onStacks U D y x) ≤ 500 := by
  simp only [onStacks,MP.satDepth,DecoderLookup.orderedDepth,depth]
  decide +kernel

theorem introduceAll (below : Pf Γ (.mem y a) (2^228))
    (tag : Pf Γ (rename (three D a y) decoder.all) (2^228))
    (body : Pf Γ (onStacks U D y x) d) :
    Pf Γ (allCase U D a x) (max d (2^228)+100) := by
  have b : Build Γ (allCase U D a x) Strong.K (max (max (2^228) (2^228)+24) d+24+12) := by
    change Build Γ (ex (andF (andF (.mem 0 a.succ)
      (rename (three D.succ a.succ 0) decoder.all))
      (onStacks U.succ D.succ 0 x.succ))) _ _
    apply Build.one y
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,onStacksMap]
    exact ((done below).and (done tag)).and (done body)
  exact pad (b (fit ((allCaseSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro
section





/-! # Introducing negation and the true constant in a verifier row

For negation the strictly positive tag gives the strict child bound.
The true constant has tag one, tested both by the atomic guard and
by the value test. It has no strict-child premise.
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

open private Rejection.smallerTagged from Hub.CodeRowGateRejectKey
open private Rejection.guarded Rejection.skip Rejection.select
  from Hub.CodeRowGateRejectKey
open DecoderArithmetic (Build done)

theorem baseContext (A : Base Γ) (G : Ground Γ U) : MP.Context Γ U :=
  ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
    fun p hp => A.closed p (.tail _ hp)⟩

theorem belowTagged (A : Base Γ) (j : Nat) (hj : j+1 ≤ 30)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t (j+1)) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (.mem x a) (2^228) := by
  let N := number x
  let T := numeralF t (j+1)
  let R := pairF t x a
  let i := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) T)
    (Force.addContext (T :: N :: Γ) R))
  have h := Rejection.smallerTagged (t:=t) (a:=a) (y:=x) hj (A.map i)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u := h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((u.inlineProof (extra T (extra N outer))).inlineProof (extra N tag)).inlineProof nx)
    (by decide)

theorem taggedAt (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (tagged k a x) 36 := by
  have p : Build Γ (tagged k a x) K 36 := by
    apply Build.one (d:=24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done tag).and (done outer)
  exact p (fit ((MP.Tag.tagSize hk a x).trans (by decide)))

def notCase (U D a σ : Fin n) :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.neg))
    ((sat U.succ D.succ 0 σ.succ).imp .bot))

theorem negInto (A : Base Γ) (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 4) 0)
    (outer : Pf Γ (pairF t x a) 0) (body : Pf Γ ((sat U D x σ).imp .bot) 0) :
    Pf Γ (formulaView U D a σ) (2^229) := by
  have b := belowTagged A 3 (by decide) nx tag outer
  have h : Pf Γ (rename (three D a x) decoder.neg) 36 := by
    change Pf Γ (rename (three D a x) (unaryF 4)) 36
    rw [MP.Tag.unaryEq]
    exact taggedAt (by decide) tag outer
  have w : Build Γ (notCase U D a σ) K (max (max (2^228) 36+24) 0+24+12) := by
    unfold notCase
    apply Build.one x
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,
      rename,satMap,rename]
    exact ((done b).and (done h)).and (done body)
  have r : depth (notCase U D a σ) ≤ 500 := by
    simp only [notCase,depth_ex,depth_and,depth_rename,depth,satDepth]
    decide +kernel
  have u : Pf Γ (notCase U D a σ) (2^228+72) := pad (w (fit (r.trans (by decide)))) (by decide)
  refine pad (Rejection.guarded (d:=2^228+72+16+16) live ?_ (formulaViewDepth U D a σ))
    (by decide)
  exact Rejection.skip (Rejection.select u)

theorem trueInto (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 1) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (formulaView U D a σ) 10000 := by
  have w : Build Γ (tagF 1 a) K 548 := by
    apply Build.one x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair]
    exact (done nx).and (done (taggedAt (by decide) tag outer))
  have r : Pf Γ (tagF 1 a) 548 := w (fit (by
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    have := MP.Tag.tagSize (k:=1) (by decide) a.succ 0
    omega))
  have atom : Pf Γ (rename (two D a) decoder.atomic) 580 := by
    change Pf Γ (rename (two D a) (orF (tagF 0 1) (orF (tagF 1 1)
      (orF (tagF 2 1) (tagF 3 1))))) _
    have h : depth (rename (two D a) (orF (tagF 0 1) (orF (tagF 1 1)
      (orF (tagF 2 1) (tagF 3 1))))) ≤ 500 := by rw [depth_rename]; decide +kernel
    simp only [Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.skip (Rejection.select r) h
  have val : Pf Γ (rename (Decoder.four U D a σ) decoder.value) 564 := by
    have h : depth (rename (Decoder.four U D a σ) decoder.value) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.select r h
  have both := atom.andI val (fit (by rw [depth_and,depth_rename,depth_rename]; decide +kernel))
  refine pad (Rejection.guarded (d:=620) live ?_ (formulaViewDepth U D a σ)) (by decide)
  exact Rejection.select both

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryPivot
section


/-! # Exposing the actual argument of a unary branch

The body may mention the child code under further quantifiers, as in
the two stack clauses. Equality transport is performed on the entire
four-parameter formula, leaving bound argument slots untouched.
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

open MP.Tag (mapPair cancel openTag)
open private MP.parts from Hub.CodeRowMPContext

theorem oneChild (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0)
    (hk : k ≤ 28) (r : Pf Γ (rename (three D a j) (unaryF k)) 48) :
    Pf Γ (.eq j x) (2^225) := by
  rw [MP.Tag.unaryEq] at r
  refine pad (openTag (p:=.eq j x) (e:=2^224+8) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h i _ v
  exact (cancel MP.Tag.Shell.injective (C.map h) v (mapPair h outer)).2

theorem moveChild (C : MP.Context Γ U) (h : Pf Γ (.eq j x) (2^225))
    (P : HF.Formula 4) (small : depth P ≤ 500)
    (p : Pf Γ (rename (Decoder.four U D j σ) P) 24) :
    Pf Γ (rename (Decoder.four U D x σ) P) (2^225+6200) := by
  have E := C.env
  have self (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have e : Order.AtRank.Agree K Γ (Decoder.four U D j σ) (Decoder.four U D x σ) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨self U,self U⟩
    · exact ⟨self D,self D⟩
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) E h⟩
    · exact ⟨self σ,self σ⟩
  have q := Order.AtRank.congr E P (by unfold K; omega) _ _ e (by decide)
  exact pad (ap q p) (by omega)

theorem matchOne (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0) (hk : k ≤ 28)
    (P : HF.Formula 4) (small : depth P ≤ 500) (D j σ : Fin n) :
    Move Γ (andF (andF (.mem j a) (rename (three D a j) (unaryF k)))
      (rename (Decoder.four U D j σ) P)) (rename (Decoder.four U D x σ) P) (2^225+6400) := by
  intro h w
  let F := andF (andF (.mem j a) (rename (three D a j) (unaryF k)))
    (rename (Decoder.four U D j σ) P)
  obtain ⟨b,s,size,_⟩ := MP.parts (get (Γ:=F :: Γ) (d:=0) List.mem_cons_self) h
  have B := C.map (Force.addContext Γ F)
  have eq := oneChild (D:=D) (j:=j) B (extra F outer) hk (MP.parts b size).2.1
  exact pad (Recognize.close h w (moveChild B eq P small s)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryPivot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryMatch
section



/-! # Matching the unique child of a negation and excluding truth at tag zero

Negation has one child. Its tag check stores precisely the outer pairing
equation, so cancellation recovers that child directly. A false constant
can pass the atomic guard but none of the three alternatives of the
atomic value test.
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

open private MP.parts from Hub.CodeRowMPContext

theorem negMatch (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0) {j σ : Fin n} :
    Move Γ (andF (andF (.mem j a) (rename (three D a j) decoder.neg))
      ((sat U D j σ).imp .bot)) ((sat U D x σ).imp .bot) (2^225+6400) := by
  have b := matchOne (k:=4) C outer (by decide) ((sat 0 1 2 3).imp .bot)
    (by rw [depth,satDepth,depth]; decide) D j σ
  rw [rename,satMap,rename,rename,satMap,rename] at b
  exact b

private theorem falseTail (L : Label Γ U a 0) (r : HF.Formula n) :
    Move Γ (andF (orF (tagF 2 a) (tagF 3 a)) r) .bot (2^225) := by
  intro h w
  let P := andF (orF (tagF 2 a) (tagF 3 a)) r
  obtain ⟨c,_,size,_⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  have i := Move.split (L.single 2 (by decide) (by decide)) (L.single 3 (by decide) (by decide))
  exact pad (Recognize.close h w (ap (extra P (i size w)) c)) (by decide)

theorem falseAtom (L : Label Γ U a 0) :
    Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) .bot (2^225+5000) := by
  intro h w
  let P := andF (rename (two D a) decoder.atomic) (rename (Decoder.four U D a σ) decoder.value)
  obtain ⟨_,v,_,size⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  have i := Move.split (L.single 1 (by decide) (by decide)) (falseTail L
    (rename (Decoder.four U D a σ) (entry 1 2 3)))
  simp only [decoder,Line.rename_or,Line.rename_and,tagF,Line.rename_ex,
    Line.rename_number,tagged,Line.rename_num,Line.rename_pair] at v size
  exact pad (Recognize.close h w (ap (extra P (i size w)) v)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveLaw
section



/-! # Recovering a propositional equation from a decoder branch

Use the decoder equation once in each direction. The elimination
assumption is a deduction under the view. The introduction assumption
is allowed to use the desired propositional result as a hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Strong (Pf get pad extra ap fit)
open MP (sat satDepth Move)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a σ : Fin n} {p : HF.Formula n}

theorem lawOfViewShort (G : Ground Γ U) (na : Pf Γ (number a) 512) (small : depth p ≤ 810)
    (out : Move Γ (formulaView U D a σ) p (2^226))
    (into : Pf (p :: Γ) (formulaView U D a σ) (2^232+1024)) :
    Pf Γ (law (sat U D a σ) p) (2^232+2048) := by
  let s := sat U D a σ
  have e := G.formulaEquation na D σ
  have b := formulaViewDepth U D a σ
  have c : depth s ≤ 800 := by rw [satDepth]; decide
  have r : price (DecoderLookup.iffF s (formulaView U D a σ)) ≤ Strong.K :=
    fit (by rw [DecoderLookup.iffDepth];omega)
  have t := out (by omega) (by omega)
  have l := ap (extra s t) (ap (extra s (e.left r)) (get (d:=0) List.mem_cons_self))
  have u := ap (extra p (e.right r)) into
  exact pad ((Recognize.close (c.trans (by decide)) (by omega) l).andI
    (Recognize.close (by omega) (c.trans (by decide)) u)
    (fit ((lawSize c small).trans (by decide)))) (by decide)

theorem lawOfView (G : Ground Γ U) (na : Pf Γ (number a) 512) (small : depth p ≤ 810)
    (out : Move Γ (formulaView U D a σ) p (2^226))
    (into : Pf (p :: Γ) (formulaView U D a σ) (2^232+1024)) :
    Pf Γ (law (sat U D a σ) p) (2^233) :=
  pad (lawOfViewShort G na small out into) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead
section




/-! # Truth equations for negation and the two nullary gates

All three cases use the actual satisfaction histories. The zero and
negation cases rule out the same six alternatives in the parser.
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

open Propositional (law signed)

/-- At labels ≤ 4, a true formula can only be an atom or a negation. -/
theorem nonbinary (L : Label Γ U a k) (small : k ≤ 4)
    (atom : Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) q d)
    (unary : Move Γ (notCase U D a σ) q e)
    (bounds : max d e ≤ 2^225+10000) : Move Γ (formulaView U D a σ) q (2^226) := by
  rw [formulaView]
  refine selectMoves (dc:=2^225+120) (dd:=2^225+120) (de:=2^225+120)
    (df:=2^225+120) (dg:=2^225+66) (dh:=2^225+66) atom unary ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by omega)))
  · exact Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by omega)))
  · exact Move.eliminate (L.fresh.oneCase 9 (by decide) (by omega))
  · exact Move.eliminate (L.fresh.oneCase 10 (by decide) (by omega))
  · omega

theorem fromNeg (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 4) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) ((sat U D x σ).imp .bot) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  refine nonbinary (e:=2^225+6400+54) L (by decide) (L.atomCase (by decide)) ?_ ?_
  · unfold notCase
    apply Move.eliminate
    rw [rename,satMap,rename]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    exact negMatch (C.map h) (MP.Tag.mapPair h outer)
  · decide

theorem fromFalse (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 0) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) .bot (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  refine nonbinary (e:=2^225+12+54) L (by decide) (falseAtom L) ?_ ?_
  · unfold notCase
    exact Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide))
  · decide

theorem negShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 4) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) ((sat U D x σ).imp .bot)) (2^232+2048) := by
  let Q := (sat U D x σ).imp .bot
  refine lawOfViewShort G na (by rw [depth,satDepth,depth]; decide)
    (fromNeg (baseContext A G) tag outer) ?_
  exact pad (negInto (D:=D) (A.map (Force.addContext Γ Q)) (extra Q live)
    (extra Q nx) (extra Q tag) (extra Q outer) (get List.mem_cons_self)) (by decide)

theorem neg (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 4) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) ((sat U D x σ).imp .bot)) (2^233) :=
  pad (negShort A G live na _nt nx tag outer) (by decide)

theorem constantShort (v : Bool) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t (if v then 1 else 0)) 0) (outer : Pf Γ (pairF t x a) 0)
    (_zero : Pf Γ (numeralF x 0) 0) :
    Pf Γ (signed v (sat U D a σ)) (2^232+2048) := by
  have h := formulaViewDepth U D a σ
  have s : price (DecoderLookup.iffF (sat U D a σ) (formulaView U D a σ)) ≤ K :=
    fit (by rw [DecoderLookup.iffDepth,satDepth]; omega)
  have eq := G.formulaEquation na D σ
  cases v with
  | true => exact pad (ap (eq.right s) (trueInto live nx tag outer)) (by decide)
  | false =>
    let P := sat U D a σ
    have f := fromFalse (D:=D) (σ:=σ) (baseContext A G) tag outer
      ((formulaViewDepth ..).trans (by decide)) (of_decide_eq_true rfl)
    have bad := ap (extra P f) (ap (extra P (eq.left s)) (get (d:=0) List.mem_cons_self))
    exact pad (Recognize.close ((satDepth ..).le.trans (by decide))
      (of_decide_eq_true rfl) bad) (by decide)

theorem constant (v : Bool) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t (if v then 1 else 0)) 0) (outer : Pf Γ (pairF t x a) 0)
    (_zero : Pf Γ (numeralF x 0) 0) :
    Pf Γ (signed v (sat U D a σ)) (2^233) :=
  pad (constantShort v A G live na _nt nx tag outer _zero) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAtom
section



/-! # Membership and equality consult the atomic diagram

At either tag, the atomic guard holds. The value clause reduces to
the row stored at the original formula and assignment addresses.
The witness below the tag is the whole payload, even for equality.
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

open private Rejection.skip Rejection.select Rejection.guarded
  from Hub.CodeRowGateRejectKey
open private MP.parts from Hub.CodeRowMPContext
open DecoderArithmetic (Build done)
open Propositional (law)

theorem valueTag (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (tagF k a) 2200 := by
  have nx : Pf Γ (number x) 2048 := by
    let p := pairF t x a
    have r := MP.Strict.rightGuard (x:=t) (y:=x) (z:=a)
      (AddSeed.get (Γ:=p :: Γ) List.mem_cons_self)
    exact (r.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof outer
  have w : Build Γ (tagF k a) K (2048+24+12) := by
    apply Build.one x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair]
    exact (done nx).and (done (taggedAt hk tag outer))
  exact pad (w (fit (by
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    have := MP.Tag.tagSize hk a.succ 0
    omega))) (by decide)

private theorem activeTag (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (orF (tagF 2 a) (tagF 3 a)) 2216 := by
  have w := valueTag (by omega) tag outer
  have h : depth (orF (tagF 2 a) (tagF 3 a)) ≤ 500 := by
    simp only [DecoderLookup.orDepth,tagF,depth_ex,depth_and,DecoderLookup.numberDepth,
      tagged,MP.Tag.size]
    have lo (k : Nat) : depth (numeralF (0 : Fin (n+2)) k) = depth (numeralF (0 : Fin 1) k) := by
      have v := depth_rename (fun _ => (0 : Fin (n+2))) (numeralF (0 : Fin 1) k)
      rw [Line.rename_num] at v
      exact v
    rw [lo 2,lo 3]
    decide +kernel
  rcases hk with rfl|rfl
  · exact Rejection.select w h
  · exact Rejection.skip (fun _ => w) h

theorem atomInto (live : Pf Γ (.mem σ U) 8192)
    (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) (row : Pf Γ (entry D a σ) 0) :
    Pf Γ (formulaView U D a σ) 10000 := by
  have w := activeTag hk tag outer
  have atom : Pf Γ (rename (two D a) decoder.atomic) 2248 := by
    have h : depth (rename (two D a) decoder.atomic) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.skip (Rejection.skip (fun _ => w)) h
  have val : Pf Γ (rename (Decoder.four U D a σ) decoder.value) 2256 := by
    have h : depth (rename (Decoder.four U D a σ) decoder.value) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair,Order.renameEntry] at h ⊢
    refine Rejection.skip ?_ h
    intro hi
    exact w.andI row (fit (hi.trans (by decide)))
  have both := atom.andI val (fit (by rw [depth_and,depth_rename,depth_rename]; decide +kernel))
  refine pad (Rejection.guarded (d:=2296) live ?_ (formulaViewDepth U D a σ)) (by decide)
  exact Rejection.select both

private theorem rowMove (L : Label Γ U a k) (ne : 1 ≠ k) :
    Move Γ (orF (tagF 1 a) (andF (orF (tagF 2 a) (tagF 3 a)) (entry D a σ)))
      (entry D a σ) (2^225) := by
  intro h w
  let F := orF (tagF 1 a) (andF (orF (tagF 2 a) (tagF 3 a)) (entry D a σ))
  have v : Pf (F :: Γ) F 0 := get List.mem_cons_self
  rw [DecoderLookup.orDepth] at h
  have no := L.single 1 (by decide) ne (by omega) (of_decide_eq_true rfl)
  have p := ap v (extra F no)
  exact pad (Recognize.close (by rw [DecoderLookup.orDepth]; omega) w
    (p.right (fit (by omega)))) (by decide)

private theorem atomMove (L : Label Γ U a k) (ne : 1 ≠ k) :
    Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) (entry D a σ) (2^225+5000) := by
  intro h w
  let P := andF (rename (two D a) decoder.atomic) (rename (Decoder.four U D a σ) decoder.value)
  obtain ⟨_,v,_,size⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  simp only [decoder,Line.rename_or,Line.rename_and,tagF,Line.rename_ex,
    Line.rename_number,tagged,Line.rename_num,Line.rename_pair,Order.renameEntry] at v size
  exact pad (Recognize.close h w (ap (extra P (rowMove L ne size w)) v)) (by decide)

theorem atomShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (entry D a σ)) (2^232+2048) := by
  have L := Label.ofPair (baseContext A G) (pad tag (by decide)) (pad outer (by decide)) (by omega)
  refine lawOfViewShort G na (by rw [DecoderLookup.entryDepth]; decide) ?_ ?_
  · refine nonbinary (e:=2^225+12+54) L (by omega) (atomMove L (by omega)) ?_ (by decide)
    unfold notCase
    exact Move.eliminate (L.fresh.oneCase 4 (by decide) (by omega))
  · let R := entry D a σ
    exact pad (atomInto (extra R live) hk (extra R tag) (extra R outer)
      (get List.mem_cons_self)) (by decide)

theorem atom (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (entry D a σ)) (2^233) :=
  pad (atomShort A G live na hk tag outer) (by decide)

variable {r : Fin n}

theorem eqBinary (tag : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) : Pf Γ (MP.Tag.binary 3 a x y) 72 := by
  have b : Build Γ (MP.Tag.binary 3 a x y) K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done inner).and (done (taggedAt (by decide) tag outer))
  have sm := MP.Tag.tagSize (k:=3) (by decide) a.succ 0
  exact b (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost

theorem eqTest (s : Fin 6 → Fin n) (σ v : Fin n)
    (tag : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x x r) 0) : Pf Γ (Quantified.eqTest s a σ x v) 72 := by
  simp only [Quantified.eqTest,Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,
    Line.rename_ex,Line.rename_and,Line.rename_pair,tagged,Line.rename_num]
  exact eqBinary tag outer inner

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase
section





/-! # Instantiating the reflexivity matrix at a term value

Tag 26 reads the same term register twice. One row of the term table
therefore supplies both values in the atomic diagram. The parser
supplies the two pair equations at the actual formula address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_comp Line.rename_and
  from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W a t r x v : Fin n}
  {f : Fin 17 → Fin n}

namespace Refl

def witnesses (f : Fin 17 → Fin n) (x v : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x
    (Fin.cases v (Fin.cases v (f ∘ up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x v : Fin n) :
    witnesses f x v ∘ up 8 = f ∘ up 7 := by
  funext i
  rfl

private theorem eqMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (a σ x v : Fin m) :
    rename ρ (Quantified.eqTest s a σ x v) =
      Quantified.eqTest (ρ ∘ s) (ρ a) (ρ σ) (ρ x) (ρ v) := by
  unfold Quantified.eqTest
  rw [Line.rename_comp]
  apply congrArg (fun g => rename g _)
  refine funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl ?_))))
  exact fun j => congrFun (SetArithmetic.three_map ρ σ a (s 4)) j

private theorem termMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (σ x v : Fin m) :
    rename ρ (Quantified.term s σ x v) =
      Quantified.term (ρ ∘ s) (ρ σ) (ρ x) (ρ v) := rfl

private theorem testMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (a σ x v : Fin m) :
    rename ρ (Quantified.reflTest s a σ x v) =
      Quantified.reflTest (ρ ∘ s) (ρ a) (ρ σ) (ρ x) (ρ v) := by
  simp only [Quantified.reflTest,Line.rename_and,Line.rename_number,rename,
    Order.renameEntry,Children.answer,Line.rename_comp,Decoder.four_map,termMap,eqMap]
  rfl

theorem matrixMap (f : Fin 17 → Fin n) (x v : Fin n) :
    rename (witnesses f x v) (Quantified.matrix 6) =
      Quantified.reflTest (f ∘ site) (f 10) (f 9) x v := by
  rw [Quantified.matrix,testMap]
  have h : witnesses f x v ∘ Quantified.ambient = f ∘ site := by
    funext i
    rfl
  rw [h]
  rfl

theorem parse (h : Read Γ X Y Z W (Pattern.logical 26) a) :
    ∃ t r, Pf Γ (number X) 0 ∧ Pf Γ (numeralF t 3) 0 ∧
      Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF X X r) 0 := by
  change Read Γ X Y Z W (.node (.lit 3) (.node .x .x)) a at h
  cases h with
  | pair _ _ out hl hr =>
    cases hl with
    | lit tag =>
      cases hr with
      | pair nx _ inner l r =>
        cases l
        cases r
        exact ⟨_,_,nx,tag,out,inner⟩

open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

private theorem fourth {ρ : Fin 5 → Fin n} (h : Pf Γ (rename ρ Line.bookF) 0) :
    Pf Γ (rename (two (ρ 1) (ρ 3)) Line.termsF) 96 := by
  have b := (depth_rename ρ _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  obtain ⟨_,u,s⟩ := Quantified.separate h b
  obtain ⟨_,w,t⟩ := Quantified.separate u s
  obtain ⟨_,a,c⟩ := Quantified.separate w t
  have d := (Quantified.separate a c).1
  rw [Line.rename_comp,SetArithmetic.two_map] at d
  exact d

theorem terms (e : Force.extend f seeded Γ) :
    Pf Γ (rename (two (f (site 2)) (f (site 4))) Line.termsF) 8192 := by
  have b := fourth (ρ:=Atomic.five (site 1) (site 2) (site 3) (site 4) (site 5))
    (atRow (rowOf lookupLaws)).valid
  have h := carry e (Strong.extra _ b)
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact pad h (by decide)

theorem atValue (e : Force.extend f seeded Γ)
    (nx : Pf Γ (number x) 0) (tag : Pf Γ (numeralF t 3) 0)
    (outer : Pf Γ (pairF t r (f 10)) 0) (inner : Pf Γ (pairF x x r) 0)
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^234) := by
  let ρ := witnesses f x v
  have A := lookupBase.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have na := MP.numMap e rootNum
  have u := Gate.atom (D:=f (site 3)) A (decoderGround.map e) live na
    (Or.inr rfl) tag outer
  have j := u.right (fit (by
    simp only [depth_and,depth,MP.satDepth,DecoderLookup.entryDepth]
    decide))
  have b := Gate.eqTest (f ∘ site) (f 9) v tag outer inner
  have refl : Pf Γ (Quantified.reflexive n) 0 := get A.eq.r
  have out : Build Γ (rename ρ (Quantified.matrix 6)) Strong.K (2^233+168) := by
    rw [matrixMap]
    unfold Quantified.reflTest Children.answer
    rw [MP.satAt]
    exact (done live).and ((done na).and ((done nx).and ((done val).and
      ((done b).and ((done refl).and (done j))))))
  have bound := (Quantified.checkedMatrix 6 (by decide)).bound
  have c : price (rename ρ (Quantified.matrix 6)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have h := Quantified.introMatrix 6 (by decide) ρ (out c)
  rw [inherited] at h
  exact pad h (by decide)

theorem fromTotal (h : Read Γ X Y Z W (Pattern.logical 26) (f 10))
    (e : Force.extend f seeded Γ)
    (val : Pf Γ (ex (tripleF (f (site 4)).succ X.succ (f 9).succ 0)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^235) := by
  obtain ⟨t,r,nx,tag,outer,inner⟩ := parse h
  let P := tripleF (f (site 4)).succ X.succ (f 9).succ 0
  let q := rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))
  let i := Strong.bind Γ P
  have body : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^234) := by
    unfold q
    rw [Line.rename_comp]
    exact atValue (f:=Fin.succ ∘ f) (v:=0) (Force.comp e i) (MP.numMap i nx)
      (MP.Tag.mapLit i tag) (MP.Tag.mapPair i outer) (MP.Tag.mapPair i inner)
      (get List.mem_cons_self)
  have sm : price q + 64 ≤ Strong.K := by
    have b := (Children.Solves.bindSlotsAt (s:=placement) (a:=3) (σ:=2) (b:=950) (d:=600) 8
      (Quantified.checkedMatrix 6 (by decide)) (by decide)).bound
    unfold q
    rw [price,depth_rename]
    unfold Strong.K
    omega
  exact pad (val.exE (p:=P) (q:=q) body (of_decide_eq_true rfl) sm) (by decide)

end Refl
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductTable
section



/-! # Closing the temporary lookup table under its three binders

The region supplies the ordered pairs. Separation forms a single
table before the live stack, the numerical index and the result
are chosen. The two local directions need only the current triple.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf pad ap get extra fit K)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (lookupTest iffF)
open GuardRewrite.Lookup (raw atValue atStack tripleDepth rawDepth pointDepth lawDepth stackDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {U L s i x : Fin n}
    {σ : Fin 4 → Fin n} {p : HF.Formula n}

structure LookupRules : Prop where
  read : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U L i s x : Fin n} {σ : Fin 4 → Fin n},
    Ground Γ U → Pf Γ (Strong.law lookupTest U L σ) 0 →
    Pf Γ (tripleF L i s x) 0 → Pf Γ (raw s i x) 30000
  write : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U L i s x : Fin n} {σ : Fin 4 → Fin n},
    Ground Γ U → Pf Γ (Strong.law lookupTest U L σ) 0 →
    Pf Γ (number i) 512 → Pf Γ (.mem s U) 128 → Pf Γ (.mem x U) 128 →
    Pf Γ (raw s i x) 0 → Pf Γ (tripleF L i s x) 30000

private theorem mapped {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (inc : Force.extend f Γ Δ) (a : Pf Γ (Strong.law lookupTest U L σ) 0) :
    Pf Δ (Strong.law lookupTest (f U) (f L) (f ∘ σ)) 0 := by
  have b := Strong.carry inc a
  rw [Strong.renameLaw] at b
  exact b

private theorem tablePoint (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128)
    (hx : Pf Γ (.mem x U) 128) : Pf Γ (iffF (tripleF L i s x) (raw s i x)) 30026 := by
  let H := tripleF L i s x
  let R := raw s i x
  have e := Force.addContext Γ H
  have g := Force.addContext Γ R
  have b : Pf (H :: Γ) R 30000 :=
    r.read (G.map e) (mapped e a) (get List.mem_cons_self)
  have c : Pf (R :: Γ) H 30000 :=
    r.write (G.map g) (mapped g a) (extra R ni) (extra R hs) (extra R hx)
      (get List.mem_cons_self)
  have l : Pf Γ (H.imp R) 30002 := b.impI.enlarge (max_le le_rfl (fit (by rw [depth,show depth H = 30 from tripleDepth ..,show depth R = 188 from rawDepth ..];decide))) le_rfl
  have u : Pf Γ (R.imp H) 30002 := c.impI.enlarge (max_le le_rfl (fit (by rw [depth,show depth H = 30 from tripleDepth ..,show depth R = 188 from rawDepth ..];decide))) le_rfl
  exact l.andI u (fit ((pointDepth L s i x).le.trans (by decide)))

private theorem tableIndex (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) :
    Pf Γ (GuardRewrite.Lookup.law L U s i) 30032 := by
  let j := Strong.bind Γ (.mem 0 U.succ)
  have u := tablePoint (i:=i.succ) (x:=0) (s:=s.succ)
    r (G.map j) (mapped j a) (Strong.carry j ni) (Strong.carry j hs) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,depth,pointDepth];decide))) (fit (by rw [depth,depth,depth,pointDepth];decide))) le_rfl

private theorem tableStack (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (hs : Pf Γ (.mem s U) 128) : Pf Γ (atStack L U s) 30038 := by
  let j := Strong.bind Γ (number 0)
  have u := tableIndex (i:=0) (s:=s.succ) r (G.map j) (mapped j a)
    (get List.mem_cons_self) (Strong.carry j hs)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,DecoderLookup.numberDepth,lawDepth];decide))) (fit (by rw [depth,depth,DecoderLookup.numberDepth,lawDepth];decide))) le_rfl

private theorem tableClosed (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0) : Pf Γ (GuardRewrite.Lookup.table L U) 30044 := by
  let j := Strong.bind Γ (.mem 0 U.succ)
  have u := tableStack (s:=0) r (G.map j) (mapped j a) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,depth,stackDepth];decide))) (fit (by rw [depth,depth,depth,stackDepth];decide))) le_rfl

theorem withLookup (r : LookupRules) (G : Ground Γ U) (sm : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ L, Pf Δ (GuardRewrite.Lookup.table L (f U)) 512 → Pf Δ (rename f p) d) :
    Pf Γ p (d+2^227) := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have h : depth lookupTest ≤ 1000 := DecoderLookup.lookupTestDepth.le.trans (by decide)
  have s := Strong.separate (Strong.paid e (P:=lookupTest)
    (.tail _ List.mem_cons_self)) h U (fun _ => U)
  let W := Strong.law lookupTest U.succ (0 : Fin (n+1)) (fun _ => U.succ)
  have b := Strong.bind Γ W
  have g := tableClosed (σ:=fun _ => U.succ) (L:=0) r (G.map b) (get List.mem_cons_self)
  let Q := GuardRewrite.Lookup.table (0 : Fin (n+1)) U.succ
  have v := body (Force.comp b (Force.addContext (W :: Γ.map (rename Fin.succ)) Q))
    0 (get List.mem_cons_self)
  exact pad (s.exE (q:=p) (v.inlineProof g)
    (Strong.room ((Strong.subsetSize h ..).trans (by decide)))
    (Strong.room (sm.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductProgress
section


/-! # A single strong induction for the term relation

The lookup table and the term table remain fixed. Each application of
the induction hypothesis reads an output of the same term table at
the current live stack.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Strong (Pf pad carry)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open GraphKit (depth)
open private Line.rename_comp from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {U T i σ L : Fin n}

def LocalStep : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U T i σ L : Fin n},
    Base Γ → Ground Γ U → Pf Γ (GuardRewrite.Lookup.table L U) 512 →
    Pf Γ (rename (two U T) Line.termsF) 8192 → Pf Γ (.mem σ U) 8192 →
    Pf Γ (number i) 512 → Pf Γ (.all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))) 51 →
    Pf Γ (total T i σ) (2^231)

private theorem testAt (τ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test predicate τ i = total (τ 0) i (τ 1) := rfl

theorem byInduction (st : LocalStep) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ)
    (t : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem σ U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (total T i σ) (2^231+20000) := by
  let τ := Source.Forcing.Decoder.four T σ T σ
  have a : Strong.Progressive Γ predicate τ (2^231) := by
    intro m Δ f j u nu ih
    rw [Strong.beforeAt,testAt] at ih
    rw [testAt]
    have t' := carry j t
    rw [tableMap] at t'
    have h' := carry j h
    rw [Line.rename_comp,SetArithmetic.two_map] at h'
    exact st (A.map j) (G.map j) t' h' (carry j live) nu ih
  refine pad (Strong.withDomain (d:=2^231+16384) G.site.region
    (p:=total T i σ) (by rw [totalSize]; decide) ?_) (by decide)
  intro m Δ f ext X w
  have a' : Strong.Progressive Δ predicate (f ∘ τ) (2^231) := fun j => a (Force.comp ext j)
  have u := a'.induct (G.site.eq.map ext) w (testSize.le.trans (by decide))
     (DecoderArithmetic.Values.closedMap ext paid) (y:=f i) (carry ext ni)
  rw [testAt] at u
  rw [totalMap]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductProgress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermTriple
section



/-! # The two separated triple tables use the same layout -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {i s x U L v w : Fin n}
    {σ : Fin 4 → Fin n} {q : HF.Formula 7}

def tripleSlots (σ : Fin 4 → Fin n) (i s x : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases s (Fin.cases i σ))

def dropCodes := tripleSlots (n:=9)
  (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) 3 2 1

def tripleSelector (q : HF.Formula 7) := DecoderLookup.tripleTest (rename dropCodes q)

def payload (q : HF.Formula 7) (σ : Fin 4 → Fin n) (i s x : Fin n) :=
  rename (tripleSlots σ i s x) q

def triplePoint (q : HF.Formula 7) (σ : Fin 4 → Fin n) (i s x v w : Fin n) :=
  andF (ordered i v w) (andF (ordered s x v) (payload q σ i s x))

def tripleHits (q : HF.Formula 7) (σ : Fin 4 → Fin n) (w : Fin n) :=
  ex (ex (ex (ex (triplePoint q (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ σ)
    3 2 1 0 w.succ.succ.succ.succ))))

theorem payloadMap (f : Fin n → Fin m) :
    rename f (payload q σ i s x) = payload q (f ∘ σ) (f i) (f s) (f x) := by
  rw [payload,Line.rename_comp,payload]
  exact congrArg (fun t => rename t q)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

theorem triplePointMap (f : Fin n → Fin m) :
    rename f (triplePoint q σ i s x v w) =
      triplePoint q (f ∘ σ) (f i) (f s) (f x) (f v) (f w) := by
  rw [triplePoint,Line.rename_and,Line.rename_and,payloadMap]
  rfl

theorem tripleShape (q : HF.Formula 7) (σ : Fin 4 → Fin n) (w : Fin n) :
    Strong.test (tripleSelector q) σ w = tripleHits q σ w := by
  unfold Strong.test tripleSelector DecoderLookup.tripleTest tripleHits triplePoint payload
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex,Line.rename_ex,
    Line.rename_and,Line.rename_and,Line.rename_comp]
  congr 7
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem triplePointSize (sm : depth q ≤ 500) (σ : Fin 4 → Fin n) (i s x v w : Fin n) :
    depth (triplePoint q σ i s x v w) ≤ 550 := by
  simp only [triplePoint,payload,depth_and,orderedDepth,depth_rename]
  omega

theorem tripleSelectorSize (sm : depth q ≤ 500) : depth (tripleSelector q) ≤ 1000 := by
  simp only [tripleSelector,DecoderLookup.tripleTest,depth_ex,depth_and,orderedDepth,depth_rename]
  omega

def lookupPayload : HF.Formula 7 := GuardRewrite.Lookup.raw 1 2 0
def termPayload : HF.Formula 7 := DecoderLookup.readF 4 3 1 2 0

theorem lookupPayloadSize : depth lookupPayload ≤ 500 :=
  (GuardRewrite.Lookup.rawDepth ..).le.trans (by decide)
theorem termPayloadSize : depth termPayload ≤ 500 :=
  (DecoderLookup.readDepth ..).le.trans (by decide)

theorem lookupSelector : DecoderLookup.lookupTest = tripleSelector lookupPayload := by
  rw [tripleSelector,lookupPayload,GuardRewrite.Lookup.raw,Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem lookupActual (σ : Fin 4 → Fin n) (i s x : Fin n) :
    payload lookupPayload σ i s x = GuardRewrite.Lookup.raw s i x := by
  rw [payload,lookupPayload,GuardRewrite.Lookup.raw,Line.rename_comp,SetArithmetic.three_map]
  rfl

open private Line.rename_or from Hub.ClassCost

theorem readFMap (f : Fin n → Fin m) :
    rename f (DecoderLookup.readF L U s i x) =
      DecoderLookup.readF (f L) (f U) (f s) (f i) (f x) := by
  simp only [DecoderLookup.readF,DecoderLookup.histF,DecoderLookup.matchesF,
    DecoderLookup.iffF,DecoderLookup.stepF,Line.rename_ex,Line.rename_and,
    Line.rename_or,rename,Line.rename_comp,SetArithmetic.two_map]
  rfl

theorem termSelector : DecoderLookup.termTest = tripleSelector termPayload := by
  rw [tripleSelector,termPayload,readFMap]
  rfl

theorem termActual (σ : Fin 4 → Fin n) (i s x : Fin n) :
    payload termPayload σ i s x = DecoderLookup.readF (σ 1) (σ 0) s i x := by
  rw [payload,termPayload,readFMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermTriple

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupWrite
section



/-! # Writing a verified decoder triple into the separated table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth)
open GuardRewrite.Lookup (tripleDepth)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {i s x U L v w : Fin n}
    {σ : Fin 4 → Fin n} {q : HF.Formula 7}

open HistoryAgreement.Graph (Ground within pairClosure)

private theorem withinSize (x y z : Fin n) : depth (within x y z) = 25 := by
  simp only [within,depth_ex,depth_and,depth,orderedDepth]
  rfl

private theorem pairIn (G : Ground Γ U) (hs : Pf Γ (.mem s U) 128)
    (hx : Pf Γ (.mem x U) 128) : Pf Γ (within U s x) 160 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have h : Pf Γ ((HF.Formula.mem s U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ s.succ 0)))) 146 :=
    (p.allE s).enlarge (max_le le_rfl (fit (by simp only [depth,withinSize]; decide))) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U s x)) 149 :=
    ((ap h hs).allE x).enlarge (max_le le_rfl (fit (by simp only [depth,withinSize]; decide))) le_rfl
  exact pad (ap k hx) (by decide)

private theorem putPoint (sm : depth q ≤ 500) (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (a : Pf Γ (ordered s x v) 24) (b : Pf Γ (ordered i v w) 24)
    (mw : Pf Γ (.mem w U) 24) (h : Pf Γ (payload q σ i s x) 0) :
    Pf Γ (.mem w L) 160 := by
  have y := a.andI h (fit (by simp only [depth_and,orderedDepth,payload,depth_rename]; omega))
  have t : Pf Γ (triplePoint q σ i s x v w) 72 :=
    b.andI y (fit ((triplePointSize sm ..).trans (by decide)))
  let E := triplePoint q (n:=9) (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)
    3 2 1 0 4
  let f : Fin 9 → Fin n :=
    Fin.cases v (Fin.cases x (Fin.cases s (Fin.cases i (Fin.cases w σ))))
  have small : depth E ≤ 550 := triplePointSize sm ..
  have r : Pf Γ (rename f E) 72 := by
    unfold E
    rw [triplePointMap]
    exact t
  have atW : Pf Γ (Strong.test (tripleSelector q) σ w) 120 := by
    have res := Prepared.closeBlock (r:=5) (m:=4) (f:=f) (u:=E) r
      (fit (by rw [Prepared.telescopeDepth]; omega))
    rw [show f ∘ Prepared.shiftSlots 5 4 = Fin.cases w σ from
      funext (Fin.cases rfl fun _ => rfl)] at res
    change Pf Γ (Strong.test (Prepared.telescope 5 4 E) σ w) 120 at res
    have eq : Prepared.telescope 5 4 E = tripleSelector q := rfl
    rw [eq] at res
    exact res
  have bound := Strong.rowSize (tripleSelectorSize sm) U.succ L.succ (Fin.succ ∘ σ) 0
  have u := (l.allE w).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  have law := u.right (fit ((Strong.rowSize (tripleSelectorSize sm) ..).trans (by decide)))
  exact pad (ap law (mw.andI atW
    (fit ((Strong.partSize (tripleSelectorSize sm) ..).trans (by decide))))) (by decide)

private theorem finishEntry (a : Pf Γ (ordered i v w) 24) (mem : Pf Γ (.mem w L) 160) :
    Pf Γ (entry L i v) 196 := by
  refine Deriv.exI (p:=andF (ordered i.succ v.succ 0) (.mem 0 L.succ))
    w ?_ (fit (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
  rw [Line.rename_and,Order.renameOrdered,rename]
  exact a.andI mem (fit (by simp only [depth_and,depth,orderedDepth]; decide))

private theorem openWithin (b : Pf Γ (within U i v) 520)
    (u : Pf (andF (.mem 0 U.succ) (ordered i.succ v.succ 0) :: Γ.map (rename Fin.succ))
      (entry L.succ i.succ v.succ) 196) :
    Pf Γ (entry L i v) 568 := by
  refine b.exE (e:=196) (q:=entry L i v) ?_
    (room (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
    (room (by simp only [entryDepth]; decide))
  rw [Order.renameEntry]
  exact u

private theorem atPair (G : Ground Γ U) (sm : depth q ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (ni : Pf Γ (number i) 512) (mv : Pf Γ (.mem v U) 24)
    (a : Pf Γ (ordered s x v) 24) (h : Pf Γ (payload q σ i s x) 0) :
    Pf Γ (entry L i v) 568 := by
  let A := andF (.mem 0 U.succ) (ordered i.succ v.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have r : Pf Θ A 0 := get List.mem_cons_self
  have y := Strong.raise A l
  have u := Strong.raise A h
  rw [Strong.renameLaw] at y
  rw [payloadMap] at u
  have small : price A ≤ Strong.K := fit (by simp only [A,depth_and,depth,orderedDepth]; decide)
  have z := r.right small
  have ra := Strong.raise A a
  rw [Order.renameOrdered] at ra
  have mem : Pf Θ (.mem 0 L.succ) 160 :=
    putPoint (s:=s.succ) (x:=x.succ) (v:=v.succ) (i:=i.succ) (w:=0) sm y ra z
      (r.left small) u
  have out := finishEntry (w:=0) (i:=i.succ) (v:=v.succ) (L:=L.succ) z mem
  have b := HistoryAgreement.Graph.close (x:=v) (i:=i) (U:=U) G.closed ni (pad mv (by decide))
  exact openWithin (L:=L) b out

private theorem finishTriple (a : Pf Γ (ordered s x v) 24) (mem : Pf Γ (entry L i v) 568) :
    Pf Γ (tripleF L i s x) 604 := by
  refine Deriv.exI (p:=andF (ordered s.succ x.succ 0) (entry L.succ i.succ 0))
    v ?_ (fit (by simp only [depth_ex,depth_and,orderedDepth,entryDepth]; decide))
  rw [Line.rename_and,Order.renameOrdered,Order.renameEntry]
  exact a.andI mem (fit (by simp only [depth_and,orderedDepth,entryDepth]; decide))

private theorem openTriple (b : Pf Γ (within U s x) 160)
    (u : Pf (andF (.mem 0 U.succ) (ordered s.succ x.succ 0) :: Γ.map (rename Fin.succ))
      (tripleF L.succ i.succ s.succ x.succ) 604) : Pf Γ (tripleF L i s x) 652 := by
  refine b.exE (q:=tripleF L i s x) (e:=604) ?_
    (room (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide))
    (room (by simp only [tripleDepth]; decide))
  rw [tripleF,Line.rename_ex,Line.rename_and,Order.renameOrdered,Order.renameEntry]
  exact u

theorem writeTriple (G : Ground Γ U) (sm : depth q ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector q) U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (hx : Pf Γ (.mem x U) 128)
    (h : Pf Γ (payload q σ i s x) 0) : Pf Γ (tripleF L i s x) 652 := by
  let A := andF (.mem 0 U.succ) (ordered s.succ x.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have r : Pf Θ A 0 := get List.mem_cons_self
  have y := Strong.raise A l
  have u := Strong.raise A h
  rw [Strong.renameLaw] at y
  rw [payloadMap] at u
  have small : price A ≤ Strong.K := fit (by simp only [A,depth_and,depth,orderedDepth]; decide)
  have z := r.right small
  have zn := Strong.raise A ni
  rw [Line.rename_number] at zn
  have mem : Pf Θ (entry L.succ i.succ 0) 568 :=
    atPair (s:=s.succ) (x:=x.succ) (v:=0) (i:=i.succ) (G.map (Strong.bind Γ A)) sm y zn
      (r.left small) z u
  exact openTriple (L:=L) (i:=i) (pairIn G hs hx) (finishTriple (v:=0) z mem)

theorem writeLookup (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (hx : Pf Γ (.mem x U) 128)
    (h : Pf Γ (GuardRewrite.Lookup.raw s i x) 0) : Pf Γ (tripleF L i s x) 30000 := by
  rw [lookupSelector] at law
  rw [← lookupActual σ] at h
  exact pad (writeTriple G lookupPayloadSize law ni hs hx h) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner
section


/-! # Cancelling the two pairs of a selected triple

First compare the outer pairs. Their second components are codes for
the inner pairs. Move one inner record to the other code, then cancel
again. All three equalities are used jointly to rewrite the payload.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {σ : Fin 4 → Fin n}
    {U D a b c i j r s x y u v L T w z : Fin n}

open private HistoryAgreement.Graph.equalPair
  from Hub.CodeRowLogicSpecialDiv

private theorem shiftInner (env : AddSeed.Env Γ) (a : Pf Γ (.eq v z) 524)
    (h : Pf Γ (ordered s x v) 24) : Pf Γ (ordered s x z) 850 := by
  have E := env.toEqEnv
  have self (w : Fin n) : Pf Γ (.eq w w) 529 :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have e : Order.AtRank.Agree K Γ (three s x v) (three s x z) 529 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨self s,self s⟩
    · exact ⟨self x,self x⟩
    · exact ⟨pad a (by decide),Order.AtRank.symm (by decide) E a⟩
  have c := Order.AtRank.congr E (ordered 0 1 2)
    (by rw [orderedDepth]; decide) _ _ e (by decide)
  rw [Order.renameOrdered,Order.renameOrdered,orderedDepth] at c
  exact pad (ap c h) (by decide)

private theorem inner (env : AddSeed.Env Γ) (a : Pf Γ (.eq v z) 524)
    (h : Pf Γ (ordered s x v) 24) (l : Pf Γ (ordered r y z) 48) :
    Pf Γ (andF (.eq s r) (.eq x y)) 1500 := by
  let P := ordered s x z
  let Q := ordered r y z
  have c := HistoryAgreement.Graph.equalPair (b:=s) (y:=x) (i:=r) (x:=y) (w:=z)
    ((env.push P).push Q) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((c.inlineProof (extra P l)).inlineProof (shiftInner env a h)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupRead
section



/-! # Reading a separated table at an actual triple

Open the recorded triple and the four binders supplied by Separation.
The pair cancellations identify the three parameters of the predicate.
Its other parameters stay in the same slots throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {σ : Fin 4 → Fin n}
    {U D a b c i j r s x y u v L T w z : Fin n}


open private HistoryAgreement.Graph.equalPair
  from Hub.CodeRowLogicSpecialDiv
open Prepared (shiftSlots telescope openBlock)
variable {F : HF.Formula 7}

private theorem moveResult (env : AddSeed.Env Γ) (small : depth F ≤ 500)
    (a : Pf Γ (triplePoint F σ j r y z w) 0)
    (l : Pf Γ (ordered i v w) 24) (h : Pf Γ (ordered s x v) 24) :
    Pf Γ (payload F σ i s x) 8192 := by
  have t := fit (p:=triplePoint F σ j r y z w)
    (by simp only [triplePoint,depth_and,orderedDepth,payload,depth_rename]; omega)
  have u := a.right t
  have b := fit (p:=andF (ordered r y z) (payload F σ j r y))
    (by simp only [depth_and,orderedDepth,payload,depth_rename]; omega)
  have l₁ := HistoryAgreement.Graph.equalPair env l (a.left t)
  have l₂ := inner env (l₁.right (of_decide_eq_true rfl)) h (u.left b)
  have ei := l₁.left (of_decide_eq_true rfl)
  have es := l₂.left (of_decide_eq_true rfl)
  have ex' := l₂.right (of_decide_eq_true rfl)
  have E := env.toEqEnv
  have e : Order.AtRank.Agree K Γ (tripleSlots σ j r y) (tripleSlots σ i s x) 1529 := by
    intro d
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => ?_))) d
    · exact ⟨Order.AtRank.symm (by decide) E ex',pad ex' (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) E es,pad es (by decide)⟩
    · exact ⟨pad (Order.AtRank.symm (by decide) E ei) (by decide),pad ei (by decide)⟩
    · have m := pad (e:=1529) (Order.AtRank.refl (k:=K) (by decide) E (σ t)) (by decide)
      exact ⟨m,m⟩
  have m := Order.AtRank.congr E F (by unfold K; omega) _ _ e (by decide)
  exact pad (ap m (u.right b)) (by omega)

private theorem selectResult (G : Ground Γ U) (small : depth F ≤ 500)
    (a : Pf Γ (tripleHits F σ w) 73)
    (l : Pf Γ (ordered i v w) 24) (h : Pf Γ (ordered s x v) 24) :
    Pf Γ (payload F σ i s x) 8400 := by
  let f := shiftSlots n 4
  let P := triplePoint F (f ∘ σ) 3 2 1 0 (f w)
  let Δ := P :: Γ.map (rename f)
  have e : Force.extend f Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have b : Pf Δ (rename f (payload F σ i s x)) 8192 := by
    rw [payloadMap]
    exact moveResult (j:=3) (r:=2) (y:=1) (z:=0) (w:=f w) (v:=f v)
      (G.map e).env small (get List.mem_cons_self) (carry e l) (carry e h)
  have p : Pf Γ (telescope n 4 P) 73 := a
  have sz : depth P ≤ 550 := by
    simp only [P,triplePoint,depth_and,orderedDepth,payload,depth_rename]
    omega
  exact pad (openBlock p b (room (by rw [Prepared.telescopeDepth]; omega))
    (room (by rw [payload,depth_rename]; omega))) (by decide)

private theorem selected (small : depth F ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector F) U L σ) 0)
    (a : Pf Γ (.mem w L) 48) : Pf Γ (tripleHits F σ w) 73 := by
  have d := tripleSelectorSize small
  have b := Strong.rowSize d U.succ L.succ (Fin.succ ∘ σ) 0
  have r := (l.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at r
  have v := r.left (fit ((Strong.rowSize d U L σ w).trans (by decide)))
  have u := (ap v a).right (fit ((Strong.partSize d U σ w).trans (by decide)))
  rw [tripleShape] at u
  exact u

theorem readTriple (G : Ground Γ U) (small : depth F ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector F) U L σ) 0) (h : Pf Γ (tripleF L i s x) 0) :
    Pf Γ (payload F σ i s x) 30000 := by
  let A := andF (ordered s.succ x.succ 0) (entry L.succ i.succ 0)
  let B := andF (ordered i.succ.succ 1 0) (.mem 0 L.succ.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  let Θ := B :: Δ.map (rename Fin.succ)
  have j := Strong.bind Γ A
  have k := Strong.bind Δ B
  have e := Force.comp j k
  have a : Pf Δ A 0 := get List.mem_cons_self
  have b : Pf Θ B 0 := get List.mem_cons_self
  have t := carry e l
  rw [Strong.renameLaw] at t
  have hit := selected (w:=0) small t (pad (b.right (of_decide_eq_true rfl)) (by decide))
  have result : Pf Θ (rename Fin.succ (rename Fin.succ (payload F σ i s x))) 8400 := by
    rw [payloadMap,payloadMap]
    exact selectResult (v:=1) (w:=0) (G.map e) small hit (b.left (of_decide_eq_true rfl))
      (carry k (a.left (of_decide_eq_true rfl)))
  have r := (a.right (of_decide_eq_true rfl)).exE (p:=B) (q:=rename Fin.succ (payload F σ i s x))
    result (of_decide_eq_true rfl) (room (by rw [depth_rename,payload,depth_rename]; omega))
  exact pad (h.exE (p:=A) (q:=payload F σ i s x) r (of_decide_eq_true rfl)
    (room (by rw [payload,depth_rename]; omega))) (by decide)

theorem readLookup (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.lookupTest U L σ) 0)
    (h : Pf Γ (tripleF L i s x) 0) :
    Pf Γ (GuardRewrite.Lookup.raw s i x) 30000 := by
  rw [lookupSelector] at law
  have v := readTriple G lookupPayloadSize law h
  rw [lookupActual] at v
  exact v

theorem readTerm (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.termTest U T σ) 0)
    (h : Pf Γ (tripleF T i s x) 0) :
    Pf Γ (DecoderLookup.readF (σ 1) (σ 0) s i x) 30000 := by
  rw [termSelector] at law
  have v := readTriple G termPayloadSize law h
  rw [termActual] at v
  exact v

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermStepBase
section



/-! # Term totality when no recursive child exists

If the lookup has a unique live result, use it. Otherwise the
decoder returns an empty set already supplied by the region.
The decoder equation is specialised to each actual witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get extra ap pad fit room)
open GuardRewrite.Lookup (originalOnly originalOnlyDepth tripleDepth)
open HistoryAgreement.Graph (originalView originalViewDepth)
open DecoderLookup (child childDepth iffF iffDepth)
open Trail (Fits done)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
open private soleMap from Hub.CodeRowGateRejectKey

variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {U T i x σ : Fin n}

def hasChild (i : Fin n) := ex (rename (two i.succ 0) child)

theorem nextMap (f : Fin n → Fin m) (i : Fin n) :
    rename f (hasChild i) = hasChild (f i) := by
  rw [hasChild,Line.rename_ex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private def hasOnly (U σ i : Fin n) := ex (originalOnly U.succ σ.succ i.succ 0)

private theorem hasOnlyMap (f : Fin n → Fin m) (U σ i : Fin n) :
    rename f (hasOnly U σ i) = hasOnly (f U) (f σ) (f i) := by
  rw [hasOnly,Line.rename_ex,soleMap]
  rfl

theorem termCases (s : depth p ≤ 500) (t : depth q ≤ 500)
    (yes : Pf (p :: Γ) q d) (no : Pf (p.imp .bot :: Γ) q e) :
    Pf Γ q (max d e+32) := by
  let v := q.imp .bot
  have k : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have h := ((extra p k).mp (yes.weaken (Θ:=p :: v :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((no.impI.weaken (Θ:=v :: Γ) (fun _ i => .tail _ i)).mp h)
  apply bad.impI.classical.enlarge
  · simp only [v,price,depth,Strong.K]
    omega
  · omega

def Accept (Γ : List (HF.Formula n)) (U T σ i : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (iffF (tripleF (f T) (f i) (f σ) x) (originalView (f U) (f σ) (f i) x)) (2^229)

theorem Accept.use {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (can : Accept Γ U T σ i)
    (j : Force.extend f Γ Δ) (x : Fin m)
    (v : Fits Δ (originalView (f U) (f σ) (f i) x) d) :
    Pf Δ (total (f T) (f i) (f σ)) (max (2^229+24) d + 13) := by
  have s := originalViewDepth (f U) (f σ) (f i) x
  have r := (can j x).right (fit (by simp only [depth_and,depth,tripleDepth];omega))
  exact Deriv.exI (p:=tripleF (f T).succ (f i).succ (f σ).succ 0) x
    (ap r (v (s.trans (by decide)))) (of_decide_eq_true rfl)

private theorem noChild (can : Accept Γ U T σ i)
    (zero : Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192)
    (none : Pf Γ ((hasChild i).imp .bot) 0) :
    Pf Γ (total T i σ) (2^229+200) := by
  let P := hasOnly U σ i
  have sp : depth P ≤ 500 := by unfold P hasOnly; rw [depth_ex,originalOnlyDepth];decide
  refine pad (termCases (d:=2^229+100) (e:=2^229+100) sp
    (by rw [totalSize];decide) ?_ ?_) (by decide)
  · let W := originalOnly U.succ σ.succ i.succ 0
    let Δ := W :: (P :: Γ).map (rename Fin.succ)
    have j := Force.comp (Force.addContext Γ P) (Strong.bind _ W)
    have w : Pf Δ W 0 := get List.mem_cons_self
    have b : Pf Δ (.mem 0 U.succ) 24 := w.left (fit ((originalOnlyDepth U.succ σ.succ i.succ 0).le.trans (by decide)))
    have c := Strong.carry j none
    rw [rename,nextMap] at c
    have t := can.use (d:=13+24+2+24) j 0
      ((done b).and (((done c).and ((done w).left _)).right _))
    have g : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (g.exE (p:=W) (q:=total T i σ) t
      (room (sp.trans (by decide))) (room (by rw [totalSize];decide))) (by decide)
  · let N := P.imp .bot
    let W := andF (.mem 0 U.succ) (empty 0)
    let Δ := W :: (N :: Γ).map (rename Fin.succ)
    have j := Force.comp (Force.addContext Γ N) (Strong.bind _ W)
    have w : Pf Δ W 0 := get List.mem_cons_self
    have b : Pf Δ (.mem 0 U.succ) 24 := w.left (of_decide_eq_true rfl)
    have u : Pf Δ (empty 0) 24 := w.right (of_decide_eq_true rfl)
    have h : Pf (N :: Γ) ((hasOnly U σ i).imp .bot) 0 := get List.mem_cons_self
    have l := Strong.raise W h
    rw [rename,hasOnlyMap] at l
    have c := Strong.carry j none
    rw [rename,nextMap] at c
    have t := can.use (d:=24+24+2+24+2+24) j 0
      ((done b).and (((done c).and (((done u).and (done l)).right _)).right _))
    exact pad ((extra N zero).exE (p:=W) (q:=total T i σ) t
      (of_decide_eq_true rfl) (room (by rw [totalSize];decide))) (by decide)

theorem Accept.fallback (can : Accept Γ U T σ i)
    (zero : Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192) :
    Pf ((hasChild i).imp .bot :: Γ) (total T i σ) (2^229+200) := by
  let N := (hasChild i).imp .bot
  have k := Force.addContext Γ N
  have r : Accept (N :: Γ) U T σ i := fun j => can (Force.comp k j)
  exact noChild r (extra N zero) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermStepBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero
section


/-! # The default value of a term belongs to the region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad ap get)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open private Line.rename_and from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {U i : Fin n}

theorem inRegion (G : Ground Γ U) (ni : Pf Γ (number i) 512) :
    Pf Γ (.mem i U) 513 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (Strong.fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (Strong.fit (by omega))
  have u : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap u ni

theorem zero (A : Base Γ) (G : Ground Γ U) :
    Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192 := by
  have z := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have h := inRegion (i:=0) (G.map (Strong.bind Γ P))
    (pad (t.left (of_decide_eq_true rfl)) (by decide))
  have b := h.andI (t.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (z.exE (q:=ex (andF (.mem 0 U.succ) (empty 0)))
    (b.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep
section




/-! # The induction step for totality of the term decoder

A recursive child supplies both the strict comparison needed by
the induction hypothesis and its numerical guard. Recover the
child's output from the term table. Its two equations supply the
original reading and the membership guard for this same output.
Together they certify the parent at that output, without a new
choice of witness. The remaining case is the total default lookup.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get extra carry ap pad fit room)
open GuardRewrite.Lookup (original originalDepth tripleDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open DecoderLookup (child childDepth iffF iffDepth)
open MP.Witness.Reach (Base)
open Trail (Fits done)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T i σ L j x : Fin n}

private structure Context (Γ : List (HF.Formula n)) (U T L σ : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  table : Pf Γ (GuardRewrite.Lookup.table L U) 512
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem σ U) 8192

private theorem Context.map (C : Context Γ U T L σ) (w : Force.extend f Γ Δ) :
    Context Δ (f U) (f T) (f L) (f σ) := by
  have a := carry w C.table
  rw [tableMap] at a
  have b := carry w C.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨C.base.map w,C.ground.map w,a,b,carry w C.live⟩

private theorem Context.accept (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512) :
    Accept Γ U T σ i := by
  intro m Δ f w x
  have B := C.map w
  exact equation B.base B.ground B.table B.terms B.live (MP.numMap w ni) x

private theorem childFacts (a : Pf Γ (rename (two i j) child) 0) :
    Pf Γ (.mem j i) 24 ∧ Pf Γ (number j) 512 := by
  have r : depth (rename (two i j) child) ≤ 2000 := by rw [depth_rename,childDepth]; decide
  obtain ⟨l,t,_,s⟩ := MP.parts a r
  exact ⟨l,pad (MP.parts t s).1 (by decide)⟩

private theorem Context.fromTriple (C : Context Γ U T L σ) (nj : Pf Γ (number j) 512)
    (t : Pf Γ (tripleF T j σ x) 0) :
    Pf Γ (.mem x U) (2^229+49) ∧ Pf Γ (original.satF U σ j x) (2^229+25) := by
  have v := equation C.base C.ground C.table C.terms C.live nj x
  have l := decode C.base C.ground C.terms C.live nj x
  have s := originalViewDepth U σ j x
  have w : price (iffF (tripleF T j σ x) (originalView U σ j x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth];omega)
  have r : price (iffF (tripleF T j σ x) (original.satF U σ j x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth,originalDepth];decide)
  exact ⟨(ap (v.left w) t).left (fit (s.trans (by decide))),ap (l.left r) t⟩

private theorem useChild (a : Pf Γ (rename (two i j) child) 0)
    (v : Pf Γ (.mem x U) (2^229+49))
    (t : Pf Γ (original.satF U σ j x) (2^229+25)) :
    Fits Γ (originalView U σ i x) (2^229+98) := by
  let P := andF (rename (two i.succ 0) child) (original.satF U.succ σ.succ 0 x.succ)
  have b : Fits Γ (ex P) (2^229+61) := by
    apply Fits.some j
    unfold P
    rw [Line.rename_and,Line.rename_comp,SetArithmetic.two_map,originalMap]
    exact (done a).and (done t)
  exact (done v).and (b.left _)

private def earlier (T i σ : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))

private theorem getTotal (h : Pf Γ (earlier T i σ) 51) (b : Pf Γ (.mem j i) 24) :
    Pf Γ (total T j σ) 54 := by
  have t := h.allE j
  rw [rename,totalMap] at t
  exact (t.mp b).enlarge (max_le (max_le le_rfl (fit (by simp only [depth,totalSize];decide))) le_rfl) le_rfl

private theorem withChild (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (earlier T i σ) 51) (a : Pf Γ (rename (two i j) child) 0) :
    Pf Γ (total T i σ) (2^229+160) := by
  obtain ⟨lt,nj⟩ := childFacts a
  have out := getTotal ih lt
  let W := tripleF T.succ j.succ σ.succ 0
  let Θ := W :: Γ.map (rename Fin.succ)
  have w := Strong.bind Γ W
  have h : Pf Θ W 0 := get List.mem_cons_self
  obtain ⟨v,t⟩ := (C.map w).fromTriple (x:=0) (MP.numMap w nj) h
  have c := carry w a
  rw [Line.rename_comp,SetArithmetic.two_map] at c
  have u := Accept.use (C.accept ni) w 0 (useChild c v t)
  exact pad (out.exE (p:=W) (q:=total T i σ) u (room (by rw [depth_ex];unfold W;rw [tripleDepth];decide))
    (room (by rw [totalSize];decide))) (by decide)

private theorem recursiveCase (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (earlier T i σ) 51) : Pf (hasChild i :: Γ) (total T i σ) (2^230) := by
  let W := rename (two i.succ 0) child
  have e := Force.comp (Force.addContext Γ (hasChild i)) (Strong.bind _ W)
  have a : Pf (hasChild i :: Γ) (hasChild i) 0 := get List.mem_cons_self
  have r : depth (hasChild i) ≤ 500 := by rw [hasChild,depth_ex,depth_rename,childDepth];decide
  have t := withChild (j:=0) (C.map e) (MP.numMap e ni) (carry e ih) (get List.mem_cons_self)
  exact pad (a.exE (p:=W) (q:=total T i σ) t (room (r.trans (by decide)))
    (room (by rw [totalSize];decide))) (by decide)

theorem step (A : Base Γ) (G : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (.all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))) 51) :
    Pf Γ (total T i σ) (2^231) := by
  have C : Context Γ U T L σ := ⟨A,G,table,h,live⟩
  have r : depth (hasChild i) ≤ 500 := by rw [hasChild,depth_ex,depth_rename,childDepth];decide
  exact pad (termCases r (by rw [totalSize];decide) (recursiveCase C ni ih)
    (Accept.fallback (C.accept ni) (zero A G))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct
section






/-! # Totality of the decoder on live stacks

Separate the lookup table, then run the numerical induction with the
table as a fixed parameter. The result mentions only the term book.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Strong (Pf pad carry)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {U T i σ : Fin n}

theorem totality (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n law ∈ Γ)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem σ U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (total T i σ) (2^232) := by
  have r : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  have st : LocalStep := fun a g t b u v ih => step a g t b u v ih
  refine pad (withLookup (p:=total T i σ) (d:=2^231+20000) r G
    (by rw [totalSize];decide) ?_) (by decide)
  intro m Δ f ext L t
  have h' := carry ext h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [totalMap]
  exact byInduction st (A.map ext) (G.map ext) (DecoderArithmetic.Values.closedMap ext paid)
    t h' (carry ext live) (carry ext ni)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefl
section



/-! # Tag 26 from the term totality separation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad carry)
open SetArithmetic (rename)
open Children (up bindSlots)
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W : Fin n} {f : Fin 17 → Fin n}

theorem reflexivity (h : Read Γ X Y Z W (Pattern.logical 26) (f 10))
    (e : Force.extend f seeded Γ) (paid : Order.closed n Term.law ∈ Γ) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^235) := by
  obtain ⟨_,_,nx,_⟩ := Refl.parse h
  exact Refl.fromTotal h e (Term.totality (lookupBase.map e) (decoderGround.map e)
    paid (Refl.terms e) (carry e liveAssignment) (pad nx (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefl
