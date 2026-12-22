import Hub.CodeQuotMergeEdge
import Hub.CodeLinkUnary
import Hub.CodeOwnerNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveQuot
section


/-! # Transport on the containing side of quotient membership

Matching the literal child gives a bisimulation in either direction.
The class construction for extensionality gives it the required
orientation before composition with the member's certificate.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot.Move
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph (up litRank epOpen)
open Merge (pairs flow matchBoth track witness flowRank bothRank witRank)
variable {F : Ctx} {Γ : Assumptions F} {x y u : R F}

open private Merge.extendPair from Hub.CodeQuotMergeEdge
open private moveMem from Hub.CodeRankDown
open Source.Forcing.Realize.Critical.Local.Owner (opened)

private theorem build (p : pairs Γ 140) (small : F.length ≤ 90) (short : Γ.length ≤ 90)
    (m : Deduction Γ (matchBoth x y) 1100 48) : Deduction Γ (ep x y) 16000 1730 := by
  have a : Deduction (matchBoth x y :: Γ) (matchBoth x y) 64 32 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := Merge.extendPair ((p.weaken _).enlarge le_rfl (by decide)) a
    (by omega) (by rw [List.length_cons]; omega)
  apply (m.cut t).enlarge
  · have := epRank x y
    simp only [formulaRank,bothRank]; omega
  · decide

theorem swap (p : pairs Γ 136) (small : F.length ≤ 85) (short : Γ.length ≤ 85)
    (h : Ref Γ (ep x y)) : Deduction Γ (ep y x) 16000 1730 := by
  rw [epOpen] at h
  have m := Merge.fromReady (x:=x) (y:=y) h
  apply build (p.enlarge le_rfl (by decide)) (by omega) (by omega)
  apply (m.right.andI m.left).enlarge
  · simp only [formulaRank,flowRank]; decide
  · decide

private theorem toMember (p : pairs Γ 136) (small : F.length ≤ 85) (short : Γ.length ≤ 85)
    (h : Deduction Γ (track u y) 64 60) :
    Deduction Γ (mem u y) 16000 1750 := by
  let b := witness (up u) (up y) .here
  let Δ := b :: liftHyps .raw Γ
  have first : Deduction Δ b 0 0 := .hyp .here
  have cert : Deduction Δ (ep (up u) .here) 16000 1735 := by
    have e := first.right
    have p' := ((Merge.liftPairs .raw p).weaken b).weaken (Merge.either (up u) .here)
    have r := build (p'.enlarge le_rfl (by decide))
      (by rw [List.length_cons]; omega)
      (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
      (Merge.fromEither (a:=up u) (b:=.here) .here)
    apply (e.cut r).enlarge
    · have := epRank (up u) .here
      simp only [formulaRank,litRank,Merge.eitherRank]; omega
    · decide
  have w : Deduction Δ ((mem u y).weakenFree Kind.raw) 16000 1738 := by
    rw [moveMem]
    exact put (first.left.enlarge (by simp only [formulaRank,litRank,Merge.eitherRank]; decide)
      (by decide)) cert
  apply (h.exE (q:=mem u y) (b:=b) w).enlarge
  · have := memRank u y
    rw [show formulaRank b = 18 from witRank ..]
    omega
  · decide

theorem container (p : pairs Γ 130) (small : F.length ≤ 80) (short : Γ.length ≤ 80)
    (h : Ref Γ (ep x y)) (a : Ref Γ (mem u x)) :
    Deduction Γ (mem u y) 16000 14100 := by
  rw [epOpen] at h
  have t := Merge.fromReady (x:=x) (y:=y) h
  let Δ := pick u x :: liftHyps .raw Γ
  have d : Deduction Δ (pick u x) 0 0 := .hyp .here
  have r : Deduction Δ (track .here (up y)) 64 60 := by
    have fn := opened (D:=(lit .here (up x)).imp (track .here (up y))) t.left
    apply ((fn.weaken (pick u x)).mp d.left).enlarge
    · have := epRank (.there u : R (.raw :: F)) .here
      simp only [formulaRank,litRank,flowRank,Merge.trackRank]; omega
    · decide
  have sub := (Merge.liftPairs .raw p).weaken (pick u x)
  have m := toMember (sub.enlarge le_rfl (by decide)) (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega) r
  have w : Deduction Δ ((mem u y).weakenFree Kind.raw) 16000 14012 := by
    rw [moveMem]
    have l := (Compose.liftPairs .raw sub).weaken (pick .here (up y))
    have c := Compose.transitive (up (up u)) (up .here) .here
      (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
      (l.enlarge le_rfl (by decide))
    exact viaMember c (d.right.enlarge
      (by have := epRank (.there u : R (.raw :: F)) .here; simp only [formulaRank,litRank]; omega) (by decide))
      (m.enlarge le_rfl (by decide))
  have b := Deduction.hyp a
  rw [memOpen] at b
  apply (b.exE (q:=mem u y) (b:=pick u x) w).enlarge
  · have := memRank u y
    have := pickRank u x
    omega
  · decide

end Q5Bounds.Frontend.CodeInduction.Quot.Move
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveQuot

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveChoice
section



/-! # Moving the new-member alternative of a successor -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot.Move
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph (up litRank epOpen)
open Merge (pairs flow matchBoth track witness flowRank bothRank witRank)
variable {F : Ctx} {Γ : Assumptions F} {x y u : R F}

open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link.Accept
open private ForcedFinish.Link.Accept.Rep.fill_eq
  from Hub.CodeLinkUnary

private def pickOne (u x : R F) := ((mem u x).imp .falsum).imp (ep u x)

private theorem pickRank' (u x : R F) : formulaRank (pickOne u x) ≤ 64 := by
  have a := memRank u x
  have b := epRank u x
  simp only [pickOne,formulaRank]
  omega

private theorem send (u : R F) (p : pairs Γ 120) (small : F.length ≤ 76)
    (short : Γ.length ≤ 76) (h : Ref Γ (ep x y)) :
    Deduction Γ ((pickOne u x).imp (pickOne u y)) 16000 14120 := by
  let a := pickOne u x
  let b := (mem u y).imp .falsum
  let Δ := b :: a :: Γ
  have inc : Deduction (mem u x :: Δ) (mem u y) 16000 14100 :=
    container ((((p.weaken a).weaken b).weaken _).enlarge le_rfl (by decide))
      (by omega) (by simp only [Δ,List.length_cons]; omega)
      (.there (.there (.there h))) .here
  have no := (((Deduction.hyp (.there .here) :
    Deduction (mem u x :: Δ) b 0 0)).mp inc).intro
  have hx := (Deduction.hyp (p:=a) (Γ:=Δ) (.there .here)).mp no
  have c := Compose.transitive (Γ:=Δ) u x y (by omega)
    (by simp only [Δ,List.length_cons]; omega)
    (((p.weaken a).weaken b).enlarge le_rfl (by decide))
  have t := (c.mp hx).mp (Deduction.hyp (.there (.there h)))
  apply t.intro.intro.enlarge
  · have a₁ := memRank u x
    have b₁ := memRank u y
    have c₁ := epRank u y
    have d₁ := pickRank' u x
    simp only [a,b,formulaRank]; omega
  · decide

def alt (u x : Raw F) : Form F :=
  ((quotientMember u x).imp .falsum).imp (nameEquality u x)

def swapAlt (u x y : Raw F) : Form F :=
  (nameEquality x y).imp (((alt u x).imp (alt u y)).conj ((alt u y).imp (alt u x)))

theorem altRank (u x : Raw F) : formulaRank (alt u x) ≤ 64 := by
  have a := Rep.qrank u x
  have b := Rep.erank u x
  simp only [alt,formulaRank]; omega

theorem swapRank (u x y : Raw F) : formulaRank (swapAlt u x y) ≤ 80 := by
  have a := Rep.erank x y
  have b := altRank u x
  have c := altRank u y
  simp only [swapAlt,formulaRank]; omega

theorem eqAt (u x : R F) : nameEquality (nm u) (nm x) = ep u x :=
  ForcedFinish.Link.Accept.Rep.fill_eq ..

private theorem altAt (u x : R F) : alt (nm u) (nm x) = pickOne u x := by
  rw [alt,eqAt]
  rfl

theorem atVars (u x y : R F) (p : pairs Γ 110) (small : F.length ≤ 72)
    (short : Γ.length ≤ 72) :
    Deduction Γ (swapAlt (nm u) (nm x) (nm y)) 16000 14140 := by
  rw [swapAlt,eqAt,altAt,altAt]
  let Δ := ep x y :: Γ
  have l := send (Γ:=Δ) (x:=x) (y:=y) u ((p.weaken _).enlarge le_rfl (by decide))
    (by omega) (by rw [List.length_cons]; omega) .here
  have rev := swap (Γ:=Δ) (x:=x) (y:=y) ((p.weaken _).enlarge le_rfl (by decide))
    (by omega) (by rw [List.length_cons]; omega) .here
  have r := send (Γ:=ep y x :: Δ) (x:=y) (y:=x) u (((p.weaken _).weaken _).enlarge
    le_rfl (by decide)) (by omega) (by simp only [Δ,List.length_cons]; omega) .here
  apply (l.andI (rev.cut r)).intro.enlarge
  · have a := pickRank' u x
    have b := pickRank' u y
    have c := epRank x y
    have d := epRank y x
    simp only [formulaRank]; omega
  · decide

private theorem atValue (u x : R F) (y : Raw F) :
    (swapAlt (nm (up u)) (nm (up x)) top).instantiateFreeTop y =
      swapAlt (nm u) (nm x) y := by
  let σ : Actual (.raw :: F) F := VariableSubstitution.instantiateFreeTop y
  have a : inst (alt (nm (up u)) (nm (up x))) σ = alt (nm u) (nm x) :=
    congrArg₂ Formula.imp
      (congrArg₂ Formula.imp (subst_quotientMember (nm (up u)) (nm (up x)) σ) rfl)
      (subst_nameEquality (nm (up u)) (nm (up x)) σ)
  have b : inst (alt (nm (up u)) top) σ = alt (nm u) y :=
    congrArg₂ Formula.imp
      (congrArg₂ Formula.imp (subst_quotientMember (nm (up u)) top σ) rfl)
      (subst_nameEquality (nm (up u)) top σ)
  exact congrArg₂ Formula.imp (subst_nameEquality (nm (up x)) top σ)
    (congrArg₂ Formula.conj (congrArg₂ Formula.imp a b) (congrArg₂ Formula.imp b a))

private theorem applied (u x : R F) (y : Raw F) (p : pairs Γ 100)
    (small : F.length ≤ 70) (short : Γ.length ≤ 70) :
    Deduction Γ (swapAlt (nm u) (nm x) y) 16000 14150 := by
  have t := atVars (up u) (up x) .here ((Merge.liftPairs .raw p).enlarge le_rfl (by decide))
    (by rw [List.length_cons]; omega) (by simp only [liftHyps,List.length_map]; omega)
  have h := t.allI.allE y
  rw [show nm (.here : R (.raw :: F)) = top from rfl, atValue] at h
  apply h.enlarge
  · have := swapRank (nm (up u)) (nm (up x)) top
    omega
  · decide

theorem atTerm (u x : R F) (y : Raw F) (p : pairs Γ 138)
    (small : F.length ≤ 68) (short : Γ.length ≤ 68) :
    Deduction Γ (swapAlt (nm u) (nm x) y) 16000 14160 := by
  let a : Form F := .fromSentence RawRelationCodes.unorderedPairs
  have r : formulaRank a ≤ 1024 := by cases F <;> exact of_decide_eq_true rfl
  have t := applied (Γ:=a :: Γ) u x y
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
    (by omega) (by rw [List.length_cons]; omega)
  have b := swapRank (nm u) (nm x) y
  apply (p.cut t).enlarge
  · change max 5961 (max 16000 (formulaRank (a.imp (swapAlt (nm u) (nm x) y)))) ≤ 16000
    rw [formulaRank]; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.Quot.Move
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
section



/-! # Closing the four ground equality laws at the verifier input

The pair test is available before any condition or forcing name is chosen.
Equality in these formulas means bisimilarity of raw names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Input
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open CodeInduction.Quot
open CodeInduction.Quot.Input (add pairsAdd pairsAtContext)
open private CodeInduction.Quot.Input.introAll from Hub.CodeRankDown
open CodeInduction.Quot.Merge (pairs)

private def eqv (x y : CodeInduction.Quot.R F) := nameEquality (nm x) (nm y)
private def univ (p : Form (.raw :: F)) : Form F :=
  ((guard top).imp p).forallFreeTop Kind.raw

private theorem guardRank (F : Ctx) :
    formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl

private theorem refl (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (eqv .here .here)) 16000 14140 := by
  have e := Diagonal.reflexive (Γ:=add Γ) .here (by rw [List.length_cons]; omega)
    (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega)
    ((pairsAdd p).enlarge le_rfl (by decide))
  rw [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll e).enlarge
  · have := epRank (F:=.raw::F) .here .here
    simp only [formulaRank,guardRank]; omega
  · decide

private theorem symm (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ ((eqv (.there .here) .here).imp
      (eqv .here (.there .here))))) 16000 14140 := by
  let x : CodeInduction.Quot.R (.raw :: .raw :: F) := .there .here
  have e : Deduction (ep x .here :: add (add Γ)) (ep .here x) 16000 1730 :=
    Move.swap (((pairsAdd (pairsAdd p)).weaken _).enlarge le_rfl (by decide))
      (by simp only [List.length_cons]; omega)
      (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega) .here
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll e.intro)).enlarge
  · have a := epRank x .here
    have b := epRank .here x
    simp only [formulaRank_all,formulaRank,guardRank]; omega
  · decide

private theorem trans (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ (univ
      ((eqv (.there (.there .here)) (.there .here)).imp
        ((eqv (.there .here) .here).imp (eqv (.there (.there .here)) .here))))))
        16000 14140 := by
  let x : CodeInduction.Quot.R (.raw :: .raw :: .raw :: F) := .there (.there .here)
  let y : CodeInduction.Quot.R (.raw :: .raw :: .raw :: F) := .there .here
  have e := Compose.transitive (Γ:=add (add (add Γ))) x y .here
    (by simp only [List.length_cons]; omega)
    (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega)
    ((pairsAdd (pairsAdd (pairsAdd p))).enlarge le_rfl (by decide))
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll e))).enlarge
  · have a := epRank x y
    have b := epRank y .here
    have c := epRank x .here
    simp only [composition,formulaRank_all,formulaRank,guardRank]; omega
  · decide

private theorem congruent {x x' y y' : CodeInduction.Quot.R F} (p : pairs Γ 119)
    (small : F.length ≤ 72) (short : Γ.length ≤ 72)
    (h : Ref Γ (ep x x')) (e : Ref Γ (ep y y')) (m : Ref Γ (mem x y)) :
    Deduction Γ (mem x' y') 16000 14112 := by
  have r := Move.swap (p.enlarge le_rfl (by decide)) (by omega) (by omega) h
  have s := Move.container (p.enlarge le_rfl (by decide)) (by omega) (by omega) e m
  have t := Compose.transitive (Γ:=pick x y' :: liftHyps .raw Γ)
    (.there x') (.there x) .here
    (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    (((Compose.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  exact viaMember (t.enlarge le_rfl (by decide)) (r.enlarge le_rfl (by decide)) s

private theorem member (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ (univ (univ
      ((eqv (.there (.there (.there .here))) (.there (.there .here))).imp
        ((eqv (.there .here) .here).imp
          ((mem (.there (.there (.there .here))) (.there .here)).imp
            (mem (.there (.there .here)) .here)))))))) 16000 14140 := by
  let T := Kind.raw :: Kind.raw :: Kind.raw :: Kind.raw :: F
  let x : CodeInduction.Quot.R T := .there (.there (.there .here))
  let x' : CodeInduction.Quot.R T := .there (.there .here)
  let y : CodeInduction.Quot.R T := .there .here
  let Δ := mem x y :: ep y .here :: ep x x' :: add (add (add (add Γ)))
  have q : pairs Δ 119 :=
    ((((pairsAdd (pairsAdd (pairsAdd (pairsAdd p)))).weaken _).weaken _).weaken _)
  have u := congruent (x:=x) (x':=x') (y:=y) (y':=.here) q
    (by simp only [T,List.length_cons]; omega)
    (by simp only [Δ,add,liftHyps,List.length_map,List.length_cons]; omega)
    (.there (.there .here)) (.there .here) .here
  unfold Δ at u
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll u.intro.intro.intro)))).enlarge
  · have a := epRank x x'
    have b := epRank y .here
    have c := memRank x y
    have d := memRank x' .here
    simp only [formulaRank_all,formulaRank,guardRank,T] at *
    omega
  · decide

theorem eqReflAtSetup : Deduction start (Line.read eqRefl Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqRefl) (refl pairsAtContext (by decide) (by decide))

theorem eqSymmAtSetup : Deduction start (Line.read eqSymm Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqSymm) (symm pairsAtContext (by decide) (by decide))

theorem eqTransAtSetup : Deduction start (Line.read eqTrans Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqTrans) (trans pairsAtContext (by decide) (by decide))

theorem eqMemAtSetup : Deduction start (Line.read eqMem Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqMem) (member pairsAtContext (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.Order.Input

namespace Q5Bounds.Frontend.SetProof
open LaverWA0 SetProof.Order SetProof.Order.Input
variable {Ω : List (HF.Formula 1)}

def withEquality (Ω : List (HF.Formula 1)) :=
  closedAtInput eqRefl :: closedAtInput eqSymm :: closedAtInput eqTrans ::
    closedAtInput eqMem :: Ω

theorem Background.withEquality (b : Background Ω) : Background (SetProof.withEquality Ω) := by
  have m := b.consClosed eqMemAtSetup (by decide) (by decide)
  have t := m.consClosed eqTransAtSetup (by decide) (by decide)
  have s := t.consClosed eqSymmAtSetup (by decide) (by decide)
  exact s.consClosed eqReflAtSetup (by decide) (by decide)

theorem equalityAtInput (Ω : List (HF.Formula 1)) : Order.Equality (withEquality Ω) :=
  ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.tail _ (.head _)))⟩

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralQuotient
section



/-! # Literal membership yields quotient membership for arbitrary terms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Link.Accept
open private Link.Accept.Rep.representative Link.Accept.Rep.expose Link.Accept.Rep.repRank
  Link.Accept.Rep.fill_eq from Hub.CodeLinkUnary
open private Line.drop from Hub.ClassCost

theorem pairsStart :
    Deduction start (.fromSentence RawRelationCodes.unorderedPairs) 5961 126 := by
  have p := Local.Vacant.inSetup Quot.Input.pairsAtContext
  exact p.enlarge le_rfl (by decide)

private theorem selfMember (w : Raw F)
    (u : Variable F Kind.raw) (h : Deduction Γ (member (.fvar u) w) 0 0)
    (a : Deduction Γ (nameEquality (.fvar u) (.fvar u)) 16000 14001) :
    Deduction Γ (quotientMember (.fvar u) w) 16000 14004 := by
  have b : Deduction Γ ((member (.fvar u) w).conj (nameEquality (.fvar u) (.fvar u)))
      16000 14003 := by
    apply (h.andI a).enlarge _ (by decide)
    have m : formulaRank (member (.fvar u) w) = 0 := rfl
    have e := Rep.erank (.fvar u) (.fvar u)
    simp only [formulaRank,m]; omega
  have r : (Link.Accept.Rep.representative u w).instantiateFreeTop (.fvar u) =
      (member (.fvar u) w).conj (nameEquality (.fvar u) (.fvar u)) := by
    change (member (.fvar u) ((w.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop (.fvar u)))).conj _ = _
    rw [Line.drop]
    exact congrArg (Formula.conj _) (subst_nameEquality (.fvar (.there u)) top
      (VariableSubstitution.instantiateFreeTop (.fvar u)))
  rw [← r] at b
  rw [Link.Accept.Rep.expose]
  obtain ⟨t,tr,th⟩ := b
  refine ⟨Proof.exI _ (.fvar u) t,?_,?_⟩
  · rw [rank_exI]
    have e := Link.Accept.Rep.repRank u w
    simp only [sortRank]; omega
  · rw [height_exI]; omega

theorem quotient {x w : Raw F}
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 148)
    (small : F.length ≤ 96) (short : Γ.length ≤ 96)
    (h : Deduction Γ (member x w) k d) :
    Deduction Γ (quotientMember x w) (max k 16000) (max d 16000 + 20) := by
  let t := w.weakenFree Kind.raw
  have a : Deduction (liftHyps .raw Γ) (nameEquality top top) 16000 14000 := by
    rw [Link.Accept.Rep.fill_eq]
    apply Quot.Diagonal.reflexive .here _ _ (Quot.Compose.liftPairs .raw p)
    · simp only [List.length_cons]; omega
    · simp only [liftHyps,List.length_map]; omega
  have step := selfMember (Γ:=member top t :: liftHyps .raw Γ) t .here (.hyp .here)
    (a.weaken _)
  have b := step.intro.allI.allE x
  have r : ((member top t).imp (quotientMember top t)).instantiateFreeTop x =
      (member x w).imp (quotientMember x w) := by
    change (member x (t.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop x))).imp (inst (quotientMember top t)
      (VariableSubstitution.instantiateFreeTop x)) = _
    rw [subst_quotientMember]
    unfold t
    rw [Line.drop]
    rfl
  rw [r] at b
  refine (b.mp h).enlarge ?_ (by omega)
  have m : formulaRank (member top t) = 0 := rfl
  have e := Rep.qrank (.fvar .here) t
  simp only [formulaRank,m]
  omega

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralQuotient
