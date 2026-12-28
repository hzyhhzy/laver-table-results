import F1PA.Statement
import F1PA.Logic

/-! Reduction in Laver.Arith.Proof itself. The Π/Σ binders involved here
are object-language binders, including the input variable and the proof tape.
None of the open derivations is installed as a Lean axiom. -/
namespace F1PA
open Laver.Arith LaverReflection
noncomputable section

def compiled (mode : Kind) := Form.all (Form.all (block Legal Answer (Check mode)))
def verified (mode : Kind) := Form.ex (Check mode)
def Halt : Form 1 := halts (slot 0) 1

theorem normal_form (mode : Kind) : PA ((RF mode).iff (compiled mode)) := by
  exact .pair (.intro (map2 (firstHyp [] (RF mode)) pack))
    (.intro (map2 (firstHyp [] (compiled mode)) unpack))

theorem project_ex {n : Nat} {p q : Form (n+1)} {Γ : Context n}
    (h : Proof Γ (.ex (p.and q))) : Proof Γ (.ex p) :=
  .exE h (acceptHere (.fst (firstHyp _ _)))

theorem check_legal (mode : Kind) {Γ : Context 3} (h : Proof Γ (Check mode)) :
    Proof Γ Legal.lift :=
  project_ex (p := Instance.sub (Sub.shift 2).up) (q := Body mode) h

theorem verified_legal (mode : Kind) {Γ : Context 2} (h : Proof Γ (verified mode)) :
    Proof Γ Legal :=
  .exE h (check_legal mode (firstHyp _ _))

def simple (mode : Kind) : Form 0 := .all (.all ((verified mode).imp Eval))

theorem simplify_reflection (mode : Kind) : PA ((RF mode).iff (simple mode)) := by
  apply Proof.pair
  · apply Proof.intro
    have b := pack (L := Legal) (A := Answer) (D := Check mode)
      (Proof.fresh (Proof.fresh (firstHyp [] (RF mode))))
    apply Proof.gen; apply Proof.gen; apply Proof.intro
    have t := firstHyp (raiseCtx (raiseCtx [RF mode])) (verified mode)
    exact .snd (.mp (addHyp b _) (.pair (verified_legal mode t) t))
  · apply Proof.intro
    have b : Proof (raiseCtx (raiseCtx [simple mode])) ((verified mode).imp Eval) :=
      .fresh (.fresh (firstHyp [] (simple mode)))
    apply Proof.gen; apply Proof.gen
    apply unpack (L := Legal) (D := Check mode) (A := Answer)
    apply Proof.intro
    have h := firstHyp (raiseCtx (raiseCtx [simple mode])) (Accepted mode)
    exact .pair (.fst h) (.mp (addHyp b _) (.snd h))

/-- A derivation for a rejected-instance argument at the two free slots b,a.
The remaining proof code is bound by 'verified'. -/
def Extract : Prop :=
  Proof [verified .cone,Tot.lift.lift] Eval

/-- This is the proof compiler obligation, with no truth or reflection
assumption. It still needs the ZF derivation and syntactic tape construction. -/
def ReplaceScheme : Prop := Proof [] ((verified .seg).imp (verified .cone))

theorem lower_cone (derive : Extract) : PA (Tot.imp (RF .cone)) := by
  have p : PA (Tot.imp (simple .cone)) := .intro (.gen (.gen (.intro derive)))
  exact compose p (.snd (simplify_reflection .cone))

theorem cone_seg (compiler : ReplaceScheme) : PA ((RF .cone).imp (RF .seg)) := by
  change Proof [] ((RF .cone).imp (.all (.all (line Legal Answer (Check .seg)))))
  apply Proof.intro
  have p := firstHyp [] (RF .cone)
  have r : Proof (raiseCtx (raiseCtx [RF .cone])) (block Legal Answer (Check .cone)) :=
    pack (.fresh (.fresh p))
  apply Proof.gen; apply Proof.gen; apply unpack; apply Proof.intro
  let Γ := raiseCtx (raiseCtx [RF .cone])
  have h := firstHyp Γ (Legal.and (verified .seg))
  have c : Proof ((Legal.and (verified .seg))::Γ) ((verified .seg).imp (verified .cone)) :=
    .weak compiler (fun _ e => (List.not_mem_nil e).elim)
  exact .mp (addHyp r _) (.pair (.fst h) (.mp c (.snd h)))

theorem lower (derive : Extract) (compiler : ReplaceScheme) : PA (Tot.imp (RF .seg)) :=
  compose (lower_cone derive) (cone_seg compiler)

/-- One fixed formula code and the one-parameter list [x]. No metatheoretic
family of proofs indexed by *standard* naturals can fill these fields. -/
def args : Term 1 := cons (slot 0) (N 0) 1

structure RunCode where
  code : Term 1
  closedCode : ∃ t : Term 0, code = t.lift
  generate : Proof [] (specialize2 (verified .seg) code args)
  decode : Proof [] ((specialize2 Eval code args).imp Halt)

theorem upper (C : RunCode) : PA ((RF .seg).imp Tot) := by
  apply Proof.intro
  have rf : Proof [RF .seg] (simple .seg) :=
    .mp (addHyp (.fst (simplify_reflection .seg)) _) (firstHyp _ _)
  change Proof [RF .seg] (.all Halt)
  apply Proof.gen
  have q := use2 (P := verified .seg) (Q := Eval) C.code args (liftProof rf)
  exact .mp (addHyp C.decode _) (.mp q (addHyp C.generate _))

/-- Conditional PA reduction for the corollary on p.34. -/
theorem reduceTarget (derive : Extract) (compiler : ReplaceScheme) (C : RunCode) : Target :=
  Proof.pair (lower derive compiler) (upper C)

end
end F1PA
