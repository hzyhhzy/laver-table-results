import F1PA.HuBase

/-! Pure object-calculus steps used by both reductions. -/
namespace F1PA
open Laver.Arith
noncomputable section
variable {n m k : Nat} {Γ : Context n} {P Q R : Form n}

theorem addHyp (p : Proof Γ P) (q : Form n) : Proof (q :: Γ) P :=
  .weak p (fun _ h => List.mem_cons_of_mem _ h)

theorem firstHyp (Γ : Context n) (p : Form n) : Proof (p::Γ) p := .hyp (List.Mem.head _)

theorem cut (p : Proof Γ P) (q : Proof (P::Γ) Q) : Proof Γ Q := .mp (.intro q) p

theorem liftProof (p : Proof Γ P) : Proof (raiseCtx Γ) P.lift := by
  have a : Proof (P::Γ) (.all P.lift) := .gen (firstHyp (raiseCtx Γ) _)
  exact .fresh (cut p a)

theorem compose (p : Proof Γ (P.imp Q)) (q : Proof Γ (Q.imp R)) :
    Proof Γ (P.imp R) :=
  .intro (.mp (addHyp q _) (.mp (addHyp p _) (firstHyp _ _)))

theorem lift_sub (s : Sub n m) (t : Term n) :
    t.lift.sub s.up = (t.sub s).lift := by
  induction t with
  | var i => simp [Term.lift,Term.sub,Sub.up]
  | num => rfl
  | add a b l r | mul a b l r | pow a b l r => simp only [Term.lift,Term.sub,l,r]

theorem sub_trans_term (s : Sub n m) (t : Sub m k) (a : Term n) :
    (a.sub s).sub t = a.sub (fun i => (s i).sub t) := by
  induction a with
  | var | num => rfl
  | add _ _ l r | mul _ _ l r | pow _ _ l r => simp only [Term.sub,l,r]

theorem sub_trans (s : Sub n m) (t : Sub m k) (p : Form n) :
    (p.sub s).sub t = p.sub (fun i => (s i).sub t) := by
  induction p generalizing m k with
  | eq | lt => simp only [Form.sub,sub_trans_term]
  | neg _ h => simp only [Form.sub,h]
  | imp _ _ h g => simp only [Form.sub,h,g]
  | all p h =>
    simp only [Form.sub,h]
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa [Sub.up] using (lift_sub t (s j))

theorem sub_identity_term (a : Term n) : a.sub Term.var = a := by
  induction a with
  | var | num => rfl
  | add _ _ l r | mul _ _ l r | pow _ _ l r => simp only [Term.sub,l,r]

theorem sub_identity (p : Form n) : p.sub Term.var = p := by
  induction p with
  | eq | lt => simp only [Form.sub,sub_identity_term]
  | neg _ h => simp only [Form.sub,h]
  | imp _ _ h g => simp only [Form.sub,h,g]
  | @all n p h =>
    have e : Sub.up (Term.var : Sub n n) = Term.var := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    simp only [Form.sub,e,h]

theorem lift_drop (a : Term n) (t : Term n) : a.lift.sub (Sub.plug t) = a := by
  induction a with
  | var i => rfl
  | num => rfl
  | add _ _ l r | mul _ _ l r | pow _ _ l r => simp only [Term.lift,Term.sub,l,r]

theorem underBinder (A : Form (n+1)) :
    (A.sub (Sub.shift n).up).inst (.var 0) = A := by
  unfold Form.inst
  rw [sub_trans]
  have e : (fun i => ((Sub.shift n).up i).sub (Sub.plug (.var 0))) = Term.var := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact lift_drop ((Sub.shift n) j) _
  rw [e,sub_identity]

theorem acceptHere {D : Form (n+1)} {Λ : Context (n+1)} (h : Proof Λ D) :
    Proof Λ (Form.ex D).lift := by
  change Proof Λ (Form.ex (D.sub (Sub.shift n).up))
  apply Proof.exI (.var 0)
  rw [underBinder]
  exact h

def line (L A : Form n) (D : Form (n+1)) : Form n :=
  .all (.imp (.and L.lift D) A.lift)
def block (L A : Form n) (D : Form (n+1)) : Form n :=
  .imp (.and L (.ex D)) A

theorem pack {L A : Form n} {D : Form (n+1)} (h : Proof Γ (line L A D)) :
    Proof Γ (block L A D) := by
  let B := L.and (.ex D)
  have b := firstHyp Γ B
  have l : Proof (raiseCtx (B::Γ)) L.lift := liftProof (.fst b)
  have a : Proof (raiseCtx (B::Γ)) ((L.lift.and D).imp A.lift) :=
    .fresh (addHyp h _)
  exact .intro (.exE (.snd b) (.mp (addHyp a _) (.pair (addHyp l _) (firstHyp _ _))))

theorem unpack {L A : Form n} {D : Form (n+1)} (h : Proof Γ (block L A D)) :
    Proof Γ (line L A D) := by
  let Λ := (L.lift.and D)::raiseCtx Γ
  have e := firstHyp (raiseCtx Γ) (L.lift.and D)
  have d : Proof Λ (Form.ex D).lift := acceptHere (.snd e)
  have w : Proof Λ ((L.lift.and (Form.ex D).lift).imp A.lift) := addHyp (liftProof h) _
  exact .gen (.intro (.mp w (.pair (.fst e) d)))

theorem map2 {p q : Form 2} {Γ : Context 0} (h : Proof Γ (.all (.all p)))
    (g : Proof (raiseCtx (raiseCtx Γ)) p → Proof (raiseCtx (raiseCtx Γ)) q) :
    Proof Γ (.all (.all q)) := .gen (.gen (g (.fresh (.fresh h))))

def specialize2 (P : Form 2) (b a : Term 1) : Form 1 :=
  ((P.sub (Sub.shift 0).up.up).sub (Sub.plug b).up).inst a

theorem use2 {P Q : Form 2} {Γ : Context 1} (b a : Term 1)
    (h : Proof Γ (Form.lift (.all (.all (.imp P Q))))) :
    Proof Γ ((specialize2 P b a).imp (specialize2 Q b a)) :=
  .spec (.spec h b) a

end
end F1PA
