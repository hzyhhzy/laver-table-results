import Hub.ClassCost
import Hub.CodeForcedFinish
import Hub.GraphRank
import Hub.CodeChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
section




namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open SetArithmetic (rename)
open GraphKit (depth)

variable {n m k d h : Nat}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction

open private Line.rename_comp from Hub.ClassCost

theorem Deriv.cut {s e : Nat} (a : Deriv Δ p k d) (b : Deriv (p :: Δ) q s e) :
    Deriv Δ q (max (max s (price (.imp p q))) k) (max (e+2) d+1) :=
  b.impI.mp a

private theorem renameId (p : HF.Formula n) : rename id p = p := by
  induction p with
  | all p ih =>
    rw [rename, show (Fin.cases 0 (Fin.succ ∘ id) : Fin (_+1) → Fin (_+1)) = id
      from funext (Fin.cases rfl fun _ => rfl),ih]
  | imp p q a b => exact congrArg₂ _ a b
  | _ => rfl

/-- A premise quantified over a set may be used at the fresh slot
of a different binder. Weakening free variables is simultaneous. -/
theorem Deriv.fresh {u : HF.Formula (n+1)} (a : Deriv Δ (.all u) k d) :
    Deriv (Δ.map (rename Fin.succ)) u (max k (price (.all u))) (d+2) := by
  have b := a.subst Fin.succ
  rw [rename] at b
  have c := b.allE 0
  rw [Line.rename_comp,
    show (atSlot (0 : Fin (n+1))) ∘ Fin.cases 0 (Fin.succ ∘ Fin.succ) =
      (id : Fin (n+1) → Fin (n+1)) from funext (Fin.cases rfl fun _ => rfl),renameId] at c
  simpa only [price,depth,GraphKit.depth_rename] using c

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetLogic
section


/-! # Conjunction and existential rules in the pure set calculus

The conjunction has enough depth to pay for double negation of either
component. Existential elimination introduces one fresh slot and lifts
the refutation of the conclusion into that slot.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (andF ex)
open GraphKit (depth depth_and depth_ex)

variable {n k d e : Nat} {Δ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem pushHyp (a : Deriv Δ p k d) (u : HF.Formula n) :
    Deriv (u :: Δ) p k d :=
  a.weaken fun _ h => List.mem_cons_of_mem _ h

private theorem project {u : HF.Formula n} (f : Deriv Δ (andF p q) k d)
    (room : price (andF p q) ≤ k) (small : depth u + 2 ≤ depth (andF p q))
    (bad : Deriv (q :: p :: u.imp .bot :: Δ) .bot 0 1) :
    Deriv Δ u k (d+24) := by
  have a := (pushHyp f (u.imp .bot)).mp bad.impI.impI
  apply a.impI.classical.enlarge
  · simp only [price,depth_and,depth,Nat.max_zero] at room small ⊢
    omega
  · omega

theorem Deriv.left (f : Deriv Δ (andF p q) k d) (room : price (andF p q) ≤ k) :
    Deriv Δ p k (d+24) := by
  apply project f room (by rw [depth_and]; omega)
  have h : Deriv (q :: p :: p.imp .bot :: Δ) (p.imp .bot) 0 0 := .hyp (by simp)
  exact h.mp (.hyp (by simp))

theorem Deriv.right (f : Deriv Δ (andF p q) k d) (room : price (andF p q) ≤ k) :
    Deriv Δ q k (d+24) := by
  apply project f room (by rw [depth_and]; omega)
  have h : Deriv (q :: p :: q.imp .bot :: Δ) (q.imp .bot) 0 0 := .hyp (by simp)
  exact h.mp (.hyp (by simp))

theorem Deriv.andI (a : Deriv Δ p k d) (b : Deriv Δ q k e)
    (room : price (andF p q) ≤ k) : Deriv Δ (andF p q) k (max d e + 24) := by
  let refute := p.imp (q.imp .bot)
  have h : Deriv (refute :: Δ) refute 0 0 := .hyp List.mem_cons_self
  apply ((h.mp (pushHyp a refute)).mp (pushHyp b refute)).impI.enlarge
  · exact max_le (max_le (max_le (Nat.zero_le _) le_rfl) le_rfl) room
  · omega

theorem Deriv.exI {p : HF.Formula (n+1)} (i : Fin n)
    (a : Deriv Δ (rename (atSlot i) p) k d) (room : price (ex p) ≤ k) :
    Deriv Δ (ex p) k (d+12) := by
  let forbid := HF.Formula.all (p.imp .bot)
  have h : Deriv (forbid :: Δ) forbid 0 0 := .hyp List.mem_cons_self
  have no : Deriv (forbid :: Δ) ((rename (atSlot i) p).imp .bot)
      (max 0 (price forbid)) 2 := h.allE i
  apply (no.mp (pushHyp a forbid)).impI.enlarge
  · have small : price forbid ≤ k := by
      simp only [forbid,price,depth_ex,depth,Nat.max_zero] at room ⊢
      omega
    exact max_le (max_le (max_le (Nat.zero_le _) small) le_rfl) room
  · omega

/-- Use the most recent slot as a witness in any open scope, including
one with hypotheses added after the slot was introduced. -/
theorem Deriv.exFresh {p : HF.Formula (n+1)} {Θ : List (HF.Formula (n+1))}
    (a : Deriv Θ p k d) (room : price (ex p) ≤ k) :
    Deriv Θ (rename Fin.succ (ex p)) k (d+12) := by
  let forbid := HF.Formula.all (p.imp .bot)
  have h : Deriv [forbid] forbid 0 0 := .hyp List.mem_cons_self
  have no : Deriv (rename Fin.succ forbid :: Θ) (p.imp .bot)
      (max 0 (price forbid)) 2 := by
    apply h.fresh.weaken
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact List.mem_cons_self
  apply (no.mp (pushHyp a (rename Fin.succ forbid))).impI.enlarge
  · have small : price forbid ≤ k := by
      simp only [forbid,price,depth_ex,depth,Nat.max_zero] at room ⊢
      omega
    have rank : price (rename Fin.succ (ex p)) ≤ k := by
      rw [price,GraphKit.depth_rename]
      exact room
    exact max_le (max_le (max_le (Nat.zero_le _) small) le_rfl) rank
  · omega

theorem Deriv.exE {p : HF.Formula (n+1)} (f : Deriv Δ (ex p) k d)
    (b : Deriv (p :: Δ.map (rename Fin.succ)) (rename Fin.succ q) k e)
    (hf : price (ex p) + 64 ≤ k) (hq : price q + 64 ≤ k) :
    Deriv Δ q k (max d e + 48) := by
  let Ω := q.imp .bot :: Δ
  have lifted : Deriv (p :: Ω.map (rename Fin.succ))
      ((rename Fin.succ q).imp .bot) 0 0 := by
    apply Deriv.hyp
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have body : Deriv (p :: Ω.map (rename Fin.succ)) (rename Fin.succ q) k e := by
    apply b.weaken
    intro u h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have no := (lifted.mp body).impI.allI (Δ := Ω)
  have bad := (pushHyp f (q.imp .bot)).mp no
  apply bad.impI.classical.enlarge
  · simp only [price,depth_ex,depth,Nat.max_zero] at hf hq ⊢
    omega
  · omega

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise
section


/-! # Bounding set formulas and specializing under a renaming -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private CodeInduction.Line.rename_comp from Hub.ClassCost

variable {n m k d r B : Nat}

/-- A hypothesis contributes its own depth. Modus ponens takes a
subformula of its implication, and substitution preserves depth. -/
theorem Deriv.depth_le {Δ : List (HF.Formula n)} {p : HF.Formula n}
    (a : Deriv Δ p r d) (hyps : ∀ u ∈ Δ, depth u ≤ B) (room : r ≤ B) : depth p ≤ B := by
  induction a with
  | hyp i => exact hyps _ i
  | impI _ _ | classical _ _ | allI _ _ =>
    unfold price at room
    omega
  | mp _ _ ih _ =>
    have h := ih hyps (le_trans (le_max_left ..) room)
    rw [depth] at h
    omega
  | allE _ _ _ =>
    rw [depth_rename]
    rw [price,depth] at room
    omega
  | subst _ σ ih =>
    rw [depth_rename]
    apply ih _ room
    intro u hu
    have h := hyps _ (List.mem_map_of_mem (f := rename σ) hu)
    rw [depth_rename] at h
    exact h
  | weaken _ incl ih => exact ih (fun u hu => hyps u (incl u hu)) room
  | enlarge _ rank _ ih => exact ih hyps (rank.trans room)

/-- Specialization fills the bound slot and keeps the old renaming
on every free slot, even when it identifies variables. -/
theorem Deriv.specialise {Δ : List (HF.Formula m)} {p : HF.Formula (n+1)}
    {ρ : Fin n → Fin m} (a : Deriv Δ (rename ρ (.all p)) k d)
    (i : Fin m) (h : price (.all p) ≤ k) :
    Deriv Δ (rename (Fin.cases i ρ) p) k (d+2) := by
  rw [rename] at a
  have t := a.allE i
  have eq : atSlot i ∘ Fin.cases 0 (Fin.succ ∘ ρ) = Fin.cases i ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [CodeInduction.Line.rename_comp,eq] at t
  apply t.enlarge _ le_rfl
  exact max_le le_rfl (by simpa only [price,depth,depth_rename] using h)

end Q5Bounds.Frontend.SetProof
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
section



/-! # Costed arithmetic in the verifier's numerical sort

All arithmetic here is derived from the frontend PA leaves. Induction
is performed with numerical parameters alone. Substitution then permits
arbitrary terms and additional assumptions in the caller's scope.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

private abbrev Eqn (Γ : Assumptions F) (x y : Num F) (d : Nat) :=
  Deduction Γ (.equal x y) 16 d

private theorem refl (x : Num F) : Eqn Γ x x 0 :=
  ⟨.eqRefl x, by change 0 ≤ 16; decide, le_rfl⟩

private theorem sym (h : Eqn Γ x y d) : Eqn Γ y x (d+2) := by
  let p : Formula language [.num] F := .equal (.bvar .here) (x.weakenBound Kind.num)
  have a : Eqn Γ x x 0 := refl x
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! a
  simpa [p] using! h.eqSubstBound p b

private theorem trans (h : Eqn Γ x y d) (g : Eqn Γ y z e) :
    Eqn Γ x z (max d (e+1) + 1) := by
  let p : Formula language [.num] F := .equal (x.weakenBound Kind.num) (.bvar .here)
  have b : Deduction Γ (p.instantiateTop y) 16 d := by simpa [p] using! h
  simpa [p] using! g.eqSubstBound p b

private theorem liftSucc (h : Eqn Γ x y d) : Eqn Γ (succ x) (succ y) (d+2) := by
  let p : Formula language [.num] F := .equal ((succ x).weakenBound Kind.num)
    (.app (σ := language) .succ (.cons (.bvar .here) .nil))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (succ x)
  simpa [p] using! h.eqSubstBound p b

private theorem liftLeft (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (plus x z) (plus y z) (d+2) := by
  let p : Formula language [.num] F := .equal ((plus x z).weakenBound Kind.num)
    (.app (σ := language) .add (.cons (.bvar .here) (.cons (z.weakenBound Kind.num) .nil)))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (plus x z)
  simpa [p] using! h.eqSubstBound p b

private theorem liftRight (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (plus z x) (plus z y) (d+2) := by
  let p : Formula language [.num] F := .equal ((plus z x).weakenBound Kind.num)
    (.app (σ := language) .add (.cons (z.weakenBound Kind.num) (.cons (.bvar .here) .nil)))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (plus z x)
  simpa [p] using! h.eqSubstBound p b

private abbrev N (B F : Ctx) := FirstOrder.Term language B F .num
private abbrev Z {B F} : N B F := .app (σ := language) .zero .nil
private abbrev S {B F} (x : N B F) : N B F := .app (σ := language) .succ (.cons x .nil)
private abbrev A {B F} (x y : N B F) : N B F := .app (σ := language) .add (.cons x (.cons y .nil))
private abbrev M {B F} (x y : N B F) : N B F := .app (σ := language) .mul (.cons x (.cons y .nil))
private abbrev U {B F} : N (.num::B) F := .bvar .here
private abbrev V {B F} : N (.num::.num::B) F := .bvar (.there .here)

private theorem az (x : Num F) : Deduction Γ (.equal (plus x zero) x) 8 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .addZero)
  have a : Deduction Γ (.forallE .num (.equal (A U Z) U)) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound x).enlarge (by change 3 ≤ 8; decide) le_rfl

private theorem asucc (x y : Num F) : Deduction Γ (.equal (plus x (succ y)) (succ (plus x y))) 8 2 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .addSucc)
  have a : Deduction Γ (.forallE .num (.forallE .num (.equal (A V (S U)) (S (A V U))))) 4 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  have b : Deduction Γ (.forallE .num (.equal (A (x.weakenBound Kind.num) (S U)) (S (A (x.weakenBound Kind.num) U)))) 5 1 := a.allEBound x
  have h := (b.allEBound y).enlarge (show 5 ≤ 8 by decide) le_rfl
  simpa [plus,succ] using! h

private theorem addZero (x : Num F) : Eqn Γ (plus x zero) x 1 :=
  (az x).enlarge (by decide) le_rfl

private theorem addSucc (x y : Num F) : Eqn Γ (plus x (succ y)) (succ (plus x y)) 2 :=
  (asucc x y).enlarge (by decide) le_rfl

theorem ltSucc (x : Num F) : Deduction Γ (lt x (succ x)) 8 8 := by
  let p : Formula language [.num] F := .equal ((plus x (succ zero)).weakenBound Kind.num) (S U)
  have a : Deduction Γ (p.instantiateTop (plus x zero)) 8 2 := by
    simpa [p] using! asucc (Γ := Γ) x zero
  have b := (az x).eqSubstBound p a
  unfold lt
  refine Deduction.exIBound (k := 8) _ zero ?_
  simpa [p] using! b.enlarge (show _ ≤ 8 from le_rfl) (show 3 ≤ 7 by decide)

private theorem lessOfAdd (z : Num F) (h : Eqn Γ (plus x z) y d) :
    Deduction Γ (lt x (succ y)) 16 (d+6) := by
  have a := trans (addSucc x z) (liftSucc h)
  unfold lt
  refine Deduction.exIBound (k := 16) _ z ?_
  have h : Eqn Γ (plus x (succ z)) (succ y) (d+5) := a.enlarge le_rfl (by omega)
  simpa using! h

private theorem inst {G : Ctx} (σ : Actual G F) {p : Form G}
    (a : Deduction [] p 16 d) :
    Deduction Γ (p.substituteFree σ) 16 (d+1+Γ.length) := by
  obtain ⟨q,r,h⟩ := a
  refine ⟨(Proof.subst σ q).useLemma, ?_, ?_⟩
  · rw [rank_useLemma,rank]; exact r
  · rw [height_useLemma,height]; omega

private theorem inductionAt {G : Ctx} (params : ∀ i ∈ G, i = Kind.num)
    (small : G.length ≤ 2) (a b : Num (.num :: G))
    (base : Deduction [] ((Formula.equal a b).instantiateFreeTop zero) 16 d)
    (step : Deduction [.equal a b] (atSuccessor (.equal a b)) 16 d) :
    Deduction [] (.equal a b) 16 (d+9) := by
  obtain ⟨u,ur,uh⟩ := base
  obtain ⟨v,vr,vh⟩ := step
  let p := Formula.equal a b
  have ar : Arithmetic p := rfl
  let h := Proof.paInduction (Γ := []) p params ar u v
  refine ⟨Proof.allEHere (p := p) (h.lift .num), ?_, ?_⟩
  · erw [rank_allEHere,rank_lift]
    apply max_le
    · apply (rank_paInduction _ _ _ _ _).trans
      exact max_le (max_le ur vr) (by change 0 + max 8 (2*G.length + 6) ≤ 16; omega)
    · change 3 ≤ 16; decide
  · erw [height_allEHere,height_lift,height_paInduction,List.length_nil]
    apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
    · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right vh 2) (Nat.add_le_add_right uh 1)).trans (by omega))
    · omega

private abbrev seq1 (x : Num F) : Actual [.num] F :=
  VariableSubstitution.cons x VariableSubstitution.empty
private abbrev seq2 (x y : Num F) : Actual [.num,.num] F :=
  VariableSubstitution.cons x (seq1 y)
private abbrev seq3 (x y z : Num F) : Actual [.num,.num,.num] F :=
  VariableSubstitution.cons x (seq2 y z)

private theorem zeroAdd (x : Num F) : Eqn Γ (plus zero x) x (Γ.length + 20) := by
  let n : Num [.num] := .fvar .here
  have h : Eqn [] (plus zero n) n (10+9) := by
    apply inductionAt (G := []) (by simp) (by decide)
    · exact (addZero _).enlarge le_rfl (by decide)
    · have ih : Eqn [.equal (plus zero n) n] (plus zero n) n 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (addSucc zero n) (liftSucc ih)).enlarge le_rfl (by decide)
  exact (inst (seq1 x) h).enlarge le_rfl (by omega)

private theorem succAdd (x y : Num F) :
    Eqn Γ (plus (succ x) y) (succ (plus x y)) (Γ.length + 24) := by
  let a : Num [.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num] := .fvar .here
  let p := Formula.equal (plus (succ a) n) (succ (plus a n))
  have h : Deduction [] p 16 (14+9) := by
    apply inductionAt (G := [.num]) (by simp) (by decide)
    · let t : Num [.num] := .fvar .here
      exact (trans (addZero (succ t)) (sym (liftSucc (addZero t)))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus (succ a) n) (succ (plus a n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (addSucc (succ a) n) (liftSucc (trans ih (sym (addSucc a n))))).enlarge
        le_rfl (by decide)
  exact (inst (seq2 y x) h).enlarge le_rfl (by omega)

private theorem comm (x y : Num F) :
    Eqn Γ (plus x y) (plus y x) (Γ.length + 48) := by
  let a : Num [.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num] := .fvar .here
  let p := Formula.equal (plus a n) (plus n a)
  have h : Deduction [] p 16 (38+9) := by
    apply inductionAt (G := [.num]) (by simp) (by decide)
    · let t : Num [.num] := .fvar .here
      exact (trans (addZero t) (sym (zeroAdd t))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus a n) (plus n a) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (trans (addSucc a n) (liftSucc ih)) (sym (succAdd n a))).enlarge
        le_rfl (by decide)
  exact (inst (seq2 y x) h).enlarge le_rfl (by omega)

private theorem assoc (x y z : Num F) :
    Eqn Γ (plus (plus x y) z) (plus x (plus y z)) (Γ.length + 28) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (plus (plus a b) n) (plus a (plus b n))
  have h : Deduction [] p 16 (18+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      exact (trans (addZero (plus s t)) (sym (liftRight s (addZero t)))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus (plus a b) n) (plus a (plus b n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (trans (addSucc (plus a b) n) (liftSucc ih))
        (sym (trans (liftRight a (addSucc b n)) (addSucc a (plus b n))))).enlarge le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private def Part (Γ : Assumptions F) (x y : Num F) (d : Nat) : Prop :=
  ∃ t, Eqn Γ (plus x t) y d

private theorem self (x : Num F) : Part Γ x x 1 := ⟨zero, addZero x⟩

private theorem more (z : Num F) (a : Part Γ x y d) :
    Part Γ x (plus y z) (max d Γ.length + 34) := by
  obtain ⟨t,h⟩ := a
  exact ⟨plus t z, (trans (sym (assoc x t z)) (liftLeft z h)).enlarge le_rfl (by omega)⟩

private theorem before (z : Num F) (a : Part Γ x y d) :
    Part Γ x (plus z y) (max d Γ.length + 54) := by
  obtain ⟨t,h⟩ := more z a
  exact ⟨t, (trans h (comm y z)).enlarge le_rfl (by omega)⟩

private theorem strict (a : Part Γ x y d) :
    Deduction Γ (lt x (succ y)) 16 (d+6) := by
  obtain ⟨t,h⟩ := a
  exact lessOfAdd t h

/-- The five registers of a single search all fit the common limit. -/
theorem room (a b c d e : Num F) :
    Deduction Γ (lt a (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt b (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt c (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt d (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt e (limit a b c d e)) 32 (Γ.length + 256) := by
  let l := plus a b
  let r := plus c (plus d e)
  exact ⟨(strict (more r (more b (self a)))).enlarge (by decide) (by omega),
    (strict (more r (before a (self b)))).enlarge (by decide) (by omega),
    (strict (before l (more (plus d e) (self c)))).enlarge (by decide) (by omega),
    (strict (before l (before c (more e (self d))))).enlarge (by decide) (by omega),
    (strict (before l (before c (before d (self e))))).enlarge (by decide) (by omega)⟩

private theorem mulZero (x : Num F) : Eqn Γ (times x zero) zero 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .mulZero)
  have a : Deduction Γ (.forallE .num (.equal (M U Z) Z)) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound x).enlarge (by change 3 ≤ 16; decide) le_rfl

private theorem mulSucc (x y : Num F) :
    Eqn Γ (times x (succ y)) (plus (times x y) x) 2 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .mulSucc)
  have a : Deduction Γ (.forallE .num (.forallE .num (.equal (M V (S U)) (A (M V U) V)))) 4 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  let v := x.weakenBound Kind.num
  have b : Deduction Γ (.forallE .num (.equal (M v (S U)) (A (M v U) v))) 5 1 := a.allEBound x
  have h := (b.allEBound y).enlarge (show 5 ≤ 16 by decide) le_rfl
  simpa [v,times,plus,succ] using! h

private theorem mulLeft (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (times x z) (times y z) (d+2) := by
  let p : Formula language [.num] F := .equal ((times x z).weakenBound Kind.num)
    (M U (z.weakenBound Kind.num))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (times x z)
  simpa [p] using! h.eqSubstBound p b

private theorem mulRight (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (times z x) (times z y) (d+2) := by
  let p : Formula language [.num] F := .equal ((times z x).weakenBound Kind.num)
    (M (z.weakenBound Kind.num) U)
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (times z x)
  simpa [p] using! h.eqSubstBound p b

private theorem exchange (a b c f : Num F) :
    Eqn Γ (plus (plus a b) (plus c f)) (plus (plus a c) (plus b f)) (Γ.length+64) := by
  have h := trans (Γ := Γ) (sym (assoc b c f))
    (trans (liftLeft f (comm b c)) (assoc c b f))
  apply (trans (trans (assoc a b (plus c f)) (liftRight a h)) (sym (assoc a c (plus b f)))).enlarge
  · exact le_rfl
  · omega

private theorem addMul (x y z : Num F) :
    Eqn Γ (times (plus x y) z) (plus (times x z) (times y z)) (Γ.length + 88) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (times (plus a b) n) (plus (times a n) (times b n))
  have h : Deduction [] p 16 (78+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      have rhs := trans (Γ := []) (liftRight (times s zero) (mulZero t))
        (trans (addZero (times s zero)) (mulZero s))
      exact (trans (mulZero (plus s t)) (sym rhs)).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (times (plus a b) n) (plus (times a n) (times b n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      have rhs := trans (Γ := [p]) (liftLeft (times b (succ n)) (mulSucc a n))
        (liftRight (plus (times a n) a) (mulSucc b n))
      have lhs := trans (mulSucc (plus a b) n) (liftLeft (plus a b) ih)
      exact (trans (trans lhs (exchange (times a n) (times b n) a b)) (sym rhs)).enlarge
        le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private theorem mulAdd (x y z : Num F) :
    Eqn Γ (times x (plus y z)) (plus (times x y) (times x z)) (Γ.length + 60) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (times a (plus b n)) (plus (times a b) (times a n))
  have h : Deduction [] p 16 (50+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      have rhs := trans (Γ := []) (liftRight (times s t) (mulZero s)) (addZero (times s t))
      exact (trans (mulRight s (addZero t)) (sym rhs)).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (times a (plus b n)) (plus (times a b) (times a n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      have rhs := trans (Γ := [p]) (liftRight (times a b) (mulSucc a n))
        (sym (assoc (times a b) (times a n) a))
      have lhs := trans (Γ := [p]) (mulRight a (addSucc b n)) (mulSucc a (plus b n))
      exact (trans (trans lhs (liftLeft a ih)) (sym rhs)).enlarge le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private theorem addParts {u v : Num F} (a : Part Γ x y d) (b : Part Γ u v e) :
    Part Γ (plus x u) (plus y v) (max (max d e) (Γ.length + 64) + 8) := by
  obtain ⟨s,h⟩ := a
  obtain ⟨t,g⟩ := b
  have both := trans (liftLeft (plus u t) h) (liftRight y g)
  exact ⟨plus s t, (trans (exchange x u s t) both).enlarge le_rfl (by omega)⟩

private theorem square {s : Num F} (h : Eqn Γ (plus x s) y 0) :
    Part Γ (times x x) (times y y) (Γ.length+104) := by
  have l := trans (Γ := Γ) (liftLeft (times s (plus x s)) (sym (mulAdd x x s)))
    (sym (addMul x s (plus x s)))
  have r := trans (mulLeft (plus x s) h) (mulRight y h)
  exact ⟨plus (times x s) (times s (plus x s)),
    (trans (sym (assoc _ _ _)) (trans l r)).enlarge le_rfl (by omega)⟩

private theorem strictEq (a : Part Γ x y d) (h : Eqn Γ x z e) :
    Deduction Γ (lt z (succ y)) 16 (max d e + 12) := by
  obtain ⟨t,g⟩ := a
  have b := trans (liftLeft t (sym h)) g
  exact (lessOfAdd t b).enlarge le_rfl (by omega)

private theorem boundLeft {X Y s t : Num F}
    (a : Eqn Γ (plus x s) X 0) (b : Eqn Γ (plus y t) Y 0)
    (h : Eqn Γ (plus (times y y) x) z 4) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+200) := by
  have l := before (times X X) (square b)
  have r := before (times X Y) (more Y (show Part Γ x X 0 from ⟨s,a⟩))
  exact (strictEq (addParts l r) h).enlarge le_rfl (by omega)

private theorem boundRight {X Y s t : Num F}
    (a : Eqn Γ (plus x s) X 0) (b : Eqn Γ (plus y t) Y 0)
    (h : Eqn Γ (plus (plus (times x x) x) y) z 4) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+200) := by
  have l := more (times Y Y) (square a)
  have r := before (times X Y)
    (addParts (show Part Γ x X 0 from ⟨s,a⟩) (show Part Γ y Y 0 from ⟨t,b⟩))
  have u := trans (sym (assoc (times x x) x y)) h
  exact (strictEq (addParts l r) u).enlarge le_rfl (by omega)

private theorem pairBranch {X Y s t : Num F}
    (a : Ref Γ (.equal (plus x s) X)) (b : Ref Γ (.equal (plus y t) Y))
    (p : Ref Γ (pair x y z)) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+208) := by
  have ax (u : Form F) : Eqn (u :: Γ) (plus x s) X 0 :=
    (Deduction.hyp (.there a)).enlarge (by decide) le_rfl
  have by' (u : Form F) : Eqn (u :: Γ) (plus y t) Y 0 :=
    (Deduction.hyp (.there b)).enlarge (by decide) le_rfl
  have pl : Deduction (lt x y :: Γ) (pair x y z) 0 0 := .hyp (.there p)
  have pr : Deduction ((lt x y).neg :: Γ) (pair x y z) 0 0 := .hyp (.there p)
  have l := boundLeft (z := z) (ax _) (by' _)
    ((pl.left.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) (by decide))
  have r := boundRight (z := z) (ax _) (by' _)
    ((pr.right.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) (by decide))
  obtain ⟨u,ur,uh⟩ := l
  obtain ⟨v,vr,vh⟩ := r
  refine ⟨Proof.byCases (lt x y) u v, ?_, ?_⟩
  · simp only [Proof.byCases,rank]
    change max (max v.rank 2) (max (max u.rank 2) 5) ≤ 16
    omega
  · simp only [Proof.byCases,height]
    rw [List.length_cons] at uh vh
    omega

private abbrev value (i : Variable F Kind.num) : Num F := .fvar i

private theorem takeLt {q : Form F} (i j : Variable F Kind.num)
    (h : Ref Γ (lt (value i) (value j)))
    (body : Deduction (.equal (plus (value (.there i)) (succ (value .here))) (value (.there j)) ::
      liftHyps .num Γ) (q.weakenFree Kind.num) 16 d)
    (small : formulaRank q = 0) :
    Deduction Γ q 16 (d+4) := by
  let c := Formula.equal (plus (value (F := .num::F) (.there i)) (succ (value .here))) (value (.there j))
  apply (Deduction.exE (b := c) (.hyp h) body).enlarge
  · rw [small]; change 16 ≤ 16; decide
  · omega

private theorem pairFrom (i j k I J : Variable F Kind.num)
    (a : Ref Γ (lt (value i) (value I))) (b : Ref Γ (lt (value j) (value J)))
    (p : Ref Γ (pair (value i) (value j) (value k))) :
    Deduction Γ (lt (value k) (cap (value I) (value J))) 16 (Γ.length+224) := by
  let s : Form (.num :: F) :=
    .equal (plus (value (.there i)) (succ (value .here))) (value (.there I))
  let t : Form (.num :: .num :: F) :=
    .equal (plus (value (.there (.there j))) (succ (value .here))) (value (.there (.there J)))
  let Δ := s :: liftHyps .num Γ
  let Θ := t :: liftHyps .num Δ
  have up {G : Ctx} {Ξ : Assumptions G} {f : Form G} (r : Ref Ξ f) :
      Nonempty (Ref (liftHyps Kind.num Ξ) (f.weakenFree Kind.num)) := by
    induction r with
    | here => exact ⟨.here⟩
    | there _ ih => obtain ⟨r⟩ := ih; exact ⟨.there r⟩
  obtain ⟨b'⟩ := up b
  obtain ⟨p'⟩ := up p
  obtain ⟨p''⟩ := up (Ξ := Δ) (.there p')
  let w (u : Variable F Kind.num) : Num (.num :: .num :: F) := value (.there (.there u))
  have h := pairBranch (Γ := Θ) (x := w i) (y := w j) (z := w k) (X := w I) (Y := w J)
    (s := succ (value (.there .here))) (t := succ (value .here)) (.there .here) .here (.there p'')
  have m := takeLt (Γ := Δ) (q := lt (value (.there k)) (cap (value (.there I)) (value (.there J))))
    (.there j) (.there J) (.there b') h rfl
  apply (takeLt (q := lt (value k) (cap (value I) (value J))) i I a m rfl).enlarge le_rfl
  simp only [Θ,Δ,liftHyps,List.length_cons,List.length_map]; omega

private abbrev five : Ctx := [.num,.num,.num,.num,.num]

/-- Both arms of the pairing graph fit the same cap. The inputs to
the cap may strictly exceed the particular coordinates of this pair. -/
theorem pairBound {X Y : Num F} {r : Nat} (hx : Deduction Γ (lt x X) r d)
    (hy : Deduction Γ (lt y Y) r d) (p : Deduction Γ (pair x y z) r d) :
    Deduction Γ (lt z (cap X Y)) (max r 32) (max d Γ.length + 256) := by
  let i : Variable five Kind.num := .here
  let j : Variable five Kind.num := .there .here
  let k : Variable five Kind.num := .there (.there .here)
  let I : Variable five Kind.num := .there (.there (.there .here))
  let J : Variable five Kind.num := .there (.there (.there (.there .here)))
  let Δ := [pair (value i) (value j) (value k), lt (value j) (value J), lt (value i) (value I)]
  have h := pairFrom (Γ := Δ) i j k I J (.there (.there .here)) (.there .here) .here
  let σ : Actual five F :=
    VariableSubstitution.cons x (VariableSubstitution.cons y (seq3 z X Y))
  have u : Deduction Γ ((lt x X).imp ((lt y Y).imp ((pair x y z).imp (lt z (cap X Y))))) 16
      (231 + Γ.length) := inst σ (p := (lt (value i) (value I)).imp ((lt (value j) (value J)).imp
        ((pair (value i) (value j) (value k)).imp (lt (value k) (cap (value I) (value J))))))
        h.intro.intro.intro
  exact (((u.mp hx).mp hy).mp p).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComponent
section



/-! # The second component of a paired request

The root may equal its request. The predecessor axiom separates a zero
difference from a positive difference, so equality can be passed straight
to the inclusive readout rule.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Numeric (upTo)

open private Numeric.shift from Hub.CodeChild

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

private def hasPred (i : Variable F Kind.num) : Form F :=
  (.equal (number (.there i)) (succ (number .here)) : Form (.num :: F)).existsFreeTop Kind.num

private theorem predecessor (i : Variable F Kind.num) :
    Deduction Γ ((Formula.equal (number i) zero).disj (hasPred i)) 16 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .predecessor)
  have a : Deduction Γ (.forallE .num ((Formula.equal U Z).disj (.existsE .num (.equal V (S U))))) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound (number i)).enlarge (by change 3 ≤ 16; decide) le_rfl

private abbrev positive (i : Variable F Kind.num) (Γ : Assumptions F) :=
  Formula.equal (number (.there i)) (succ (number (F := .num :: F) .here)) ::
    liftHyps .num (hasPred i :: Γ)

private theorem splitPred (i j k : Variable F Kind.num)
    (l : Deduction (.equal (number i) zero :: Γ) (upTo j k) 16 d)
    (r : Deduction (positive i Γ) (upTo (.there j) (.there k)) 16 d) :
    Deduction Γ (upTo j k) 16 (d+10) := by
  let c := Formula.equal (number (.there i)) (succ (number (F := .num :: F) .here))
  have u : Deduction (hasPred i :: Γ) (upTo j k) 16 (d+4) := by
    apply (Deduction.exE (b := c) (q := upTo j k) (.hyp .here) r).enlarge
    · change 16 ≤ 16; decide
    · omega
  obtain ⟨p,pr,ph⟩ := predecessor (Γ := Γ) i
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨p.orE a b,?_,?_⟩
  · simp only [orE,Proof.rank]
    change max p.rank (max (max b.rank 2) (max (max a.rank 2) 6)) ≤ 16
    omega
  · simp only [orE,height]; omega

private theorem zeroDiff (i j t : Variable F Kind.num)
    (e : Ref Γ (.equal (number t) zero))
    (h : Ref Γ (.equal (plus (number i) (number t)) (number j))) :
    Deduction Γ (upTo i j) 16 20 := by
  have eq : Eqn Γ (number t) zero 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (number i) (number t)) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  obtain ⟨u,ur,uh⟩ := trans (sym a) (trans (liftRight (number i) eq) (addZero (number i)))
  refine ⟨u.orR, ?_, ?_⟩
  · simp only [orR,rank]; change max u.rank 2 ≤ 16; omega
  · simp only [orR,height]; omega

private theorem positiveDiff (i j t n : Variable F Kind.num)
    (e : Ref Γ (.equal (number t) (succ (number n))))
    (h : Ref Γ (.equal (plus (number i) (number t)) (number j))) :
    Deduction Γ (upTo i j) 16 20 := by
  have eq : Eqn Γ (number t) (succ (number n)) 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (number i) (number t)) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  have u := trans (liftRight (number i) (sym eq)) a
  have v : Deduction Γ (lt (number i) (number j)) 16 10 := by
    refine Deduction.exIBound (k := 16) _ (number n) ?_
    exact u.enlarge le_rfl (by decide)
  obtain ⟨v,vr,vh⟩ := v
  refine ⟨v.orL, ?_, ?_⟩
  · simp only [orL,rank]; change max v.rank 2 ≤ 16; omega
  · simp only [orL,height]; omega

private abbrev three : Ctx := [.num,.num,.num]

private theorem leOfAdd (i j : Variable F Kind.num) (t : Num F)
    (h : Eqn Γ (plus (number i) t) (number j) d) :
    Deduction Γ (upTo i j) 16 (max d (Γ.length + 32) + 1) := by
  let a : Variable three Kind.num := .here
  let b : Variable three Kind.num := .there .here
  let c : Variable three Kind.num := .there (.there .here)
  let q := Formula.equal (plus (number a) (number c)) (number b)
  have e : Deduction [q] (upTo a b) 16 (20+10) := by
    apply splitPred c
    · exact zeroDiff a b c .here (.there .here)
    · exact positiveDiff (.there a) (.there b) (.there c) .here .here (.there (.there .here))
  have u : Deduction Γ ((Formula.equal (plus (number i) t) (number j)).imp (upTo i j))
      16 (32+Γ.length) := inst (seq3 (number i) (number j) t) (p := q.imp (upTo a b)) e.intro
  exact (u.mp h).enlarge le_rfl (by omega)

private theorem squareZero (i j : Variable F Kind.num) (x : Num F)
    (e : Ref Γ (.equal (number i) zero))
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 80) := by
  have eq : Eqn Γ (number i) zero 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (times (number i) (number i)) x) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  have square := trans (mulRight (number i) eq) (mulZero (number i))
  have b := trans (liftLeft x (trans eq (sym square))) a
  exact (leOfAdd i j x b).enlarge le_rfl (by omega)

private theorem squareSucc (i j n : Variable F Kind.num) (x : Num F)
    (e : Ref Γ (.equal (number i) (succ (number n))))
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 80) := by
  have eq : Eqn Γ (number i) (succ (number n)) 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (times (number i) (number i)) x) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  let t := times (number i) (number n)
  have square := trans (mulRight (number i) eq) (mulSucc (number i) (number n))
  have b := trans (liftLeft x (trans (comm (number i) t) (sym square))) a
  have c := trans (sym (assoc (number i) t x)) b
  exact (leOfAdd i j (plus t x) c).enlarge le_rfl (by omega)

private theorem squareSum (i j : Variable F Kind.num) (x : Num F)
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 94) := by
  apply (splitPred (Γ := Γ) (d := Γ.length + 84) i i j _ _).enlarge le_rfl le_rfl
  · exact (squareZero i j x .here (.there h)).enlarge le_rfl (by rw [List.length_cons]; omega)
  · let z : Num (.num :: F) := x.weakenFree Kind.num
    have u : Ref (positive i Γ)
        (.equal (plus (times (number (.there i)) (number (.there i))) z) (number (.there j))) :=
      .there (.there (Numeric.shift .num h))
    apply (squareSucc (Γ := positive i Γ) (.there i) (.there j) .here z .here u).enlarge le_rfl
    simp only [positive,liftHyps,List.length_cons,List.length_map]; omega

private theorem component (i j : Variable F Kind.num) (x : Num F)
    (p : Ref Γ (pair x (number i) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 112) := by
  let u := lt x (number i)
  have l : Deduction (u :: Γ) (upTo i j) 16 (Γ.length + 104) := by
    have f : Deduction (u :: Γ) (pair x (number i) (number j)) 0 0 := .hyp (.there p)
    have a := f.left.mp (.hyp .here)
    apply (a.cut (squareSum i j x .here)).enlarge
    · change 16 ≤ 16; decide
    · rw [List.length_cons,List.length_cons]; omega
  have r : Deduction (u.neg :: Γ) (upTo i j) 16 (Γ.length + 104) := by
    have f : Deduction (u.neg :: Γ) (pair x (number i) (number j)) 0 0 := .hyp (.there p)
    let t := plus (times x x) x
    have a : Eqn (u.neg :: Γ) (plus t (number i)) (number j) 2 :=
      (f.right.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) le_rfl
    apply (leOfAdd i j t (trans (comm (number i) t) a)).enlarge le_rfl
    rw [List.length_cons]; omega
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := r
  refine ⟨Proof.byCases u a b,?_,?_⟩
  · simp only [Proof.byCases,rank]
    change max (max b.rank 2) (max (max a.rank 2) 5) ≤ 16
    omega
  · simp only [Proof.byCases,height]; omega

/-- For a decoded pair the second component is at most the input.
The comparison has exactly the orientation needed by `Numeric.guardedRoot`. -/
theorem pairUpTo (i j : Variable F Kind.num) {x : Num F} {r : Nat}
    (p : Deduction Γ (pair x (number i) (number j)) r d) :
    Deduction Γ (upTo i j) (max r 32) (max d Γ.length + 256) := by
  apply (p.cut (component i j x .here)).enlarge
  · change max r (max 16 3) ≤ _
    omega
  · rw [List.length_cons]; omega

end Q5Bounds.Frontend.CodeInduction.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComponent
