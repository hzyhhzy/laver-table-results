import CertObstruction

/-!
# Shared Hilbert proofs

An earlier line is reusable for free. Each written line and the data of
the rule used there are charged once. The order of the list is reversed,
so that the newest line is at the head. Expansion into a proof tree costs
strictly less than two to the power of the total line cost.
-/
set_option autoImplicit false
namespace Q5Bounds.Shared
open LaverWA0 WholenessProof RawEndpoint Q5 Q5.Lower
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

structure Line where
  ctx : SortContext lang
  formula : OpenFormula lang ctx

def Line.cost (x : Line) := x.ctx.length + formulaSize x.formula + 1

inductive Step (T : Theory lang) (seen : List Line) : Line → Nat → Prop
  | logic {F p} (a : HilbertBaseAxiom lang (free:=F) p) :
      Step T seen ⟨F,p⟩ (annotationSize a)
  | theory {F : SortContext lang} {p : Sentence lang} (a : T p) :
      Step T seen ⟨F,Formula.fromSentence p⟩ 0
  | mp {F : SortContext lang} {p q : OpenFormula lang F} :
      ⟨F,p⟩ ∈ seen → ⟨F,.imp p q⟩ ∈ seen → Step T seen ⟨F,q⟩ 0
  | generalize {F s} {p : OpenFormula lang (s :: F)} :
      ⟨s :: F,p⟩ ∈ seen → Step T seen ⟨F,p.forallFreeTop s⟩ 0
  | strengthen {F s} {p : OpenFormula lang F} :
      ⟨s :: F,p.weakenFree s⟩ ∈ seen → Step T seen ⟨F,p⟩ 0
  | subst {F G : SortContext lang} (r : VariableSubstitution lang F [] G)
      {p : OpenFormula lang F} :
      ⟨F,p⟩ ∈ seen → Step T seen ⟨G,p.substituteFree r⟩ (substitutionSize r)

inductive Valid (T : Theory lang) : List Line → Nat → Prop
  | nil : Valid T [] 0
  | add {xs n x a} :
      Valid T xs n → Step T xs x a → Valid T (x :: xs) (n + (x.cost + a))

def Proved (T : Theory lang) (p : Matrix) (n : Nat) :=
  ∃ xs, Valid T xs n ∧ ⟨[],translation (.existsE Item1IntrinsicQuantified.N p)⟩ ∈ xs

variable {T : Theory lang} {xs : List Line} {x : Line} {k a : Nat}

private def Expandable (T : Theory lang) (xs : List Line) (n : Nat) :=
  ∀ x ∈ xs, ∃ d : HilbertDerivation T x.ctx x.formula, proofSize d < 2^n

private theorem pay (k c a : Nat) : 2 * 2^k + c + a ≤ 2^(k+(c+1+a)) := by
  suffices h : ∀ s : Nat, 2 * 2^k + s ≤ 2^(k+(s+1)) by
    rw [show c+1+a = c+a+1 by omega, Nat.add_assoc (2*2^k)]
    exact h _
  intro s
  induction s with
  | zero => rw [Nat.zero_add, Nat.pow_succ]; omega
  | succ s ih =>
    rw [← Nat.add_assoc k, Nat.pow_succ]
    have h := Nat.two_pow_pos (k+(s+1))
    omega

private theorem expand (prev : Expandable T xs k) (j : Step T xs x a) :
    ∃ d : HilbertDerivation T x.ctx x.formula, proofSize d < 2^(k+(x.cost+a)) := by
  have pos : 0 < 2^k := Nat.two_pow_pos _
  suffices h : ∃ d : HilbertDerivation T x.ctx x.formula,
      proofSize d < 2*2^k + (x.ctx.length + formulaSize x.formula) + a by
    obtain ⟨d,h⟩ := h
    exact ⟨d,h.trans_le (pay k _ a)⟩
  cases j with
  | logic ax =>
    refine ⟨.logical_axiom ax,?_⟩
    simp only [proofSize]
    omega
  | theory t =>
    refine ⟨.theory_axiom t,?_⟩
    simp only [proofSize]
    omega
  | mp l r =>
    obtain ⟨d,hd⟩ := prev _ l
    obtain ⟨e,he⟩ := prev _ r
    refine ⟨.modus_ponens d e,?_⟩
    simp only [proofSize]
    omega
  | generalize l =>
    obtain ⟨d,hd⟩ := prev _ l
    refine ⟨.forall_generalization d,?_⟩
    simp only [proofSize]
    omega
  | strengthen l =>
    obtain ⟨d,hd⟩ := prev _ l
    refine ⟨.free_strengthening d,?_⟩
    simp only [proofSize]
    omega
  | subst r l =>
    obtain ⟨d,hd⟩ := prev _ l
    refine ⟨.free_substitution r d,?_⟩
    simp only [proofSize]
    omega

theorem tree (v : Valid T xs k) (x : Line) (j : x ∈ xs) :
    ∃ d : HilbertDerivation T x.ctx x.formula, proofSize d < 2^k := by
  induction v generalizing x with
  | nil => cases j
  | @add ys n y b _ h ih =>
    rcases List.mem_cons.mp j with rfl | t
    · exact expand ih h
    · obtain ⟨d,hd⟩ := ih _ t
      exact ⟨d,hd.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n _))⟩

theorem to_request {p : Matrix} (d : Proved T p k) : ∃ r : Request T p, proofSize r < 2^k := by
  obtain ⟨_,h,t⟩ := d
  exact tree h _ t

private theorem raise {l n m : Nat} (h : k ≤ Two.tower l n) (u : Two.tower (l+1) n ≤ m) :
    2^k ≤ m := by
  rw [Two.tower] at u
  exact (Nat.pow_le_pow_right (by decide) h).trans u

theorem room : Two.tower 11 1 ≤ Hierarchy.fastEpsilon 120 := by
  rw [← Hierarchy.level_eq]
  have mono : Monotone (fun i => Hierarchy.level i 120) :=
    monotone_nat_of_le_succ (fun i => Two.level_le_next i 120)
  exact (Two.tower_le_level (n:=120) (by decide)).trans (mono (by decide : 1 ≤ 120))

theorem length {p : Matrix} {goal : Nat → Prop}
    (h : Cert.Obstruction p goal) (d : Proved ZFCthreeHuge p k) :
    Two.tower 10 1 < k ∧ Hierarchy.fastEpsilon 120 < 2^k := by
  obtain ⟨r,hr⟩ := to_request d
  have ht := ((h.fast r).2.2).trans hr
  exact ⟨lt_of_not_ge (fun a => ht.not_ge (raise a room)),ht⟩

theorem witness {m : Nat} (h : WitnessBound T m symbolLimit)
    {p : Matrix} (b : Bounded p) (d : Proved T p k) (c : k ≤ Two.tower 10 1) :
    ∃ n < m, witnessed p n := by
  obtain ⟨r,hr⟩ := to_request d
  exact h b r (hr.le.trans (raise c (room.trans epsilon_le_limit)))

#print axioms tree
#print axioms length
#print axioms witness
end Q5Bounds.Shared
