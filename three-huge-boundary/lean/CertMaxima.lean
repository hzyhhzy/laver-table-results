import CertGrowth
import Q5Bounds.Q5.Lower.LeastWitness

/-!
# Witness maxima for proofs with and without line sharing

Every proof tree can be printed as a sequence of lines at exactly the same
cost. In the reverse direction the cost can grow exponentially. At adjacent
diagonal inputs of the hierarchy this still yields nested witness sets.
The maxima below are actual maxima after adjoining zero for the empty case.
-/
set_option autoImplicit false
namespace Q5Bounds.Shared
open LaverWA0 WholenessProof RawEndpoint Q5 Q5.Lower
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {T : Theory lang}

private theorem extend_line {xs ys : List Line} {m n a : Nat} {x : Line}
    (prev : Valid T ys n) (before : xs ⊆ ys)
    (step : Step T ys x a) (pay : m = n + (x.cost + a)) :
    ∃ zs, Valid T zs m ∧ xs ⊆ zs ∧ x ∈ zs := by
  subst m
  exact ⟨x :: ys,.add prev step,fun _ h => List.mem_cons_of_mem _ (before h),List.mem_cons_self⟩

theorem print_tree {F : SortContext lang} {p : OpenFormula lang F}
    (d : HilbertDerivation T F p) {xs : List Line} {k : Nat} (prev : Valid T xs k) :
    ∃ ys, Valid T ys (k + proofSize d) ∧ xs ⊆ ys ∧ (⟨F,p⟩ : Line) ∈ ys := by
  induction d generalizing xs k with
  | logical_axiom a => exact extend_line prev (fun _ h => h) (.logic a) rfl
  | theory_axiom a => exact extend_line prev (fun _ h => h) (.theory a) rfl
  | modus_ponens l r il ir =>
    obtain ⟨ys,v,i,a⟩ := il prev
    obtain ⟨zs,w,j,b⟩ := ir v
    refine extend_line w (fun _ h => j (i h)) (.mp (j a) b) ?_
    simp only [Line.cost,proofSize]
    omega
  | forall_generalization _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line v i (.generalize a) ?_
    simp only [Line.cost,proofSize]
    omega
  | free_strengthening _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line v i (.strengthen a) ?_
    simp only [Line.cost,proofSize]
    omega
  | free_substitution r _ ih =>
    obtain ⟨_,v,i,a⟩ := ih prev
    refine extend_line v i (.subst r a) ?_
    simp only [Line.cost,proofSize]
    omega

theorem from_request {p : Matrix} (r : Request T p) : Proved T p (proofSize r) := by
  obtain ⟨xs,v,_,m⟩ := print_tree r .nil
  rw [Nat.zero_add] at v
  exact ⟨xs,v,m⟩

def lineWitnesses (T : Theory lang) (L : Nat) : Set Nat :=
  {n | ∃ p : Matrix, Bounded p ∧ ∃ k ≤ L, Proved T p k ∧ IsLeast {m | witnessed p m} n}

theorem tree_subset (T : Theory lang) (L : Nat) :
    leastWitnesses T L ⊆ lineWitnesses T L := by
  rintro n ⟨p,b,d,h,l⟩
  exact ⟨p,b,proofSize d,h,from_request d,l⟩

theorem line_subset (T : Theory lang) {x : Nat} (hx : 2 ≤ x) :
    lineWitnesses T (Hierarchy.fastEpsilon x) ⊆ leastWitnesses T (Hierarchy.fastEpsilon (x+1)) := by
  rintro n ⟨p,b,k,h,d,l⟩
  obtain ⟨r,e⟩ := to_request d
  exact ⟨p,b,r,e.le.trans ((Nat.pow_le_pow_right (by decide) h).trans (Two.exp_fast hx)),l⟩

/-- For any bounded set of naturals, the least upper bound is attained
unless the set is empty. Including zero handles both cases. -/
private theorem attained {S : Set Nat} {m : Nat} (u : m ∈ upperBounds S)
    (mn : ∀ k ∈ upperBounds S, m ≤ k) : IsGreatest (insert 0 S) m := by
  constructor
  · by_cases zero : m = 0
    · exact Or.inl zero
    refine Or.inr ?_
    by_contra miss
    have k := mn (m-1) (by
      intro n hn
      have le : n ≤ m := u hn
      have ne : n ≠ m := by rintro rfl; exact miss hn
      omega)
    omega
  · rintro n (rfl|h)
    · exact Nat.zero_le _
    · exact u h

theorem witness_maxima {m : Nat} (h : WitnessBound T m (Hierarchy.fastEpsilon 120))
    (hm : 0 < m) :
    ∃ a b, IsGreatest (insert 0 (leastWitnesses T (Hierarchy.fastEpsilon 119))) a ∧
      IsGreatest (insert 0 (lineWitnesses T (Hierarchy.fastEpsilon 119))) b ∧
      IsGreatest (insert 0 (leastWitnesses T (Hierarchy.fastEpsilon 120)))
        (maxLeastWitness T (Hierarchy.fastEpsilon 120)) ∧
      a ≤ b ∧ b ≤ maxLeastWitness T (Hierarchy.fastEpsilon 120) ∧
      maxLeastWitness T (Hierarchy.fastEpsilon 120) < m := by
  classical
  let A := leastWitnesses T (Hierarchy.fastEpsilon 119)
  let B := lineWitnesses T (Hierarchy.fastEpsilon 119)
  let C := leastWitnesses T (Hierarchy.fastEpsilon 120)
  have ab : A ⊆ B := tree_subset _ _
  have bc : B ⊆ C := line_subset T (x:=119) (by decide)
  have cu : ∃ b, b ∈ upperBounds C := by
    refine ⟨m,?_⟩
    rintro n ⟨p,b,d,le,l⟩
    obtain ⟨z,lt,t⟩ := h b d le
    exact (l.2 t).trans lt.le
  have bu : ∃ b, b ∈ upperBounds B := ⟨_,fun _ i => Nat.find_spec cu (bc i)⟩
  have au : ∃ b, b ∈ upperBounds A := ⟨_,fun _ i => Nat.find_spec bu (ab i)⟩
  have top := h.leastWitnesses_lt hm
  unfold maxLeastWitness at top ⊢
  rw [dif_pos cu] at top ⊢
  exact ⟨Nat.find au,Nat.find bu,
    attained (Nat.find_spec au) (fun _ => Nat.find_min' au),
    attained (Nat.find_spec bu) (fun _ => Nat.find_min' bu),
    attained (Nat.find_spec cu) (fun _ => Nat.find_min' cu),
    Nat.find_min' au (fun _ i => Nat.find_spec bu (ab i)),
    Nat.find_min' bu (fun _ i => Nat.find_spec cu (bc i)),top⟩

#print axioms from_request
#print axioms witness_maxima
end Q5Bounds.Shared
