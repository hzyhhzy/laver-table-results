import StandardNumbers
import StandardLogic

/-! # The six fixed ZF axioms and the disjoint-family choice axiom in V -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open LaverWA0 WholenessProof VonNeumannArithmetic
open SetArithmetic (Holds Form)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open private LaverWA0.PureZFCore.neg LaverWA0.PureZFCore.conj LaverWA0.PureZFCore.ex
  LaverWA0.PureZFCore.bothWays LaverWA0.PureZFCore.disj
  LaverWA0.PureZFCore.subset LaverWA0.PureZFCore.empty LaverWA0.PureZFCore.successor
  from Q5Bounds.Theory.SetTheory
open private LaverWA0.WholenessProof.nonemptyMembers LaverWA0.WholenessProof.pairwiseDisjoint
  LaverWA0.WholenessProof.hasTransversal LaverWA0.WholenessProof.ex LaverWA0.WholenessProof.andF
  from Q5Bounds.Theory.Choice
open private LaverWA0.VonNeumannArithmetic.eval_iff from Q5Bounds.Theory.VonNeumannArithmetic

universe u
variable {n : Nat} {s : Fin n → ZFSet.{u}}

private theorem c_ex {p : Form (n+1)} :
    Holds mem (LaverWA0.PureZFCore.ex p) s ↔ ∃ x, Holds mem p (Fin.cases x s) := eval_ex _ _ _
private theorem c_and {p q : Form n} :
    Holds mem (LaverWA0.PureZFCore.conj p q) s ↔ Holds mem p s ∧ Holds mem q s := eval_and _ _ _ _
private theorem c_or {p q : Form n} :
    Holds mem (LaverWA0.PureZFCore.disj p q) s ↔ Holds mem p s ∨ Holds mem q s := eval_or _ _ _ _
private theorem c_iff {p q : Form n} :
    Holds mem (LaverWA0.PureZFCore.bothWays p q) s ↔ (Holds mem p s ↔ Holds mem q s) :=
  LaverWA0.VonNeumannArithmetic.eval_iff _ _ _ _

theorem core_valid (a : LaverWA0.PureZFCore.Axiom) :
    (pureSentence (LaverWA0.PureZFCore.sentence a)).satisfies (Env.empty (M:=V.{u})) := by
  rw [AxiomReading.readPure]
  change Holds mem.{u} (LaverWA0.PureZFCore.sentence a) Fin.elim0
  cases a <;> simp only [LaverWA0.PureZFCore.sentence,LaverWA0.PureZFCore.subset,LaverWA0.PureZFCore.empty,
    LaverWA0.PureZFCore.successor,c_iff,c_ex,c_and,c_or,eval_all,eval_mem,eval_eq,eval_imp]
  · exact fun x y h => ZFSet.ext h
  · exact fun x y => ⟨{x,y},fun _ => ZFSet.mem_pair⟩
  · exact fun x => ⟨ZFSet.sUnion x,fun _ => ZFSet.mem_sUnion⟩
  · intro x
    refine ⟨ZFSet.powerset x,fun z => ?_⟩
    exact ZFSet.mem_powerset.trans ⟨fun h _ t => h t,fun h _ t => h _ t⟩
  · refine ⟨ZFSet.range num.{u},⟨∅,ZFSet.mem_range.mpr ⟨0,rfl⟩,fun t => ZFSet.notMem_empty t⟩,?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨num (i+1),ZFSet.mem_range.mpr ⟨i+1,rfl⟩,succ_iff.mpr rfl⟩
  · rintro x ⟨z,hz⟩
    obtain ⟨y,b,e⟩ := ZFSet.regularity x (by rintro rfl; exact ZFSet.notMem_empty z hz)
    refine ⟨y,b,?_⟩
    intro w m k
    have hw : w ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨m,k⟩
    rw [e] at hw
    exact ZFSet.notMem_empty _ hw

private theorem ch_ex {p : Form (n+1)} :
    Holds mem (LaverWA0.WholenessProof.ex p) s ↔ ∃ x, Holds mem p (Fin.cases x s) := eval_ex _ _ _
private theorem ch_and {p q : Form n} :
    Holds mem (LaverWA0.WholenessProof.andF p q) s ↔ Holds mem p s ∧ Holds mem q s := eval_and _ _ _ _

theorem choice_valid : choice.satisfies (Env.empty (M:=V.{u})) := by
  rw [choice,AxiomReading.readPure]
  change Holds mem.{u} choiceFormula Fin.elim0
  simp only [choiceFormula, LaverWA0.WholenessProof.nonemptyMembers,LaverWA0.WholenessProof.pairwiseDisjoint,
    LaverWA0.WholenessProof.hasTransversal,ch_ex,ch_and,eval_all,eval_mem,eval_imp,eval_eq]
  intro x ne dis
  change (∀ y, y ∈ x → ∃ z, z ∈ y) at ne
  change (∀ y, y ∈ x → ∀ w, w ∈ x → ∀ z, z ∈ y → z ∈ w → y = w) at dis
  have get (i : x) : ∃ z, z ∈ i.val := ne _ i.property
  choose f hf using get
  refine ⟨ZFSet.range f,?_⟩
  intro y b
  let i : x := ⟨y,b⟩
  refine ⟨f i,hf i,ZFSet.mem_range_self i,?_⟩
  intro z yz hz
  obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hz
  exact congrArg f (Subtype.ext (dis _ j.property y b _ (hf j) yz))

#print axioms core_valid
#print axioms choice_valid
end Q5Bounds.StandardReading
end
