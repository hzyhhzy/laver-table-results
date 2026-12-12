import StandardCuts
import FullLanguage
import Soundness

/-! Classical arithmetic of all finite orders. Even granting every true
    Π⁰₁ sentence does not prove unboundedness of the first-row periods. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V Ctx)
open FiniteTypes.Lev
variable {g : Ctx}

/-- One universal block of numerical quantifiers over a bounded matrix. -/
inductive PiOne : {g : Ctx} → Form g → Prop where
  | matrix {g : Ctx} {a : Form g} : Bounded a → PiOne a
  | all {g : Ctx} {a : Form (n::g)} : PiOne a → PiOne (.all n a)

def TruePiOne (a : Form []) : Prop := PiOne a ∧ standardModel.sat a standardModel.empty

/-- Finitely many uses of true Π⁰₁ axioms, without any bound on their number. -/
def ProvesPlus (a : Form []) : Prop :=
  ∃ Γ : Hyps [], (∀ u, u ∈ Γ → TruePiOne u) ∧ Refute (a.neg :: Γ)

theorem transfer {S : Model} (h : S.TruePiOne) {a : Form g} (b : PiOne a)
    (t : ∀ e, standardModel.sat a e) : ∀ e, S.sat a e := by
  induction b with
  | matrix d => exact h d t
  | @all g a _ ih =>
    intro e
    apply (S.sat_all a e).mpr
    intro x
    apply ih _ (S.push e x)
    intro f
    let u : standardModel.Env g := fun v => f (.s v)
    have e' : @Model.push g n standardModel u (f .z) = @f := by
      funext i v; cases v <;> rfl
    rw [←e']
    exact (standardModel.sat_all a u).mp (t u) _

theorem soundPlus {S : Model} (H : S.Axioms) (h : S.TruePiOne) {a : Form []}
    (d : ProvesPlus a) : S.sat a S.empty := by
  obtain ⟨Γ,ok,z⟩ := d
  have k : S.Holds Γ S.empty := by
    intro b i
    apply transfer h (ok b i).1
    intro e
    have he : @e = @Model.empty standardModel := by funext k v;cases v
    rw [he]; exact (ok b i).2
  exact Classical.byContradiction fun v => S.sound H z _ (k.add v)

theorem firstRow_unprovable_with_truePiOne : ¬ ProvesPlus LT.unbounded := by
  obtain ⟨S,H,t,_,_,l⟩ := common_period_model
  exact fun d => l (soundPlus H t d)

theorem viaModel : ¬ Proves LT.unbounded := by
  obtain ⟨S,H,_,_,_,l⟩ := common_period_model
  exact fun d => l (S.proves H d)

/-- Reading the standard arithmetic formula in the same semantics as the model. -/
theorem ordinary :
    standardModel.sat LT.unbounded standardModel.empty ↔
      ∀ x : Nat, ∃ m : Nat, ∃ T : LaverLowerBounds.FiniteTable (2^m),
        ∀ p, 0 < p → (∀ b, T.mul 1 (p+b) = T.mul 1 b) → x < p :=
  (StdTruth.formula LT.unbounded standardModel.empty).trans LT.standard_meaning

theorem unbounded_iff :
    standardModel.sat LT.unbounded standardModel.empty ↔
    ∀ x : Nat, ∃ m : Nat, x < LT.p m :=
  (StdTruth.formula LT.unbounded standardModel.empty).trans LT.reading

#print axioms unbounded_iff
#print axioms ordinary
#print axioms soundPlus
#print axioms viaModel
#print axioms firstRow_unprovable_with_truePiOne
end ZOmega
