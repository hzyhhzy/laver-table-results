import Model
import Calculus

/-! The ordinary proof system is sound in every model satisfying the
    displayed axioms, also when the number sort is nonstandard. -/
set_option autoImplicit false
namespace ZOmega.Model
open FiniteTypes (Lev V VN Ctx wk keepArg)
open FiniteTypes.Lev
variable {S : Model} {g : Ctx} {Γ : Hyps g} {e : S.Env g} {k : Lev}

def Holds (S : Model) (Γ : Hyps g) (e : S.Env g) := ∀ a, a ∈ Γ → S.sat a e
theorem Holds.add {a : Form g} (h : S.Holds Γ e) (t : S.sat a e) :
    S.Holds (a::Γ) e := by
  intro b i
  rcases List.mem_cons.mp i with rfl|j
  · exact t
  exact h _ j
theorem Holds.more (h : S.Holds Γ e) (x : S.D k) :
    S.Holds (ZOmega.more k Γ) (S.push e x) := by
  intro a i
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp i
  rw [Form.up,S.sat_ren]
  exact h _ j

theorem equation (A : S.Arithmetic) (h : S.Holds Γ e) {x y} (d : Eqn Γ x y) :
    S.val e x = S.val e y := by
  induction d with
  | hyp i => exact h _ i
  | notNe i => exact Classical.byContradiction (h _ i)
  | ge i => exact Classical.byContradiction (h _ i)
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | step _ ih => exact congrArg S.suc ih
  | inj _ ih => exact A.injective _ _ ih
  | congr o _ _ a b => simp only [val,a,b]
  | addZ => exact A.addZ _
  | addS => exact A.addS _ _
  | mulZ => exact A.mulZ _
  | mulS => exact A.mulS _ _
  | powZ => exact A.powZ _
  | powS => exact A.powS _ _
  | subZ => exact A.subZ _
  | subS => exact A.subS _ _
  | zSub => exact A.zSub _
  | divZ => exact A.divZ _
  | modZ => exact A.modZ _
  | division => exact A.division _ _
  | remainder => exact A.remainder _ _

theorem impossible (A : S.Arithmetic) (h : S.Holds Γ e) (d : Conflict Γ) : False := by
  cases d with
  | impossible _ u => exact A.nonzero _ (equation A h u)
  | diff i u => exact h _ i (equation A h u)
  | deny i u => exact h _ i (equation A h u)
  | lt i u => exact h _ i (equation A h u)

theorem sound (A : S.Axioms) (d : Refute Γ) : ∀ e, S.Holds Γ e → False := by
  induction d with
  | clash a i j => exact fun _ h => h _ j (h _ i)
  | cut a _ _ u v =>
    intro e h
    by_cases z : S.sat a e
    · exact u _ (h.add z)
    · exact v _ (h.add z)
  | thin i _ u => exact fun _ h => u _ (fun a j => h a (i a j))
  | dn i _ u => exact fun _ h => u _ (h.add (Classical.byContradiction (h _ i)))
  | pair i _ u => exact fun _ h => u _ ((h.add (h _ i).2).add (h _ i).1)
  | @branch g Γ a b i _ _ u v =>
    intro e h
    by_cases z : S.sat a e
    · exact v _ (h.add (fun l => h _ i ⟨z,l⟩))
    exact u _ (h.add z)
  | fresh i _ d =>
    intro e h
    obtain ⟨x,hx⟩ := h _ i
    exact d _ ((h.more x).add hx)
  | @useAt _ _ _ a x i _ d =>
    exact fun e h => d _ (h.add (fun z => h _ i ⟨e x,(S.sat_at a x e).mp z⟩))
  | nonempty k _ d =>
    exact fun _ h => d _ (h.more (Classical.choice (A.inhabited k)))
  | arithmetic d => exact fun _ h => impossible A.toArithmetic h d
  | eval t _ d =>
    intro e h
    apply d _ ((h.more (S.val e t)).add ?_)
    rw [value,sat,test,val,val_ren];rfl
  | replace a x y i j _ d =>
    intro e h
    have l := (S.sat_at a x e).mp (h _ j)
    rw [show e x = e y from h _ i] at l
    exact d _ (h.add ((S.sat_at a y e).mpr l))
  | zero _ d => exact fun _ h => d _ ((h.more S.zero).add rfl)
  | succ x _ d => exact fun e h => d _ ((h.more (S.suc (e x))).add rfl)
  | induction a x i _ _ u v =>
    intro e h
    apply h _ i
    apply (S.sat_at a x e).mpr
    apply A.induction a e
    · exact Classical.byContradiction fun z => u _ (((h.more S.zero).add (a:=a.neg) z).add rfl)
    intro m ih
    apply Classical.byContradiction
    intro z
    have l : S.sat (a.up n) (S.push (S.push e m) (S.suc m)) :=
      (S.sat_ren a (wk n) _).mpr ih
    exact v _ (((((h.more m).more (S.suc m)).add (a:=(a.ren (keepArg n n)).neg)
      (fun q => z ((S.sat_keep a (i:=n) e (S.suc m) m).mp q))).add l).add rfl)
  | @collect g k Γ a _ d =>
    intro e h
    obtain ⟨y,hy⟩ := A.comprehension a e
    exact d _ ((h.more y).add ((S.sat_def a e y).mpr hy))
  | @ext _ k _ x y u i j l =>
    intro e h
    have eq : e x = e y := by
      apply A.extensionality
      intro b
      exact (S.sat_iff _ _ _).mp ((S.sat_all _ _).mp (h _ i) b)
    have m : S.mem (pwr k) (e u) (e x) := h _ j
    rw [eq] at m
    exact h _ l m

theorem proves (A : S.Axioms) {a : Form []} (d : Proves a) : S.sat a S.empty :=
  Classical.byContradiction fun v => sound A d S.empty
    ((show S.Holds [] S.empty from fun _ j => nomatch j).add v)

#print axioms sound
end ZOmega.Model
