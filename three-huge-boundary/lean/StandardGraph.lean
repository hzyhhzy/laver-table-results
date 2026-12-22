import StandardOps

/-! # Reading the graph of a numerical term inside the set universe -/
set_option autoImplicit false
noncomputable section
namespace Q5Bounds.StandardReading
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open LaverWA0 SetArithmetic VonNeumannArithmetic
open private LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.conj
  LaverWA0.SetArithmetic.neg LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private LaverWA0.VonNeumannArithmetic.times from Q5Bounds.Theory.VonNeumannArithmetic

universe u
variable {n : Nat} {B F : SortContext sig}

theorem ex_iff (p : Form (n+1)) (s : Fin n → ZFSet.{u}) :
    Holds mem (LaverWA0.SetArithmetic.ex p) s ↔ ∃ a, Holds mem p (Fin.cases a s) :=
  eval_ex mem p s

theorem conj_iff (p q : Form n) (s : Fin n → ZFSet.{u}) :
    Holds mem (LaverWA0.SetArithmetic.conj p q) s ↔ Holds mem p s ∧ Holds mem q s :=
  eval_and mem p q s

theorem neg_iff (p : Form n) (s : Fin n → ZFSet.{u}) :
    Holds mem (LaverWA0.SetArithmetic.neg p) s ↔ ¬Holds mem p s := Iff.rfl

def Aligned (s : Slots B F n) (ρ : Fin n → ZFSet.{u}) (e : Env fullModel B F) :=
  (∀ i, ρ (s.bound i) = num (e.boundVal i)) ∧ ∀ i, ρ (s.free i) = num (e.freeVal i)

theorem Aligned.up {s : Slots B F n} {ρ : Fin n → ZFSet.{u}} {e : Env fullModel B F}
    (a : Aligned s ρ e) (x : ZFSet.{u}) :
    Aligned (LaverWA0.SetArithmetic.Slots.up s) (Fin.cases x ρ) e := by
  constructor
  · intro i
    exact a.1 i
  · intro i
    exact a.2 i

theorem Aligned.bind {s : Slots B F n} {ρ : Fin n → ZFSet.{u}} {e : Env fullModel B F}
    (a : Aligned s ρ e) (x : Nat) :
    Aligned s.bind (Fin.cases (num x) ρ) (e.pushBound (sort:=N) x) := by
  constructor
  · intro i
    cases i with
    | here => rfl
    | there j => exact a.1 j
  · intro i
    exact a.2 i

local notation "S₀" => ArithmeticPath.canonical

theorem graph_iff (s : Slots B F n) (z : Fin n) (t : FirstOrder.Term sig B F N)
    (ρ : Fin n → ZFSet.{u}) (e : Env fullModel B F) (a : Aligned s ρ e) :
    Holds mem (graph S₀ s z t) ρ ↔ ρ z = num (t.eval e) := by
  induction n,s,z,t using SetArithmetic.graph.induct with
  | case1 n s z i =>
    rw [graph,eval_eq,a.1]
    rfl
  | case2 n s z i =>
    rw [graph,eval_eq,a.2]
    rfl
  | case3 n s z =>
    rw [graph,holds_rename]
    exact (eval_empty mem 0 _).trans (isEmpty _)
  | case4 n s z t ih =>
    rw [graph,ex_iff]
    let b := num.{u} (t.eval e)
    constructor
    · rintro ⟨x,p⟩
      obtain ⟨hx,hs⟩ := (conj_iff _ _ _).mp p
      have ex : x = b := (ih _ (a.up x)).mp hx
      subst x
      rw [holds_rename,SetArithmetic.two_map] at hs
      exact (successor_iff 0 1 _).mp hs
    · intro h
      refine ⟨b,(conj_iff _ _ _).mpr ⟨(ih _ (a.up b)).mpr rfl,?_⟩⟩
      rw [holds_rename,SetArithmetic.two_map]
      exact (successor_iff 0 1 _).mpr h
  | case5 n s z t r ih jh =>
    rw [graph,ex_iff]
    let b := num.{u} (t.eval e)
    let c := num.{u} (r.eval e)
    constructor
    · rintro ⟨x,p⟩
      obtain ⟨y,v⟩ := (ex_iff _ _).mp p
      obtain ⟨hx,u⟩ := (conj_iff _ _ _).mp v
      obtain ⟨hy,hz⟩ := (conj_iff _ _ _).mp u
      have he : x = b := (ih _ ((a.up x).up y)).mp hx
      have hf : y = c := (jh _ ((a.up x).up y)).mp hy
      subst x y
      rw [holds_rename,SetArithmetic.three_map] at hz
      exact (plus_iff (a:=t.eval e) (b:=r.eval e) 0 1 2 (three b c (ρ z)) rfl rfl).mp hz
    · intro h
      refine ⟨b,(ex_iff _ _).mpr ⟨c,(conj_iff _ _ _).mpr ⟨(ih _ ((a.up b).up c)).mpr rfl,
        (conj_iff _ _ _).mpr ⟨(jh _ ((a.up b).up c)).mpr rfl,?_⟩⟩⟩⟩
      rw [holds_rename,SetArithmetic.three_map]
      exact (plus_iff (a:=t.eval e) (b:=r.eval e) 0 1 2 (three b c (ρ z)) rfl rfl).mpr h
  | case6 n s z t r ih jh =>
    rw [graph,ex_iff]
    let b := num.{u} (t.eval e)
    let c := num.{u} (r.eval e)
    constructor
    · rintro ⟨x,p⟩
      obtain ⟨y,v⟩ := (ex_iff _ _).mp p
      obtain ⟨hx,u⟩ := (conj_iff _ _ _).mp v
      obtain ⟨hy,hz⟩ := (conj_iff _ _ _).mp u
      have he : x = b := (ih _ ((a.up x).up y)).mp hx
      have hf : y = c := (jh _ ((a.up x).up y)).mp hy
      subst x y
      rw [holds_rename,SetArithmetic.three_map] at hz
      exact (times_iff (a:=t.eval e) (b:=r.eval e) 0 1 2 (three b c (ρ z)) rfl rfl).mp hz
    · intro h
      refine ⟨b,(ex_iff _ _).mpr ⟨c,(conj_iff _ _ _).mpr ⟨(ih _ ((a.up b).up c)).mpr rfl,
        (conj_iff _ _ _).mpr ⟨(jh _ ((a.up b).up c)).mpr rfl,?_⟩⟩⟩⟩
      rw [holds_rename,SetArithmetic.three_map]
      exact (times_iff (a:=t.eval e) (b:=r.eval e) 0 1 2 (three b c (ρ z)) rfl rfl).mpr h

#print axioms graph_iff
end Q5Bounds.StandardReading
end
