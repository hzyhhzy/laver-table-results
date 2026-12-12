import ZDeck
/-! The other case: if standard periods are bounded, use the ordinary
    finite superstructure over the natural numbers. -/
set_option autoImplicit false
namespace Zerm.Standard
open ZOmega

def L : Nat → Type
  | 0 => Nat
  | n+1 => ((Σ i : Fin (n+1), L i.val) → Prop)
termination_by n => n
decreasing_by exact i.isLt

abbrev D := Σ n, L n
abbrev Part (n : Nat) := Σ i : Fin (n+1), L i.val
def toFun (n : Nat) (x : L (n+1)) : Part n → Prop := cast (L.eq_2 n) x
def pack (n : Nat) (p : Part n → Prop) : L (n+1) := cast (L.eq_2 n).symm p
def toN (x : L 0) : Nat := cast L.eq_1 x
def fromN (x : Nat) : L 0 := cast L.eq_1.symm x
def nu (i : Nat) : D := ⟨0,fromN i⟩
def idx : D → Nat
  | ⟨0,x⟩ => toN x
  | ⟨_+1,_⟩ => 0

def trim (n : Nat) (x : D) (h : x.1 < n+1) : Part n := ⟨⟨x.1,h⟩,x.2⟩
def full {n : Nat} (p : Part n) : D := ⟨p.1.val,p.2⟩
def edge : D → D → Prop
  | ⟨0,_⟩,_ => False
  | ⟨n+1,x⟩,y => ∃ h : y.1 < n+1, toFun n x (trim n y h)

def B : Board where
  D := D
  rel r x y := match r with
    | .base => x.1 = 0
    | .line => x.1 = y.1
    | .earlier => x.1 < y.1
    | .eqN => idx x = idx y
    | .ltN => idx x < idx y
    | .field f => f.has (idx x) (idx y)
  edge := edge

theorem probe {n} (x : L (n+1)) (p : Part n) :
    edge ⟨n+1,x⟩ (full p) ↔ toFun n x p := by
  cases p with
  | mk i v => exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.isLt,h⟩⟩

theorem same (x y : D) : B.same x y ↔ x = y := by
  constructor
  · rintro ⟨e,a,p⟩
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    change i = j at e
    subst j
    cases i with
    | zero =>
      change toN x = toN y at a
      have t : x = y := by
        have f := congrArg fromN a
        simpa [toN,fromN] using f
      rw [t]
    | succ n =>
      have f : toFun n x = toFun n y := by
        funext t
        exact propext ((probe x t).symm.trans (((p (full t)).2).trans (probe y t)))
      have u := congrArg (pack n) f
      have t : x = y := by simpa [pack,toFun] using u
      rw [t]
  rintro rfl
  exact ⟨rfl,rfl,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem fill (x : D) (h : ¬ B.rel .base x x) (a : Syn) (v : Nat → D) :
    ∃ z : D, B.rel .line z x ∧ ∀ y : D, B.rel .earlier y z →
      (edge z y ↔ B.holds a (push y v)) := by
  obtain ⟨_|i,x⟩ := x
  · exact (h rfl).elim
  let p := fun t : Part i => B.holds a (push (full t) v)
  refine ⟨⟨i+1,pack i p⟩,rfl,?_⟩
  intro y l
  have q := probe (pack i p) (trim i y l)
  have e : toFun i (pack i p) = p := by simp [toFun,pack]
  rw [e] at q
  exact q

theorem unbounded_of (u : standardModel.sat LT.unbounded standardModel.empty) :
    ∀ x, ∃ m, StableRows.Above x m := by
  intro x
  obtain ⟨m,h⟩ := (standardModel.sat_all _ _).mp u x
  exact ⟨m,(LT.test_iff _).mp ((StdTruth.formula _ _).mp h)⟩

def deck (l : ¬∀ x, ∃ m, StableRows.Above x m) : Deck where
  B := B
  M := standardModel
  pi := fun _ h => h
  barred := fun u => l (unbounded_of u)
  same := same
  irr := fun _ => Nat.lt_irrefl _
  trans := fun p q => Nat.lt_trans p q
  up := by
    intro a b
    let x : D := a
    let y : D := b
    let n := max x.1 y.1
    exact ⟨(⟨n+1,pack n (fun _ => False)⟩ : D),
      Nat.lt_succ_of_le (Nat.le_max_left ..),Nat.lt_succ_of_le (Nat.le_max_right ..)⟩
  move := by
    change ∀ {x y : D}, x.1 = y.1 → ∀ z : D, (x.1 < z.1 ↔ y.1 < z.1) ∧ (z.1 < x.1 ↔ z.1 < y.1)
    intro x y h z;rw [h];exact ⟨Iff.rfl,Iff.rfl⟩
  lower := by
    change ∀ {z y : D}, edge z y → y.1 < z.1
    rintro ⟨_|n,x⟩ y k
    · exact False.elim k
    · exact (show ∃ h, toFun n x (trim n y h) from k).elim fun h _ => h
  notBase := by
    change ∀ {x y : D}, x.1 < y.1 → y.1 ≠ 0
    intros;omega
  first := by
    change ∀ {x y : D}, x.1 = 0 → y.1 ≠ 0 → x.1 < y.1
    intros;omega
  fill := fill
  nu := nu
  base := fun _ => rfl
  allBase := by
    change ∀ x : D, x.1 = 0 → ∃ y, nu y = x
    rintro ⟨_|i,x⟩ h
    · exact ⟨toN x,by simp [nu,fromN,toN]⟩
    · cases h
  unique := by
    change ∀ {x y : Nat}, nu x = nu y → x = y
    intro x y e
    simpa [idx,nu,toN,fromN] using congrArg idx e
  lt := by
    change ∀ x y : Nat, idx (nu x) < idx (nu y) ↔ standardModel.lt x y
    intro x y
    simpa [idx,nu,toN,fromN] using (Road.stdLt x y).symm
  op := by
    intro o x y z
    change (∃ p : D, Field.has .left (idx p) (idx (nu x)) ∧
      Field.has .right (idx p) (idx (nu y)) ∧
      Field.has (.out o) (idx p) (idx (nu z))) ↔ o.run x y = z
    have e (m : Nat) : idx (nu m) = m := by simp [idx,nu,toN,fromN]
    rw [e x,e y,e z]
    constructor
    · rintro ⟨p,a,b,c⟩
      exact has_eval o _ _ _ _ a b c
    intro h
    refine ⟨nu (pairCode x y),?_⟩
    rw [e]
    exact ⟨⟨x,y,rfl,rfl⟩,⟨x,y,rfl,rfl⟩,⟨x,y,rfl,h⟩⟩
  rowInd := by
    change ∀ z : D, edge z (nu 0) → (∀ x, edge z (nu x) → edge z (nu (x+1))) →
      ∀ x, edge z (nu x)
    exact fun _ h s x => Nat.rec h s x

end Zerm.Standard

theorem Zerm.deckExists : Nonempty Zerm.Deck := by
  by_cases u : ∀ x, ∃ m, StableRows.Above x m
  · obtain ⟨R⟩ := Zerm.roadExists u
    exact ⟨R.deck⟩
  exact ⟨Zerm.Standard.deck u⟩
#print axioms Zerm.deckExists
