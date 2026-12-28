import YarnI3.Comparison

/-! Section 6.1 of the strength paper. Enumerate the checked pairs by
an injective natural-number key. Missing keys are empty blocks. This
section proves the order-theoretic statement, with no reflection premise
silently identified with a consistency statement. -/
namespace YarnI3

namespace PR
def key : {n : Nat} → PR n → Nat
  | _,.zero => 0
  | _,.arg i => LTF.B.cons 0 i.val
  | _,.succ p => LTF.B.cons 1 p.key
  | _,.loop a z f => LTF.B.cons 2 (LTF.B.cons a.key (LTF.B.cons z.key f.key))

theorem key_inj {n} (p q : PR n) : p.key = q.key → p = q := by
  induction p with
  | zero => cases q <;> simp [key,eq_comm (a := (0 : Nat))]
  | arg i =>
    cases q <;> simp [key]
    exact Fin.ext
  | succ p ih =>
    cases q <;> simp [key]
    exact ih _
  | loop a z f ha hz hf =>
    cases q <;> simp [key]
    exact fun u v w => ⟨ha _ u,hz _ v,hf _ w⟩
end PR

def Checked.key (p : Checked) : Nat :=
  LTF.B.cons p.code (LTF.B.cons p.D.domain.key p.D.compare.key)

theorem Checked.key_inj (p q : Checked) : p.key = q.key → p = q := by
  rcases p with ⟨⟨a,b⟩,k,u⟩
  rcases q with ⟨⟨c,d⟩,m,v⟩
  simp only [Checked.key,LTF.B.cons_inj]
  rintro ⟨rfl,h,g⟩
  cases PR.key_inj a c h
  cases PR.key_inj b d g
  rfl

namespace WO
namespace Blocks
variable {I : Type}
abbrev Point (D : I → WO) := (i : I) × (D i).α

inductive Less (D : I → WO) (key : I → Nat) : Point D → Point D → Prop where
  | earlier {i j x y} (h : key i < key j) : Less D key ⟨i,x⟩ ⟨j,y⟩
  | within {i x y} (h : (D i).rel x y) : Less D key ⟨i,x⟩ ⟨i,y⟩

variable (D : I → WO) (key : I → Nat)

theorem linear (inj : ∀ i j, key i = key j → i = j) : Linear (Less D key) := by
  constructor
  · rintro ⟨i,x⟩ h
    cases h with
    | earlier k => exact Nat.lt_irrefl _ k
    | within k => exact (D i).lin.irrefl _ k
  · intro x y z h g
    cases h with
    | earlier k =>
      cases g with
      | earlier l => exact .earlier (Nat.lt_trans k l)
      | within => exact .earlier k
    | within k =>
      cases g with
      | earlier l => exact .earlier l
      | within l => exact .within ((D _).lin.trans k l)
  rintro ⟨i,x⟩ ⟨j,y⟩
  rcases Nat.lt_trichotomy (key i) (key j) with h|h|h
  · exact .inl (.earlier h)
  · have e := inj i j h
    subst j
    rcases (D i).lin.tri x y with k|rfl|k
    · exact .inl (.within k)
    · exact .inr (.inl rfl)
    exact .inr (.inr (.within k))
  exact .inr (.inr (.earlier h))

theorem wf : WellFounded (Less D key) := by
  have run : ∀ n, ∀ i, key i = n → ∀ x, Acc (Less D key) ⟨i,x⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro i rfl x
      induction x using (D i).wf.induction with
      | h x rest =>
        constructor
        intro y a
        cases a with
        | earlier l => exact ih _ l _ rfl _
        | within l => exact rest _ l
  exact ⟨fun ⟨i,x⟩ => run _ i rfl x⟩

def sum (inj : ∀ i j, key i = key j → i = j) : WO :=
  ⟨Point D,Less D key,linear D key inj,wf D key⟩

theorem embeds (inj : ∀ i j, key i = key j → i = j) (i : I) :
    D i ≤ sum D key inj := ⟨⟨fun x => ⟨i,x⟩,fun h => .within h⟩⟩
end Blocks

variable (A : WO)

def Last : Option A.α → Option A.α → Prop
  | some x,some y => A.rel x y
  | some _,none => True
  | none,_ => False

theorem last_linear : Linear A.Last := by
  constructor
  · rintro (_|x)
    · exact id
    exact A.lin.irrefl x
  · rintro (_|x) (_|y) (_|z) h g <;> simp [Last] at * <;> exact A.lin.trans h g
  rintro (_|x) (_|y) <;> simp [Last]
  exact A.lin.tri x y

theorem last_wf : WellFounded A.Last := by
  have good (x : A.α) : Acc A.Last (some x) := by
    induction x using A.wf.induction with
    | h x ih =>
      constructor
      rintro (_|y) l
      · contradiction
      exact ih y l
  constructor
  rintro (_|x)
  · constructor
    rintro (_|y) l
    · contradiction
    exact good y
  exact good x

def successor : WO := ⟨_,A.Last,A.last_linear,A.last_wf⟩

theorem lt_successor : A < A.successor :=
  ⟨none,⟨⟨fun x => ⟨some x,trivial⟩,fun h => h⟩⟩⟩

end WO

noncomputable section
def reflectionOrder (S : Sound) := (WO.Blocks.sum (orders S) Checked.key Checked.key_inj).successor

theorem larger_than_PTO (S : Sound) : PTO S < WO.typeOf (reflectionOrder S) :=
  WO.type_lt.mpr (WO.le_lt (WO.sup_le (WO.Blocks.embeds (orders S) Checked.key
    Checked.key_inj)) (WO.lt_successor _))

theorem strict_by_reflection {H : YarnI3.Dyadic.Periods} {wf : WellFounded (YarnI3.Dyadic.yarn H).lt}
    (S : Sound) (p : WO.typeOf (reflectionOrder S) ≤ LTY H wf) : PTO S < LTY H wf :=
  WO.type_lt.mpr (WO.lt_le (WO.type_lt.mp (larger_than_PTO S)) (WO.type_le.mp p))

end
end YarnI3
