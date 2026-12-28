import F1PA.Answers
/-! First-order syntax of the actual proof tapes. Strong induction on
codes is internal to M, including degenerate inputs to the syntax. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.B.FromTape.Source

def Leaf (p : M) :=
  (∀ x, p ≠ negS x) ∧ (∀ x y, p ≠ impS x y) ∧ (∀ i x, p ≠ allS i x)

def Blank (p : M) := Leaf p ∧ ∀ i j, ¬IsAtom p i j

theorem syntax_induct [IsPA M] {P : M → Prop} (D : Definable P)
    (leaf : ∀ p, Leaf p → P p)
    (neg : ∀ p, P p → P (negS p))
    (imp : ∀ p q, P p → P q → P (impS p q))
    (all : ∀ i p, P p → P (allS i p)) (p : M) : P p := by
  apply strong_induction_on p D
  intro v ih
  by_cases a : ∃ t, v = negS t
  · obtain ⟨t,rfl⟩ := a
    exact neg t (ih _ (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)))
  by_cases b : ∃ t u, v = impS t u
  · obtain ⟨t,u,rfl⟩ := b
    exact imp t u (ih _ (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)))
      (ih _ (lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))))
  by_cases c : ∃ i t, v = allS i t
  · obtain ⟨i,t,rfl⟩ := c
    exact all i t (ih _ (lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))))
  exact leaf _ ⟨fun _ e => a ⟨_,e⟩,fun _ _ e => b ⟨_,_,e⟩,fun _ _ e => c ⟨_,_,e⟩⟩

structure Names (M : Type) [Ops M] where
  same : Setoid M
  edge : M → M → Prop
  respects : ∀ {x x' y y'}, same.r x x' → same.r y y' → (edge x y ↔ edge x' y')
  numeral : M → M
  zero : ∀ x, ¬edge x (numeral (num 0))
  succ : ∀ i x, edge x (numeral (S i)) ↔ edge x (numeral i) ∨ same.r x (numeral i)
  arith : Definable₂ same.r
  names : Definable₂ (fun i x => same.r x (numeral i))

namespace Names
variable (N : Names M)

def Agree (a b : M) := ∀ i, N.same.r (Store.read a i) (Store.read b i)

theorem agree_def : Definable₂ N.Agree := by
  have h := N.arith
  have t : Definable₂ (fun a b => ∀ i x y, Store.get a i x → Store.get b i y → N.same.r x y) := by
    unfold Store.get Store.one bit
    definable
  apply dp_change t
  intro e
  simp only [Store.lookup,Agree]
  exact ⟨fun g i => g i _ _ rfl rfl,fun g i _ _ e f => e ▸ f ▸ g i⟩

theorem eq_def : Definable (fun s => ∃ a i b j, s = tag 0 [a,i,b,j] ∧
    N.same.r (Store.read a i) (Store.read b j)) := by
  have h := N.arith
  have d : Definable (fun s => ∃ a i b j, s = tag 0 [a,i,b,j] ∧ ∃ x y,
      Store.get a i x ∧ Store.get b j y ∧ N.same.r x y) := by
    simp only [tag,List.foldr,Store.get,Store.one,bit]
    definable
  apply dp_change d
  intro e
  simp only [Store.lookup]
  constructor
  · rintro ⟨a,i,b,j,r,_,_,rfl,rfl,l⟩
    exact ⟨a,i,b,j,r,l⟩
  rintro ⟨a,i,b,j,r,l⟩
  exact ⟨a,i,b,j,r,_,_,rfl,rfl,l⟩

theorem name_def : Definable (fun s => ∃ a i n, s = tag 0 [a,i,n] ∧
    N.same.r (Store.read a i) (N.numeral n)) := by
  have d : Definable (fun s => ∃ a i n, s = tag 0 [a,i,n] ∧ ∃ x,
      Store.get a i x ∧ N.same.r x (N.numeral n)) := by
    apply dp_ex; apply dp_ex; apply dp_ex
    apply dp_and
    · simp only [tag,List.foldr]
      definable
    apply dp_ex
    apply dp_and _ (app₂ N.names (dt_var 1) (dt_var 0))
    unfold Store.get Store.one bit
    definable
  apply dp_change d
  intro e
  simp only [Store.lookup,exists_eq_left']

variable [IsPA M]
theorem write_agree (u : N.Agree a b) (i x : M) :
    N.Agree (Store.write a i x) (Store.write b i x) := by
  intro j
  by_cases d : j = i
  · subst j; rw [Store.top,Store.top]; exact N.same.refl _
  rw [Store.keep _ _ _ _ d,Store.keep _ _ _ _ d]
  exact u j

end Names

end
end F1PA.Reading

