import Extensional
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g : Ctx} {Γ : Hyps g} {a b : Form g} {p q : Numeric g}

theorem Open.choose (s : Open Γ) (b : Cap g) {a : Numeric (n::g)} (h : Total b a) :
    Open (Form.ar a::more n Γ) := fun d => s (.number b a h d)

theorem Open.values (s : Open Γ) :
    ∃ e : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a e) ∧
      (∀ a, (Form.ar a).neg ∈ Γ → ¬ a e) := by
  apply Classical.byContradiction
  intro k
  exact s (.arithmetic fun e p q => k ⟨e,p,q⟩)

theorem Open.assert (s : Open Γ) (p : Numeric g)
    (h : Open ((Form.ar p).neg::Γ) → False) : Open (Form.ar p::Γ) :=
  (s.split _).resolve_right h

def Reduces (a : Form g) (p : Numeric g) : Prop :=
  ∀ ⦃Γ : Hyps g⦄, Open Γ →
    (a ∈ Γ → Open (Form.ar p::Γ)) ∧ (a.neg ∈ Γ → Open (Form.ar (fun e => ¬ p e)::Γ))

theorem atom (p : Numeric g) : Reduces (Form.ar p) p := by
  intro Γ s
  constructor
  · exact fun i => s.sub fun _ j => (List.mem_cons.mp j).elim (fun e => e.symm ▸ i) id
  · intro i
    apply s.assert
    intro t
    obtain ⟨e,_,h⟩ := t.values
    exact h _ List.mem_cons_self (h _ (List.mem_cons_of_mem _ i))

theorem Reduces.eq (h : Reduces a p) (e : ∀ v, p v ↔ q v) : Reduces a q := by
  rw [←show p = q from funext fun v => propext (e v)]
  exact h

theorem Reduces.not (h : Reduces a p) : Reduces a.neg (fun v => ¬ p v) := by
  intro Γ s
  refine ⟨(h s).2,?_⟩
  intro i
  apply s.assert
  intro t
  have k := t.dbl (List.mem_cons_of_mem _ i)
  obtain ⟨e,u,v⟩ := ((h k).1 List.mem_cons_self).values
  exact v (fun e => ¬¬p e) (by simp) (fun q => q (u _ List.mem_cons_self))

theorem Reduces.and (h : Reduces a p) (l : Reduces b q) :
    Reduces (a.conj b) (fun e => p e ∧ q e) := by
  intro Γ s
  constructor
  · intro i
    apply s.assert
    intro t
    have k := t.pair (List.mem_cons_of_mem _ i)
    have m := (h k).1 List.mem_cons_self
    obtain ⟨e,u,v⟩ := ((l m).1 (by simp)).values
    exact v (fun e => p e ∧ q e) (by simp) ⟨u p (by simp),u _ List.mem_cons_self⟩
  · intro i
    apply s.assert
    intro t
    rcases t.either (List.mem_cons_of_mem _ i) with k|k
    · obtain ⟨e,u,v⟩ := ((h k).2 List.mem_cons_self).values
      exact v (fun e => ¬ (p e ∧ q e)) (by simp) (fun j => u _ List.mem_cons_self j.1)
    · obtain ⟨e,u,v⟩ := ((l k).2 List.mem_cons_self).values
      exact v (fun e => ¬ (p e ∧ q e)) (by simp) (fun j => u _ List.mem_cons_self j.2)

def tail (e : VN (n::g) → Nat) : VN g → Nat := fun v => e (.s v)
theorem whole (e : VN (n::g) → Nat) : assign (tail e) (e .z) = e := by
  funext j;cases j <;> rfl

theorem Reduces.exists {b : Form (n::g)} {p : Numeric (n::g)} (h : Reduces b p)
    (c : Cap g) (le : ∀ e, p e → e .z ≤ c.val (tail e)) :
    Reduces (.ex n b) (fun e => ∃ i, p (assign e i)) := by
  intro Γ s
  let D : Numeric g := fun e => ∃ i, p (assign e i)
  constructor
  · intro i
    apply s.assert
    intro t
    have k := t.fresh (List.mem_cons_of_mem _ i)
    have m := (h k).1 List.mem_cons_self
    obtain ⟨e,u,v⟩ := m.values
    have a : D (tail e) := ⟨e .z,by rw [whole];exact u _ List.mem_cons_self⟩
    exact v (fun z => D (tail z)) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (more_mem n (a:=(Form.ar D).neg) List.mem_cons_self))) a
  intro i
  let W : Numeric (n::g) := fun z => D (tail z) → p z
  have w : Total c W := by
    intro e
    by_cases k : D e
    · obtain ⟨x,z⟩ := k
      exact ⟨x,le _ z,fun _ => z⟩
    exact ⟨0,Nat.zero_le _,fun l => (k l).elim⟩
  apply s.assert
  intro t
  have m := t.choose c w
  have v := m.use (u:=b.ren (keepArg n n))
    (List.mem_cons_of_mem _ (more_mem n (List.mem_cons_of_mem _ i))) .z
  rw [again] at v
  obtain ⟨e,u,k⟩ := ((h v).2 List.mem_cons_self).values
  have d : D (tail e) := Classical.byContradiction
    (k (fun z => ¬ D (tail z)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (more_mem n (a:=(Form.ar fun z => ¬D z).neg) List.mem_cons_self)))))
  exact u _ List.mem_cons_self (u W (by simp) d)

/-- A numerical witness for the actual formula can be exchanged for the
    single arithmetic test. This is a proof-theoretic implication. -/
theorem reduceBound {a : Form [n,n]} {R : Nat → Nat → Prop}
    (h : Reduces a (fun e => R (e (.s .z)) (e .z)))
    (d : Close [(Form.all n (Form.ex n a)).neg]) : Close [(bound R).neg] := by
  apply Classical.byContradiction
  intro l
  have s : Open [(bound R).neg] := l
  rcases s.split (Form.all n (Form.ex n a)) with u|u
  · let P : Numeric [n,n] := fun e => R (e (.s .z)) (e .z)
    have v := u.failAll (u:=.ex n (.ar P)) (by simp [bound,P])
    have k := v.every (u:=.ex n (a.ren (lift n (keepArg n n))))
      (List.mem_cons_of_mem _ (more_mem n (a:=Form.all n (Form.ex n a)) List.mem_cons_self)) .z
    have eq : (Form.ex n (a.ren (lift n (keepArg n n)))).atV (g:=[n]) .z = .ex n a := by
      rw [Form.atV,Form.ren,Form.comp a _ _ (fun i => i),Form.ident _ _ (by intros;rfl)]
      intro i j
      cases j with
      | z => rfl
      | s j => cases j with
        | z => rfl
        | s w => cases w
    rw [eq] at k
    have t := k.fresh (u:=a) List.mem_cons_self
    have z := t.use (u:=(Form.ar P).ren (keepArg n n)) (List.mem_cons_of_mem _
      (more_mem n (List.mem_cons_of_mem _ List.mem_cons_self))) .z
    rw [again] at z
    exact ((h z).1 (by simp)).clash (a:=.ar P) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
  exact u (.thin (by intro a i; simp only [List.mem_cons,List.not_mem_nil,or_false] at i; simp [i]) d)
end FiniteTypes
