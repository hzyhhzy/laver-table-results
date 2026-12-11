import Syntax3
set_option autoImplicit false
namespace Third
open Sort3
def Val : Sort3 → Type
  | n => Nat
  | r => Nat → Prop
  | f => (Nat → Prop) → Prop
abbrev Env (g : Ctx) := ∀ {i}, V g i → Val i
variable {g h : Ctx} {k : Sort3}
def push (e : Env g) (x : Val k) : Env (k::g)
  | _,.z => x
  | _,.s v => e v
def truth : {g : Ctx} → Form g → Env g → Prop
  | _, .ar a, e => a fun i => e i
  | _, .mem x i, e => (show Nat → Prop from e x) (e i)
  | _, .has y x, e => (show (Nat → Prop) → Prop from e y) (e x)
  | _, .neg a, e => ¬ truth a e
  | _, .conj a b, e => truth a e ∧ truth b e
  | _, .ex k a, e => ∃ x : Val k, truth a (push e x)
theorem truth_ren (a : Form g) (ρ : Ren g h) (e : Env h) :
    truth (a.ren ρ) e ↔ truth a (fun i => e (ρ i)) := by
  induction a generalizing h with
  | ar | mem | has => rfl
  | neg _ ih => simp only [Form.ren,truth,ih]
  | conj _ _ ih jh => simp only [Form.ren,truth,ih,jh]
  | @ex g k a ih =>
    simp only [Form.ren,truth,ih]
    apply exists_congr
    intro x
    have eq : (fun {i} (v : V (k::g) i) => push e x (lift k ρ v)) =
        @push g k (fun v => e (ρ v)) x := by
      funext i v;cases v <;> rfl
    rw [eq]
theorem truth_plug (a : Form (k::g)) (x : V g k) (e : Env g) :
    truth (a.atV x) e ↔ truth a (push e (e x)) := by
  rw [Form.atV,truth_ren]
  have eq : (fun {i} (v : V (k::g) i) => e (plug x v)) = @push g k e (e x) := by
    funext i v; cases v <;> rfl
  rw [eq]
theorem truth_keep (a : Form (k::g)) {i} (e : Env g) (x : Val k) (y : Val i) :
    truth (a.ren (keepArg k i)) (push (push e y) x) ↔ truth a (push e x) := by
  rw [truth_ren]
  have eq : (fun {l} (v : V (k::g) l) => push (push e y) x (keepArg k i v)) =
      @push g k e x := by funext i v; cases v <;> rfl
  rw [eq]
def models (Γ : Hyps g) (e : Env g) := ∀ a, a ∈ Γ → truth a e
variable {Γ : Hyps g} {e : Env g}
theorem models.add {a : Form g} (h : models Γ e) (v : truth a e) : models (a::Γ) e := by
  intro b i
  rcases List.mem_cons.mp i with rfl|j
  · exact v
  exact h b j
theorem models.wk (h : models Γ e) (x : Val k) : models (more k Γ) (push e x) := by
  intro a i
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp i
  rw [Form.up,truth_ren]; exact h b j

theorem standard (d : Close Γ) : ∀ e : Env g, models Γ e → False := by
  induction d with
  | clash a i j => exact fun _ h => h _ j (h _ i)
  | cut a _ _ u v =>
    intro e h
    by_cases z : truth a e
    · exact u _ (h.add z)
    · exact v _ (h.add z)
  | thin i _ u => exact fun _ h => u _ (fun a j => h a (i a j))
  | dn i _ u => exact fun _ h => u _ (h.add (Classical.byContradiction (h _ i)))
  | pair i _ u => exact fun _ h => u _ ((h.add (h _ i).2).add (h _ i).1)
  | @branch g Γ a b i _ _ u v =>
    intro e h
    by_cases z : truth a e
    · exact v _ (h.add (fun l => h _ i ⟨z,l⟩))
    exact u _ (h.add z)
  | fresh i _ d =>
    intro e h
    obtain ⟨x,hx⟩ := h _ i
    exact d _ ((h.wk x).add hx)
  | @useAt _ _ _ a x i _ d =>
    exact fun e h => d _ (h.add (fun z => h _ i ⟨e x,(truth_plug a x e).mp z⟩))
  | nonempty k _ d =>
    intro e h
    have u : Nonempty (Val k) := by
      cases k
      · exact ⟨(0:Nat)⟩
      · exact ⟨fun _ : Nat => False⟩
      · exact ⟨fun _ : Nat → Prop => False⟩
    exact d _ (h.wk (Classical.choice u))
  | arithmetic d => exact fun e h => d (fun i => e i) (fun _ i => h _ i) (fun _ i => h _ i)
  | number b a t _ d =>
    intro e h
    obtain ⟨x,_,z⟩ := t (fun j => e j)
    have eq : (fun j : VN (n::_) => (show Nat from push (k:=n) e x j)) =
        assign (fun j => e j) x := by funext j; cases j <;> rfl
    rw [←eq] at z
    exact d _ ((h.wk (k:=n) x).add (a:=.ar a) z)
  | replace a x y i j _ d =>
    intro e h
    have l := (truth_plug a x e).mp (h _ j)
    rw [show e x = e y from h _ i] at l
    exact d _ (h.add ((truth_plug a y e).mpr l))
  | zero _ d => exact fun _ h => d _ ((h.wk (k:=n) (0:Nat)).add rfl)
  | succ x _ d => exact fun e h => d _ ((h.wk (k:=n) (Nat.succ (e x))).add rfl)
  | pred x _ d => exact fun e h => d _ ((h.wk (k:=n) (Nat.pred (e x))).add rfl)
  | induction a x i _ _ u v =>
    intro e h
    have all (m : Nat) : truth a (push (k:=n) e m) := by
      induction m with
      | zero =>
        exact Classical.byContradiction fun z =>
          u _ (((h.wk (k:=n) (0:Nat)).add (a:=a.neg) z).add rfl)
      | succ m ih =>
        apply Classical.byContradiction
        intro z
        have l : truth (a.up n) (push (push (k:=n) e m) (k:=n) (m+1)) :=
          (truth_ren a (wk n) _).mpr ih
        exact v _ (((((h.wk (k:=n) m).wk (k:=n) (m+1)).add (a:=(a.ren (keepArg n n)).neg)
          (fun q => z ((truth_keep a (i:=n) e (m+1) m).mp q))).add l).add rfl)
    exact h _ i ((truth_plug a x e).mpr (all (e x)))
  | collect a _ d =>
    intro e h
    let y : Nat → Prop := fun x => truth a (push (k:=n) e x)
    apply d _ ((h.wk (k:=r) y).add ?_)
    intro v
    obtain ⟨x,hx⟩ := v
    have eq := truth_keep a (i:=r) e x y
    exact hx ⟨fun z => z.2 (eq.mpr z.1),fun z => z.2 (eq.mp z.1)⟩
  | collectF a _ d =>
    intro e h
    let y : (Nat → Prop) → Prop := fun x => truth a (push (k:=r) e x)
    apply d _ ((h.wk (k:=f) y).add ?_)
    intro v
    obtain ⟨x,hx⟩ := v
    have eq := truth_keep a (i:=f) e x y
    exact hx ⟨fun z => z.2 (eq.mpr z.1),fun z => z.2 (eq.mp z.1)⟩

theorem trueBound {R : Nat → Nat → Prop} (d : Close [(bound R).neg]) :
    ∀ x, ∃ y, R x y := by
  let e : Env [] := fun v => nomatch v
  intro x
  apply Classical.byContradiction
  intro h
  exact standard d e ((show models [] e from fun _ i => nomatch i).add
    (fun k => k ⟨x,h⟩))
end Third
