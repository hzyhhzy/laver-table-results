import Exchange
set_option autoImplicit false
namespace Third
open Sort3
variable {g h l : Ctx} {k : Sort3}

structure Match (Γ : Hyps h) (ρ σ : Ren g h) : Prop where
  num (i : V g n) : ρ i = σ i
  fam (i : V g f) : ρ i = σ i
  sets (i : V g r) : Alias Γ (ρ i) (σ i)

variable {ρ σ : Ren g h} {Γ : Hyps h}
theorem Match.add (m : Match Γ ρ σ) (a : Form h) : Match (a::Γ) ρ σ :=
  ⟨m.num,m.fam,fun i => (m.sets i).add a⟩
theorem Match.inv (m : Match Γ ρ σ) : Match Γ σ ρ :=
  ⟨fun i => (m.num i).symm,fun i => (m.fam i).symm,fun i => (m.sets i).sym⟩
theorem Match.push (m : Match Γ ρ σ) (k) :
    Match (more k Γ) (lift k ρ) (lift k σ) := by
  constructor
  · intro i
    cases i with
    | z => rfl
    | s i => exact congrArg V.s (m.num i)
  · intro i
    cases i with
    | z => rfl
    | s i => exact congrArg V.s (m.fam i)
  · intro i
    cases i with
    | z => exact .refl _
    | s i => exact (m.sets i).up k

theorem again (a : Form (k::g)) : (a.ren (keepArg k k)).atV .z = a := by
  rw [Form.atV,Form.comp a _ _ (fun v => v),Form.ident _ _ (by intros;rfl)]
  intro i v; cases v <;> rfl

theorem swap (a : Form g) (s : Open Γ) (m : Match Γ ρ σ)
    (u : (tr a).ren ρ ∈ Γ) (v : ((tr a).ren σ).neg ∈ Γ) : False := by
  induction a generalizing h with
  | ar a =>
    simp only [tr,Form.ren,m.num] at u v
    exact s.clash u v
  | mem x i =>
    simp only [tr,Form.ren,m.num] at u v
    exact ((m.sets x).matchAt (σ i) Γ (fun _ h => h) s).1 u v
  | has b x =>
    have l : belongs (ρ b) (ρ x) ∈ Γ := u
    rw [m.fam] at l
    exact (m.sets x).family s l v
  | neg a ih =>
    simp only [tr,Form.ren] at u v
    exact ih (s.dbl v) (m.inv.add _) List.mem_cons_self (List.mem_cons_of_mem _ u)
  | conj a b p q =>
    simp only [tr,Form.ren] at u v
    have s' := s.pair u
    rcases s'.either (a:=(tr a).ren σ) (b:=(tr b).ren σ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)) with l|l
    · exact p l (((m.add _).add _).add _) (by simp) List.mem_cons_self
    · exact q l (((m.add _).add _).add _) (by simp) List.mem_cons_self
  | @ex g k a ih =>
    simp only [tr,Form.ren] at u v
    have s' := s.fresh u
    let B := (tr a).ren (lift k σ)
    have l := s'.use (u:=B.ren (keepArg k k))
      (List.mem_cons_of_mem _ (more_mem k v)) .z
    rw [again] at l
    exact ih l (((m.push k).add _).add _) (by simp) List.mem_cons_self

theorem via (a : Form (r::g)) (ρ : Ren g h) (x y : V h r)
    (s : Open Γ) (m : Alias Γ x y)
    (u : ((tr a).ren (lift r ρ)).atV x ∈ Γ)
    (v : (((tr a).ren (lift r ρ)).atV y).neg ∈ Γ) : False := by
  let subst (x : V h r) : Ren (r::g) h := fun v => plug x (lift r ρ v)
  rw [Form.atV,Form.comp _ _ _ (subst x) (by intros;rfl)] at u
  rw [Form.atV,Form.comp _ _ _ (subst y) (by intros;rfl)] at v
  apply swap a s (ρ:=subst x) (σ:=subst y) _ u v
  constructor
  · intro i; cases i;rfl
  · intro i; cases i;rfl
  · intro i; cases i with
    | z => exact m
    | s => exact .refl _
end Third
