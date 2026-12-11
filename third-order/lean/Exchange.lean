import Quotient
set_option autoImplicit false
namespace Third
open Sort3
variable {g h : Ctx} {Γ Δ : Hyps g} {x y z : V g r}

theorem more_mem {a : Form g} (k : Sort3) (i : a ∈ Γ) : a.up k ∈ more k Γ :=
  List.mem_map.mpr ⟨a,i,rfl⟩

inductive Alias (Γ : Hyps g) : V g r → V g r → Prop where
  | refl (x : V g r) : Alias Γ x x
  | atom {x y : V g r} : same x y ∈ Γ → Alias Γ x y
  | sym {x y : V g r} : Alias Γ x y → Alias Γ y x
  | join {x y z : V g r} : Alias Γ x y → Alias Γ y z → Alias Γ x z

theorem Alias.add (e : Alias Γ x y) (a : Form g) : Alias (a::Γ) x y := by
  induction e with
  | refl => exact .refl _
  | atom h => exact .atom (List.mem_cons_of_mem _ h)
  | sym _ u => exact .sym u
  | join _ _ u v => exact .join u v

theorem Alias.up (e : Alias Γ x y) (k) : Alias (more k Γ) (.s x) (.s y) := by
  induction e with
  | refl => exact .refl _
  | atom h => exact .atom (more_mem _ h)
  | sym _ u => exact .sym u
  | join _ _ u v => exact .join u v

theorem Alias.matchAt (e : Alias Γ x y) (i : VN g) :
    ∀ Δ, (∀ a, a ∈ Γ → a ∈ Δ) → Open Δ →
    (Form.mem x i ∈ Δ → (Form.mem y i).neg ∈ Δ → False) ∧
    (Form.mem y i ∈ Δ → (Form.mem x i).neg ∈ Δ → False) := by
  induction e with
  | refl => exact fun _ _ s => ⟨s.clash,s.clash⟩
  | @atom x y h =>
    intro Δ m s
    have l : Open (Form.iffF (.mem x i) (.mem y i)::Δ) := s.every
      (u:=Form.iffF (.mem (.s x) .z) (.mem (.s y) .z)) (m _ h) i
    have k := l.agree (a:=.mem x i) (b:=.mem y i) List.mem_cons_self
    exact ⟨fun u v => k.1 (by simp [u]) (by simp [v]),fun u v => k.2 (by simp [u]) (by simp [v])⟩
  | sym _ ih =>
    intro Δ m s
    exact And.symm (ih Δ m s)
  | @join x y z _ _ p q =>
    intro Δ m s
    constructor
    · intro u v
      rcases s.split (.mem y i) with l|l
      · exact (q _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).1
          List.mem_cons_self (by simp [v])
      exact (p _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).1
        (by simp [u]) List.mem_cons_self
    · intro u v
      rcases s.split (.mem y i) with l|l
      · exact (p _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).2
          List.mem_cons_self (by simp [v])
      exact (q _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).2
        (by simp [u]) List.mem_cons_self

theorem Alias.noDiff (e : Alias Γ x y) (s : Open Γ) (h : (same x y).neg ∈ Γ) : False := by
  have w := s.failAll (u:=Form.iffF (.mem (.s x) .z) (.mem (.s y) .z)) h
  rcases w.failIff (a:=.mem (.s x) .z) (b:=.mem (.s y) .z) List.mem_cons_self with l|l
  · exact ((e.up n).matchAt .z _ (by intro a i; simp [i]) l).1 (by simp) (by simp)
  exact ((e.up n).matchAt .z _ (by intro a i; simp [i]) l).2 (by simp) (by simp)

theorem direct (s : Open Γ) {u : V g f} (h : Form.has u x ∈ Γ)
    (b : (belongs u x).neg ∈ Γ) : False := by
  have w : Open ((Form.conj (same x x) (.has u x)).neg::Γ) :=
    s.use (u:=Form.conj (same (.s x) .z) (.has (.s u) .z)) b x
  rcases w.either (a:=same x x) (b:=.has u x) List.mem_cons_self with l|l
  · exact (Alias.refl x).noDiff l List.mem_cons_self
  exact l.clash (by simp [h]) (List.mem_cons_self (a:=(Form.has u x).neg))

theorem Alias.family (e : Alias Γ x y) (s : Open Γ) {u : V g f}
    (h : belongs u x ∈ Γ) (b : (belongs u y).neg ∈ Γ) : False := by
  let A : Form (r::g) := (same (.s x) .z).conj (.has (.s u) .z)
  have l := (s.fresh (u:=A) h).pair (a:=same (.s x) .z) (b:=.has (.s u) .z) List.mem_cons_self
  have j : (belongs (.s u) (.s y)).neg ∈ more r Γ := more_mem r b
  have a : Open ((Form.conj (same (.s y) .z) (.has (.s u) .z)).neg::
      same (.s x) .z::Form.has (.s u) .z::A::more r Γ) :=
    l.use (u:=Form.conj (same (.s (.s y)) .z) (.has (.s (.s u)) .z)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j))) .z
  rcases a.either (a:=same (.s y) .z) (b:=.has (.s u) .z) List.mem_cons_self with p|p
  · apply Alias.noDiff _ p List.mem_cons_self
    exact ((((((e.up r).add _).add _).add _).add _).add _).sym.join (.atom (by simp))
  exact p.clash (a:=.has (.s u) .z) (by simp) (by simp)
end Third
