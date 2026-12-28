import F1PA.ComprehendClosure
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}


abbrev Term (Y X : Type) (n : Nat) := (Y → X) → Vars X n → X
abbrev Formula (Y X Z : Type) (n : Nat) := (Y → X) → Vars X n → X → Z → Prop

inductive At : Term Y X n → Prop where
  | var (i : Fin n) : At (fun _ s => s i)
  | lit (x : Y) : At (fun a _ => a x)

def bind (s : Vars X n) (x : X) : Vars X (n+1) := Fin.cases x s

inductive Test {A : Space X} (E : Block A Z) : {n : Nat} → Formula Y X Z n → Prop where
  | eq {n : Nat} {a b : Term Y X n} : At a → At b → Test E (n:=n)
      (fun r s _ _ => a r s = b r s)
  | mem {n : Nat} {a b : Term Y X n} : At a → At b → Test E (n:=n)
      (fun r s _ _ => A.child (a r s) (b r s))
  | tri {n : Nat} {a b d : Term Y X n} : At a → At b → At d → Test E (n:=n)
      (fun r s _ _ => A.read (a r s) (b r s) (d r s))
  | atom {n : Nat} {a b : Term Y X n} : At a → At b → Test E (n:=n)
      (fun r s c p => E.test c p (a r s) (b r s))
  | neg {n : Nat} {P : Formula Y X Z n} : Test E P → Test E
      (fun r s c p => ¬ P r s c p)
  | both {n : Nat} {P Q : Formula Y X Z n} : Test E P → Test E Q → Test E
      (fun r s c p => P r s c p ∧ Q r s c p)
  | either {n : Nat} {P Q : Formula Y X Z n} : Test E P → Test E Q → Test E
      (fun r s c p => P r s c p ∨ Q r s c p)
  | iff {n : Nat} {P Q : Formula Y X Z n} : Test E P → Test E Q → Test E
      (fun r s c p => P r s c p ↔ Q r s c p)
  | arr {n : Nat} {P Q : Formula Y X Z n} : Test E P → Test E Q → Test E
      (fun r s c p => P r s c p → Q r s c p)
  | ex {n : Nat} {P : Formula Y X Z (n+1)} : Test E P → Test E (n:=n)
      (fun r s c p => ∃ x, A.below x c ∧ P r (bind s x) c p)
  | all {n : Nat} {P : Formula Y X Z (n+1)} : Test E P → Test E (n:=n)
      (fun r s c p => ∀ x, A.below x c → P r (bind s x) c p)

def Uses (l : List Y) (Γ : Slots I X) (r : I → Y → X) := ∀ y ∈ l, Γ (fun i => r i y)
def Index (Γ : Slots I X) (s : I → Vars X n) := ∀ k, Γ (fun i => s i k)

theorem Uses.left {u v : List Y} {r : I → Y → X} (h : Uses (u ++ v) Γ r) : Uses u Γ r :=
  fun y e => h y (List.mem_append_left _ e)
theorem Uses.right {u v : List Y} {r : I → Y → X} (h : Uses (u ++ v) Γ r) : Uses v Γ r :=
  fun y e => h y (List.mem_append_right _ e)

theorem Index.up {s : I → Vars X n} (h : Index Γ s) :
    Index (Up Γ) (fun i => bind (s i.1) i.2) := by
  intro a
  refine Fin.cases ?_ (fun j => ?_) a
  · exact Up.here
  exact Up.prev (h j)

theorem At.slots {a : Term Y X n} (h : At a) :
    ∃ l : List Y, ∀ {I : Type} {Γ : Slots I X} (r : I → Y → X) (s : I → Vars X n),
    Uses l Γ r → Index Γ s → Γ (fun i => a (r i) (s i)) := by
  cases h with
  | var i => exact ⟨[],fun _ _ _ q => q i⟩
  | lit y => exact ⟨[y],fun _ _ d _ => d y (by simp)⟩

variable {P : Formula Y X Z n}
theorem Test.slots (t : Test E P) :
    ∃ l : List Y, ∀ {I : Type} {Γ : Slots I X} (r : I → Y → X) (s : I → Vars X n) (c : I → X),
    Uses l Γ r → Index Γ s → Γ c → Local E Γ (fun i p => P (r i) (s i) (c i) p) := by
  induction t with
  | eq x y =>
    obtain ⟨l,a⟩ := x.slots
    obtain ⟨m,b⟩ := y.slots
    exact ⟨l++m,fun r s _ v u _ => .eq (a r s v.left u) (b r s v.right u)⟩
  | mem x y =>
    obtain ⟨l,a⟩ := x.slots
    obtain ⟨m,b⟩ := y.slots
    exact ⟨l++m,fun r s _ v u _ => .mem (a r s v.left u) (b r s v.right u)⟩
  | tri x y z =>
    obtain ⟨l,a⟩ := x.slots
    obtain ⟨m,b⟩ := y.slots
    obtain ⟨o,g⟩ := z.slots
    exact ⟨l++m++o,fun r s _ v u _ => .tri (a r s v.left.left u) (b r s v.left.right u) (g r s v.right u)⟩
  | atom x y =>
    obtain ⟨l,a⟩ := x.slots
    obtain ⟨m,b⟩ := y.slots
    exact ⟨l++m,fun r s _ v u c => .extra c (a r s v.left u) (b r s v.right u)⟩
  | neg _ d =>
    obtain ⟨l,a⟩ := d
    exact ⟨l,fun r s x v u c => (a r s x v u c).neg⟩
  | both _ _ d f =>
    obtain ⟨l,a⟩ := d
    obtain ⟨m,b⟩ := f
    exact ⟨l++m,fun r s x v u c => .both (a r s x v.left u c) (b r s x v.right u c)⟩
  | either _ _ d f =>
    obtain ⟨l,a⟩ := d
    obtain ⟨m,b⟩ := f
    exact ⟨l++m,fun r s x v u c => .either (a r s x v.left u c) (b r s x v.right u c)⟩
  | iff _ _ d f =>
    obtain ⟨l,a⟩ := d
    obtain ⟨m,b⟩ := f
    exact ⟨l++m,fun r s x v u c => .iff (a r s x v.left u c) (b r s x v.right u c)⟩
  | arr _ _ d f =>
    obtain ⟨l,a⟩ := d
    obtain ⟨m,b⟩ := f
    exact ⟨l++m,fun r s x v u c => .arr (a r s x v.left u c) (b r s x v.right u c)⟩
  | all _ d =>
    obtain ⟨l,a⟩ := d
    refine ⟨l,?_⟩
    intro I Γ r s x v u c
    apply Local.all
    apply Local.arr (Local.low .here (.prev c))
    exact a _ _ _ (fun _ e => Up.prev (v _ e)) u.up (Up.prev c)
  | ex _ d =>
    obtain ⟨l,a⟩ := d
    refine ⟨l,?_⟩
    intro I Γ r s x v u c
    apply Local.ex
    apply Local.both (Local.low .here (.prev c))
    exact a _ _ _ (fun _ e => Up.prev (v _ e)) u.up (Up.prev c)

end Cut
end
end F1PA.Labels
