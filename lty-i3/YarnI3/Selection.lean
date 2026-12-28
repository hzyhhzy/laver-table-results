import YarnI3.FiniteTasks
import YarnI3.Ultra

/-! Combine every prescribed witness task in one ultrafilter, together
with cofinal growth of the available length, height and digit. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods} {P : Domain H}

structure Sample (P : Domain H) where
  n : Nat
  o : Instance (Names P) n

namespace Sample
variable (a : Sample P)

abbrev W := a.o.W
abbrev i : a.W.Ix := a.o.i
abbrev U := a.o.C 0
abbrev read : Name P → (P a.W).α := a.o.x
abbrev values {m} (v : Fin m → Name P) : Fin m → (P a.W).α := a.read ∘ v
theorem valid (x : Name P) : (P a.W).ok a.i (a.U 0) (a.read x) := a.o.ok x

def With (m : Nat) (l : List (Task P)) : Prop :=
  m ≤ a.n ∧ ∀ t ∈ l, a.o.Has t.condition

def required (f : Sample P → Prop) : Prop :=
  ∃ m l, ∀ a, a.With m l → f a

theorem proper (p : P.Populated) (wf : WellFounded (yarn H).lt) (s : Universal.Supply H) :
    Proper (required (P := P)) where
  full := ⟨0,[],fun _ _ => trivial⟩
  mono := fun ⟨m,l,h⟩ k => ⟨m,l,fun a g => k a (h a g)⟩
  and := by
    rintro _ _ ⟨m,l,h⟩ ⟨n,b,t⟩
    refine ⟨max m n,l ++ b,?_⟩
    rintro o ⟨r,w⟩
    exact ⟨h o ⟨by omega,fun a q => w a (List.mem_append_left _ q)⟩,
      t o ⟨by omega,fun a q => w a (List.mem_append_right _ q)⟩⟩
  nonempty := by
    rintro _ ⟨m,l,h⟩
    obtain ⟨o,g⟩ := (Constraint.at_iff _).mp (Task.finite p wf s l m)
    exact ⟨⟨m,o⟩,h _ ⟨Nat.le_refl _,(Task.spec o l).mp g⟩⟩

end Sample

structure Selection (P : Domain H) extends Ultra (Sample P) where
  populated : P.Populated
  large : ∀ m, yes (fun a => m ≤ a.n)
  task : ∀ t : Task P, yes (fun a => a.o.Has t.condition)

namespace Selection
variable (u : Selection P)

theorem exists_of_supply (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Supply H) : Nonempty (Selection P) := by
  obtain ⟨v,h⟩ := (Sample.proper p wf s).extend
  exact ⟨⟨v,p,fun m => h _ ⟨m,[],fun _ b => b.1⟩,
    fun t => h _ ⟨0,[t],fun _ b => b.2 t List.mem_cons_self⟩⟩⟩

theorem high (r : Nat) : u.yes (fun a => r ≤ a.W.h) :=
  u.mono (u.large r) fun a h => Nat.le_trans h a.o.high

theorem wide (d : Nat) : u.yes (fun a => d ≤ a.W.d a.i) :=
  u.mono (u.large d) fun a h => Nat.le_trans h a.o.wide

def sees {m : Nat} (T : Request (P.Vec m)) (x : Fin m → Name P) :=
  u.yes (fun a => (T.test a.W).holds a.i a.U (a.values x))

theorem accepts (B : Recipe P) (v : Fin B.arity → Name P) :
    u.yes (fun a => (B.result.side a.W).holds a.i a.n a.o.C
      (a.values v,a.values (Task.out ⟨B,v⟩))) :=
  u.mono (u.task ⟨B,v⟩) fun _ h => h.2

end Selection
end
end YarnI3
