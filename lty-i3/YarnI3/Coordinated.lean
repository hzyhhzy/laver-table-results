import YarnI3.JointTasks
import YarnI3.ProfileLaws

/-! Selection with shared synchronizers. Projecting away the rows recovers every arithmetic decision and all growth requirements. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {D : W.Route i j} {E : W.Route j k}

structure Run (P : Domain H) extends Sample P where
  R : Roster toSample.i
  ready : R.Ready n o.C

namespace Run
variable (a : Run P)

abbrev C := a.o.C
abbrev row := a.R.now
def initial (B : Marked (Originals P)) :=
  B.holds a.W a.i a.n a.C a.R (a.read ∘ Name.initial)
def meets (t : Task P) := t.marked.holds a.W a.i a.n a.C a.R a.read
def needs (B : Marked (Originals P)) (f : Nat → Nat) (m : Nat) (l : List (Task P)) :=
  a.initial B ∧ a.W.sys.Fast f ∧ m ≤ a.n ∧ ∀ t ∈ l, a.meets t
def demand (B : Marked (Originals P)) (p : Run P → Prop) :=
  ∃ f m l, ∀ a, a.needs B f m l → p a

end Run

namespace Marked
variable (B : Marked (Originals P))

def Open := ∀ f, (B.both (.plain (Constraint.flag (Originals P) (Constraint.growth f)))).Large

theorem Open.proper {B : Marked (Originals P)} (h : B.Open) : Proper (Run.demand B) where
  full := ⟨id,0,[],fun _ _ => trivial⟩
  mono := fun ⟨f,m,l,t⟩ k => ⟨f,m,l,fun a g => k a (t a g)⟩
  and := by
    rintro _ _ ⟨f,m,l,u⟩ ⟨g,n,b,t⟩
    refine ⟨fun j => max (f j) (g j),max m n,l ++ b,?_⟩
    rintro o ⟨r,w,d,s⟩
    exact ⟨u o ⟨r,fun i k j y => (Nat.max_le.mp (w i k j y)).1,by omega,
      fun a q => s a (List.mem_append_left _ q)⟩,
      t o ⟨r,fun i k j y => (Nat.max_le.mp (w i k j y)).2,by omega,
        fun a q => s a (List.mem_append_right _ q)⟩⟩
  nonempty := by
    rintro _ ⟨f,m,l,t⟩
    obtain ⟨o,R,r,⟨a,_,g⟩,s⟩ := Task.all_joint _ (h f) l m
    exact ⟨⟨⟨m,o⟩,R,r⟩,t _ ⟨a,g,Nat.le_refl _,s⟩⟩

end Marked

structure Coordinated (P : Domain H) extends Ultra (Run P) where
  populated : P.Populated
  long : ∀ m, yes (fun a => m ≤ a.n)
  meet : ∀ t : Task P, yes (fun a => a.meets t)
  fast : ∀ f, yes (fun a => a.W.sys.Fast f)

namespace Coordinated
variable (u : Coordinated P)

theorem create (p : P.Populated) {B : Marked (Originals P)} (h : B.Open) :
    ∃ u : Coordinated P, u.yes (fun a => a.initial B) := by
  obtain ⟨v,g⟩ := h.proper.extend
  exact ⟨⟨v,p,fun m => g _ ⟨id,m,[],fun _ b => b.2.2.1⟩,
    fun t => g _ ⟨id,0,[t],fun _ b => b.2.2.2 t List.mem_cons_self⟩,
    fun f => g _ ⟨f,0,[],fun _ b => b.2.1⟩⟩,g _ ⟨id,0,[],fun _ b => b.1⟩⟩

def rapid : Rapid P where
  toUltra := u.toUltra.map Run.toSample
  populated := u.populated
  large := u.long
  fast := u.fast
  task := fun t => u.mono (u.meet t) (fun a h => t.B.weaken (R := a.R) h)

theorem high (m : Nat) : u.yes (fun a => m ≤ a.W.h) := u.rapid.high m
theorem wide (m : Nat) : u.yes (fun a => m ≤ a.W.d a.i) := u.rapid.wide m

theorem realize (B : Marked ((P.Vec n).prod (P.Vec m))) (b : Marked.Dense B)
    (x : Fin n → Name P) : ∃ y : Fin m → Name P,
    u.yes (fun a => B.holds a.W a.i a.n a.C a.R (a.values x,a.values y)) := by
  let t : Task P := ⟨Recipe.mark u.populated B b,x⟩
  exact ⟨t.out,u.meet t⟩

end Coordinated

end
end YarnI3
