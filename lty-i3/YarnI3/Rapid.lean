import YarnI3.Selection

/-! One selection can be made simultaneously closed under every
standard growth requirement. No enumeration of functions is needed. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Periods} {P : Domain H}

namespace Sample

def strong (q : Sample P → Prop) : Prop :=
  ∃ f m l, ∀ a, a.With m l → a.W.sys.Fast f ∧ a.W.sys.Verified → q a

theorem strong_proper (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Rich H) : Proper (strong (P := P)) where
  full := ⟨id,0,[],fun _ _ _ => trivial⟩
  mono := fun ⟨f,m,l,h⟩ k => ⟨f,m,l,fun a g b => k a (h a g b)⟩
  and := by
    rintro _ _ ⟨f,m,l,h⟩ ⟨g,n,b,t⟩
    refine ⟨fun j => max (f j) (g j),max m n,l ++ b,?_⟩
    rintro o ⟨r,w⟩ ⟨fast,ok⟩
    exact ⟨h o ⟨by omega,fun a q => w a (List.mem_append_left _ q)⟩
        ⟨fun i k j y => (Nat.max_le.mp (fast i k j y)).1,ok⟩,
      t o ⟨by omega,fun a q => w a (List.mem_append_right _ q)⟩
        ⟨fun i k j y => (Nat.max_le.mp (fast i k j y)).2,ok⟩⟩
  nonempty := by
    rintro _ ⟨f,m,l,h⟩
    have d := Task.finite_flag _ (Constraint.large_growth f p.family wf s) l
    obtain ⟨o,g⟩ := (Constraint.at_iff _).mp (d m)
    obtain ⟨t,b⟩ := (Task.demand_spec _ o l).mp g
    exact ⟨⟨m,o⟩,h _ ⟨Nat.le_refl _,b⟩ t⟩

end Sample

structure Rapid (P : Domain H) extends Selection P where
  fast : ∀ f, yes (fun a => a.W.sys.Fast f)

def Rapid.Verified (u : Rapid P) := u.yes (fun a => a.W.sys.Verified)

theorem Rapid.obtain (p : P.Populated) (wf : WellFounded (yarn H).lt)
    (s : Universal.Rich H) : ∃ u : Rapid P, u.Verified := by
  obtain ⟨v,h⟩ := (Sample.strong_proper p wf s).extend
  exact ⟨⟨⟨v,p,fun m => h _ ⟨id,m,[],fun _ b _ => b.1⟩,
    fun t => h _ ⟨id,0,[t],fun _ b _ => b.2 t List.mem_cons_self⟩⟩,
    fun f => h _ ⟨f,0,[],fun _ _ w => w.1⟩⟩,h _ ⟨id,0,[],fun _ _ w => w.2⟩⟩

end
end YarnI3
