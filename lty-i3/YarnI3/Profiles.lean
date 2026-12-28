import YarnI3.Recipes
import YarnI3.Ultra

/-! Compactness for closure arguments. A profile is a limit of finite
blocks deciding every request at the head. All instances in this file
are ordinary finite blocks, and the indices of realizations are arbitrary. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Periods} {P Q : Domain H}

structure Site (P : Domain H) where
  n : Nat
  o : Instance P n

namespace Site
variable (a : Site P)
abbrev W := a.o.W
abbrev i : a.W.Ix := a.o.i
abbrev C := a.o.C
abbrev U := a.C 0
abbrev x : (P a.W).α := a.o.x
abbrev has (A : Constraint P) := a.o.Has A
abbrev sees (t : Request P) := (t.test a.W).holds a.i a.U a.x
def settled (T : Request P) := a.sees T ∨ a.sees T.reject
def project (f : Domain.Map P Q) : Site Q := ⟨_,a.o.project f⟩

theorem choose (A : Constraint P) (h : A.Large) (n : Nat) (l : List (Request P)) :
    ∃ o : Instance P n, o.Has A ∧ ∀ t ∈ l, (Site.mk n o).settled t := by
  induction l generalizing A with
  | nil =>
    obtain ⟨o,g⟩ := (Constraint.at_iff A).mp (h n)
    exact ⟨o,g,fun _ b => (List.not_mem_nil b).elim⟩
  | cons t l ih =>
    rcases A.select t h with w|w
    · obtain ⟨o,g,p⟩ := ih _ w
      obtain ⟨f,q⟩ := (o.both _ _).mp g
      refine ⟨o,f,?_⟩
      intro r e
      rcases List.mem_cons.mp e with rfl|e
      · exact .inl q.2
      exact p r e
    obtain ⟨o,g,p⟩ := ih _ w
    obtain ⟨f,q⟩ := (o.both _ _).mp g
    refine ⟨o,f,?_⟩
    intro r e
    rcases List.mem_cons.mp e with rfl|e
    · exact .inr q.2
    exact p r e

end Site

structure Profile (P : Domain H) extends Ultra (Site P) where
  long : ∀ m, yes (fun a => m ≤ a.n)
  complete : ∀ t, yes (fun a => a.settled t)

namespace Profile
variable (u : Profile P)
def has (A : Constraint P) := u.yes (fun a => a.has A)
def sees (t : Request P) := u.yes (fun a => a.sees t)

theorem high (n : Nat) : u.yes (fun a => n ≤ a.W.h) :=
  u.mono (u.long n) (fun a l => Nat.le_trans l a.o.high)
theorem wide (n : Nat) : u.yes (fun a => n ≤ a.W.d a.i) :=
  u.mono (u.long n) (fun a l => Nat.le_trans l a.o.wide)
theorem has_iff (t : Request P) : u.has t.side ↔ u.sees t :=
  ⟨fun h => u.mono h (fun _ g => g.2),fun h => u.and (u.high t.rank) h⟩
theorem large {A : Constraint P} (h : u.has A) : A.Large := by
  intro n
  obtain ⟨a,b,c⟩ := u.get (u.and (u.long n) h)
  exact A.lower ((Constraint.at_iff A).mpr ⟨a.o,c⟩) b

theorem both (A B : Constraint P) : u.has (A.both B) ↔ u.has A ∧ u.has B :=
  (u.congr (fun a => a.o.both A B)).trans u.iff_and

theorem conj (t s : Request P) : u.sees (t.both s) ↔ u.sees t ∧ u.sees s := u.iff_and

theorem reject (t : Request P) : u.sees t.reject ↔ ¬ u.sees t := by
  refine ⟨?_,fun n => (u.iff_or.mp (u.complete t)).resolve_left n⟩
  intro g h
  obtain ⟨a,p,q⟩ := u.get (u.and ((u.has_iff _).mpr h) ((u.has_iff _).mpr g))
  exact a.o.conflict t p q

theorem top : u.has (Constraint.truth P) := u.always (fun _ => ⟨Nat.zero_le _,trivial⟩)

structure Basis (P : Domain H) where
  use : Constraint P → Prop
  init : ∃ A, use A
  combined : ∀ {A B}, use A → use B → ∃ C, use C ∧ ∀ a : Site P, a.has C → a.has A ∧ a.has B
  large : ∀ {A}, use A → A.Large

namespace Basis
variable (B : Basis P)

def required (f : Site P → Prop) :=
  ∃ (A : Constraint P) (m : Nat) (l : List (Request P)), B.use A ∧
    ∀ a : Site P, m ≤ a.n → a.has A → (∀ t ∈ l, a.settled t) → f a

theorem proper : Proper B.required where
  full := by
    obtain ⟨A,p⟩ := B.init
    exact ⟨A,0,[],p,fun _ _ _ _ => trivial⟩
  mono := fun ⟨A,m,l,h,r⟩ k => ⟨A,m,l,h,fun a b c d => k a (r a b c d)⟩
  and := by
    rintro _ _ ⟨A,m,l,p,f⟩ ⟨D,n,t,q,g⟩
    obtain ⟨C,e,s⟩ := B.combined p q
    refine ⟨C,max m n,l++t,e,fun a k h r => ?_⟩
    exact ⟨f a (by omega) (s a h).1 fun _ z => r _ (List.mem_append_left _ z),
      g a (by omega) (s a h).2 fun _ z => r _ (List.mem_append_right _ z)⟩
  nonempty := by
    rintro _ ⟨A,m,l,h,f⟩
    obtain ⟨o,p,g⟩ := Site.choose A (B.large h) m l
    exact ⟨⟨m,o⟩,f _ (Nat.le_refl _) p g⟩

theorem exists_profile : ∃ u : Profile P, ∀ A, B.use A → u.has A := by
  obtain ⟨A,p⟩ := B.init
  obtain ⟨v,h⟩ := B.proper.extend
  exact ⟨⟨v,fun m => h _ ⟨A,m,[],p,fun _ g _ _ => g⟩,
    fun t => h _ ⟨A,0,[t],p,fun _ _ _ g => g t List.mem_cons_self⟩⟩,
    fun D g => h _ ⟨D,0,[],g,fun _ _ t _ => t⟩⟩

end Basis

theorem of_large {A : Constraint P} (h : A.Large) : ∃ u : Profile P, u.has A := by
  let B : Basis P :=
    ⟨(· = A),⟨_,rfl⟩,fun {C D} e f => by subst C D; exact ⟨_,rfl,fun _ t => ⟨t,t⟩⟩,
      fun {C} e => e.symm ▸ h⟩
  obtain ⟨v,p⟩ := B.exists_profile
  exact ⟨v,p A rfl⟩

end Profile
end
end YarnI3
