import YarnI3.Profiles
import YarnI3.Arguments

/-! Images of profiles, and the extension property for fresh
parameters. This gives an external proof of uniform finite costs
without prescribing a recurrence for the costs. -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2400000
variable {H : Periods} {P Q R : Domain H}

def Ultra.map {I J : Type} (u : Ultra I) (f : I → J) : Ultra J where
  yes := fun p => u.yes (fun i => p (f i))
  prop := {
    full := u.prop.full
    mono := fun h e => u.mono h fun _ a => e _ a
    and := fun h k => u.and h k
    nonempty := fun h => by obtain ⟨i,g⟩ := u.get h; exact ⟨f i,g⟩ }
  neg := fun _ h => u.neg _ h

namespace Profile
variable (u : Profile P)

def project (f : Domain.Map P Q) : Profile Q where
  toUltra := u.toUltra.map (fun a => a.project f)
  long := u.long
  complete := by
    intro t
    apply u.mono (u.complete (t.pull f))
    intro a h
    change a.sees (t.pull f) ∨ (t.reject.test a.W).holds a.i a.U ((f a.W).fn a.x)
    apply h.imp id
    intro p j D V s g
    apply p D V s
    change (t.test a.W).holds j V ((f a.W).fn ((P a.W).move D (a.o.C 0 0) (V 0) a.o.x))
    rw [(f a.W).commute a.o.ok s.slot]
    exact g

theorem pulled (f : Domain.Map P Q) (t : Request Q) :
    (u.project f).sees t ↔ u.sees (t.pull f) := Iff.rfl

theorem witness_large (t : Request (P.prod Q)) (h : ¬ u.sees (Request.forbid t))
    {A : Constraint P} (p : u.has A) : (Constraint.witness P Q A t).Large := by
  have q := (u.has_iff _).mpr ((u.reject _).mpr h)
  let B := A.add (Request.forbid t).reject
  have b : u.has B := (u.both _ _).mpr ⟨p,q⟩
  rcases B.decide t (u.large b) with e|e
  · intro n
    obtain ⟨o,m⟩ := (Constraint.at_iff _).mp (e n)
    obtain ⟨r,s⟩ := (o.both _ _).mp m
    have g := ((o.project (P.first Q)).both _ _).mp r
    exact (Constraint.at_iff _).mpr ⟨o,(o.both _ _).mpr ⟨g.1,s⟩⟩
  obtain ⟨o,m⟩ := (Constraint.at_iff _).mp (e 0)
  obtain ⟨r,s⟩ := (o.both _ _).mp m
  exact (o.conflict _ s ((o.both _ _).mp r).2).elim

def Ext (u : Profile P) (w : Profile (P.prod Q)) :=
  ∀ t : Request P, w.sees (t.pull (P.first Q)) ↔ u.sees t

theorem witness (t : Request (P.prod Q)) (h : ¬ u.sees (Request.forbid t)) :
    ∃ w : Profile (P.prod Q), u.Ext w ∧ w.sees t := by
  let B : Basis (P.prod Q) := {
    use := fun C => ∃ A, u.has A ∧ C = Constraint.witness P Q A t
    init := ⟨_,_,u.top,rfl⟩
    combined := by
      rintro _ _ ⟨A,p,rfl⟩ ⟨D,q,rfl⟩
      refine ⟨_,⟨_,(u.both A D).mpr ⟨p,q⟩,rfl⟩,?_⟩
      intro a g
      obtain ⟨r,s⟩ := (a.o.both _ _).mp g
      obtain ⟨l,k⟩ := ((a.o.project (P.first Q)).both _ _).mp r
      exact ⟨(a.o.both _ _).mpr ⟨l,s⟩,(a.o.both _ _).mpr ⟨k,s⟩⟩
    large := by
      rintro _ ⟨A,p,rfl⟩
      exact u.witness_large t h p }
  obtain ⟨w,f⟩ := B.exists_profile
  have g (A : Constraint P) (p : u.has A) :=
    (w.both _ _).mp (f _ ⟨A,p,rfl⟩)
  have inc (r : Request P) (p : u.sees r) : (w.project (P.first Q)).sees r :=
    ((w.project (P.first Q)).has_iff _).mp (g r.side ((u.has_iff r).mpr p)).1
  refine ⟨w,fun r => ⟨?_,inc r⟩,(w.has_iff t).mp (g _ u.top).2⟩
  intro l
  exact Classical.byContradiction fun no =>
    ((w.project (P.first Q)).reject r).mp (inc _ ((u.reject r).mpr no)) l

theorem clash {t : Request (P.prod Q)} (h : u.sees (Request.forbid t))
    {w : Profile (P.prod Q)} (e : u.Ext w) (p : w.sees t) : False := by
  obtain ⟨a,r,s,g⟩ := w.get (w.and (w.high (t.rank+1)) (w.and ((e _).mpr h) p))
  exact Test.clash (t.test a.W) (lower (a.o.block.1 0 (Nat.zero_le _)).column r)
    (x := a.x.1) a.o.ok.1 s (y := a.x.2) a.o.ok.2 g

theorem forbid (t : Request (P.prod Q)) :
    u.sees (Request.forbid t) ↔ ¬ ∃ w, u.Ext w ∧ w.sees t := by
  constructor
  · rintro h ⟨_,p,q⟩
    exact u.clash h p q
  exact fun h => Classical.byContradiction fun no => h (u.witness t no)

end Profile

namespace Selection
variable (u : Selection P) (v : Argument P Q)

def site (a : Sample P) : Site Q :=
  ⟨a.n,a.o.project (.comp v.run (P.reindex v.names))⟩

def profile : Profile Q where
  toUltra := u.toUltra.map (site v)
  long := u.large
  complete := by
    intro t
    rcases Classical.em (u.check v t) with h|h
    · exact u.mono h fun _ g => Or.inl g
    exact u.mono ((u.check_reject v t).mpr h) fun _ g => Or.inr g

theorem profile_sees (t : Request Q) : (u.profile v).sees t ↔ u.check v t := Iff.rfl
end Selection

end
end YarnI3
