import YarnI3.ProfileLaws
import YarnI3.LabelTests

/-! Complementarity in all head profiles implies a uniform finite
bound on counterexamples. Conjunction and quantification use (5). -/
namespace YarnI3
open YarnI3.Dyadic Scene
noncomputable section
set_option maxHeartbeats 2100000
variable {H : Periods} {P Q R : Domain H}

namespace Constraint
theorem cost (A : Constraint P) (no : ∀ u : Profile P, ¬ u.has A) :
    ∃ m, ∀ n, m ≤ n → ∀ o : Instance P n, ¬ o.Has A := by
  have f : ¬ A.Large := fun h => by obtain ⟨u,p⟩ := Profile.of_large h; exact no u p
  have e : ∃ m, ¬ A.At m := Classical.byContradiction fun t => f fun m =>
    Classical.byContradiction fun a => t ⟨m,a⟩
  obtain ⟨m,r⟩ := e
  exact ⟨m,fun _ l o p => r (A.lower ((A.at_iff).mpr ⟨o,p⟩) l)⟩
end Constraint

structure Signs (P : Domain H) where
  pos : Request P
  neg : Request P

namespace Signs
variable (S T : Signs P)
def get (b : Bool) := if b then S.pos else S.neg
def flip : Signs P := ⟨S.neg,S.pos⟩
def pull (f : Domain.Map Q P) : Signs Q := ⟨S.pos.pull f,S.neg.pull f⟩
def meet : Signs P :=
  ⟨(S.pos.both T.pos).reject.reject,(S.neg.reject.both T.neg.reject).reject⟩
def bind (G : Request Q) (V : Signs (P.prod Q)) : Signs P :=
  let A := G.pull (P.second Q)
  ⟨(Request.forbid (A.both V.pos)).reject,Request.forbid (A.both V.neg.reject)⟩

def guard (G : Request P) : Signs P :=
  ⟨(G.both S.pos).reject.reject,(G.both S.neg.reject).reject⟩

def Complement (A : Request P) :=
  ∀ u : Profile P, u.sees A → (u.sees S.neg ↔ ¬ u.sees S.pos)

variable {S T} {A : Request P}

theorem Complement.get (h : S.Complement A) {u : Profile P} (g : u.sees A)
    (b : Bool) : u.sees (S.get (!b)) ↔ ¬ u.sees (S.get b) := by
  cases b
  · change u.sees S.pos ↔ ¬ u.sees S.neg
    rw [h u g,Classical.not_not]
  exact h u g

theorem Complement.flip (h : S.Complement A) : S.flip.Complement A :=
  fun _ g => h.get g false

theorem Complement.pull (h : S.Complement A) (f : Domain.Map Q P) :
    (S.pull f).Complement (A.pull f) := fun u g => h (u.project f) g

theorem Complement.of_imp {B : Request P} (h : S.Complement A)
    (e : ∀ u : Profile P, u.sees B → u.sees A) : S.Complement B :=
  fun u b => h u (e u b)

theorem Complement.meet (h : S.Complement A) (k : T.Complement A) :
    (S.meet T).Complement A := by
  intro u g
  change u.sees (S.neg.reject.both T.neg.reject).reject ↔ ¬ u.sees (S.pos.both T.pos).reject.reject
  rw [u.reject,u.conj,u.reject,u.reject,u.reject,u.reject,u.conj,h u g,k u g]
  simp only [Classical.not_not]

theorem Complement.bind {G : Request Q} {V : Signs (P.prod Q)}
    (h : V.Complement ((A.pull (P.first Q)).both (G.pull (P.second Q)))) :
    (Signs.bind G V).Complement A := by
  intro u g
  let E := G.pull (P.second Q)
  change u.sees (Request.forbid (E.both V.neg.reject)) ↔
    ¬ u.sees (Request.forbid (E.both V.pos)).reject
  rw [u.reject,Classical.not_not,u.forbid,u.forbid]
  apply not_congr
  apply exists_congr
  intro w
  apply and_congr_right
  intro c
  rw [w.conj,w.conj]
  apply and_congr_right
  intro f
  rw [w.reject,h w ((w.conj _ _).mpr ⟨(c _).mpr g,f⟩),Classical.not_not]

theorem Complement.guard {G : Request P} (h : S.Complement (A.both G)) :
    (S.guard G).Complement A := by
  intro u g
  change u.sees (G.both S.neg.reject).reject ↔ ¬ u.sees (G.both S.pos).reject.reject
  rw [u.reject,u.reject,u.reject,Classical.not_not,u.conj,u.conj,u.reject]
  apply not_congr
  apply and_congr_right
  intro z
  rw [h u ((u.conj _ _).mpr ⟨g,z⟩),Classical.not_not]

theorem guard_at (S : Signs P) (G : Request P) {u : Profile P} (g : u.sees G) (b : Bool) :
    u.sees ((S.guard G).get b) ↔ u.sees (S.get b) := by
  cases b
  · change u.sees (G.both S.neg.reject).reject ↔ u.sees S.neg
    rw [u.reject,u.conj,u.reject,and_iff_right g,Classical.not_not]
  change u.sees (G.both S.pos).reject.reject ↔ u.sees S.pos
  rw [u.reject,u.reject,Classical.not_not,u.conj,and_iff_right g]

theorem Complement.closed (h : S.Complement A) :
    ∃ m, ∀ n, m ≤ n → ∀ o : Instance P n, o.Sees A →
      (o.Sees S.pos → o.Sees S.neg → False) ∧
      (o.Sees S.pos.reject → o.Sees S.neg.reject → False) := by
  let bad := fun (s t : Request P) => (A.both (s.both t)).side
  have close (s t : Request P) (no : ∀ u : Profile P, u.sees A → u.sees s → u.sees t → False) :
      ∃ m, ∀ n, m ≤ n → ∀ o : Instance P n, o.Sees A → o.Sees s → o.Sees t → False := by
    obtain ⟨m,k⟩ := (bad s t).cost fun u f => by
      obtain ⟨g,l⟩ := (u.conj _ _).mp ((u.has_iff _).mp f)
      exact no u g ((u.conj _ _).mp l).1 ((u.conj _ _).mp l).2
    exact ⟨m,fun n l o g r z => k n l o
      ((o.both _ _).mpr ⟨g,(o.both _ _).mpr ⟨r,z⟩⟩)⟩
  obtain ⟨m,p⟩ := close S.pos S.neg (fun u g a b => (h u g).mp b a)
  obtain ⟨r,q⟩ := close S.pos.reject S.neg.reject
    (fun u g a b => (u.reject _).mp b ((h u g).mpr ((u.reject _).mp a)))
  exact ⟨max m r,fun n l o g => ⟨p _ (by omega) o g,q _ (by omega) o g⟩⟩

end Signs
end
end YarnI3
