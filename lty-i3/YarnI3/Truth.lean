import YarnI3.Logic

/-! The external satisfaction clauses, including quantification over every admissible name of the designated sort. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

def Covered (P : Domain H) (B : SortOf H) :=
  ∃ g : Domain.Map P B.dom, Domain.Map.Onto g

namespace Env
variable (v : Env u A) (F G : Formula A)

theorem by_value {w : Env u A} (e : ∀ r, v.val r = w.val r) :
    v.holds F ↔ w.holds F := u.congr fun r => by rw [show v.arg.atRun r = w.arg.atRun r from e r]

theorem pull (g : Term A B) (f : Formula B) :
    v.holds (f.pull g) ↔ (v.via g).holds f := Iff.rfl

theorem not : v.holds F.not ↔ ¬ v.holds F := F.good (u.rapid.profile v.arg) v.good

theorem and : v.holds (F.and G) ↔ v.holds F ∧ v.holds G := by
  change u.test v.arg (F.data.pos.both G.data.pos).reject.reject ↔ _
  rw [u.deny,u.deny,Classical.not_not,u.both]
  exact Iff.rfl

theorem or : v.holds (F.or G) ↔ v.holds F ∨ v.holds G := by
  rw [Formula.or,v.not,v.and,v.not,v.not]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun a =>
    Classical.byContradiction fun b => h ⟨a,b⟩),fun k h => k.elim h.1 h.2⟩

theorem imp : v.holds (F.imp G) ↔ (v.holds F → v.holds G) := by
  rw [Formula.imp,v.not,v.and,v.not]
  exact ⟨fun h a => Classical.byContradiction (fun b => h ⟨a,b⟩),fun h a => a.2 (h a.1)⟩

theorem iff : v.holds (F.iff G) ↔ (v.holds F ↔ v.holds G) := by
  rw [Formula.iff,v.and,v.imp,v.imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem ex (c : Covered P B) (f : Formula (A.prod B)) :
    v.holds f.ex ↔ ∃ w : Env u B, (v.pair w).holds f := by
  obtain ⟨g,p⟩ := c
  refine (u.bind v.arg p B.guard f.data).trans ?_
  exact ⟨fun ⟨y,h,t⟩ => ⟨⟨y,h⟩,t⟩,fun ⟨w,t⟩ => ⟨w.arg,w.good,t⟩⟩

theorem all (c : Covered P B) (f : Formula (A.prod B)) :
    v.holds f.all ↔ ∀ w : Env u B, (v.pair w).holds f := by
  rw [Formula.all,v.not,v.ex c]
  exact ⟨fun h w => Classical.byContradiction fun a => h ⟨w,((v.pair w).not f).mpr a⟩,
    fun h ⟨w,g⟩ => ((v.pair w).not f).mp g (h w)⟩

theorem tri (x y z : Term A (obj H)) :
    v.holds (Formula.tri x y z) ↔ u.Reads true (v.via x).arg (v.via y).arg (v.via z).arg :=
  Iff.rfl

theorem clause (f : Formula (A.prod (SortOf.pair H))) (x y : Env u (obj H)) :
    (v.pair (x.pair y)).holds f ↔ u.Sat f.clause true v.arg x.arg y.arg :=
  (u.sat_iff (F := f.clause) true v.arg x.arg y.arg).symm

end Env

end SortOf

end
end YarnI3
