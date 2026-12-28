import YarnI3.InternalElementarity

/-! An ordinary test for the entry with a prescribed (possibly nonstandard) index in the second table. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace ArrayRows
variable {G : Matrix H} {b : Bool} {U V : Col}

open Concrete SortOf
variable {u : Coordinated (names H)}

namespace Model
variable (M : Model H)

open LTF.A.Model (S le lt pair mul)

open F1PA.Sets
abbrev LookupBase (H : Periods) := (table H).prod (SortOf.pair H)
abbrev LookupSlot (H : Periods) := (LookupBase H).prod (number H)

def asking (H : Periods) : Formula (LookupSlot H) :=
  let v := Term.snd (table H) (SortOf.pair H)
  let x := ((Term.fst _ _).comp v).prev (number H)
  let i := Term.snd (LookupBase H) (number H)
  (Atom.numbered H).form.pull (x.pair i)

def answering (H : Periods) : Formula (LookupSlot H) :=
  let v := Term.snd (table H) (SortOf.pair H)
  let y := ((Term.snd _ _).comp v).prev (number H)
  let i := Term.snd (LookupBase H) (number H)
  let t := (Term.fst (table H) (SortOf.pair H)).prev (number H)
  Formula.equal y ((Term.entry H).comp (t.pair i))

def lookup (H : Periods) := ((asking H).and (answering H)).ex

theorem eventual_point {x y : Raw M.u} (h : M.u.yes (fun r => x.label r = y.label r)) :
    x.point = y.point := by
  apply Env.eq_point.mpr
  apply Env.Precedes.equiv (covers_object H)
  apply M.u.mono (M.u.and (Env.Precedes.refl x) h)
  intro r k
  have t : x.val r = y.val r := k.2
  rw [← t]
  exact k.1

def askEnv (x y : Raw M.u) := (M.tables true).pair (x.pair y)

theorem asking_for (x y : Raw M.u) (i : Env M.u (number H)) :
    ((M.askEnv x y).pair i).holds (asking H) ↔ x.bottom i.arg := by
  rw [asking,Env.pull,Atom.meaning]
  apply M.u.congr
  intro r
  let v := (M.askEnv x y).pair i
  change (Atom.digit (v.val r).1.2.1 = some (v.val r).2) ↔
    Atom.digit (x.label r) = some (i.arg.atRun r)
  simp only [v,askEnv,Env.at_pair]

theorem answering_with (x y : Raw M.u) (i : Env M.u (number H)) :
    ((M.askEnv x y).pair i).holds (answering H) ↔ y.point = (M.chart i.arg).point := by
  rw [answering,Env.equal _ (covers_object H),← Env.eq_point]
  let v := (M.askEnv x y).pair i
  apply iff_of_eq
  apply congrArg₂ Eq
  · apply M.eventual_point
    apply M.u.always
    intro r
    change (v.val r).1.2.2 = y.val r
    simp only [v,askEnv,Env.at_pair]
  · apply M.eventual_point
    apply M.u.always
    intro r
    change ((v.val r).1.1).get (v.val r).2 = (M.entryAt true i.arg).label r
    apply Eq.trans _ (M.entry_value true i.arg r).symm
    simp only [v,askEnv,Env.at_pair]
    rfl

end Model

end ArrayRows

end
end YarnI3
