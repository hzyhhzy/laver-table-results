import YarnI3.Alternating
import YarnI3.Chain

/-! The alternating columns start a common selection. Turning the initial position into an object uses the very same record construction as ordinary comprehension. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

def rowZero (P : Domain H) : NumArg P :=
  ⟨0,Fin.elim0,fun _ => ⟨fun _ => (0 : Nat),fun _ => Nat.zero_le _,fun _ _ => rfl⟩⟩

namespace Cell

def startMark (g : Domain.Map P (space H)) : Marked (Originals P) :=
  (starting H).pull (.comp g (fun _ => ⟨fun x => x 0,fun p => p 0,fun _ _ => rfl⟩))

theorem opened {g : Domain.Map P (space H)} (f : Domain.Map.Onto g)
    (wf : WellFounded (yarn H).lt) (s : Universal.Rich H) : (startMark g).Open := by
  intro v n
  obtain ⟨o,R,r,p,t⟩ := first_run wf s v n
  obtain ⟨x,h,e⟩ := f o.W o.i (o.C 0 0) (Block.slot o.block (Nat.zero_le _)).source o.x o.ok
  refine ⟨⟨o.W,o.i,o.C,fun _ => x,o.high,o.wide,o.block,fun _ => h⟩,R,r,?_,Nat.zero_le _,t⟩
  change (starting H).holds o.W o.i n o.C R ((g o.W).fn x)
  rwa [e]

theorem depth_start {x y : Cell} (l : x.below y) : x.depth ≤ y.start := by
  cases y with
  | bottom => exact l.elim
  | upper =>
    cases x with
    | bottom => exact Nat.zero_le _
    | upper => exact l

end Cell

namespace SortOf.Ambient
variable {u : Coordinated P} (V : Ambient u)

theorem from_cell (d : PosArg P) (h : u.Free d)
    (k : u.yes (fun r => Cell.Initial (r.row (V.e.atRun r)) (d.atRun r))) :
    Nonempty (Pilot V) := by
  have a : u.allows V.e V.zero.place d := by
    apply u.mono (u.and V.base k)
    rintro r ⟨p,g⟩
    have b : V.zero.place.atRun r = Cell.bottom := ((Env.bottom_iff _ _).mp p).1
    change Clause.permitted _ _ _
    rw [b]
    generalize d.atRun r = x at *
    cases x with
    | bottom => exact g.2.elim
    | upper => exact ⟨trivial,trivial⟩
  obtain ⟨_,f⟩ := V.cover
  obtain ⟨z,q,w,_⟩ := Coordinated.comprehension (F := (Formula.read H).clause)
    (v := V.zero.rep.arg) f V.zero.rep.good h a
  let y : Raw u := ⟨z,q⟩
  have p : u.Same y.point.place d := u.mono (u.and (Obj.rep_eq y).1 w)
    fun _ t => t.1.trans t.2
  have move : y.point.Lower (V.h y.point) := by
    apply u.mono (u.and k (u.and p (Obj.action_cell V.cover V.e y.point)))
    rintro r ⟨g,b,c⟩
    change Cell.below (y.point.place.atRun r) ((V.h y.point).place.atRun r)
    rw [← c,b]
    exact g.2
  have bot : V.zero.Lower y.point := by
    apply u.mono (u.and a p)
    rintro r ⟨g,b⟩
    change Cell.below (V.zero.place.atRun r) (y.point.place.atRun r)
    rw [b]
    exact g.1
  refine ⟨⟨y.point,?_,move,bot⟩⟩
  intro x l
  have m : u.yes (fun r => (r.row (V.e.atRun r)).Fixes (x.rep.label r).cell.depth) := by
    apply u.mono (u.and k (u.and p l))
    rintro r ⟨g,b,t⟩
    change Cell.below (x.place.atRun r) (y.point.place.atRun r) at t
    rw [b] at t
    exact fun j a => g.1 _ (Nat.lt_of_lt_of_le a (Cell.depth_start t))
  have l' := Obj.fixed V.cover V.e m
  rw [Obj.point_rep] at l'
  exact l'

end SortOf.Ambient

end
end YarnI3
