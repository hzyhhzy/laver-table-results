import YarnI3.Walks

/-! The part of a formula used when constructing a record. Parameters
can include an arbitrary finite tuple of the other sorts. -/
namespace YarnI3.Label
open YarnI3.Dyadic F1PA.Machine LTF.HUGE.Finite Scene
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
variable {H : Periods} {W : Scene H} {i j k : W.Ix} {u v w : Nat}
  {x x' y y' z z' : Label W} {U V : Col} {b : Bool}
  {D : W.Route i j} {E : W.Route j k} {L : W.Local i}

variable {P : Domain H}

abbrev Input (P : Domain H) := P.prod (Pair H)
abbrev inputs (P : Domain H) := P.prod (roads H)
abbrev left (P : Domain H) := P.first (Pair H)
abbrev right (P : Domain H) := P.second (Pair H)
def permits (G : Request P) := (G.pull (left P)).both ((guard₂ H).pull (right P))
def along (P : Domain H) := (Comparison.eq P).prod (order₂ H)

structure Clause (P : Domain H) where
  active : Request P
  signs : Signs (Input P)
  monotone : (along P).increasing signs
  complement : signs.Complement (permits active)

namespace Clause
variable (F : Clause P)
def openCells (P : Domain H) := (cells H).pull (right P)
def minimal := (F.active.pull (left P)).both ((lows H).pull (right P))
def guarded := F.signs.guard (openCells P)
def B (b : Bool) := F.guarded.get b
def KB (b : Bool) := (F.B b).reject
def origin (b : Bool) := F.signs.get b
def width := 1 + max 6 (max (F.KB true).rank (F.KB false).rank)

theorem six : 6 < F.width := by unfold width; omega
theorem below_bar (b : Bool) : (F.KB b).rank < F.width := by cases b <;> unfold width <;> omega
theorem under (b : Bool) : (F.B b).rank < F.width := Nat.lt_trans (Nat.lt_succ_self _) (F.below_bar b)

theorem cells_inc : (along P).grows (openCells P) := by
  intro W i U p q a c l h t
  change Cell.free i U p.2.1.cell ∧ Cell.free i U p.2.2.cell at t
  change Cell.free i U q.2.1.cell ∧ Cell.free i U q.2.2.cell
  rwa [← l.2.1.same,← l.2.2.same]

theorem cells_rev : (along P).dual.grows (openCells P) := by
  intro W i U p q a c l h t
  change Cell.free i U p.2.1.cell ∧ Cell.free i U p.2.2.cell at t
  change Cell.free i U q.2.1.cell ∧ Cell.free i U q.2.2.cell
  rwa [l.2.1.same,l.2.2.same]

theorem guarded_inc : (along P).increasing F.guarded :=
  F.monotone.guard cells_inc cells_rev

theorem guarded_comp : F.guarded.Complement F.minimal := by
  apply Signs.Complement.guard
  apply F.complement.of_imp
  intro p h
  obtain ⟨l,r⟩ := (p.conj _ _).mp h
  obtain ⟨a,c⟩ := (p.conj _ _).mp l
  exact (p.conj _ _).mpr ⟨a,(pair_full (p := p.project (right P))).mpr ⟨c,r⟩⟩

theorem plus {q : Profile (Input P)} (h : q.sees F.minimal) (b : Bool) :
    q.sees (F.B (!b)) ↔ ¬ q.sees (F.B b) := F.guarded_comp.get h b

theorem agrees {q : Profile (Input P)} (h : q.sees (openCells P)) (b : Bool) :
    q.sees (F.B b) ↔ q.sees (F.origin b) := F.signs.guard_at _ h _

theorem grow {p : (P W).α} {a d : Duo W}
    (hp : (P W).ok i (U 0) p) (g : (Pair H W).ok i (U 0) a)
    (f : (Pair H W).ok i (U 0) d) (l : cmp i (U 0) a d)
    (r : Ray.Column (W.cap i) (F.B b).rank U) (t : ((F.B b).test W).holds i U (p,a)) :
    ((F.B b).test W).holds i U (p,d) :=
  F.guarded_inc.get b (x := (p,a)) (y := (p,d)) ⟨hp,g⟩ ⟨hp,f⟩ ⟨rfl,l⟩ r t

abbrev pick (P : Domain H) (m : Fin 7) : Domain.Map (inputs P) (Input P) :=
  .along (.component (Pair H) m) P

def route := (F.active.pull (P.first (roads H))).both ((walking H).pull (P.second (roads H)))

theorem allowed {q : Profile (inputs P)} (h : q.sees F.route) (k : Fin 7) :
    (q.project (pick P k)).sees F.minimal :=
  q.mono h fun _ p => ⟨p.1,(p.2.1 k).2.2.1,(p.2.1 k).2.2.2⟩

theorem increase {q : Profile (inputs P)} {k m : Fin 7}
    (p : q.yes fun a => cmp a.i (a.U 0) (a.x.2 k) (a.x.2 m)) (b : Bool)
    (t : (q.project (pick P k)).sees (F.B b)) :
    (q.project (pick P m)).sees (F.B b) := by
  apply q.mono (q.and (q.high (F.B b).rank) (q.and p t))
  intro a h
  exact F.grow a.o.ok.1 (a.o.ok.2 k) (a.o.ok.2 m) h.2.1
    (lower (a.o.block.1 0 (Nat.zero_le _)).column h.1) h.2.2

theorem next {q : Profile (inputs P)} (h : q.sees F.route) (k : Fin 6) (b : Bool)
    (t : (q.project (pick P k.castSucc)).sees (F.B b)) :
    (q.project (pick P k.succ)).sees (F.B b) := by
  have l : q.yes (fun a => adjacent a.i (a.U 0) (a.x.2 k.castSucc) (a.x.2 k.succ)) :=
    q.mono h fun _ g => g.2.2 k
  rcases q.iff_or.mp l with p|p
  · exact F.increase p b t
  apply Classical.byContradiction
  intro n
  exact (F.plus (F.allowed h k.castSucc) b).mp
    (F.increase p (!b) ((F.plus (F.allowed h k.succ) b).mpr n)) t

theorem last {q : Profile (inputs P)} (h : q.sees F.route) (b : Bool)
    (t : (q.project (pick P 0)).sees (F.B b)) :
    (q.project (pick P 6)).sees (F.B b) :=
  F.next h 5 b (F.next h 4 b (F.next h 3 b (F.next h 2 b (F.next h 1 b (F.next h 0 b t)))))

end Clause

end
end YarnI3.Label
