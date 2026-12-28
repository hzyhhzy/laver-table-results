import YarnI3.Denotation

/-! Section 16.1. A record is obtained in the same selection as its parameters and all possible future arguments. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Coordinated
variable (u : Coordinated P) (F : Clause Q) (e : NumArg P) (v : Argument P Q)
  (d c : PosArg P) (z : ObjArg P)

def records := u.yes (fun r => F.Witness (r.row (e.atRun r)) r.U (v.atRun r)
  (d.atRun r) (c.atRun r) (z.atRun r))

def allows := u.yes (fun r =>
  Clause.permitted (r.row (e.atRun r)) (d.atRun r) (c.atRun r))

theorem allowed {d' : PosArg P} (g : u.Below d c) (t : u.paired e d d') (k : u.Below d' c) :
    u.allows e d c := by
  apply u.mono (u.and g (u.and t k))
  rintro r ⟨a,p,b⟩
  refine ⟨a,?_⟩
  have w : Cell.map (r.row (e.atRun r)) (d.atRun r) = Cell.map (Route.refl r.i) (d'.atRun r) := p
  rw [Cell.stay (d'.valid r) (Block.slot r.o.block (Nat.zero_le _)).source] at w
  rw [w]
  exact b

theorem construct {g : Domain.Map P (Label.space H)} (onto : Domain.Map.Onto g)
    (a : u.test v F.active) (f : u.Free c) (k : u.allows e d c) :
    ∃ z : ObjArg P, u.records F e v d c z := by
  let arg := e.pair (v.pair (d.pair c))
  have h : u.test arg F.trigger := by
    apply u.mono (u.and a f)
    intro r h
    unfold arg
    rw [Argument.pair_at,Argument.pair_at,Argument.pair_at]
    exact h
  have p : (Label.space H).Populated := by
    intro W i t l
    obtain ⟨x,b,_⟩ := inhabited_at l
    exact ⟨x,b⟩
  obtain ⟨x,j⟩ := u.produce_if arg (Clause.spend F) onto p h
  refine ⟨(Argument.single x).via g,u.mono (u.and (u.long 1) (u.and k j)) ?_⟩
  rintro r ⟨l,b,w⟩
  unfold arg at w
  rw [Argument.pair_value,Argument.pair_value,Argument.pair_value] at w
  exact w.resolve_right (fun n => n l b)

namespace records
variable {u F e v d c z} (t : u.records F e v d c z)
include t

theorem full : u.Full z := u.mono t fun _ h => h.full

theorem position : u.Same z.cell c := u.mono t fun _ h => h.place

theorem domain {x y : ObjArg P} (g : u.Reads true z x y) :
    u.Le x.cell d ∧ u.Below y.cell c := by
  apply u.iff_and.mp
  apply u.mono (u.and t g)
  rintro r ⟨⟨a,h,_,_,b,k,j⟩,p⟩
  rw [← j] at p
  have p' := (a.record_reply (x := x.atRun r) (y := y.atRun r) (b := true) h.prior.fits).mp p
  have u' : a.eligible r.U (x.atRun r) (y.atRun r) :=
    Classical.byContradiction fun n => Bool.noConfusion ((a.reply_no n).mp p')
  rw [← b,← k]
  exact u'.2.2

end records

end Coordinated

end
end YarnI3
