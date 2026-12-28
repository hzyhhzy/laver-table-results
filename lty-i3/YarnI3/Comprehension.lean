import YarnI3.Agreement

/-! Section 17.2, equation (9). The same record works for every subsequent pair of names. Images are substituted arguments, never function symbols in the auxiliary formula. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat} {C : Nat → Nat → Nat} {D : W.Route i j} {E : W.Route j k}

namespace Coordinated
variable {u : Coordinated P} {F : Clause Q} {e : NumArg P} {v : Argument P Q}
  {d c : PosArg P} {z x x' y : ObjArg P}

namespace records
variable (t : u.records F e v d c z)
include t

theorem compatible {b : Bool} (p : u.paired e x x') (f : u.Full x) (h : u.Full y)
    (l : u.Le x.cell d) (m : u.Below y.cell c)
    (yes : u.Sat F b v x' y) (no : u.Reads (!b) z x y) : False := by
  obtain ⟨r,k,w,g,a,b',g₁,g₂,s,q⟩ := u.get (u.and (u.long (F.length+1))
    (u.and t (u.and p (u.and f (u.and h (u.and l (u.and m (u.and yes no))))))))
  exact Clause.Witness.block r.o.block r.ready k r.o.high r.o.wide (e.valid r)
    w (x.valid r) (x'.valid r) (y.valid r) a b' g₁ g₂ g s q

theorem active : u.test v F.active := by
  apply u.mono t
  rintro r ⟨a,q,_,g,_⟩
  rw [← g]
  exact q.active

theorem reading (p : u.paired e x x') (f : u.Full x) (f' : u.Full x') (h : u.Full y) :
    u.Reads true z x y ↔ u.Le x.cell d ∧ u.Below y.cell c ∧ u.Sat F true v x' y := by
  constructor
  · intro q
    obtain ⟨l,m⟩ := t.domain q
    refine ⟨l,m,Classical.byContradiction fun a => ?_⟩
    exact t.compatible (b := false) p f h l m ((u.sat_neg t.active f' h true).mpr a) q
  rintro ⟨l,m,k⟩
  exact Classical.byContradiction fun a =>
    t.compatible p f h l m k ((u.read_neg t.full f h true).mpr a)

end records

theorem paired.full (p : u.paired e x x') : u.Full x ↔ u.Full x' :=
  p.test (admissibleRequest H)

theorem paired.free {d' : PosArg P} (p : u.paired e d d') : u.Free d ↔ u.Free d' :=
  p.test (Cell.admissibleRequest H)

theorem comprehension {g : Domain.Map P (Label.space H)} (onto : Domain.Map.Onto g)
    (a : u.test v F.active) (f : u.Free c) (k : u.allows e d c) :
    ∃ z : ObjArg P, u.Full z ∧ u.Same z.cell c ∧
      ∀ (x x' y : ObjArg P), u.paired e x x' → u.Full x → u.Full y →
        (u.Reads true z x y ↔ u.Le x.cell d ∧ u.Below y.cell c ∧ u.Sat F true v x' y) := by
  obtain ⟨z,w⟩ := u.construct F e v d c onto a f k
  exact ⟨z,w.full,w.position,fun _ _ _ p l h => w.reading p l (p.full.mp l) h⟩

end Coordinated

end
end YarnI3
