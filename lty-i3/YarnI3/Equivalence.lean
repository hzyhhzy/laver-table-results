import YarnI3.Identical

/-! Ordinary equivalence is a congruence and is preserved and reflected by any paired images. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

namespace Env
variable {x y z x' y' z' : Raw u}

namespace Equiv

theorem refl (x : Raw u) : x.Equiv x :=
  ⟨u.always (fun _ => rfl),u.always (fun _ => rfl),fun _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩⟩

theorem symm (p : x.Equiv y) : y.Equiv x :=
  ⟨u.mono p.1 (fun _ e => e.symm),u.mono p.2.1 (fun _ e => e.symm),
    fun a b => ⟨(p.2.2 a b).1.symm,(p.2.2 a b).2.1.symm,(p.2.2 a b).2.2.symm⟩⟩

theorem trans (p : x.Equiv y) (q : y.Equiv z) : x.Equiv z :=
  ⟨u.mono (u.and p.1 q.1) (fun _ e => e.1.trans e.2),
    u.mono (u.and p.2.1 q.2.1) (fun _ e => e.1.trans e.2),fun a b =>
      ⟨(p.2.2 a b).1.trans (q.2.2 a b).1,(p.2.2 a b).2.1.trans (q.2.2 a b).2.1,
        (p.2.2 a b).2.2.trans (q.2.2 a b).2.2⟩⟩

theorem read (p : x.Equiv x') (q : y.Equiv y') (r : z.Equiv z') :
    x.R y z ↔ x'.R y' z' :=
  (p.2.2 _ _).1.trans ((q.2.2 _ _).2.1.trans (r.2.2 _ _).2.2)

theorem lower (p : x.Equiv x') (q : y.Equiv y') : x.Lower y ↔ x'.Lower y' :=
  u.local_congr (u.mono (u.and p.1 q.1) fun _ e => iff_of_eq (congrArg₂ Cell.below e.1 e.2))

theorem digits (p : x.Equiv x') (q : y.Equiv y') (t : Option Nat → Option Nat → Prop) :
    x.Digits y t ↔ x'.Digits y' t :=
  u.local_congr (u.mono (u.and p.2.1 q.2.1) fun _ e => iff_of_eq (congrArg₂ t e.1 e.2))

theorem child (p : x.Equiv x') (q : y.Equiv y') (r : z.Equiv z') :
    Env.child z x y ↔ Env.child z' x' y' :=
  or_congr (q.read r p) (p.digits q Atom.before)

end Equiv

def setoid (u : Coordinated P) : Setoid (Raw u) :=
  ⟨Equiv,Equiv.refl,Equiv.symm,Equiv.trans⟩

theorem Identical.equiv (h : x.Identical y) : x.Equiv y := by
  refine ⟨(h.same (refl y)).mpr ?_,(h.digits (refl y) Eq).mpr ?_,?_⟩
  · exact (Equiv.refl y).1
  · exact (Equiv.refl y).2.1
  exact fun p q => (h.replace (refl y) (refl p) (refl q)).mpr ((Equiv.refl y).2.2 p q)

def equality (H : Periods) : Formula (SortOf.pair H) :=
  Formula.equal (Term.fst _ _) (Term.snd _ _)

theorem equality_iff (c : Covered P (obj H)) (x y : Raw u) :
    (x.pair y).holds (equality H) ↔ x.Equiv y := by
  rw [equality,Env.equal _ c]
  have p := (x.first y).equiv
  have q := (x.last y).equiv
  exact ⟨fun h => p.symm.trans (h.trans q),fun h => p.trans (h.trans q.symm)⟩

theorem Linked.equiv {e : NumArg P} (c : Covered P (obj H))
    (p : x.Linked e x') (q : y.Linked e y') : x.Equiv y ↔ x'.Equiv y' := by
  rw [← equality_iff c,← equality_iff c]
  exact (Coordinated.paired.pair p q).test _

end Env

end SortOf

end
end YarnI3
