import YarnI3.CutRecord

/-! The row of all good labels strictly below a position, and the exact description of its elements in the extensional quotient. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels F1PA.Labels.Cut
namespace Ambient
variable (V : Ambient u) {I : Type} {Γ : Slots I (Obj u)} {x y z c d : Obj u}

def Region (c d z : Obj u) :=
  z.Same d ∧ ∀ x, V.zero.child x z ↔ x.Lower d ∧ V.Safe c x

theorem region_exists (c : Obj u) (p : V.zero.Lower d) : ∃ z, V.Region c d z :=
  V.record (V.ordinary (V.safe_local (.lit c) .self)) p

variable {V}
namespace Region

theorem below (s : V.Region c d z) (l : d.Lower c) : z.Lower c :=
  (Obj.same_lower s.1 c.same_rfl).mpr l

theorem well (s : V.Region c d z) (l : d.Lower c) :
    (V.space.board c).W ⟨z,s.below l⟩ := by
  apply Board.good
  intro a h
  exact (V.safe_iff a).mp (((s.2 a.val).mp h).2)

theorem element (s : V.Region c d z) (l : d.Lower c) (R : RowModel (V.space.board c))
    (t : R.Set) : R.mem t (R.val ⟨z,s.below l⟩) ↔
      ∃ a : Seg V.space c, (V.space.board c).W a ∧ a.val.Lower d ∧ R.val a = t := by
  obtain ⟨b,h,rfl⟩ := R.represent t
  rw [R.in_set h (s.well l)]
  constructor
  · rintro ⟨a,g,k⟩
    obtain ⟨u,v⟩ := (s.2 a.val).mp g
    have p := (V.safe_iff a).mp v
    exact ⟨a,p,u,((R.same h p).mpr k).symm⟩
  rintro ⟨a,p,u,k⟩
  exact ⟨a,(s.2 _).mpr ⟨u,(V.safe_iff a).mpr p⟩,(R.same h p).mp k.symm⟩

theorem moves (s : V.Region c d z) {b e : Obj u} (p : (V.h c).Same b) (q : (V.h d).Same e) :
    V.Region b e (V.h z) := by
  let Γ : Slots Bool (Obj u) := fun g => V.h (g false) = g true
  let w (t : Obj u) (j : Bool) := if j then V.h t else t
  have g (t) : Γ (w t) := rfl
  have a : Local V.space.bare Γ (fun i _ =>
      ∀ x, V.zero.child x (w z i) ↔ x.Lower (w d i) ∧ V.Safe (w c i) x) := by
    apply Local.all
    exact .iff (.mem Up.here (Up.prev (g z))) (.both (.low Up.here (Up.prev (g d)))
      (V.safe_local (Up.prev (g c)) Up.here))
  have b' := (V.mirror a false true (fun _ k => k)).mp s.2
  have same : (V.h z).Same (V.h d) := by
    apply u.mono (u.and s.1 (u.and (Obj.action_cell V.cover V.e z)
      (Obj.action_cell V.cover V.e d)))
    rintro r ⟨t,v,k⟩
    exact v.symm.trans ((congrArg (Cell.map _) t).trans k)
  refine ⟨Env.Same.trans same q,fun t => (b' t).trans ?_⟩
  exact and_congr (Obj.same_lower t.same_rfl q) (V.safe_change p)

end Region

end Ambient

end SortOf

end
end YarnI3
