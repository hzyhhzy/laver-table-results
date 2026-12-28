import YarnI3.HighMaps

/-! The well-founded part of a bounded structure is expressible in the ordinary language with one parameter for the cutoff. -/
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

def Safe (c x : Obj u) :=
  ¬ ∃ t, t.Lower c ∧ V.zero.child x t ∧
    ∀ a, V.zero.child a t → ∃ b, V.zero.child b t ∧ V.zero.child b a

theorem safe_local {a b : I → Obj u} (p : Γ a) (q : Γ b) :
    Local V.space.bare Γ (fun i _ => V.Safe (a i) (b i)) := by
  unfold Safe
  apply Local.neg
  apply Local.ex
  apply Local.both (.low Up.here (Up.prev p))
  apply Local.both (.mem (Up.prev q) Up.here)
  apply Local.all
  apply Local.arr (.mem Up.here (Up.prev Up.here))
  apply Local.ex
  exact .both (.mem Up.here (Up.prev (Up.prev Up.here))) (.mem Up.here (Up.prev Up.here))

theorem safe_iff (a : Seg V.space c) :
    V.Safe c a.val ↔ (V.space.board c).W a := by
  apply not_congr
  constructor
  · rintro ⟨t,l,k,g⟩
    refine ⟨⟨t,l⟩,k,fun b h => ?_⟩
    obtain ⟨z,e,d⟩ := g b.val h
    exact ⟨⟨z,Obj.closed e l⟩,e,d⟩
  rintro ⟨s,k,g⟩
  refine ⟨s.val,s.property,k,fun b h => ?_⟩
  obtain ⟨z,e,d⟩ := g ⟨b,Obj.closed h s.property⟩ h
  exact ⟨z.val,e,d⟩

theorem safe_change (h : c.Same d) : V.Safe c x ↔ V.Safe d x :=
  not_congr (exists_congr fun t => and_congr_left' (Obj.same_lower t.same_rfl h))

theorem safe_image : V.Safe c x ↔ V.Safe (V.h c) (V.h x) := by
  let Δ : Slots Bool (Obj u) := fun p => V.h (p false) = p true
  let p (t : Obj u) (j : Bool) := if j then V.h t else t
  have g (t) : Δ (p t) := rfl
  exact V.mirror (V.safe_local (g c) (g x)) false true (fun _ i => i)

end Ambient

end SortOf

end
end YarnI3
