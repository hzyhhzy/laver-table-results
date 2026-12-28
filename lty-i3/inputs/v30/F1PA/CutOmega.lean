import F1PA.CutArrange
/-! The old ordinal height is above the same omega. -/
namespace F1PA.Labels
open F1PA.Sets F1PA.Reading Board LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {X Z M : Type} {r : Z → Z → Prop} {U V z : Z} {a b c d x y : X}
namespace Arena
variable {H : Arena X}

namespace Interpretation
variable {K : Interpretation H r}

namespace Full
theorem omega_ord (A : LTF.HUGE.Standard.PureZF r) {w : Z} (o : Omega r w) : Ordinal r w := by
  have tr : Trans r w := by
    intro x t
    change Sub r x w
    refine induction_set A o (P:=fun v => Sub r v w) ?_ ?_ ?_ t
    · exact Sets.cut A w (s:=fun _ => w) (i:=LaverReflection.N 2)
        (φ:=LaverReflection.subSet (LaverReflection.N 0) (LaverReflection.N 1))
        (fun _ => view_Sub ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)
    · exact fun _ h z e => (h z e).elim
    intro m n t s q y p
    rcases (s y).mp p with e|rfl
    · exact q _ e
    exact t
  have ord : ∀ y, r y w → Ordinal r y := by
    intro y h
    refine induction_set A o (P:=Ordinal r) (OldRank.cut_exists A w) ?_
      (fun _ _ _ s q => OldRank.successor_ord q s) h
    intro v p
    exact ⟨fun x q => (p x q).elim,fun x q => (p x q).elim,fun x q => (p x q).elim⟩
  exact ⟨tr,fun _ m => (ord _ m).1,fun _ p _ q => (ord _ p).compare A (ord _ q)⟩

theorem above_omega (A : LTF.HUGE.Standard.PureZF r) {w : Z}
    (E : OldRank.Elementary r U) (h : Omega r w) (o : Ordinal r V) (j : Level r V U) :
    r w V := by
  obtain ⟨x,q⟩ := E.1
  obtain ⟨w',u,p⟩ := E.realize q (P:=Omega r) (φ:=LaverReflection.omegaZ (LaverReflection.N 0))
    (fun _ => view_Omega ⟨by decide,rfl⟩) ⟨w,h⟩
  have e : w = w' := Sets.ext A fun i => (h i).trans (p i).symm
  exact j.ord_height A o (omega_ord A h) (e.symm ▸ u)

end Full
end Interpretation
end Arena
end
end F1PA.Labels
