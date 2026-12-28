import F1PA.CutCoherent
import F1PA.OldRankFrame
/-! Adjacent elementary inclusions are enough. Transfer truth by
induction over the finitely many intervening cuts. -/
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

open LTF.B (Fm)
open LTF.B.Fm (Holds)


structure Full (K : Interpretation H r) (a : X) : Prop extends K.Coherent a where
  truth : ∀ (s : Nat → H.Cut a), (∀ i, (H.part a).W (s i)) → ∀ p : Fm,
    (H.part a).test s p ↔ Holds r (fun i => K.val (s i).val) p

namespace Full
variable (B : K.Full b)
include B
theorem prev (p : Neighbor H a b) : K.Full a := by
  refine ⟨B.toCoherent.prev p,?_⟩
  intro s t g
  have i := p.inclusion.elem
  exact (i.test s g).trans (B.truth _ (fun j => (i.well _).mp (t j)) g)

theorem elem (s : K.Valid b U) (h : ∃ z, r z U) : OldRank.Elementary r U := by
  refine ⟨h,?_⟩
  intro p t
  have e := fun i => s.model.onto _ (t i).property
  let f : Nat → H.Cut b := fun i => Classical.choose (e i)
  have q : ∀ i, (H.part b).W (f i) ∧ K.val (f i).val = (t i).val :=
    fun i => Classical.choose_spec (e i)
  have eq : (fun i => K.val (f i).val) = fun i => (t i).val := funext fun i => (q i).2
  rw [← eq]
  exact (s.model.test (s:=f) q p).symm.trans (B.truth f (fun i => (q i).1) p)

theorem frame (U₀ : LTF.HUGE.Standard.PureZF r) (s : K.Valid b U)
    (R : (H.part b).Rich) (x : H.Cut b) : Frame r U := by
  obtain ⟨y,t,_⟩ := R.empty x
  exact (B.elem s ⟨_,s.model.inside t⟩).frame U₀ s.trans

theorem lower (p : Neighbor H a b) (q : K.Valid b V) :
    ∃ U, K.Valid a U ∧ r U V := by
  obtain ⟨U,s,x,k,j,rfl⟩ := B.toCoherent.earlier p
  exact ⟨_,s,q.image k j⟩

end Full
end Interpretation
end Arena
end
end F1PA.Labels
