import SuperLocal

/-! # The reflection step actually needed for the two targets

Reach θ a b means that a has a two-image measure with first image above
b and last image below θ. Both Reach and its bounded universal closure
reflect between the first and last image. This uses no elementary-
embedding axiom or general reflection principle.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Cardinal Ordinal ThreeHuge ThreeHuge.Standard Set
universe u v w
namespace Q5Bounds.Targets

variable {ι O : Type u} [LinearOrder O] [WellFoundedLT O] [OrderBot O] [OrderTop O]
variable {U : Ultra ι} {D E : ι → Set O} {k l s a b t y z : O} {r : ι → O → O}

def Reach (θ a b : O) : Prop :=
  ∃ x, x < θ ∧ ∃ t, t < θ ∧ b < x ∧ Spot a x t

def Every (θ a : O) : Prop := ∀ b, b < θ → Reach θ a b

structure Between (U : Ultra ι) (E : ι → Set O) (r : ι → O → O) (y z : O) : Prop where
  n : Normal U (Iio y) E
  q : U.many fun i => Slice (r i) (E i) z

namespace Between
variable (c : Between U E r y z)
include c

theorem ex {p : O → Prop} {q : ι → O → Prop}
    (e : ∀ x, x < y → Valid U (p x) (fun i => q i (r i x))) :
    Valid U (∃ x, x < y ∧ p x) (fun i => ∃ x, x < z ∧ q i x) := by
  apply Valid.of_iff
  constructor
  · rintro ⟨x,hx,h⟩
    exact U.mono₃ (c.n.fine x hx) c.q ((e x hx).iff_many.mp h) fun _ a b d =>
      ⟨_,b.inside _ a,d⟩
  intro h
  have w : U.many fun i => ∃ x ∈ E i, q i (r i x) := by
    apply U.mono₂ c.q h
    rintro i m ⟨x,hx,hi⟩
    obtain ⟨a,ha,rfl⟩ := m.back x hx
    exact ⟨a,ha,hi⟩
  obtain ⟨a,ha,h'⟩ := c.n.witness (P:=fun i x => q i (r i x)) w
  exact ⟨a,ha,(e a ha).iff_many.mpr (U.mono h' fun _ d => d.2)⟩

theorem all {p : O → Prop} {q : ι → O → Prop}
    (e : ∀ x, x < y → Valid U (p x) (fun i => q i (r i x))) :
    Valid U (∀ x, x < y → p x) (fun i => ∀ x, x < z → q i x) := by
  apply Valid.of_iff
  constructor
  · intro h
    have w := c.n.diag (fun i x => q i (r i x))
      fun x hx => (e x hx).iff_many.mp (h x hx)
    apply U.mono₂ c.q w
    intro i m d x hx
    obtain ⟨a,ha,rfl⟩ := m.back x hx
    exact d a ha
  intro h x hx
  apply (e x hx).iff_many.mpr
  exact U.mono₃ (c.n.fine x hx) c.q h fun _ a b d => d _ (b.inside _ a)

variable (v : Ranks U D k l s r)
include v

theorem reach (h : y ≤ s) (ha : a < y) (hb : b < y) :
    Valid U (Reach y a b) (fun i => Reach z (r i a) (r i b)) := by
  unfold Reach
  apply c.ex
  intro x hx
  apply c.ex
  intro t ht
  exact (v.lt (hb.trans_le h) (hx.trans_le h)).and
    (v.spot (ha.trans_le h) (hx.trans_le h) (ht.trans_le h))

theorem every (h : y ≤ s) (ha : a < y) :
    Valid U (Every y a) (fun i => Every z (r i a)) := by
  unfold Every
  apply c.all
  exact fun _ hb => c.reach v h ha hb

end Between

namespace Ranks
variable (v : Ranks U D k l s r)
include v

theorem down : Between U D r s l := ⟨v.pair.normal,v.full⟩
theorem lower : Between U (fun i => D i ∩ Iio l) r l k :=
  ⟨v.pair.normal.inside v.pair.ls.le,v.middle⟩

theorem bounce (F : O → O → O → Prop)
    (h : ∀ x, x < s → ∀ y, y < s → Valid U (F s x y) (fun i => F l (r i x) (r i y)))
    (g : ∀ x, x < l → ∀ y, y < l → Valid U (F l x y) (fun i => F k (r i x) (r i y)))
    (ha : a < l) (hb : b < l) : F s a b ↔ F l a b := by
  have below (x : O) (hx : x < k) (y : O) (hy : y < k) : F l x y ↔ F k x y := by
    apply (g x (hx.trans v.pair.kl) y (hy.trans v.pair.kl)).agree (Valid.const U (F k x y))
    exact U.mono₂ (v.fixed hx) (v.fixed hy) fun i u w => by rw [u,w]
  apply (h a (ha.trans v.pair.ls) b (hb.trans v.pair.ls)).agree (g a ha b hb)
  exact U.mono₂ (v.low ha) (v.low hb) fun _ u w => below _ u _ w

theorem reflect_reach (ha : a < l) (hb : b < l) : Reach s a b ↔ Reach l a b :=
  v.bounce Reach (fun _ hx _ hy => v.down.reach v le_rfl hx hy)
    (fun _ hx _ hy => v.lower.reach v v.pair.ls.le hx hy) ha hb

theorem reflect_every (ha : a < l) : Every s a ↔ Every l a :=
  v.bounce (fun θ x _ => Every θ x) (fun _ hx _ _ => v.down.every v le_rfl hx)
    (fun _ hx _ _ => v.lower.every v v.pair.ls.le hx) ha ha

end Ranks

theorem Duo.cofinal (v : Duo U D k l s) {w : O} (hw : w < s) (h : Spot k l w) :
    Every s k := by
  obtain ⟨r,m⟩ := v.ranks
  apply (m.reflect_every v.kl).mpr
  intro a ha
  exact (m.reflect_reach v.kl ha).mp ⟨l,v.ls,w,hw,ha,h⟩

#print axioms Duo.cofinal
end Q5Bounds.Targets
