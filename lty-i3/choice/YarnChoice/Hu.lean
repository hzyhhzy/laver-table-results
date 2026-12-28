import YarnChoice.Ground
import LTF.CHOICE.LiftMaster

/-! Connect the abstract construction to the master theorems in
Roger Hu's pinned development. All adjacent parameters belong to
one iteration. In particular the extension conclusion is an equality
of projected conditions, not merely another existence assertion. -/
namespace YarnChoice
open LTF.G LTF.CHOICE LTF.CHOICE.Lift LTF.CHOICE.Lift.Iteration
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
variable {X Y : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

theorem padding (ab : r a.val b.val) (p : (F.side a).Cond) :
    ∃ q, (F.between limits ab).down q = p := by
  let q : (F.side b).Cond := ⟨p.val,F.padHigher limits ab p⟩
  have small : Stock.Trim r a.val q.val p.val := (F.rest a).self a.property p
  exact ⟨q,Subtype.ext ((F.trimBetween limits ab q).unique B.sets small)⟩

variable (sites : Nat → Sites r D.tail)
  (up : ∀ i, r (sites i).val (sites (i+1)).val)

def critical : System r where
  P := fun i => F.side (sites i)
  proj := fun i => F.between limits (up i)

variable {r' : Y → Y → Prop} {I J : Y → X} {shift : X → X}
  (data : F.MasterData S)
  (direct : ∀ i, r (sites i).val D.direct)
  (E : ∀ i, Action r' I J shift (F.side (sites i)) (F.side (sites (i+1)))
    (sites i).val (sites (i+1)).val)
  (act : ∀ i, ∃ g, ∀ (p : (F.side (sites i)).Cond) y, Reads r g p.val y ↔ ((E i).image p).val = y)
  (fixed : ∀ p, ((E 0).image p).val = p.val)

def adjacent (data : F.MasterData S)
    (direct : ∀ i, r (sites i).val D.direct)
    (act : ∀ i, ∃ g, ∀ (p : (F.side (sites i)).Cond) y, Reads r g p.val y ↔ ((E i).image p).val = y)
    (fixed : ∀ p, ((E 0).image p).val = p.val) :
    (critical F limits sites up).stages.Masters where
  move := fun i => (E i).image
  pad := padding F limits (up 0)
  start := F.masterStart limits (up 0) fixed
  extend := by
    intro i p aligned
    exact F.masterStep limits S data (a := sites i) (b := sites (i+1)) (c := sites (i+2))
      (φ := (E i).image) (up i) (up (i+1)) (direct (i+1)) (direct (i+2))
      (E (i+1)) (act (i+1)) (E i).height (p := p) aligned (fun _ => rfl)

include data direct act fixed in
theorem countable_family (a : Nat → X) (inv : ∀ x, ∃ n, a n = x)
    (inh : ∀ i, Nonempty (F.side (sites i)).Cond) :
    ∃ G : ∀ i, (F.side (sites i)).Cond → Prop,
      (∀ i, (F.side (sites i)).Context (G i)) ∧
      (∀ i, (F.between limits (up i)).project (G (i+1)) = G i) ∧
      ∀ i x, G i x → G (i+1) ((E i).image x) := by
  let M := adjacent F limits sites up E data direct act fixed
  obtain ⟨G,h⟩ := (critical F limits sites up).obtain_family a inv S M inh
  exact ⟨G,h.context,h.projects,h.contains⟩

end
end YarnChoice
