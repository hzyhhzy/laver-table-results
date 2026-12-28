import F1PA.ProtectPath
/-! The cost calculus at (6). A signed test has two signs and
two refusals. A refusal is not defined as pointwise negation. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open Path
variable {F : Path M W}


structure Signs (F : Path M W) (g : M) where
  yes : Bool → W → Prop
  no : Bool → W → Prop
  stays : ∀ e, F.Stable (yes e)
  refusal : ∀ e, F.Stable (no e)
  command : ∀ e, F.Block (yes e) (no e)
  yes_clash : ∀ e : Bool, F.Clash g (yes e) (yes (!e))
  no_clash : ∀ e : Bool, F.Clash g (no e) (no (!e))

def toll (g : M) := S (add (S g) g)
def six (g : M) :=
  add (toll g) (add (toll g) (add (toll g) (add (toll g) (add (toll g) (toll g)))))

namespace Signs
variable (B C : Signs F g) (e : Bool)

/-- Contravariance along u ⪯ v. -/
def Below := ∀ e, ∀ x, C.no e x → B.no e x

theorem immediate (q : Below B C) {k : M} (_a : F.Stable P)
    (j : F.Clash k P (B.no e)) : F.Clash k P (C.no e) :=
  fun x h p n => j x h p (q _ _ n)

theorem opposite (q : Below B C) :
    F.Clash (add (S g) g) (B.no e) (C.yes e) := by
  have d : F.After (S g) (C.yes e) (C.no (!e)) := (C.command (!e)).compress (C.stays e) (C.yes_clash e)
  have r : F.After (S g) (C.yes e) (B.no (!e)) :=
    fun s p => q _ _ (d s p)
  exact (one_after r (B.refusal e) (B.no_clash e).swap).swap

theorem propagate (q : Below B C) : F.After (toll g) (B.no e) (C.no e) :=
  (C.command e).compress (B.refusal e) (B.opposite C e q)

theorem backwards (q : Below B C) (a : F.Stable P)
    (j : F.Clash k P (C.no e)) : F.Clash (add (toll g) k) P (B.no e) :=
  (one_after (B.propagate C e q) a j.swap).swap

variable [IsPA M]

theorem carry (q : Below B C ∨ Below C B) (a : F.Stable P)
    (j : F.Clash k P (B.no e)) : F.Clash (add (toll g) k) P (C.no e) := by
  rcases q with d|d
  · exact (B.immediate C e d a j).enlarge (le_add_left ..)
  exact C.backwards B e d a j

theorem line (B₀ B₁ B₂ B₃ B₄ B₅ B₆ : Signs F g)
    (a : B₀.Below B₁) (b : B₂.Below B₁) (c : B₂.Below B₃)
    (d : B₄.Below B₃) (h : B₄.Below B₅) (j : B₆.Below B₅) :
    F.Clash (six g) (B₀.yes e) (B₆.no e) := by
  have p : F.Stable (B₀.yes e) := B₀.stays e
  have h1 := B₀.immediate B₁ e a p ((B₀.command e).clash (n:=toll g))
  have h2 := B₁.carry B₂ e (.inr b) p h1
  have h3 := B₂.carry B₃ e (.inl c) p h2
  have h4 := B₃.carry B₄ e (.inr d) p h3
  have h5 := B₄.carry B₅ e (.inl h) p h4
  exact B₅.carry B₆ e (.inr j) p h5

end Signs
end
end F1PA.Protect
