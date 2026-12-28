import F1PA.ProtectVault
/-! The two candidate exclusions in §8.1, *before* using any long
comparison. Low qualifications of the bound arguments are included
in the predicates A and B. -/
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

variable {e : Bool}


/-- For [z ; Δ] the inner witness is '∃z, Δ'. Its covariance
to every legal image, followed by the identity arrow there, proves
K [z ; Δ]. These images need not preserve the full column. -/
structure Double (F : Path M W) (A L D : W → Prop) where
  first : F.Block A L
  second : F.Block L D
  Face : W → Type
  present : ∀ {x}, Face x → Prop
  denied : ∀ {x}, Face x → Prop
  transport : ∀ {x}, A x → ∀ i : Face x, present i
  identity : ∀ {x} (i : Face x), present i → denied i → False
  universal : ∀ {x}, (∀ i : Face x, ¬denied i) → D x

theorem Double.intro (q : Double F P Q R) (p : P x) : R x :=
  q.universal fun i => q.identity i (q.transport p i)

/-- The first test is K L₀. The second test is D₂. -/
structure Archive (F : Path M W) where
  stage : W → Vault M
  col : W → M → M
  large : ∀ x, lt (stage x).threshold (col x (num 0))
  weak : ∀ x, le (col x (num 0)) (col x (num 5))
  inside : ∀ x, lt (col x (num 0)) (stage x).cap
  inside6 : ∀ x, lt (col x (num 6)) (stage x).cap
  later : ∀ {x y n}, F.step (S n) x y → stage x = stage y ∧
    lt (col x (num 5)) (col y (num 0))
  e_live : F.Stable fun x => (stage x).E (col x)
  bit_live : ∀ e, F.Stable fun x => (stage x).stored e (col x (num 0))
  forbid : Bool → W → Prop
  k_test : ∀ e, F.Block (fun x => (stage x).D (col x) e) (forbid e)
  local_arrow : ∀ e x, forbid e x → (stage x).localRefusal (col x) e
  negBit : W → Prop
  k_bit : F.Block (fun x => (stage x).stored true (col x (num 0))) negBit
  neg_live : F.Stable negBit

namespace Archive
variable (A : Archive F)
abbrev E (x : W) := (A.stage x).E (A.col x)
abbrev bit (e : Bool) (x : W) := (A.stage x).stored e (A.col x (num 0))
abbrev D (e : Bool) (x : W) := (A.stage x).D (A.col x) e

def H := both A.negBit (A.bit false)
def full := both A.H A.E

theorem full_live : F.Stable A.full :=
  both_stable (both_stable A.neg_live (A.bit_live _)) A.e_live

variable [IsPA M]
theorem store : F.After (S n) (both A.E (A.D e)) (A.bit e) := by
  intro x y s p
  obtain ⟨a,b⟩ := A.later s
  unfold bit
  rw [←a]
  exact Vault.save p.1 (A.large _) b p.2

theorem exclude (q : A.E x) (b : A.bit e x) : ¬ A.forbid e x :=
  fun h => Vault.survives q (A.weak _) (A.inside6 _) (A.inside _) b (A.local_arrow _ _ h)

theorem not_twice (t : Double F P Q (A.D true)) :
    F.Clash (S (num 0)) A.full P := by
  intro x r a p
  have d : F.room x (add (S (num 0)) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := F.next d
  exact A.k_bit.excludes _ (A.store s ⟨a.2,t.intro p⟩) (A.neg_live (F.future s) a.1.1)

theorem not_refused (t : Double F P (A.D false) (A.forbid false)) :
    F.Clash n A.full P := fun _ _ a p => A.exclude a.2 a.1.2 (t.intro p)

end Archive
end
end F1PA.Protect
