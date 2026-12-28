import F1PA.Compression
/-! Finite costs for test compression, in a possibly nonstandard
arithmetic model. A world contains its assignment, including all
parameters that have to survive truncation of a tail. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}


structure Path (M W : Type) [Ops M] where
  room : W → M → Prop
  step : M → W → W → Prop
  image : W → W → Prop
  zero : ∀ x, room x (num 0)
  shrink : ∀ {x a b}, le a b → room x b → room x a
  next : ∀ {x a b}, room x (add a b) → ∃ y, step a x y ∧ room y b
  future : ∀ {x y a}, step a x y → image x y
  join : ∀ {x y z a b}, step a x y → step b y z → step (add a b) x z

namespace Path
variable (F : Path M W)

def Stable (P : W → Prop) := ∀ {x y}, F.image x y → P x → P y
def Clash (n : M) (P Q : W → Prop) := ∀ x, F.room x n → P x → Q x → False
def After (n : M) (P Q : W → Prop) := ∀ {x y}, F.step n x y → P x → Q y

/-- Compression at *one* command. 'P' includes the qualifications
of the arguments if it is a bound conjunction. The witness at a
failure need not be named in the original assignment. -/
structure Block (P Q : W → Prop) : Prop where
  excludes : ∀ x, P x → Q x → False
  recover : ∀ {a x y}, F.step (S a) x y → ¬Q y → ∃ u, F.image x u ∧ F.room u a ∧ P u

variable {F}
theorem Stable.atStep (p : F.Stable P) (s : F.step n x y) : P x → P y := p (F.future s)
theorem Stable.both (p : F.Stable P) (q : F.Stable Q) :
    F.Stable (fun x => P x ∧ Q x) := fun s a => ⟨p s a.1,q s a.2⟩
theorem Clash.swap (a : F.Clash n P Q) : F.Clash n Q P := fun x h s p => a x h p s
theorem Clash.enlarge (a : F.Clash n P Q) (b : le n m) : F.Clash m P Q :=
  fun x h => a x (F.shrink b h)
theorem Clash.strengthen (a : F.Clash n P Q) (h : ∀ x, R x → P x) :
    F.Clash n R Q := fun x s z => a x s (h x z)
theorem Clash.combine (a : F.Clash n P Q) (s : F.Stable P) (j : F.After m P Q) :
    ∀ x, F.room x (add m n) → P x → False := by
  intro x e p
  obtain ⟨y,h,d⟩ := F.next e
  exact a _ d (s.atStep h p) (j h p)
theorem Block.compress (a : F.Block Q R) (s : F.Stable P) (b : F.Clash n P Q) :
    F.After (S n) P R := by
  intro x y d p
  apply Classical.byContradiction
  intro r
  obtain ⟨_,h,j,q⟩ := a.recover d r
  exact b _ j (s h p) q
theorem Block.clash (a : F.Block P Q) : F.Clash n P Q := fun x _ => a.excludes x

theorem two_after (a : F.After m P R) (b : F.After m Q T) (c : F.Clash n R T) :
    F.Clash (add m n) P Q := by
  intro x h p q
  obtain ⟨y,s,d⟩ := F.next h
  exact c _ d (a s p) (b s q)

theorem one_after (a : F.After m P R) (b : F.Stable Q) (c : F.Clash n R Q) :
    F.Clash (add m n) P Q :=
  two_after a (fun s q => b.atStep s q) c

/-- Branching at the two signs of a test, with one common cost.
The two compressions are simultaneous. -/
theorem branch (u : F.Stable P) (v : F.Stable Q)
    (a : F.Block R T) (b : F.Block U V) (c : F.Clash n T V)
    (j : F.Clash m (fun x => P x ∧ Q x) R) (k : F.Clash m (fun x => P x ∧ Q x) U) :
    F.Clash (add (S m) n) P Q := by
  intro x h p q
  exact two_after (a.compress (u.both v) j) (b.compress (u.both v) k)
    c x h ⟨p,q⟩ ⟨p,q⟩

end Path
end
end F1PA.Protect
