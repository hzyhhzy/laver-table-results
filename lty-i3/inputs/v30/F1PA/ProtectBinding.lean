import F1PA.ProtectSigns
/-! Rules for adding fresh qualified parameters and removing them.
Projection preserves the number of future edges, not only the fact
that a successor exists. -/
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


structure Binding (F : Path M W) (G : Path M X) where
  forget : X → W
  length : ∀ {x n}, F.room (forget x) n → G.room x n
  maps : ∀ {x y}, G.image x y → F.image (forget x) (forget y)

variable {G : Path M X} {A B : X → Prop}
namespace Binding
variable (J : Binding F G)

def pack (A : X → Prop) (s : W) := ∃ x, J.forget x = s ∧ A x
def lift (P : W → Prop) (x : X) := P (J.forget x)

theorem stable (h : F.Stable P) : G.Stable (J.lift P) := fun q => h (J.maps q)

theorem lower (h : G.Clash m (J.lift P) A) : F.Clash m P (J.pack A) := by
  rintro _ t p ⟨x,rfl,a⟩
  exact h _ (J.length t) p a

theorem denied (k : F.Block (J.pack A) P) (x : X) (a : A x) (p : J.lift P x) : False :=
  k.excludes _ ⟨_,rfl,a⟩ p

end Binding

def both {Z : Type} (P Q : Z → Prop) := fun z => P z ∧ Q z
theorem both_stable (a : F.Stable P) (b : F.Stable Q) : F.Stable (both P Q) := a.both b

/-- The signs in (5), including the two ordinary refusals needed to
form the next syntax layer. For a single bound subformula take A=B. -/
structure Compound (J : Binding F G) (A B : Signs G g) where
  inner : W → Prop
  pos : W → Prop
  neg : W → Prop
  refusals : Bool → W → Prop
  inner_live : F.Stable inner
  pos_live : F.Stable pos
  neg_live : F.Stable neg
  refuses : ∀ e, F.Stable (refusals e)
  temporary : F.Block (J.pack (both (A.yes true) (B.yes true))) inner
  positive : F.Block inner pos
  negative : F.Block (J.pack (both (A.no false) (B.no false))) neg
  not_pos : F.Block pos (refusals true)
  not_neg : F.Block neg (refusals false)

def single (g : M) := add (S (num 0)) g
def pairTime (g : M) := add (S (single g)) g
def denTime (g : M) := S (S (pairTime g))

namespace Compound
variable {J : Binding F G} {A B : Signs G g} (D : Compound J A B)
include D

variable [IsPA M]
theorem success : F.Clash (S (S g)) D.neg D.pos := by
  have aux : F.Clash (S g) D.neg (J.pack (both (A.yes true) (B.yes true))) := by
    apply J.lower
    intro x r p h
    have t : G.room x (add (S g) (num 0)) := by rwa [add_zero]
    obtain ⟨y,s,_⟩ := G.next t
    have a := (A.command false).compress (A.stays true) (A.yes_clash true) s h.1
    have b := (B.command false).compress (B.stays true) (B.yes_clash true) s h.2
    exact J.denied D.negative _ ⟨a,b⟩ ((J.stable D.neg_live) (G.future s) p)
  intro x r p q
  have t : F.room x (add (S (S g)) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := F.next t
  exact D.positive.excludes _ (D.temporary.compress D.neg_live aux s p) (D.pos_live (F.future s) q)

omit [IsPA M] in
theorem no_first :
    G.Clash (single g) (both (J.lift D.inner) (both (A.no false) (B.no false))) (A.yes true) := by
  let ctx := both (both (J.lift D.inner) (both (A.no false) (B.no false))) (A.yes true)
  have k : G.Stable ctx :=
    both_stable (both_stable (J.stable D.inner_live) (both_stable (A.refusal _) (B.refusal _))) (A.stays _)
  have impossible : G.Clash (num 0) ctx (B.yes true) := by
    intro x _ h b
    exact J.denied D.temporary x ⟨h.2,b⟩ h.1.1
  intro x t p q
  obtain ⟨y,s,r⟩ := G.next t
  have u := (B.command true).compress k impossible s ⟨p,q⟩
  exact B.no_clash true _ r u ((B.refusal false) (G.future s) p.2.2)

omit [IsPA M] in
theorem simultaneous :
    F.Clash (pairTime g) D.inner (J.pack (both (A.no false) (B.no false))) := by
  apply J.lower
  intro x t p q
  obtain ⟨y,s,r⟩ := G.next t
  have k := (A.command true).compress
    (both_stable (J.stable D.inner_live) (both_stable (A.refusal false) (B.refusal false))) D.no_first s ⟨p,q⟩
  exact A.no_clash true _ r k ((A.refusal false) (G.future s) q.1)

theorem rejection : F.Clash (denTime g) (D.refusals true) (D.refusals false) := by
  have aux : F.Clash (S (pairTime g)) (D.refusals false) D.inner := by
    intro x t p q
    have d : F.room x (add (S (pairTime g)) (num 0)) := by rwa [add_zero]
    obtain ⟨y,s,_⟩ := F.next d
    exact D.not_neg.excludes _ (D.negative.compress D.inner_live D.simultaneous s q)
      ((D.refuses false) (F.future s) p)
  intro x t p q
  have d : F.room x (add (denTime g) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := F.next d
  exact D.not_pos.excludes _ (D.positive.compress (D.refuses false) aux s q)
    ((D.refuses true) (F.future s) p)

end Compound
end
end F1PA.Protect
