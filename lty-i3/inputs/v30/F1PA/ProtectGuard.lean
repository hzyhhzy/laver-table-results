import F1PA.ProtectBinding
/-! Composition at (5), with the same rule for the pair protected by E.
Only the latter transfer back to D requires E in the current world. -/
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


theorem next_le [IsPA M] (a : le k n) : le (S k) (S n) :=
  lt_succ.mp (succ_lt_succ (lt_succ.mpr a))

theorem den_le [IsPA M] (g : M) : le (S (S g)) (denTime g) :=
  next_le (next_le (le_add_left ..))

namespace Compound
variable {G : Path M X} {J : Binding F G} {A B : Signs G g} [IsPA M]

def signs (D : Compound J A B) : Signs F (denTime g) where
  yes := fun e => match e with | true => D.pos | false => D.neg
  no := D.refusals
  stays := by intro e; cases e; exact D.neg_live; exact D.pos_live
  refusal := D.refuses
  command := by intro e; cases e; exact D.not_neg; exact D.not_pos
  yes_clash := by
    intro e; cases e
    · exact D.success.enlarge (den_le _)
    · exact D.success.swap.enlarge (den_le _)
  no_clash := by intro e; cases e; exact D.rejection.swap; exact D.rejection

end Compound

/-- E is enforced on the argument in the bound domain G.
The same argument is used twice to obtain the unary rule. -/
structure Guard {G : Path M X} (J : Binding F G) (A : Signs G g) where
  test : Compound J A A
  inject : ∀ x y, J.forget x = J.forget y → x = y
  stable : ∀ e, F.Stable (J.pack (A.yes e))

namespace Guard
variable {G : Path M X} {J : Binding F G} {A : Signs G g} [IsPA M]
variable (D : Guard J A)
include D

theorem against_neg :
    F.Clash (S g) (J.pack (A.yes false)) D.test.pos := by
  have conflict : F.Clash g (J.pack (A.yes false))
      (J.pack (both (A.yes true) (A.yes true))) := by
    rintro _ h ⟨x,rfl,u⟩ ⟨y,e,t⟩
    have b := D.inject _ _ e
    subst y
    exact A.yes_clash false x (J.length h) u t.1
  intro x r p q
  have t : F.room x (add (S g) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := F.next t
  exact D.test.positive.excludes _
    (D.test.temporary.compress (D.stable false) conflict s p) (D.test.pos_live (F.future s) q)

theorem against_pos : F.Clash (S g) (J.pack (A.yes true)) D.test.neg := by
  apply Clash.swap
  apply Binding.lower
  intro x r p q
  have t : G.room x (add (S g) (num 0)) := by rwa [add_zero]
  obtain ⟨y,s,_⟩ := G.next t
  have u := (A.command false).compress (A.stays true) (A.yes_clash true) s q
  exact J.denied D.test.negative _ ⟨u,u⟩ (D.test.neg_live (J.maps (G.future s)) p)

theorem cross (e : Bool) :
    F.Clash (denTime g) (J.pack (A.yes (!e))) (D.test.signs.yes e) := by
  have t : le (S g) (denTime g) := le_trans (le_of_lt (lt_succ_self _)) (den_le g)
  cases e
  · exact D.against_pos.enlarge t
  exact D.against_neg.enlarge t

end Guard
end
end F1PA.Protect
