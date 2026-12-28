import F1PA.WidthCollection
/-! Nonstandard widths. A live configuration at n+1 is swept once
to obtain one at n. The live configurations are quantified over
sets, so the least remaining width exists in internal omega. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

namespace Grid
variable {G : Grid A} (L : G.Laws m)


variable [IsPA M]
open LTF.A.Model (succ_le_of_lt lt_add_of_pos_left zero_lt_succ)
include L

theorem diagonal (d : G.Walk n t u) (h : le t m) (a : le G.start i)
    (p : At r u (A.bar i) x) : ∃ y, G.turn i n x y :=
  L.total _ _ (le_trans a (le_add_right ..)) h x (d.2 i a x p).1

theorem zero_impossible (d : G.Walk (num 0) t u) (h : le t m) : False := by
  obtain ⟨b,w⟩ := image_range L d h
  obtain ⟨x,p⟩ := d.1
  obtain ⟨z,t⟩ := diagonal L d h (le_refl _) p
  have zb := (w _).mpr ⟨_,le_refl _,_,p,t⟩
  obtain ⟨y,q,s⟩ := foundation A.U zb
  obtain ⟨i,k,x,p,t⟩ := (w _).mp q
  obtain ⟨v,a,c,r,l,e,o⟩ := (d.2 i k _ p).2
  have g := L.functional _ _ _ _ _ e (turn_zero.mp t)
  have ab := (w _).mpr ⟨S i,le_trans k (le_of_lt (lt_succ_self _)),v,r,l⟩
  exact s a (g ▸ o) ab

theorem sweep (d : G.Walk (S n) t u) (h : lt t m) : ∃ v, G.Walk n (S t) v := by
  obtain ⟨v,p⟩ := image_set L d (le_of_lt h)
  refine ⟨v,?_,?_⟩
  · obtain ⟨x,a⟩ := d.1
    obtain ⟨y,e⟩ := diagonal L d (le_of_lt h) (le_refl _) a
    exact ⟨y,(p _ _).mpr ⟨le_refl _,_,a,e⟩⟩
  intro i k a b
  obtain ⟨_,x,l,mx⟩ := (p _ _).mp b
  obtain ⟨s,y,q,z,e,my,f,rq⟩ := d.2 _ k _ l
  have g := le_trans k (le_add_right i (S n))
  have k' := le_trans k (le_of_lt (lt_succ_self _))
  refine ⟨L.rises _ _ g (le_of_lt h) _ _ s mx,?_⟩
  have low := L.rises _ _ (le_trans k' (le_add_right (S i) (S n))) (le_of_lt h)
    _ _ (d.2 _ k' _ e).1 my
  obtain ⟨c,r⟩ := L.total _ _ g (succ_le_of_lt h) _ low
  obtain ⟨b',u',v'⟩ := L.square i n t k h x z a s f mx
  exact ⟨q,c,b',(p _ _).mpr ⟨k',y,e,my⟩,turn_shift.mp r,v',L.increasing _ _ _ _ _ r u' rq⟩

theorem lower (d : G.Live m (S n)) : G.Live m n := by
  obtain ⟨t,e,u,k⟩ := d
  have h : lt t m := e ▸ lt_add_of_pos_left (zero_lt_succ _) t
  obtain ⟨v,t'⟩ := sweep L k h
  exact ⟨S t,by rw [add_succ,← succ_add,e],v,t'⟩

theorem no_live (p : G.Live m n) : False := by
  obtain ⟨i,d,q⟩ := A.first (G.live_def m) p
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · obtain ⟨t,e,u,k⟩ := d
    rw [zero_add] at e
    exact zero_impossible L k (.inr e)
  exact q i (lt_succ_self _) (lower L d)

end Grid

end
end F1PA.Sets

