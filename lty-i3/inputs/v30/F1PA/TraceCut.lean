import F1PA.TracePeriod

/-! A local member-trace table at a critical cutoff. Its only index
arithmetic is the finite multiplication table and the return law
at each lower cut. In particular no 2-adic classification, strict
increase of the enumeration, or comparison of h and N is assumed. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS

open LTF.A.Model (mul pow pow_zero lt_trichotomy pow_lt_pow_two pow_le_pow_two two_pow_pos)
open Machine (size Valid Look Power Multiple)

structure MemberTable (A : Presentation r w M) (k p : X) (h n : M) (θ g : X) where
  cp : M → X
  height : At r k (A.bar h) θ
  graph : Fn r g (A.bar n)
  list : ∀ t, lt t n → At r g (A.bar t) (cp (size t))
  base : At r k (A.bar (num 0)) (cp (num 1))
  cap : cp (size n) = θ
  inside : ∀ a, lt (num 0) a → lt a (size n) → r (cp a) θ
  cutoff : ∀ b, Valid (size n) b → ReturnCut A (size n) (fun a => ¬ r (cp a) (cp b))
  moves : ∀ a c, lt a (size n) → Look (size n) a a c → r (cp a) (cp c)
  product : ∀ i a b c f y, lt i h → At r p (A.bar i) f → Power (size n) i a →
    Look (size n) a b c → At r f (cp b) y → r y θ → cp c = y

namespace MemberTable
variable {A : Presentation r w M} {h n : M} {θ : X}
    (D : MemberTable A k p h n θ g) [IsPA M]

omit [IsPA M] in
theorem in_lambda (C : Core r w l v j k p) {a : M} (ha : Valid (size n) a) :
    r (D.cp a) l := by
  have θl := C.orbit.1.2 _ _ D.height
  rcases ha.2 with e|e
  · exact C.2.1.1.1 _ θl _ (D.inside _ ha.1 e)
  · rw [e,D.cap]; exact θl

theorem test (C : Core r w l v j k p) {b : M} (hb : Valid (size n) b) :
    ∃ t, ∀ a, Valid (size n) a → (¬ r (D.cp a) (D.cp b) ↔ Multiple t a) := by
  have no : ¬r (D.cp (size n)) (D.cp b) := by
    rw [D.cap]
    intro x
    rcases hb.2 with e|e
    · have θl := C.orbit.1.2 _ _ D.height
      exact irreflexive A.U _ (C.2.1.1.2.1 _ θl _ (D.inside _ hb.1 e) _ x)
    · rw [e,D.cap] at x; exact irreflexive A.U _ x
  obtain ⟨d,F⟩ := (D.cutoff _ hb).multiples (two_pow_pos n) no
  obtain ⟨y,e⟩ := (F _ (Valid.top (two_pow_pos _))).mp no
  obtain ⟨t,rfl⟩ := Machine.power_factor e
  exact ⟨t,fun a ha => (F a ha).trans ⟨fun ⟨u,e⟩ => ⟨u,e.symm⟩,fun ⟨u,e⟩ => ⟨u,e.symm⟩⟩⟩

theorem test_same (C : Core r w l v j k p) {a b t : M} (ha : Valid (size n) a)
    (hb : Valid (size n) b) (ht : le t n) (d : Multiple t a) (e : ¬ Multiple (S t) a) :
    (¬ r (D.cp a) (D.cp b)) ↔ ¬ r (D.cp (size t)) (D.cp b) := by
  obtain ⟨i,F⟩ := D.test C hb
  rw [F _ ha,F (size t) ⟨two_pow_pos _,pow_le_pow_two ht⟩]
  constructor
  · intro u
    exact Multiple.size_mul (le_of_not_lt (fun l => e (u.down (LTF.A.Model.succ_le_of_lt l))))
  · intro u
    have it : le i t := by
      apply le_of_not_lt
      intro l
      have top : Multiple (S t) (size t) := u.down (LTF.A.Model.succ_le_of_lt l)
      have f := Machine.less_double t
      have eq := (Machine.at_top (c:=size t) (z:=S t) ⟨two_pow_pos t,le_of_lt f⟩).mp top
      exact lt_irrefl _ (eq ▸ f : lt (size (S t)) (size (S t)))
    exact d.down it

theorem classify (C : Core r w l v j k p) {a t : M}
    (ha : Valid (size n) a) (ht : le t n) (d : Multiple t a) (e : ¬ Multiple (S t) a) :
    D.cp a = D.cp (size t) := by
  have vt : Valid (size n) (size t) := ⟨two_pow_pos _,pow_le_pow_two ht⟩
  rcases C.2.1.1.2.2 _ (D.in_lambda C ha) _ (D.in_lambda C vt) with u|u|u
  · exact ((D.test_same C ha vt ht d e).mpr (irreflexive A.U _) u).elim
  · exact u
  exact ((D.test_same C ha ha ht d e).mp (irreflexive A.U _) u).elim

theorem successive (C : Core r w l v j k p) {t : M} (d : lt (S t) n) :
    r (D.cp (size t)) (D.cp (size (S t))) := by
  obtain ⟨c,q,m,r⟩ := Machine.diagonal_high d
  have u := D.moves _ _ (pow_lt_pow_two (lt_trans (lt_succ_self _) d)) q
  rw [D.classify C q.bounds (le_of_lt d) m r] at u
  exact u

end MemberTable
end
end F1PA.Sets

