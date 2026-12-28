import F1PA.DyadicGraph

/-! Work with relations on V_θ. The local multiplication law only tests
membership below θ. From it we derive the movement and critical-value
rules, even if some images under the embedding leave the lower rank. -/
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

open LTF.A.Model (two_pow_pos pow_lt_pow_two pow_le_pow_two lt_trichotomy zero_lt_succ)
open Machine (size Valid Power Look)
open LTF.B (Fm)
open LTF.B.Fm (Holds)
open LaverReflection (powZ iffS)
variable {d q R W θ U : X}
open LTF.A.Model (add)

structure TraceBlock (A : Presentation r w M) (l v j k p : X) where
  h : M
  n : M
  θ : X
  U : X
  key : X
  row : M → X
  cp : M → X
  height : At r k (A.bar h) θ
  seed : ∃ a, At r k (A.bar (num 0)) a ∧ Generator r l v j a θ U (row (num 1))
  record : Points A n key cp
  cap : cp (size n) = θ
  unit : ∀ x, r x θ → ¬ At r (row (size n)) x x
  diagonal : ∀ a, lt (num 0) a → lt a (size n) → FirstDiagonal r θ (row a) (cp a)
  reset : ∀ b, Valid (size n) b → ∀ a t, lt (num 0) a → lt (num 0) t →
    le (add a t) (size n) → ¬ r (cp a) (cp b) →
      (¬r (cp (add a t)) (cp b) ↔ ¬r (cp t) (cp b))
  action : ∀ i a f, lt i h → At r p (A.bar i) f → Power (size n) i a → MemTrace r U f (row a)
  multiply : ∀ a b c, Look (size n) a b c → lt b (size n) →
    ∀ y, r y θ → (At r (row a) (cp b) y ↔ r y (cp c))

namespace TraceBlock
variable {A : Presentation r w M} (B : TraceBlock A l v j k p) [IsPA M]

theorem nonunit : lt (num 1) (size B.n) := by
  rcases Machine.one_le (two_pow_pos B.n) with e|e
  · exact e
  obtain ⟨a,_,G⟩ := B.seed
  have r := G.first.2.1
  have t : B.row (num 1) = B.row (size B.n) := congrArg _ e
  rw [t] at r
  exact (B.unit _ G.first.1 r).elim

omit [IsPA M] in
theorem inside {a : M} (p : lt (num 0) a) (h : lt a (size B.n)) :
    r (B.cp a) B.θ := (B.diagonal a p h).1

omit [IsPA M] in
theorem moves {a c : M} (h : lt a (size B.n)) (m : Look (size B.n) a a c)
    (pa : lt (num 0) a) : r (B.cp a) (B.cp c) := by
  have d := B.diagonal a pa h
  exact (B.multiply _ _ _ m h _ d.1).mp d.2.1

theorem initial (C : Core r w l v j k p) : At r k (A.bar (num 0)) (B.cp (num 1)) := by
  obtain ⟨a,ka,G⟩ := B.seed
  have e := G.first.unique C.2.1.1 (C.orbit.1.2 _ _ B.height)
    (B.diagonal _ LTF.A.Model.zero_lt_one B.nonunit)
  exact e ▸ ka

theorem product (C : Core r w l v j k p) {i a b c : M} (ih : lt i B.h)
    (pf : At r p (A.bar i) f) (h : Power (size B.n) i a) (m : Look (size B.n) a b c)
    (e : At r f (B.cp b) y) (u : r y B.θ) : B.cp c = y := by
  have θl := C.orbit.1.2 _ _ B.height
  have tr := C.2.1.1.2.1 _ θl
  have E := C.element A pf
  have bt : lt b (size B.n) := by
    rcases m.right.2 with q|q
    · exact q
    have t := congrArg B.cp q
    rw [B.cap] at t
    rw [t] at e
    exact (E.nondecreasing A.U C.2.2.2.1 C.2.1.1.1 θl e u).elim
  obtain ⟨_,_,G⟩ := B.seed
  have inc := G.level.contains A.U tr
  have inside : Sub r (B.cp c) B.θ := by
    rcases m.bounds.2 with q|q
    · exact tr _ (B.inside m.bounds.1 q)
    · rw [q,B.cap]
      exact fun _ h => h
  have agree (x : X) (xl : r x B.θ) : r x (B.cp c) ↔ r x y :=
    (B.multiply a b c m bt x xl).symm.trans
      ((B.action i a f ih pf h).at_value A.U E.1.1 (inc _ (B.inside m.right.1 bt)) (inc _ xl) e)
  exact ext A.U (fun x => ⟨fun t => (agree x (inside _ t)).mp t,fun t => (agree x (tr _ u _ t)).mpr t⟩)

def toMember (C : Core r w l v j k p) (G : PowerGraph r g (A.bar B.n) B.key (A.bar (num 2))) :
    MemberTable A k p B.h B.n B.θ g where
  cp := B.cp
  height := B.height
  graph := B.record.function G
  list := fun _ h => B.record.at_power G h
  base := B.initial C
  cap := B.cap
  inside := fun _ u h => B.inside u h
  cutoff := fun b q => ⟨B.record.return_set _,B.reset b q⟩
  moves := fun _ _ h m => B.moves h m m.left.1
  product := fun _ _ _ _ _ _ h pf pow m e u => B.product C h pf pow m e u

theorem extract (C : Core r w l v j k p) : ∃ g, PowerGraph r g (A.bar B.n) B.key (A.bar (num 2)) := by
  exact B.record.collect l C.2.2.1 C.2.1.1.1 fun i h =>
    C.2.1.1.1 _ (C.orbit.1.2 _ _ B.height) _
      (B.inside (two_pow_pos i) (pow_lt_pow_two h))

end TraceBlock
end
end F1PA.Sets

