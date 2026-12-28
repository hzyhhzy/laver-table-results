import F1PA.RayClock
/-! A supply of tables including the entire retained interval.
The history is shared across all admissible columns of a run. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U V W X Y : M → M}
variable {x y d c e w : M}

structure Schedule (c : M → M) (t b : M) where
  f : M → M
  endAt : M
  graph : Definable₂ (fun i y => f i = y)
  init : f (num 0) = b
  kept : ∀ i, lt (c (add t i)) (f i) ↔ lt i endAt
  step : ∀ i, lt i endAt → Valuation (add t i) (f i) (S (f (S i)))
  sink : ∀ i d, act (f (add i d)) (block (f (add i d)) (add t i) d) (f i) = f (add i d)
  future : ∀ {i h k U}, AtDigit (S h) (add t i) k →
    Edge (f i) (S h) c U → le (c (add t i)) (U (num 0)) → le (num 1) h →
    Room c (add t i) (f i) h k U (fun j => f (add i j))

def schedule (H : sat (Internal.empty (M:=M)) Tot) (t b : M) :
    Schedule (critical H) t b where
  f := limitAt H t b
  endAt := cutoff H t b
  graph := walk_def .. 
  init := walk_zero ..
  kept := fun _ => retained_iff H
  step := left_bound H t b
  sink := thru H t b
  future := fun g p q u => AtDigit.keep H g p q u

theorem Schedule.advance {c : M → M} (R : Schedule c t b)
    (g : AtDigit (S h) (add t i) k) (p : Edge (R.f i) (S h) c U)
    (q : le (c (add t i)) (U (num 0))) (u : le (num 1) h) :
    ∃ d, lt i (add i d) ∧ lt (add i d) R.endAt ∧ AtDigit (S h) (add t (add i d)) (S k) ∧
      Carry c (add t i) (R.f i) (U (num 1)) d (fun j => R.f (add i j)) := by
  obtain ⟨_,d,r,m,v⟩ := R.future g p q u
  have e := v.1 d (le_refl _)
  have y := lt_of_le_of_lt e.1 e.2
  rw [add_assoc] at m y
  refine ⟨d,?_,(R.kept _).mp y,m,v⟩
  rcases zero_le d with s|s
  · exact lt_add_of_pos_right _ s
  rw [← s,add_zero] at r
  exact (lt_irrefl _ r).elim

structure Developed (M : Type) [Ops M] [IsPA M] extends Stages M where
  run : ∀ t b, Schedule c t b
  transfer : ∀ {b z h t d U} {D : Pair z}, lt h t →
    D.path = block z t d → le (S (c h)) (height D.localRow) →
    Edge b h c U → le (c t) (U (num 0)) → le (c (add t d)) z →
    lt (act z D.total (U h)) z →
    Edge z h c (fun x => act z D.total (U x)) ∧
    le (c (add t d)) (act z D.total (U (num 0)))

def developed (H : sat (Internal.empty (M:=M)) Tot) : Developed M where
  toStages := stages H
  run := schedule H
  transfer := fun l p q g n v m => Pair.across H l p q g n v m
end
end F1PA.Machine.Ray
