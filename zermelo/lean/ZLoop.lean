import ZRelations
/-! Internal recursion. A pair belongs to the orbit iff it belongs to
    every set relation containing the initial pair and closed under the
    indicated step on the natural numbers. -/
set_option autoImplicit false
namespace Zerm
namespace SF
variable {α : Type}

def allN (a : SF (Option α)) : SF α := all ((natural none).imp a)
def exN (a : SF (Option α)) : SF α := ex ((natural none).conj a)
def vars2 (x : α) := some (some x)
def vars3 (x : α) := some (vars2 x)
def vars4 (x : α) := some (vars3 x)
def vars5 (x : α) := some (vars4 x)

abbrev Step := ∀ {β : Type}, β → β → β → SF β

def start (r b : α) : SF α := ex ((zero none).conj (has (some r) none (some b)))
def progress (s : Step) (r a : α) : SF α :=
  allN (allN (allN (allN
    ((has (vars4 r) (vars3 none) (vars2 none)).imp
      ((next (vars3 none) (some none)).imp
        ((s (vars4 a) (vars2 none) none).imp (has (vars4 r) (some none) none)))))))
def loop (s : Step) (a b y z : α) : SF α :=
  all ((start none (some b)).imp
    ((progress s none (some a)).imp (has none (some y) (some z))))
end SF

namespace World
variable (W : World) {α : Type}

def Start (r b : W.D) := ∃ x, W.Zero x ∧ W.Has r x b
def Progress (r : W.D) (s : W.D → W.D → Prop) :=
  ∀ i, W.Natural i → ∀ u, W.Natural u → ∀ j, W.Natural j → ∀ v, W.Natural v →
    W.Has r i u → W.Next i j → s u v → W.Has r j v
def Loop (s : W.D → W.D → Prop) (b y z : W.D) :=
  ∀ r, W.Start r b → W.Progress r s → W.Has r y z

theorem sat_allN (a : SF (Option α)) (v : α → W.D) :
    W.sat a.allN v ↔ ∀ i, W.Natural i → W.sat a (bind v i) := by
  simp only [SF.allN,sat_all,sat_imp,sat_natural];rfl
theorem sat_exN (a : SF (Option α)) (v : α → W.D) :
    W.sat a.exN v ↔ ∃ i, W.Natural i ∧ W.sat a (bind v i) := by
  simp only [SF.exN,sat,sat_natural];rfl

theorem sat_start (r b : α) (v : α → W.D) :
    W.sat (SF.start r b) v ↔ W.Start (v r) (v b) := by
  simp only [SF.start,sat,sat_zero,sat_has];rfl

def Reads (s : SF.Step) (S : W.D → W.D → W.D → Prop) :=
  ∀ {β : Type} (x y z : β) (e : β → W.D), W.sat (s x y z) e ↔ S (e x) (e y) (e z)

theorem sat_progress {s : SF.Step} {S} (h : W.Reads s S) (r a : α) (v : α → W.D) :
    W.sat (SF.progress s r a) v ↔ W.Progress (v r) (S (v a)) := by
  unfold Reads at h
  simp only [SF.progress,sat_allN,sat_imp,sat_has,sat_next,h];rfl

theorem sat_loop {s : SF.Step} {S} (h : W.Reads s S) (a b y z : α) (v : α → W.D) :
    W.sat (SF.loop s a b y z) v ↔ W.Loop (S (v a)) (v b) (v y) (v z) := by
  simp only [SF.loop,sat_all,sat_imp,sat_start,W.sat_progress h,sat_has];rfl
end World

namespace Deck
variable (A : Deck)
theorem zero_iff (X : A.Set) : A.world.Zero X ↔ X = A.nat A.M.zero := by
  constructor
  · intro h
    exact ext _ _ (fun t => ⟨fun g => (h _ g).elim,fun g => (A.natZero _ g).elim⟩)
  rintro rfl;exact A.natZero

theorem next_iff (i : A.M.Num) (X : A.Set) :
    A.world.Next (A.nat i) X ↔ X = A.nat (A.M.suc i) := by
  constructor
  · intro h
    exact ext _ _ fun t => (h t).trans (A.natSuc i t).symm
  rintro rfl;exact A.natSuc _

theorem nextNat (i j : A.M.Num) :
    A.world.Next (A.nat i) (A.nat j) ↔ A.M.suc i = j :=
  (A.next_iff i _).trans ⟨fun e => (A.natInj e).symm,fun e => congrArg A.nat e.symm⟩

theorem nn (i : A.M.Num) : A.world.Natural (A.nat i) := (A.natural _).mpr ⟨i,rfl⟩

theorem iterate (o : ZOmega.Op) (s : A.Set → A.Set → Prop) (a y z : A.M.Num)
    (step : ∀ i j, s (A.nat (A.M.op o a i)) (A.nat j) ↔ A.M.op o a (A.M.suc i) = j) :
    A.world.Loop s (A.nat (A.M.op o a A.M.zero)) (A.nat y) (A.nat z) ↔ A.M.op o a y = z := by
  constructor
  · intro l
    obtain ⟨r,h⟩ := A.graphOp o a
    refine (h ..).mp (l r ⟨_,A.natZero,(h ..).mpr rfl⟩ ?_)
    intro i ni u nu j nj v nv b e q
    obtain ⟨m,rfl⟩ := (A.natural _).mp ni
    obtain ⟨n,rfl⟩ := (A.natural _).mp nu
    obtain ⟨k,rfl⟩ := (A.natural _).mp nv
    obtain rfl := (A.next_iff _ _).mp e
    obtain rfl := (h ..).mp b
    exact (h ..).mpr ((step ..).mp q)
  rintro rfl r ⟨w,d,b⟩ p
  have g := (A.zero_iff w).mp d
  subst w
  apply A.graphInd _ _ _ b _ y
  intro i u
  exact p _ (A.nn _) _ (A.nn _) _ (A.nn _) _ (A.nn _) u (A.natSuc _)
    ((step ..).mpr rfl)
end Deck
end Zerm
