import F1PA.RayCandidates
/-! Package the available cell geometry without an assumed proof
of totality in its statement. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {M : Type} [Ops M] [IsPA M]
variable {a b i j k h m n t u v r z : M} {U W X Y : M → M}


def shifted (c : M → M) (z h a k u i x : M) :=
  act z a (act z (tailRow z h (delta h h) k u) (col c h i x))

def Supports (c : M → M) (z h a k u n : M) :=
  Valid (size z) a ∧ lt (col c h n h) z ∧ lt (shifted c z h a k u n h) z

structure Grid (c : M → M) (z h a k u n : M) : Prop where
  col : ∀ i, le i n → Column z h (shifted c z h a k u i)
  edge : ∀ i j, lt i j → le j n → Edge z h (shifted c z h a k u i) (shifted c z h a k u j)
  cell : ∀ r, lt r h → ∀ i j, lt i j → le j n →
    Cell z r (c h) (shifted c z h a k u j (num 0)) (shifted c z h a k u i)
  ready : ∀ r : Nat, lt (num r) h → ∀ i j, lt i j → le j n →
    Qualified z h (num r) (shifted c z h a k u i) (shifted c z h a k u j)
  low : ∀ i, le i n → lt i k → ∀ x, le x h →
    shifted c z h a k u i x = act z a (Ray.col c h i x)
  high : ∀ m q, k = add m q → ∀ j, le (add j q) n → le m j → ∀ x, le x h →
    shifted c z h a k u (add j q) x = shifted c z h a m (add (mul q (delta h h)) u) j x
  moves : ∀ i j, le i j → le (S j) n → ∀ x, le x h →
    act z (Q z a h (delta h h) i k u) (shifted c z h a k u j x) =
      shifted c z h a k u (S j) x
  crit : ∀ i, le i n → lt i k → height (Q z a h (delta h h) i k u) =
    shifted c z h a k u i (num 0)
  first : le k n → height (Q z a h (delta h h) k k u) = shifted c z h a k u k (num 0)
  start : le k n → shifted c z h a k u k (num 0) =
    act z a (c (add (Ray.start h (delta h h) k) u))

structure Stages (M : Type) [Ops M] [IsPA M] extends Supply M where
  initial : ∀ h n k, ∃ z, layout c z h n ∧ Supports c z h (size z) k (num 0) n
  grid : ∀ {z h a k u n}, Supports c z h a k u n → Grid c z h a k u n

def stages (H : sat (Internal.empty (M:=M)) Tot) : Stages M where
  toSupply := supply H
  initial := by
    intro h n k
    obtain ⟨z,p⟩ := (supply H).chain h n
    have g := stage_initial (H:=H) (p.1 _ (le_refl n)).right.room k
    exact ⟨z,p,g.valid,g.before,g.room⟩
  grid := by
    intro z h a k u n q
    have B : OpenStage H z h a k u n := ⟨q.1,q.2.1,q.2.2⟩
    exact ⟨fun _ l => (B.earlier l).col,fun _ _ l t => (B.earlier t).edge l,
      fun _ e _ _ l t => B.cellAt e l t,fun r e _ _ l t => B.qualifiedAt r e l t,
      fun _ l g _ t => B.low l g t,fun _ _ e _ l g _ t => B.high e l g t,
      fun _ _ p v _ t => B.action t p v,fun _ l g => B.crit l g,B.first_cut,B.front⟩
end
end F1PA.Machine.Ray
