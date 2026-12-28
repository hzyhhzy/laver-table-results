import F1PA.CutRead
/-! Two successor edges suffice for the low composition square.
The extended representatives need not be injective for a single trial. -/
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

namespace Arena
variable {H : Arena X} {f : X → X}

variable {K : Interpretation H r}
open LTF.A.Model (Ops IsPA le lt add S num le_add_left le_add_right le_trans
  le_refl lt_succ_self le_of_lt succ_add add_succ zero_add add_zero)
variable {N : Type} [Ops N] {i n m t₀ o : N}

variable {w k θ : Z} {A : Presentation r w N}

namespace Tower
variable {T : Tower K} {g h : X → X} {P Q J : Z → Z → Prop}


namespace Index
variable {I : Index T A}
open LTF.A.Model (zero_le lt_succ succ_lt_succ)

open F1PA.Reading F1PA.Reading.Transport F1PA.Protect
variable [Ops M] [IsPA M] {G : Agenda M} {J₀ : Trials M} {h₀ : G.Feasible J₀}

namespace Names
variable {D : Names I h₀} (L : D.Laws)
namespace Laws
include L

theorem separate {a b : D.Name} {t : Bool}
    (e : Persists h₀ (fun w => D.next w t a = D.next w t b)) : D.val a = D.val b := by
  apply Classical.byContradiction
  intro n
  have p := L.eq t a a true (iff_of_true rfl rfl)
  have q := L.eq t a b false (iff_of_false (by decide) n)
  obtain ⟨w,d,r,l,u⟩ := (e.both (p.both (q.both (L.clash t a)))).get
  rw [← d] at l
  exact u ⟨r,l⟩

theorem square [IsPA N] (s : I.active i n) (x : X) (o : H.below x T.lo) :
    I.act i n (I.act (add i (S n)) (num 0) x) =
    I.act (add i (S n)) (num 0) (I.act i (S n) x) := by
  obtain ⟨v,rfl⟩ := D.onto x
  obtain ⟨a,u,p⟩ := L.pair s.side v
  obtain ⟨b,j,q⟩ := L.pair s.more v
  obtain ⟨a',z,l⟩ := L.pair s a
  obtain ⟨b',t,h⟩ := L.pair s.side b
  rw [← u,← j,← z,← t]
  apply L.separate (t:=true)
  apply ((L.slot s v o).both (((p false).both (q false)).both ((l true).both (h true)))).map
  rintro w ⟨e,⟨d,g⟩,y,k⟩
  rw [d,g] at e
  rw [← y,← k]
  exact e

theorem readout [IsPA N] : I.Readout :=
  ⟨fun s => L.first s,fun s => L.second s,fun s => L.square s⟩
end Laws
end Names
end Index
end Tower
end Arena
end
end F1PA.Labels
