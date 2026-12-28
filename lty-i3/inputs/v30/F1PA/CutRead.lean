import F1PA.CutNames
/-! Compare the original and shifted record using the corresponding slots. -/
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

theorem test {b : Bool} {x y z : D.Name} (s : I.active i n)
    (a : Persists h₀ (fun w => D.here w b z = D.source w b i n))
    (q : Persists h₀ (fun w => Checked M
      (D.read w b (D.source w b i n) (D.here w b x) (D.here w b y))
      (D.eq w b (D.run w b i n x) (D.next w b y)))) :
    H.read (D.val z) (D.val x) (D.val y) ↔ D.val y = I.act i n (D.val x) := by
  obtain ⟨u,k,l⟩ := L.pair s x
  rw [← k,eq_comm]
  apply same_sign q
  · intro e v
    exact (a.both (L.read b z x y _ v)).map fun w p => by rw [← p.1]; exact p.2
  intro e v
  exact ((l b).both (L.eq b u y _ v)).map fun w p => by rw [p.1]; exact p.2

theorem first (s : I.active i n) : T.first (I.record i n) (I.act i n) := by
  intro a b
  obtain ⟨x,rfl⟩ := D.onto a
  obtain ⟨y,rfl⟩ := D.onto b
  intro u v
  obtain ⟨z,q,p⟩ := L.record s
  rw [← q]
  exact L.test (b:=false) s p (L.original s x y u v)

theorem shifted_record [IsPA N] (s : I.active i (S n)) :
    ∃ z, D.val z = I.act (num 0) (add i (S n)) (I.record i (S n)) ∧
    Persists h₀ (fun w => D.here w true z = D.source w true (S i) n) := by
  obtain ⟨z,p,u⟩ := L.record s
  obtain ⟨v,k,l⟩ := L.pair s.cap z
  refine ⟨v,k.trans (congrArg _ p),?_⟩
  apply ((l false).both (u.both (L.covariant s))).map
  intro w h
  have eq : D.apply w false (num 0) (add i (S n)) (D.raw w z) = D.here w true v := h.1
  rw [← eq,h.2.1,h.2.2]

theorem second [IsPA N] (s : I.active i (S n)) :
    T.second (I.act (num 0) (add i (S n)) (I.record i (S n))) (I.act (S i) n) := by
  intro a b
  obtain ⟨x,rfl⟩ := D.onto a
  obtain ⟨y,rfl⟩ := D.onto b
  intro u v
  obtain ⟨z,q,p⟩ := L.shifted_record s
  rw [← q]
  exact L.test s.turn p (L.shifted s x y u v)
end Laws
end Names
end Index
end Tower
end Arena
end
end F1PA.Labels
