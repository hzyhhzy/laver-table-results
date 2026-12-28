import F1PA.CutLevel
/-! The two predicates identify the values by cuts. -/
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

def pairs (A : Presentation r w N) (dom : N → Prop) (pos : N → X)
    (K : Interpretation H r) (p : Z) :=
  ∃ i z, dom i ∧ K.boundary (pos i) z ∧ OP r p (A.bar i) z

def firstSet (I : Index T A) := pairs A (fun _ => True) I.zeta K
def highSet (I : Index T A) (m : N) := pairs A (fun t => le t (S m)) I.high K

variable {dom : N → Prop} {pos : N → X}

theorem pairAt (s : ∀ v, r v k ↔ pairs A dom pos K v) (d : dom i) :
    At r k (A.bar i) V ↔ K.boundary (pos i) V := by
  constructor
  · rintro ⟨p,h,q⟩
    obtain ⟨j,y,_,u,v⟩ := (s _).mp h
    obtain ⟨e,rfl⟩ := q.inj v
    rwa [A.inj e]
  intro v
  obtain ⟨p,q⟩ := ordered A.U (A.bar i) V
  exact ⟨p,(s _).mpr ⟨_,_,d,v,q⟩,q⟩

namespace Heights
variable [IsPA N] (B : Heights I m)
include B

theorem strict (p : K.boundary (I.zeta i) U) (v : K.boundary (I.zeta (S i)) V) :
    r U V := by
  obtain ⟨a,q,t,y⟩ := B.one i
  rw [p.unique A.U q]
  exact v.contains t y

theorem bound (p : K.boundary (I.zeta i) U) : r U (B.cap (num 0)) := by
  obtain ⟨a,q,t,x,h,g,k⟩ := B.one i
  rw [p.unique A.U q]
  exact (B.highCut (zero_le _)).contains t ⟨x,B.before _ _ h,g,k⟩

theorem series (s : ∀ p, r p k ↔ I.firstSet p) : Maps r k w (B.cap (num 0)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨i,z,_,_,q⟩ := (s _).mp h
    exact ⟨_,A.mem i,z,q⟩
  · intro x t
    obtain ⟨i,rfl⟩ := A.full _ t
    obtain ⟨a,u,_⟩ := B.one i
    exact ⟨a,(pairAt s trivial).mpr u,fun y q => u.unique A.U ((pairAt s trivial).mp q)⟩
  rintro x y ⟨p,t,h⟩
  obtain ⟨i,z,_,u,q⟩ := (s _).mp t
  obtain ⟨_,rfl⟩ := h.inj q
  exact B.bound u

end Heights
theorem oldTop (h : r U T.src) : r U T.top :=
  subset_of_within (Within.trans T.sub₂ T.sub₃) T.origin.exact T.upper.exact _ h

namespace Heights
variable [IsPA N] (B : Heights I m)
include B
theorem fit (p : I.firstSet U) : r U T.top := by
  obtain ⟨i,z,_,u,q⟩ := p
  exact T.last.op_mem (T.last.nat_mem ((A.omega _).mp (A.mem i)))
    (oldTop (B.source.trans _ (B.inSource (zero_le _)) _ (B.bound u))) q

omit [IsPA N] in
theorem fitHigh (p : I.highSet m U) : r U T.top := by
  obtain ⟨i,z,s,u,q⟩ := p
  rw [u.unique A.U (B.highCut s)] at q
  exact T.last.op_mem (T.last.nat_mem ((A.omega _).mp (A.mem i))) (oldTop (B.inSource s)) q
end Heights
end Index
end Tower
end Arena
end
end F1PA.Labels
