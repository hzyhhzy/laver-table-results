import F1PA.CutMovement
/-! From three auxiliary rows, the shifts of the cell markers and
the two record readings to the internal observation layer. -/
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

variable [IsPA N] {v d : Z}
variable (B : Heights I m) (C : Shifts I m) (R : Readout I)
variable (ks : ∀ p, r p k ↔ I.firstSet p) (ds : ∀ p, r p d ↔ I.quad p)

variable (vs : ∀ p, r p v ↔ I.highSet m p)
include B C R ks ds vs
def observed (ht : Limit r θ) (src : Level r θ T.src) :
    (I.layer v d).Observed m k θ where
  cap := B.cap
  bottom := B.region (num 0)
  base := B.level _ (zero_le _)
  big := B.big
  height := ht
  src := src
  dst := T.right
  above := src.ord_height A.U ht.1 (B.lim _ (zero_le _)).1 (B.inSource (zero_le _))
  sequence := B.series ks
  strict := fun _ _ _ h g => B.strict ((pairAt ks trivial).mp h) ((pairAt ks trivial).mp g)
  high := fun _ p => (pairAt vs p).mpr (B.highCut p)
  unique_high := fun _ p _ h => ((pairAt vs p).mp h).unique A.U (B.highCut p)
  contains := fun _ t => B.source.trans _ (B.inSource (extend_le t))
  action := fun _ _ p => ⟨(C.step p).action (R.first p) (point ds p)⟩
  advance := fun _ _ p _ t => high_motion B C R ds p t
  fixed := fun _ _ _ p h _ q => fixed B C R ks ds p h q
  move := fun _ _ p _ t _ _ a b => motion B C R ks ds p t a b
  square := by
    intro i n p x y z u h q a b g t
    change I.active i n at p
    have s : r x T.small := by
      rcases q with e|⟨l,e,j⟩
      · exact B.inSmall (zero_le _) _ e
      have k := extend_le (le_of_lt e)
      exact B.inSmall k _ ((B.level _ k).contains A.U (B.lim _ k).1.1 _ j)
    exact Tower.square (C.step p) (R.first p) (C.step p.more) (R.first p.more)
      (C.step p.side) (R.first p.side) (R.law p) s ((point ds p.side).mp a)
      ((point ds p.more).mp b) ((point ds p).mp g) ((point ds p.side).mp t)
  marked := fun _ _ _ _ _ _ a l _ _ o => marked B C R ks ds a l o

omit ks ds vs in
theorem observations (Q : Records I m) : HasObservations r (A.bar m) := by
  obtain ⟨k,v,d,t,y,j⟩ := Q.obtain_sets B
  obtain ⟨θ,h,u⟩ := B.source.ht
  exact ⟨_,_,_,N,_,inferInstance,A,m,I.layer v d,rfl,⟨observed B C R t j y h u⟩⟩
end Index
end Tower
end Arena
end
end F1PA.Labels
