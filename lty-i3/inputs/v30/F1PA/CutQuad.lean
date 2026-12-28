import F1PA.CutSeries
/-! Reading a quadruple does not presuppose compatibility of a choice
of representatives. That compatibility is proved separately. -/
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

def quad (I : Index T A) (p : Z) :=
  ∃ i n u v s y, I.active i n ∧ T.reads (I.record i n) u v ∧
    OP r s (A.bar i) (A.bar n) ∧ OP r y u v ∧ OP r p s y

theorem read_bounds (p : T.reads z U V) : r U T.src ∧ r V T.dst := by
  obtain ⟨x,y,⟨u,q,rfl⟩,⟨v,t,rfl⟩,_⟩ := p
  exact ⟨T.origin.image u q,T.target.image v t⟩

theorem fits (p : I.quad U) : r U T.top := by
  obtain ⟨i,n,u,v,s,y,_,a,b,c,d⟩ := p
  have l := read_bounds a
  have r' : r v T.top := subset_of_within T.sub₃ T.target.exact T.upper.exact v l.2
  exact T.last.op_mem (T.last.op_mem (T.last.nat_mem ((A.omega _).mp (A.mem i)))
    (T.last.nat_mem ((A.omega _).mp (A.mem n))) b) (T.last.op_mem (oldTop l.1) r' c) d

def layer (I : Index T A) (v d : Z) : Layer A := ⟨I.start,v,T.src,T.dst,d⟩

theorem point {v d : Z} (s : ∀ p, r p d ↔ I.quad p) (t : I.active i n) :
    (I.layer v d).point i n U V ↔ T.reads (I.record i n) U V := by
  constructor
  · rintro ⟨_,_,l,y,u,w,g,h,o⟩
    obtain ⟨j,k,x',y',a,b,_,m,e,f,q⟩ := (s _).mp h
    obtain ⟨rfl,rfl⟩ := o.inj q
    obtain ⟨i',n'⟩ := u.inj e
    obtain ⟨rfl,rfl⟩ := w.inj f
    rwa [A.inj i',A.inj n']
  intro h
  obtain ⟨x,y⟩ := read_bounds h
  obtain ⟨a,b⟩ := ordered A.U (A.bar i) (A.bar n)
  obtain ⟨z,k⟩ := ordered A.U U V
  obtain ⟨p,q⟩ := ordered A.U a z
  exact ⟨x,y,a,z,b,k,p,(s _).mpr ⟨_,_,_,_,_,_,t,h,b,k,q⟩,q⟩

structure Records (I : Index T A) (m : N) : Prop where
  collect : ∃ c U, K.Valid c U ∧ H.Within T.e c ∧
    K.Row T.e c c I.firstSet ∧ K.Row T.e c c (I.highSet m) ∧ K.Row T.e c c I.quad

theorem Records.obtain_sets [IsPA N] (s : Records I m) (h : Heights I m) :
    ∃ k v d, (∀ p, r p k ↔ I.firstSet p) ∧
      (∀ p, r p v ↔ I.highSet m p) ∧ (∀ p, r p d ↔ I.quad p) := by
  obtain ⟨c,U,L,i,u,p,q⟩ := s.collect
  obtain ⟨k,a⟩ := L.set i T.upper.exact u fun _ => h.fit
  obtain ⟨v,b⟩ := L.set i T.upper.exact p fun _ => h.fitHigh
  obtain ⟨d,g⟩ := L.set i T.upper.exact q fun _ => fits
  exact ⟨_,_,_,a,b,g⟩
end Index
end Tower
end Arena
end
end F1PA.Labels
