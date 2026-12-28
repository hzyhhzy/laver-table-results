import F1PA.StateGraph

/-! §24.2 in an arbitrary pure ZF model. M in this file presents that
model's *own entire omega*, in contrast to the outer PA model of §23.
No map from the standard integers onto the model is used. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1200000
variable {X M : Type} [Ops M] {r : X → X → Prop} {w l v j k p d g : X}

/-- Arithmetic presentation of the natural numbers of the set model.
The last field is comprehension for a binary arithmetic predicate. -/
structure Arithmetic (r : X → X → Prop) (w : X) (M : Type) [Ops M] where
  bar : M → X
  mem : ∀ x, r (bar x) w
  full : ∀ z, r z w → ∃ x, z = bar x
  zero : Empty r (bar (num 0))
  next : ∀ i, Succ r (bar i) (bar (S i))
  sum : ∀ i m, Sum r (bar i) (bar m) (bar (add i m))
  binary : ∀ P : M → M → Prop, Definable₂ P → ∃ D, ∀ i b, At r D (bar i) (bar b) ↔ P i b

/-- Local information required of the critical sequence in Lemma 24.1.
The search condition states a first hit at K_i(b)+1 and contains no
assumption about the termination of the whole program. -/
structure Critical (A : Arithmetic r w M) (l k p : X) where
  gamma : M → X
  index : M → M
  graph : ∃ g, Fn r g w ∧ ∀ b, At r g (A.bar b) (gamma b)
  inside : ∀ b, r (gamma b) l
  strict : ∀ {a b}, lt a b → r (gamma a) (gamma b)
  lower : ∀ n, le n (index n)
  orbit : ∀ n, At r k (A.bar n) (gamma (index n))
  shift : ∀ i n f, le i n → At r p (A.bar i) f →
    At r f (gamma (index n)) (gamma (index (S n)))
  lookup : ∀ i b f, lt (num 0) b → At r p (A.bar i) f →
    ∃ t, lt (num 0) t ∧ Machine.First i b (S t) ∧ At r f (gamma b) (gamma t)

namespace Critical
variable [IsPA M] {A : Arithmetic r w M} (T : Critical A l k p)

omit [IsPA M] in
theorem dead_graph (A : Arithmetic r w M) : ∃ D, ∀ i b,
    At r D (A.bar i) (A.bar b) ↔ ¬ Machine.Stops i b := by
  apply A.binary
  exact dp_not (app₁ Machine.prov_def (Internal.dt_tag2 4 (dt_var 0) (dt_var 1)))

theorem first_failure {i b : M} {f : X} (pb : ¬ Machine.Stops i b) (pf : At r p (A.bar i) f) :
    ∃ y, ¬ Machine.Stops (S i) y ∧ At r f (T.gamma b) (T.gamma (S y)) := by
  have pos := Machine.running pb
  obtain ⟨t,pt,hit,atf⟩ := T.lookup i b f pos pf
  obtain ⟨y,rfl⟩ := pos_is_succ pt
  have eq : add y (num 2) = S (S y) := by
    rw [numeral 1,add_succ]; rfl
  refine ⟨y,?_,atf⟩
  have found : Machine.First i b (add y (num 2)) := eq.symm ▸ hit
  exact fun ok => pb ((Machine.run_step pos found).mpr ok)

theorem serial_of_failure (U : PureZF r) (C : Core r w l v j k p)
    {x m : M} (ltxm : lt x m) (failure : ¬ Machine.Stops (num 0) x)
    (T : Critical A l k p) :
    ∃ D, Serial r (A.bar m) w k p D := by
  obtain ⟨g,hg,gg⟩ := T.graph
  obtain ⟨d,hd⟩ := dead_graph A
  obtain ⟨D,hD⟩ := state_graph U C g d (A.bar m)
  have N := (C.1 _).mp (A.mem m)
  have O := C.2.1.1
  have K := C.2.2.2.2.2.1.1.1
  have J := C.2.2.2.2.2.2
  have bound (i : M) : Bound r k (A.bar i) (A.bar m) (T.gamma (T.index (add i m))) :=
    ⟨_,A.sum i m,T.orbit _⟩
  refine ⟨D,⟨_,T.gamma x,A.zero,(hD _ _).mpr ⟨A.mem _,⟨A.bar x,A.mem _,gg x,
    (hd _ _).mpr failure⟩,_,bound (num 0),?_⟩⟩,?_⟩
  · rw [zero_add]
    exact T.strict (lt_of_lt_of_le ltxm (T.lower m))
  intro t tw z dz
  obtain ⟨i,rfl⟩ := A.full t tw
  obtain ⟨_,⟨e,ew,ez,de⟩,c,kc,zc⟩ := (hD _ _).mp dz
  obtain ⟨b,rfl⟩ := A.full e ew
  have eq := hg.unique ez (gg b)
  subst z
  have eqc := kc.unique U C.1 N K (bound i)
  subst c
  obtain ⟨_,f,_,_,pf,_,ef,_⟩ := J.2.2 _ tw
  obtain ⟨y,no,fy⟩ := T.first_failure ((hd i b).mp de) pf
  have moved := T.shift i (add i m) f (le_add_right i m) pf
  have image := ef.preserves U fy moved zc
  have smaller := T.strict (lt_succ_self y)
  have inside := O.2.1 _ (T.inside (T.index (S (add i m)))) _ image _ smaller
  have next : At r D (A.bar (S i)) (T.gamma y) := by
    refine (hD _ _).mpr ⟨A.mem _,⟨A.bar y,A.mem _,gg _,(hd _ _).mpr no⟩,_,bound (S i),?_⟩
    rw [succ_add]
    exact inside
  exact ⟨_,_,f,_,_,A.next i,pf,bound i,zc,fy,O.2.1 _ (T.inside _),next,smaller⟩

theorem stops (U : PureZF r) (C : Core r w l v j k p) (T : Critical A l k p)
    {x m : M} (ltxm : lt x m) (no : ¬∃ a, Descent r (A.bar m) w l k p a) :
    Machine.Stops (num 0) x := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨D,hD⟩ := serial_of_failure U C ltxm fail T
  exact no (hD.descent U C.1 C.2.1.1 C.2.2.2.2.2.1.1)

end Critical
end
end F1PA.Sets
