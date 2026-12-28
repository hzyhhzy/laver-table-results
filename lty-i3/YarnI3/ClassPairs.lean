import YarnI3.Denotes

/-! The ordinary formulas compute genuine ordered pairs and graph evaluation regardless of the representatives chosen. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels
namespace Pilot
variable {V : Ambient u} (K : Pilot V)

open F1PA.Sets
namespace Denotes
variable {K} {p x y z : Obj u} {a b c d : K.N n}

theorem two (t : K.Denotes p d) (u : K.Denotes x a) (v : K.Denotes y b) :
    V.Couple (K.step n) p x y ↔ F1PA.Sets.Pair (K.rel n) d a b := by
  unfold Ambient.Couple F1PA.Sets.Pair
  apply K.all_good
  intro z c w
  exact iff_congr (w.belongs t) (or_congr (w.same u) (w.same v))

theorem op (t : K.Denotes p d) (u : K.Denotes x a) (v : K.Denotes y b) :
    V.Ordered (K.step n) p x y ↔ OP (K.rel n) d a b := by
  unfold Ambient.Ordered OP
  apply K.ex_good
  intro s x h
  apply K.ex_good
  intro r y g
  exact and_congr (h.two u u) (and_congr (g.two u v) (t.two h g))

theorem eval (t : K.Denotes p d) (u : K.Denotes x a) (v : K.Denotes y b) :
    V.Evaluates (K.step n) p x y ↔ At (K.rel n) d a b := by
  unfold Ambient.Evaluates At
  apply K.ex_good
  intro s x h
  exact and_congr (h.belongs t) (h.op u v)

end Denotes

theorem pins {x : Obj u} {a : K.N n} (t : K.Denotes x a) {z : K.L n} (h : z.val = x) :
    (K.Bn n).W z ∧ (K.row n).val z = a := by
  obtain ⟨b,g,v,w⟩ := t
  have e : z = b := Subtype.ext (h.trans g.symm)
  exact e.symm ▸ And.intro v w

theorem collect_names (n : Nat) {p : Obj u → Prop} {q : K.N n → Prop}
    (l : Ambient.Testable p) (g : ∀ x, p x → V.Good (K.step n) x)
    (w : ∀ {x a}, K.Denotes x a → (p x ↔ q a)) :
    ∃ t, ∀ y, K.rel (n+1) y t ↔ ∃ a, q a ∧ K.up n a = y := by
  have k (z : K.L n) (h : p z.val) : (K.Bn n).W z := (V.safe_iff z).mp (g _ h).2
  obtain ⟨t,h⟩ := K.collect_old n l k
  refine ⟨t,fun y => (h y).trans ?_⟩
  constructor
  · rintro ⟨z,u,rfl⟩
    exact ⟨_,(w ⟨z,rfl,k z u,rfl⟩).mp u,rfl⟩
  rintro ⟨a,h,rfl⟩
  obtain ⟨x,v⟩ := K.name_for a
  have m := (w v).mpr h
  obtain ⟨z,rfl,_,rfl⟩ := v
  exact ⟨z,m,rfl⟩

end Pilot

end SortOf

end
end YarnI3
