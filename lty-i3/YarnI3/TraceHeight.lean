import YarnI3.TraceChart

/-! The first diagonal of a row is determined by its two-adic valuation. Strictness follows from self-application and the diagonal calculation. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Traces
open LTF.A.Model (Ops IsPA num S lt le pow mul add le_refl lt_succ_self zero_le
  zero_lt_succ lt_trans lt_of_lt_of_le lt_of_le_of_lt le_trans le_of_lt lt_irrefl
  le_of_not_lt not_lt_of_le succ_le_of_lt pow_le_pow_two pow_lt_pow_two two_pow_pos
  lt_succ lt_trichotomy num_lt add_succ add_zero zero_add succ_add)
open F1PA.Machine (size Valid Look Power Multiple First Query Valuation)
open F1PA.Machine.Ray (K height act vk vpow)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M I : Type} [Ops M] [IsPA M] {Γ : Scope I X} {θ η V W w g f x y z h : X}
  {A : F1PA.Sets.Presentation r w M} {i j a b c d n m l : M}

namespace Chart
variable {G : Surface r θ V} (C : Chart A G g)

open F1PA.Machine.Ray (height_size divides small bound)

theorem test (b : M) :
    ∃ t, ∀ a, Valid (size C.n) a → (¬ r (C.cp a) (C.cp b) ↔ le t (height a)) := by
  have no : ¬ r (C.cp (size C.n)) (C.cp b) := by
    rw [C.cap]
    exact fun h => irreflexive A.U _ ((C.mark b).sub G.geo.lim.1 _ h)
  obtain ⟨d,T⟩ := (C.cutoff b).multiples (two_pow_pos C.n) no
  obtain ⟨y,e⟩ := (T _ (Valid.top (two_pow_pos _))).mp no
  obtain ⟨t,rfl⟩ := F1PA.Machine.power_factor e
  refine ⟨t,fun a q => (T a q).trans (Iff.trans ?_ (divides q.1))⟩
  exact ⟨fun ⟨u,h⟩ => ⟨u,h.symm⟩,fun ⟨u,h⟩ => ⟨u,h.symm⟩⟩

theorem mono (p : Valid (size C.n) a) (q : Valid (size C.n) b) (h : le (height a) (height b)) :
    ¬ r (C.cp b) (C.cp a) := by
  obtain ⟨t,f⟩ := C.test a
  exact (f _ q).mpr (le_trans ((f _ p).mp (irreflexive A.U _)) h)

theorem classify (p : Valid (size C.n) a) : C.cp a = C.point (height a) := by
  rcases p.2 with k|k
  · have q := vpow (bound p)
    rcases G.geo.lim.1.2.2 _ (C.diagonal p.1 k).1 _ (C.small ((F1PA.Machine.Ray.small p).mpr k))
      with t|t|t
    · exact (C.mono q p (.inr (height_size _)) t).elim
    · exact t
    exact (C.mono p q (.inr (height_size _).symm) t).elim
  rw [k,height_size]
  rfl

theorem successive (d : lt (S i) C.n) : r (C.point i) (C.point (S i)) := by
  obtain ⟨c,q,m,p⟩ := F1PA.Machine.diagonal_high d
  have k := C.moves (pow_lt_pow_two (lt_trans (lt_succ_self _) d)) q
  have e : height c = S i := LTF.A.Model.le_antisymm
    (le_of_not_lt fun h => p ((divides q.bounds.1).mpr (succ_le_of_lt h)))
    ((divides q.bounds.1).mp m)
  rw [C.classify q.bounds,e] at k
  exact k

theorem grow (l : lt i j) (k : lt j C.n) : r (C.point i) (C.point j) := by
  have q := C.successive (lt_of_le_of_lt (succ_le_of_lt l) k)
  have m := C.mono (vpow (le_of_lt (lt_of_le_of_lt (succ_le_of_lt l) k))) (vpow (le_of_lt k))
    (by rw [height_size,height_size]; exact succ_le_of_lt l)
  rcases G.geo.lim.1.2.2 _ (C.small (lt_of_le_of_lt (succ_le_of_lt l) k)) _ (C.small k)
    with t|t|t
  · exact G.geo.lim.1.2.1 _ (C.small k) _ t _ q
  · exact t ▸ q
  exact (m t).elim

end Chart

end Traces

end
end YarnI3
