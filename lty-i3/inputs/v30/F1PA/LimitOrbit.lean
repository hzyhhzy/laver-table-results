import F1PA.GraphShift
/-! Read off the critical orbit of the zeroth limit map from the
finite rows. The early columns before the starting threshold may be
absent. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}

namespace Grid
variable {G : Grid A}




structure Summit (G : Grid A) (l v k : X) : Prop where
  limit : Limit r l
  big : r w l
  rank : Level r l v
  sequence : Maps r k w l
  cofinal : ∀ a, r a l → ∃ i b, At r k (A.bar i) b ∧ r a b
  strict : ∀ i a b, At r k (A.bar i) a → At r k (A.bar (S i)) b → r a b
  present : ∀ n, le G.start n → ∃ f, G.entry (num 0) n f
  fixed : ∀ n f b x, G.entry (num 0) n f → At r k (A.bar (num 0)) b → r x b → At r f x x
  elementary : ∀ i f, G.limitGraph v i f → Elem r f v v
  patches : ∀ i, G.Patches l v i

namespace Summit
variable [IsPA M] (R : G.Rows m l k) (Z : G.Summit l v k)

include Z
omit [IsPA M] in
theorem fixes (F : G.limitGraph v (num 0) j) (b : At r k (A.bar (num 0)) a)
    (d : r x a) : At r j x x := by
  have h := Z.rank.contains A.U Z.limit.1.1 x (Z.limit.1.1 _ (Z.sequence.2 _ _ b) _ d)
  refine F.read.mpr ⟨h,h,G.start,?_⟩
  intro n e
  obtain ⟨f,t⟩ := Z.present n e
  exact action.mpr ⟨_,t,Z.fixed _ _ _ _ t b d⟩

include R
theorem moves (F : G.limitGraph v (num 0) j)
    (d : At r k (A.bar i) a) (e : At r k (A.bar (S i)) b) : At r j a b := by
  have h := Z.rank.contains A.U Z.limit.1.1
  refine F.read.mpr ⟨h a (Z.sequence.2 _ _ d),h b (Z.sequence.2 _ _ e),S (add i G.start),?_⟩
  intro n k
  obtain ⟨f,t⟩ := Z.present n (le_trans (le_add_left ..) (le_trans (le_of_lt (lt_succ_self _)) k))
  rcases zero_or_succ n with rfl|⟨n,rfl⟩
  · exact (LTF.A.Model.not_lt_zero _ (lt_of_lt_of_le (lt_succ_self _) k)).elim
  have u : le i n := le_trans (le_add_right ..) (lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) k))
  refine action.mpr ⟨f,t,R.shift _ _ _ t _ u _ _ ?_ ?_⟩
  · rwa [zero_add]
  rwa [zero_add]

theorem orbit (F : G.limitGraph v (num 0) j) : Orbit r w l j k := by
  refine ⟨Z.sequence,?_,?_,?_⟩
  · obtain ⟨a,d⟩ := Z.sequence.1.get (A.mem (num 0))
    obtain ⟨b,e⟩ := Z.sequence.1.get (A.mem (S (num 0)))
    refine ⟨_,a,A.zero,d,Z.limit.1.lower (Z.sequence.2 _ _ d),?_,fun _ => Z.fixes F d⟩
    intro k
    have q := (Z.elementary _ _ F).1.1.unique k (Z.moves R F d e)
    exact no_self A.U _ (q ▸ Z.strict _ _ _ d e)
  · intro x h
    obtain ⟨i,rfl⟩ := A.full _ h
    obtain ⟨a,d⟩ := Z.sequence.1.get (A.mem i)
    obtain ⟨b,e⟩ := Z.sequence.1.get (A.mem (S i))
    exact ⟨_,a,b,A.next i,d,e,Z.moves R F d e⟩
  intro a t
  obtain ⟨i,b,d,h⟩ := Z.cofinal a t
  exact ⟨_,A.mem i,b,d,h⟩

end Summit
end Grid

end
end F1PA.Sets

