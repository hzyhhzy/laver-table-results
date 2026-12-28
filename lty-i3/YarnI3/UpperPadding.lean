import YarnI3.UpperLevels
import YarnI3.SerialRanks

/-! Ordinal plus an internal finite tail. The base may be any set, and the tail may be nonstandard. -/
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

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

variable (A : F1PA.Sets.Presentation r w M)
open LTF.A.Model (lt_succ not_lt_zero)
omit [IsPA M] in
theorem plus_zero (x : X) : F1PA.Sets.Sum r x (A.bar (num 0)) x :=
  RecGraph.start (B:=fun u => x = u) (F:=Succ r) A.U A.zero rfl

omit [IsPA M] in
theorem plus_step (h : F1PA.Sets.Sum r x (A.bar i) y) (q : Succ r y z) :
    F1PA.Sets.Sum r x (A.bar (S i)) z :=
  RecGraph.next (B:=fun u => x = u) (F:=Succ r) A.U h (A.next i) q

omit [IsPA M] in
theorem plus_all (x : X) (n : M) : ∃ y, F1PA.Sets.Sum r x (A.bar n) y := by
  apply A.induct (P:=fun i => ∃ y, F1PA.Sets.Sum r x (A.bar i) y) _ ⟨_,plus_zero A x⟩ _ n
  · apply Local.ex
    exact Local.sum (.const _) (Var.root _).wk (.top _)
  rintro i ⟨y,h⟩
  obtain ⟨z,q⟩ := succ A.U y
  exact ⟨z,plus_step A h q⟩

def pad (x : X) (n : M) := Classical.choose (plus_all A x n)

omit [IsPA M] in
theorem pad_spec (x : X) (n : M) : F1PA.Sets.Sum r x (A.bar n) (pad A x n) :=
  Classical.choose_spec (plus_all A x n)

omit [IsPA M] in
theorem pad_iff (x : X) (n : M) (y : X) : F1PA.Sets.Sum r x (A.bar n) y ↔ pad A x n = y :=
  ⟨(pad_spec A x n).unique A.U A.omega ((A.omega _).mp (A.mem n)),fun h => h ▸ pad_spec A x n⟩

omit [IsPA M] in
theorem pad_local {I : Type} {Γ : Scope I X} {x : I → X} {m : I → M} {y : I → X}
    (a : Var Γ x) (b : Var Γ (fun e => A.bar (m e))) (c : Var Γ y) :
    Local r Γ (fun e => pad A (x e) (m e) = y e) :=
  (Local.sum (r:=r) a b c).change fun _ => pad_iff A _ _ _

omit [IsPA M] in
theorem pad_zero (x : X) : pad A x (num 0) = x := (pad_iff A _ _ _).mp (plus_zero A _)

omit [IsPA M] in
theorem pad_next (x : X) (i : M) : Succ r (pad A x i) (pad A x (S i)) := by
  obtain ⟨z,q⟩ := succ A.U (pad A x i)
  rw [(pad_iff A _ _ _).mp (plus_step A (pad_spec A x i) q)]
  exact q

omit [IsPA M] in
theorem pad_under (L : Limit r l) (h : r x l) (i : M) : r (pad A x i) l := by
  apply A.induct (P:=fun j => r (pad A x j) l) _ (by rw [pad_zero]; exact h) _ i
  · apply Local.change (P:=fun j => ∃ y, pad A x j = y ∧ r y l)
    · apply Local.ex
      exact (pad_local A (.const _) (Var.root _).wk (.top _)).both (Local.mem (.top _) (.const _))
    exact fun _ => ⟨fun ⟨_,e,s⟩ => e.symm ▸ s,fun q => ⟨_,rfl,q⟩⟩
  intro j u
  obtain ⟨k,d,e⟩ := L.2.2 _ u
  have a := pad_next A x j
  have tr := L.1.2.1 _ d
  have core : F1PA.Sets.Sub r (pad A x (S j)) k := by
    intro b hb
    rcases (a _).mp hb with v|rfl
    · exact tr _ e _ v
    exact e
  have t : Trans r (pad A x (S j)) := by
    intro b hb c cb
    rcases (a _).mp hb with v|rfl
    · exact a.sub _ (L.1.2.1 _ u _ v _ cb)
    exact a.sub _ cb
  rcases Ordinal.subset A.U t (L.1.lower d) core with v|v
  · exact L.1.1 _ d _ v
  exact v.symm ▸ d

end Upper

end
end YarnI3
