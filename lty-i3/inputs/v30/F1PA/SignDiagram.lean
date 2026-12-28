import F1PA.SignedCommands
/-! Quotient invariance for all outer codes follows from the atom rules
and the preceding internal sign induction. -/
namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {M : Type} [Ops M]
variable {a b c d e f g h i j k l n m x y z q t u : M}

open LTF.B.FromTape.Source
namespace Agenda.Signs
variable [IsPA M] {A : Agenda M} {T : Trials M} {H : A.Feasible T}
variable (G : Signs H) (N : Names M)

structure Atoms : Prop where
  eq : ∀ i j a, G.yes (equal i j) a ↔ N.same.r (Store.read a i) (Store.read a j)
  mem : ∀ i j a, G.yes (member i j) a ↔ N.edge (Store.read a i) (Store.read a j)
  blank : ∀ p, Blank p → ∀ a, ¬G.yes p a

def Stable (p : M) := ∀ a b, N.Agree a b → (G.yes p a ↔ G.yes p b)
theorem stable_def : Definable (G.Stable N) := by
  unfold Definable Stable
  apply dp_all; apply dp_all
  exact dp_imp (app₂ N.agree_def (dt_var 1) (dt_var 0))
    (dp_iff (app₂ G.positive_def (dt_var 2) (dt_var 1))
      (app₂ G.positive_def (dt_var 2) (dt_var 0)))

variable {G N}
theorem Atoms.stable (Z : G.Atoms N) (p : M) : G.Stable N p := by
  apply syntax_induct (G.stable_def N) _ _ _ _ p
  · intro p l a b e
    by_cases k : ∃ i j, IsAtom p i j
    · obtain ⟨i,j,rfl|rfl⟩ := k
      · rw [Z.eq,Z.eq]
        exact ⟨fun h => N.same.trans (N.same.symm (e i)) (N.same.trans h (e j)),
          fun h => N.same.trans (e i) (N.same.trans h (N.same.symm (e j)))⟩
      rw [Z.mem,Z.mem]
      exact N.respects (e i) (e j)
    have d : Blank p := ⟨l,fun i j u => k ⟨_,_,u⟩⟩
    exact iff_of_false (Z.blank p d a) (Z.blank p d b)
  · intro p h a b e
    rw [G.negation,G.negation,h a b e]
  · intro p q u v a b e
    rw [G.implies,G.implies,u a b e,v a b e]
  intro i p h a b e
  rw [G.every,G.every]
  exact forall_congr' fun x => h _ _ (N.write_agree e i x)

def Atoms.diagram (Z : G.Atoms N) : Diagram M where
  same := N.same
  edge := N.edge
  congr := N.respects
  entry := Store.read
  write := Store.write
  numeral := N.numeral
  top := fun _ _ _ => by rw [Store.top]; exact N.same.refl _
  keep := fun _ _ _ _ h => by rw [Store.keep _ _ _ _ h]; exact N.same.refl _
  test := G.yes
  stable := Z.stable
  eqn := fun a i j => Z.eq i j a
  member := fun a i j => Z.mem i j a
  neg := fun a p => G.negation p a
  imp := fun a p q => G.implies p q a
  all := fun a i p => G.every i p a
  zero := N.zero
  succ := N.succ
  eqDef := N.eq_def
  nameDef := N.name_def
  truthDef := G.positive_def

end Agenda.Signs

end
end F1PA.Reading

