import F1PA.ComprehendCoding
namespace F1PA.Labels
open F1PA.Reading
open LTF.A.Model
open Board
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X Y Z M I J : Type} {n : Nat}
namespace Cut

variable {A : Space X} {E : Block A Z} {Γ : Slots I X} {u v x y z a b c d : X}
variable [Ops M] {K : Chain A M}

variable [IsPA M] {i : M}

theorem Laws.elem (L : Laws K E) (hi : lt i K.last) (p : Z) (e : E.good (K.y i) p) :
    (A.board (K.y i)).Elementary (A.board (K.y (S i))) (Chain.inc hi)
      (E.rel (K.y i) p) (E.rel (K.y (S i)) p) := by
  intro P Q m
  obtain ⟨T,t,a,b⟩ := relativize (f:=Chain.inc hi) (fun _ => rfl) m
  have z := L.agree t hi Subtype.val (fun x => x.property) p e
  have nil : ∀ c : X, unbox (A:=A) (c:=c) (Fin.elim0 : Vars (Seg A c) 0) = Fin.elim0 :=
    fun _ => funext fun i => i.elim0
  specialize a Fin.elim0
  specialize b Fin.elim0
  rw [nil] at a b
  exact a.trans (z.trans b.symm)

theorem Laws.square (L : Laws K E) (hi : lt i K.last) (p : Z) :
    (A.board (K.y i)).Square (E.rel (K.y i) p) :=
  L.table (Y:=Unit) hi (.atom (.var 0) (.var 1)) (K.y i) (fun _ => K.y i) p

theorem Laws.whole [Nonempty Z] (L : Laws K E) (hi : lt i K.last) :
    ∃ t : Seg A (K.y (S i)), ∀ u : Seg A (K.y (S i)),
      A.child u.val t.val ↔ A.below u.val (K.y i) := by
  have d : Local E Two (fun j _ => ∃ t, A.below t j.2 ∧
      ∀ x, A.child x t ↔ A.below x j.1) := by
    apply Local.ex
    apply Local.both (.low .here (.prev .snd))
    apply Local.all
    exact Local.iff (.mem Up.here (Up.prev Up.here)) (.low Up.here (Up.prev (Up.prev Two.fst)))
  have e : ∀ p : Z, ∃ t, A.below t (K.y (S (num 0))) ∧
      ∀ x, A.child x t ↔ A.below x (K.y (num 0)) := by
    intro p
    obtain ⟨t,b,h⟩ := L.unary (.eq .self .self) p
    exact ⟨t,b,fun x => (h x).trans ⟨And.left,fun a => ⟨a,rfl⟩⟩⟩
  obtain ⟨t,b,h⟩ := L.induct d e hi (Classical.choice ‹Nonempty Z›)
  exact ⟨⟨t,b⟩,fun x => h x.val⟩

def Space.bare (A : Space X) : Block A Unit :=
  ⟨fun _ _ => True,fun _ _ => A.child,id⟩

theorem Laws.cover (L : Laws K A.bare) (hi : lt i K.last) (x y : Seg A (K.y i)) :
    ∃ s, (A.board (K.y i)).Transitive s ∧ (A.board (K.y i)).child x s ∧
      (A.board (K.y i)).child y s := by
  let f := Chain.inc hi
  let B := A.board (K.y (S i))
  have h : ∃ s, B.Transitive s ∧ B.child (f x) s ∧ B.child (f y) s := by
    obtain ⟨s,q⟩ := L.whole hi
    refine ⟨s,?_,(q _).mpr x.property,(q _).mpr y.property⟩
    intro a u b v
    exact (q _).mpr (A.closed a.val b.val _ v ((q _).mp u))
  refine ((L.elem hi () trivial) _ _ ?_).mpr h
  unfold Transitive
  mirror_formula

end Cut
end
end F1PA.Labels
