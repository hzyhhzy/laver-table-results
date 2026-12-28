import F1PA.LabelRows
/-! Internally coded bisimulations suffice for reflexivity, symmetry,
composition and the back-and-forth description of equality. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
variable {B : Board X} {P Q : X → X → Prop}

theorem Matches.mono (h : B.Matches P x y) (f : ∀ u v, P u v → Q u v) :
    B.Matches Q x y := by
  constructor
  · intro u z
    obtain ⟨v,a,b⟩ := h.1 u z
    exact ⟨v,a,f _ _ b⟩
  intro v z
  obtain ⟨u,a,b⟩ := h.2 v z
  exact ⟨u,a,f _ _ b⟩

theorem back_forth (h : B.Sim x y) : B.Matches B.Sim x y := by
  obtain ⟨s,t,m,c⟩ := h
  exact (c x y m).mono fun _ _ q => ⟨s,t,q,c⟩

/-- Restrict an expressible bisimulation to one transitive row, and code
that restriction with an ordinary R label. -/
theorem Rich.coinduct (H : B.Rich) (d : B.binary P) (b : B.Bisim P) (h : P x y) :
    B.Sim x y := by
  obtain ⟨s,c,r,t⟩ := H.cover x y
  obtain ⟨l,k⟩ := H.square s P d
  refine ⟨s,l,⟨r,t,(k x y r t).mpr h⟩,?_⟩
  rintro u v ⟨i,j,a⟩
  have p := b u v ((k _ _ i j).mp a)
  constructor
  · intro m e
    obtain ⟨n,f,w⟩ := p.1 _ e
    have g := c _ i _ e
    have h' := c _ j _ f
    exact ⟨_,f,g,h',(k _ _ g h').mpr w⟩
  intro n f
  obtain ⟨m,e,w⟩ := p.2 _ f
  have g := c _ i _ e
  have h' := c _ j _ f
  exact ⟨_,e,g,h',(k _ _ g h').mpr w⟩

namespace Rich
variable (H : B.Rich)
include H

theorem refl (x : X) : B.Sim x x := by
  apply H.coinduct (P:=Eq) _ _ rfl
  · unfold binary; row_formula
  rintro u _ rfl
  exact ⟨fun v e => ⟨v,e,rfl⟩,fun v e => ⟨v,e,rfl⟩⟩

theorem symm (e : B.Sim x y) : B.Sim y x := by
  apply H.coinduct (P:=fun u v => B.Sim v u) _ _ e
  · unfold binary Sim Bisim Matches rel
    row_formula
  intro u v a
  exact ⟨(back_forth a).2,(back_forth a).1⟩

theorem trans (e : B.Sim x y) (f : B.Sim y z) : B.Sim x z := by
  let R := fun a b => ∃ c, B.Sim a c ∧ B.Sim c b
  apply H.coinduct (P:=R) _ _ ⟨y,e,f⟩
  · unfold binary R Sim Bisim Matches rel
    row_formula
  rintro a b ⟨c,l,r⟩
  constructor
  · intro u h
    obtain ⟨m,k,i⟩ := (back_forth l).1 _ h
    obtain ⟨v,t,j⟩ := (back_forth r).1 _ k
    exact ⟨v,t,m,i,j⟩
  intro v h
  obtain ⟨m,k,j⟩ := (back_forth r).2 _ h
  obtain ⟨u,t,i⟩ := (back_forth l).2 _ k
  exact ⟨u,t,m,i,j⟩

theorem iff_matches : B.Sim x y ↔ B.Matches B.Sim x y := by
  refine ⟨back_forth,fun g => ?_⟩
  let R := fun a b => B.Sim a b ∨ (a = x ∧ b = y)
  apply H.coinduct (P:=R) _ _ (.inr ⟨rfl,rfl⟩)
  · unfold binary R Sim Bisim Matches rel
    row_formula
  rintro u v (h|⟨rfl,rfl⟩)
  · exact (back_forth h).mono fun _ _ w => Or.inl w
  exact g.mono fun _ _ w => Or.inl w

def setoid (H : B.Rich) : Setoid X := ⟨B.Sim,H.refl,H.symm,H.trans⟩

end Rich
end Board

end
end F1PA.Labels

