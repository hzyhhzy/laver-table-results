import F1PA.LabelBisim
/-! Well-founded labels are defined by absence of a coded bad row,
even when the ambient order is externally ill-founded. -/
namespace F1PA.Labels
open F1PA.Reading
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {X Y M : Type} {x y z a b c d u v s t p q w : X}

namespace Board
variable {B : Board X}

theorem good (h : ∀ u, B.child u x → B.W u) : B.W x := by
  rintro ⟨s,e,k⟩
  obtain ⟨y,w,t⟩ := k _ e
  exact h y t ⟨s,w,k⟩

theorem bad_of_not (h : ¬ B.W x) : ∃ u, B.child u x ∧ ¬ B.W u := by
  apply Classical.byContradiction
  exact fun g => h (good fun y t => Classical.byContradiction fun n => g ⟨_,t,n⟩)

namespace Rich
variable (H : B.Rich)
include H

theorem restrict {P : X → Prop} (e : B.unary P) (h : ∀ x, P x → B.child x s) :
    ∃ a, B.Exact a P := by
  obtain ⟨a,k⟩ := H.cut s P e
  exact ⟨a,fun x => (k x).trans ⟨And.right,fun t => ⟨h _ t,t⟩⟩⟩

theorem insert (x s : X) : ∃ t, B.Exact t (fun y => y = x ∨ B.child y s) := by
  obtain ⟨u,c,h,g⟩ := H.cover x s
  apply H.restrict (s:=u)
  · unfold unary; row_formula
  rintro y (rfl|e)
  · exact h
  exact c _ g y e

theorem hereditary (p : B.W x) (q : B.child y x) : B.W y := by
  rintro ⟨s,v,w⟩
  obtain ⟨t,d⟩ := H.insert x s
  apply p
  refine ⟨t,(d _).mpr (.inl rfl),?_⟩
  intro z f
  rcases (d _).mp f with rfl|u
  · exact ⟨_,(d _).mpr (.inr v),q⟩
  obtain ⟨a,l,k⟩ := w _ u
  exact ⟨_,(d _).mpr (.inr l),k⟩

theorem good_iff (x : X) : B.W x ↔ ∀ u, B.child u x → B.W u :=
  ⟨fun h _ => H.hereditary h,good⟩

theorem minimal {P : X → Prop} (e : B.unary P) (h : ∀ x, P x → B.W x)
    (p : P x) : ∃ z, P z ∧ ∀ u, B.child u z → ¬ P u := by
  obtain ⟨s,t,u,_⟩ := H.cover x x
  obtain ⟨a,f⟩ := H.cut s P e
  apply Classical.byContradiction
  intro g
  apply h _ p
  refine ⟨_,(f _).mpr ⟨u,p⟩,?_⟩
  intro z c
  obtain ⟨v,r⟩ := (f _).mp c
  apply Classical.byContradiction
  exact fun n => g ⟨z,r,fun i k l => n ⟨_,(f i).mpr ⟨t _ v _ k,l⟩,k⟩⟩

theorem good_sim (p : B.W x) (q : B.Sim x y) : B.W y := by
  let P := fun u => B.W u ∧ ∃ v, B.Sim u v ∧ ¬ B.W v
  have e : B.unary P := by
    unfold unary P Sim W Bisim Matches rel Bad
    row_formula
  apply Classical.byContradiction
  intro n
  obtain ⟨z,⟨k,v,i,t⟩,m⟩ := H.minimal e (fun _ r => r.1) (x:=x) ⟨p,y,q,n⟩
  obtain ⟨b,w,c⟩ := bad_of_not t
  obtain ⟨a,r,f⟩ := (back_forth i).2 _ w
  exact m _ r ⟨H.hereditary k r,b,f,c⟩

theorem invariant (q : B.Sim x y) : B.W x ↔ B.W y :=
  ⟨fun u => H.good_sim u q,fun u => H.good_sim u (H.symm q)⟩

theorem nil (x : X) : ∃ t, ∀ u, ¬ B.child u t := by
  obtain ⟨a,h⟩ := H.cut x (fun t => ¬ t = t) (by unfold unary; row_formula)
  exact ⟨a,fun u k => ((h u).mp k).2 rfl⟩

theorem pair (x y : X) : ∃ t, B.Exact t (fun z => z = x ∨ z = y) := by
  obtain ⟨s,_,a,b⟩ := H.cover x y
  apply H.restrict (s:=s)
  · unfold unary; row_formula
  rintro _ (rfl|rfl)
  · exact a
  exact b

theorem union (x : X) : ∃ t, B.Exact t (fun z => ∃ a, B.child a x ∧ B.child z a) := by
  obtain ⟨s,k,f,_⟩ := H.cover x x
  apply H.restrict (s:=s)
  · unfold unary; row_formula
  rintro _ ⟨_,e,d⟩
  exact k _ (k _ f _ e) _ d

end Rich
end Board

end
end F1PA.Labels

