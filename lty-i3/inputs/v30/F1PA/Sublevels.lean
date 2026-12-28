import F1PA.TraceFamily

/-! Restrictions of actual set graphs and rank levels, including every
critical cutoff of a witness, in an arbitrary model of pure ZF. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {X M : Type} [Ops M] {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {n i h : Nat} {s t : Nat → X}
open LTF.A.Model (num_lt num_inj zero_le le_of_not_lt not_lt_of_le lt_succ lt_succ_self
  lt_of_le_of_lt le_refl lt_irrefl lt_of_lt_of_le le_of_lt le_trans lt_trans)
open LaverReflection (T Z N exZ allZ inSet onSet joinZ andS impS notZ memZ eqZ atZ succZ)
local infixr:40 " ∧ₛ " => joinZ andS
local infixr:30 " →ₛ " => joinZ impS


variable {d q : X}

theorem Fn.truncate (U : PureZF r) (F : Fn r f d) (B : Sub r b d) :
    ∃ g, Restricted r f b g := by
  obtain ⟨g,G⟩ := cut U f (i:=N 2) (s:=fun _ => b)
    (φ:=inSet (N 1) fun x => exZ fun y => LaverReflection.ordered (N 0) x y)
    (P:=fun q => ∃ x, r x b ∧ ∃ y, OP r q x y) (by
      intro q
      apply View.ex; intro x; apply View.both (View.mem Slot.top ⟨by decide,rfl⟩)
      apply View.ex; intro y
      exact view_OP ⟨by decide,rfl⟩ Slot.top.wk Slot.top)
  have inc : ∀ x y, At r g x y → At r f x y := by
    rintro x y ⟨q,hq,op⟩
    exact ⟨q,((G _).mp hq).1,op⟩
  refine ⟨g,⟨fun q hq => ((G _).mp hq).2,?_⟩,inc⟩
  intro x hx
  obtain ⟨y,q,hq,op⟩ := F.get (B x hx)
  exact ⟨y,⟨q,(G _).mpr ⟨hq,x,hx,y,op⟩,op⟩,fun _ u =>
    F.unique ⟨q,hq,op⟩ (inc _ _ u)⟩

theorem Restricted.at_iff (F : Fn r f d) (G : Restricted r f b g) (hx : r x b) :
    At r g x y ↔ At r f x y := by
  refine ⟨G.2 _ _,?_⟩
  intro p
  obtain ⟨t,u⟩ := G.1.get hx
  exact F.unique (G.2 _ _ u) p ▸ u

structure Ladder (r : X → X → Prop) (l v f : X) : Prop where
  graph : ∃ d, Succ r l d ∧ Fn r f d
  root : At r f l v
  levels : ∀ j a, At r f j a → ∀ x, r x a ↔ ∃ i, r i j ∧ ∃ b, At r f i b ∧ Sub r x b

theorem Level.ladder (H : Level r l v) : ∃ f, Ladder r l v f := by
  obtain ⟨d,f,ld,F,V,L⟩ := H
  exact ⟨f,⟨⟨d,ld,F⟩,V,L⟩⟩

namespace Ladder
variable (H : Ladder r l v f)
include H

theorem get (al : r a l) : ∃ x, At r f a x := by
  obtain ⟨d,ld,F⟩ := H.graph
  exact F.get (ld.sub a al)

theorem nested (T : Ordinal r l) (bl : r b l) (ab : r a b)
    (ax : At r f a x) (by' : At r f b y) : Sub r x y := by
  intro z zx
  obtain ⟨i,ia,c,p,s⟩ := (H.levels a _ ax z).mp zx
  exact (H.levels b _ by' z).mpr ⟨i,T.2.1 b bl a ab i ia,c,p,s⟩

theorem subset (T : Trans r l) (al : r a l) (ax : At r f a x) : Sub r x v := by
  intro z zx
  obtain ⟨i,ia,c,p,s⟩ := (H.levels a _ ax z).mp zx
  exact (H.levels l _ H.root z).mpr ⟨i,T a al i ia,c,p,s⟩

theorem lower (U : PureZF r) (T : Ordinal r l) (al : r a l) (ax : At r f a x) :
    Level r a x := by
  obtain ⟨d,ld,F⟩ := H.graph
  obtain ⟨e,ae⟩ := succ U a
  have el : Sub r e l := by
    intro t te
    rcases (ae t).mp te with p|p
    · exact T.1 _ al _ p
    · exact p.symm ▸ al
  obtain ⟨g,G⟩ := F.truncate U (show Sub r e d from fun t h => ld.sub _ (el _ h))
  refine ⟨e,g,ae,G.1,(G.at_iff F ae.self).mpr ax,?_⟩
  intro j y jy z
  rw [H.levels j y (G.2 _ _ jy) z]
  constructor
  · rintro ⟨i,ij,c,ic,s⟩
    have je := G.1.dom jy
    have ie : r i e := by
      rcases (ae j).mp je with ja|ja
      · exact ae.sub _ (T.2.1 _ al _ ja _ ij)
      · subst j; exact ae.sub _ ij
    exact ⟨i,ij,c,(G.at_iff F ie).mpr ic,s⟩
  · rintro ⟨i,ij,c,ic,s⟩
    exact ⟨i,ij,c,G.2 _ _ ic,s⟩

end Ladder
end
end F1PA.Sets

