import YarnI3.Ambient

/-! Realizing finite formulas with a relation between the parameters of v30 and the actual environments. The relation permits repeated slots, constant parameters and different representatives. -/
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
variable {I J : Type} {Γ : Cut.Slots I (Obj u)}


abbrev Assignment (u : Coordinated P) (I : Type) (A : SortOf H) := I → Env u A → Prop

namespace Assignment

def names (r : Assignment u I A) (x : I → Obj u) :=
  ∃ f : Term A (obj H), ∀ i v, r i v → (v.via f).point = x i

def says (r : Assignment u I A) (p : I → Prop) :=
  ∃ f : Formula A, ∀ i v, r i v → (v.holds f ↔ p i)

def up (r : Assignment u I A) : Assignment u (I × Obj u) (A.prod (obj H)) :=
  fun k w => ∃ (v : Env u A) (x : Raw u), r k.1 v ∧ x.point = k.2 ∧ w = v.pair x

variable {r : Assignment u I A} {x y z : I → Obj u} {p q : I → Prop}

theorem names.prev (a : r.names x) : r.up.names (fun k => x k.1) := by
  obtain ⟨f,h⟩ := a
  refine ⟨f.prev _,?_⟩
  rintro k _ ⟨v,t,b,_,rfl⟩
  exact (Env.eq_point.mpr (v.previous t f).equiv).trans (h _ _ b)

theorem here (r : Assignment u I A) : r.up.names Prod.snd := by
  refine ⟨Term.snd _ _,?_⟩
  rintro k _ ⟨v,t,_,e,rfl⟩
  exact (Env.eq_point.mpr (v.last t).equiv).trans e

theorem names.id (c : Covered P (obj H)) (a : r.names x) (b : r.names y) :
    r.says (fun i => x i = y i) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨Formula.equal f g,fun i v t => (v.equal c f g).trans
    (Env.eq_point.symm.trans (iff_of_eq (congrArg₂ Eq (h i v t) (k i v t))))⟩

theorem names.read (a : r.names x) (b : r.names y) (d : r.names z) :
    r.says (fun i => (x i).R (y i) (z i)) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  obtain ⟨l,m⟩ := d
  refine ⟨Formula.tri f g l,fun i v t => ?_⟩
  dsimp only
  rw [← h i v t,← k i v t,← m i v t,Obj.read_at]
  exact v.tri _ _ _

theorem names.child (a : r.names x) (b : r.names y) (d : r.names z) :
    r.says (fun i => (z i).child (x i) (y i)) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  obtain ⟨l,m⟩ := d
  refine ⟨Formula.member l f g,fun i v t => ?_⟩
  dsimp only
  rw [← h i v t,← k i v t,← m i v t,Obj.child_at]
  exact v.member f g l

theorem names.low (a : r.names x) (b : r.names y) : r.says (fun i => (x i).Lower (y i)) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨Formula.lower f g,fun i v t => ?_⟩
  dsimp only
  rw [← h i v t,← k i v t,Obj.below_at]
  exact v.lower f g

theorem says.unary (a : r.says p) :
    r.says (fun i => ¬ p i) := by
  obtain ⟨f,h⟩ := a
  exact ⟨f.not,fun i v t => (v.not f).trans (not_congr (h i v t))⟩

theorem says.binary {c : Prop → Prop → Prop} {b : Formula A → Formula A → Formula A}
    (f : ∀ (v : Env u A) g h, v.holds (b g h) ↔ c (v.holds g) (v.holds h))
    (a : r.says p) (d : r.says q) : r.says (fun i => c (p i) (q i)) := by
  obtain ⟨g,h⟩ := a
  obtain ⟨k,l⟩ := d
  exact ⟨b g k,fun i v t => (f v g k).trans (iff_of_eq
    (congrArg₂ c (propext (h i v t)) (propext (l i v t))))⟩

end Assignment

end SortOf

end
end YarnI3
