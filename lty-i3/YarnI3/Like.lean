import YarnI3.Directory

/-! Bisimilarity as a uniform ordinary formula. The cut is a variable, so it may move in the comparison of two charts. -/
namespace YarnI3
open YarnI3.Dyadic F1PA.Machine Scene LTF.HUGE.Finite Label
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {H : Periods} {P Q S T : Domain H} {W : Scene H} {i j k : W.Ix}
  {n m a q : Nat}

namespace SortOf
variable {A B C D : SortOf H} {u : Coordinated P}

open F1PA.Labels F1PA.Labels.Cut
namespace Ambient
variable (V : Ambient u) {I : Type} {Γ : Slots I (Obj u)} {x y z c d : Obj u}

def Good (c x : Obj u) := x.Lower c ∧ V.Safe c x

def Join (s t x y : Obj u) := V.zero.child x s ∧ V.zero.child y s ∧ t.R x y

def Cone (s t x y : Obj u) :=
  (∀ a, V.zero.child a x → ∃ b, V.zero.child b y ∧ V.Join s t a b) ∧
  (∀ b, V.zero.child b y → ∃ a, V.zero.child a x ∧ V.Join s t a b)

def Like (c x y : Obj u) :=
  ∃ s t, s.Lower c ∧ t.Lower c ∧ V.Join s t x y ∧ ∀ a b, V.Join s t a b → V.Cone s t a b

def Under (c x y : Obj u) := ∃ a, V.zero.child a y ∧ V.Like c x a

theorem like_iff (x y : Seg V.space c) :
    V.Like c x.val y.val ↔ (V.space.board c).Sim x y := by
  constructor
  · rintro ⟨s,t,l,k,p,h⟩
    refine ⟨⟨s,l⟩,⟨t,k⟩,p,?_⟩
    intro a b d
    have r := h a.val b.val d
    constructor
    · intro u w
      obtain ⟨v,g,e⟩ := r.1 u.val w
      exact ⟨⟨v,Obj.closed g b.property⟩,g,e⟩
    intro v w
    obtain ⟨u,g,e⟩ := r.2 v.val w
    exact ⟨⟨u,Obj.closed g a.property⟩,g,e⟩
  rintro ⟨s,t,p,h⟩
  refine ⟨s.val,t.val,s.property,t.property,p,?_⟩
  intro a b d
  have l := Obj.closed d.1 s.property
  have k := Obj.closed d.2.1 s.property
  have r := h ⟨a,l⟩ ⟨b,k⟩ d
  constructor
  · intro u w
    obtain ⟨v,g,e⟩ := r.1 ⟨u,Obj.closed w l⟩ w
    exact ⟨v.val,g,e⟩
  intro v w
  obtain ⟨u,g,e⟩ := r.2 ⟨v,Obj.closed w k⟩ w
  exact ⟨u.val,g,e⟩

theorem under_iff (x y : Seg V.space c) :
    V.Under c x.val y.val ↔ (V.space.board c).Member x y := by
  constructor
  · rintro ⟨a,h,k⟩
    let z : Seg V.space c := ⟨a,Obj.closed h y.property⟩
    exact ⟨z,h,(V.like_iff x z).mp k⟩
  rintro ⟨z,h,k⟩
  exact ⟨z.val,h,(V.like_iff x z).mpr k⟩

theorem good_local {a b : I → Obj u} (p : Γ a) (q : Γ b) :
    Local V.space.bare Γ (fun i _ => V.Good (a i) (b i)) :=
  .both (.low q p) (V.safe_local p q)

theorem join_local {a b r s : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ r) (h : Γ s) :
    Local V.space.bare Γ (fun i _ => V.Join (a i) (b i) (r i) (s i)) :=
  .both (.mem g p) (.both (.mem h p) (.tri q g h))

theorem cone_local {a b r s : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ r) (h : Γ s) :
    Local V.space.bare Γ (fun i _ => V.Cone (a i) (b i) (r i) (s i)) := by
  unfold Cone
  apply Local.both
  · apply Local.all
    apply Local.arr (.mem Up.here (Up.prev g))
    apply Local.ex
    exact .both (.mem Up.here (Up.prev (Up.prev h))) (V.join_local (Up.prev (Up.prev p))
      (Up.prev (Up.prev q)) (Up.prev Up.here) Up.here)
  apply Local.all
  apply Local.arr (.mem Up.here (Up.prev h))
  apply Local.ex
  exact .both (.mem Up.here (Up.prev (Up.prev g))) (V.join_local (Up.prev (Up.prev p))
    (Up.prev (Up.prev q)) Up.here (Up.prev Up.here))

theorem like_local {a b r : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ r) :
    Local V.space.bare Γ (fun i _ => V.Like (a i) (b i) (r i)) := by
  unfold Like
  apply Local.ex
  apply Local.ex
  apply Local.both (.low (Up.prev Up.here) (Up.prev (Up.prev p)))
  apply Local.both (.low Up.here (Up.prev (Up.prev p)))
  apply Local.both (V.join_local (Up.prev Up.here) Up.here (Up.prev (Up.prev q)) (Up.prev (Up.prev g)))
  apply Local.all
  apply Local.all
  exact .arr (V.join_local (Up.prev (Up.prev (Up.prev Up.here))) (Up.prev (Up.prev Up.here)) (Up.prev Up.here) Up.here)
    (V.cone_local (Up.prev (Up.prev (Up.prev Up.here))) (Up.prev (Up.prev Up.here)) (Up.prev Up.here) Up.here)

theorem under_local {a b r : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ r) :
    Local V.space.bare Γ (fun i _ => V.Under (a i) (b i) (r i)) := by
  unfold Under
  apply Local.ex
  exact .both (.mem Up.here (Up.prev g)) (V.like_local (Up.prev p) (Up.prev q) Up.here)

end Ambient

end SortOf

end
end YarnI3
