import YarnI3.Like

/-! Kuratowski pairs and evaluation in the ordinary language with a movable cutoff. -/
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

def Couple (c p x y : Obj u) :=
  ∀ a, V.Good c a → (V.Under c a p ↔ V.Like c a x ∨ V.Like c a y)

def Ordered (c p x y : Obj u) :=
  ∃ a, V.Good c a ∧ ∃ b, V.Good c b ∧
    V.Couple c a x x ∧ V.Couple c b x y ∧ V.Couple c p a b

def Evaluates (c g x y : Obj u) :=
  ∃ p, V.Good c p ∧ V.Under c p g ∧ V.Ordered c p x y

theorem couple_local {a b x y : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ x) (h : Γ y) :
    Local V.space.bare Γ (fun i _ => V.Couple (a i) (b i) (x i) (y i)) := by
  unfold Couple
  apply Local.all
  apply Local.arr (V.good_local (Up.prev p) Up.here)
  exact .iff (V.under_local (Up.prev p) Up.here (Up.prev q)) (.either
    (V.like_local (Up.prev p) Up.here (Up.prev g)) (V.like_local (Up.prev p) Up.here (Up.prev h)))

theorem ordered_local {a b x y : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ x) (h : Γ y) :
    Local V.space.bare Γ (fun i _ => V.Ordered (a i) (b i) (x i) (y i)) := by
  unfold Ordered
  apply Local.ex
  apply Local.both (V.good_local (Up.prev p) Up.here)
  apply Local.ex
  have a := Up.prev (Up.prev p)
  have b := Up.prev (Up.prev q)
  have x := Up.prev (Up.prev g)
  have y := Up.prev (Up.prev h)
  exact .both (V.good_local a Up.here) (.both (V.couple_local a (Up.prev Up.here) x x)
    (.both (V.couple_local a Up.here x y) (V.couple_local a b (Up.prev Up.here) Up.here)))

theorem eval_local {a b x y : I → Obj u} (p : Γ a) (q : Γ b) (g : Γ x) (h : Γ y) :
    Local V.space.bare Γ (fun i _ => V.Evaluates (a i) (b i) (x i) (y i)) := by
  unfold Evaluates
  apply Local.ex
  exact .both (V.good_local (Up.prev p) Up.here) (.both (V.under_local (Up.prev p)
    Up.here (Up.prev q)) (V.ordered_local (Up.prev p) Up.here (Up.prev g) (Up.prev h)))

theorem good_same (h : c.Same d) : V.Good c = V.Good d := by
  funext x
  exact propext (and_congr (Obj.same_lower x.same_rfl h) (V.safe_change h))

theorem like_same (h : c.Same d) : V.Like c = V.Like d := by
  funext x y
  exact propext (exists_congr fun s => exists_congr fun t =>
    and_congr (Obj.same_lower s.same_rfl h) (and_congr_left' (Obj.same_lower t.same_rfl h)))

theorem under_same (h : c.Same d) : V.Under c = V.Under d := by
  funext x y
  unfold Under
  rw [V.like_same h]

theorem eval_same (h : c.Same d) : V.Evaluates c = V.Evaluates d := by
  funext g x y
  unfold Evaluates Ordered Couple
  rw [V.under_same h,V.like_same h,V.good_same h]

end Ambient

end SortOf

end
end YarnI3
