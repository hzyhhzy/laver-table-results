import YarnBridge.SerialTree

/-! Choice in a larger rank suffices to choose a successor on any serial subset belonging to that rank. Only the set of nonempty subsets of the vertex set is used. -/
namespace YarnBridge
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
open LTF.CHOICE
open YarnI3 YarnI3.FiniteLift
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Tree
variable {x y z a b c f g p q v w A B D W H : X}
open Collapse
variable {δ i j h : X} {B₀ : Collapse.Sets r}

def Picks (r : X → X → Prop) (U f : X) :=
  (∀ v, Sub r v U → (∃ y, r y v) → ∃ y, r y v ∧ At r f v y) ∧
  ∀ v x y, At r f v x → At r f v y → x = y

theorem choose_on (S : Collapse.Sets r) (F : Frame r W) (ac : ChoiceIn (Rel r W))
    (m : r A W) : ∃ f, Picks r A f := by
  obtain ⟨Q,p⟩ := S.power A
  have q := Numeric.power_in F m p
  have dp : TypedPure r id (fun v => ∃ y, r y v) := by
    apply TypedPure.ex
    exact .mem .top (.wk .root)
  obtain ⟨B,e⟩ := S.sep _ dp Q
  have b := F.sub q (x:=B) (fun x h => ((e x).mp h).1)
  let K : InSet r W := ⟨B,b⟩
  have live (x : InSet r W) (h : Rel r W x K) : ∃ y, Rel r W y x := by
    obtain ⟨y,k⟩ := ((e _).mp h).2
    exact ⟨⟨y,F.trans _ x.property _ k⟩,k⟩
  obtain ⟨f,g,t⟩ := ac K live
  refine ⟨f.val,?_,fun _ _ _ x y => ((F.fn ..).mp g).unique x y⟩
  intro v h a
  have u := (e _).mpr ⟨(p _).mpr h,a⟩
  obtain ⟨y,l,k⟩ := t ⟨v,F.sub m h⟩ u
  exact ⟨y.val,l,(F.graph ..).mp k⟩

def Fiber (r : X → X → Prop) (w U x b : X) :=
  ∀ y, r y b ↔ r y U ∧ Follows r w x y

def PickNext (r : X → X → Prop) (w U f x y : X) :=
  ∃ b, Fiber r w U x b ∧ At r f b y

theorem nextForm (w U f : X) : Formula r (PickNext r w U f) := by
  intro Δ instScope x y hx hy
  unfold PickNext
  apply TypedPure.ex
  apply TypedPure.both _ (TypedPure.reads (.param f) .top (.wk hy))
  unfold Fiber
  apply TypedPure.all
  exact .iff' (.mem .top (.wk .top)) (.both (.mem .top (.param U))
    (Coding.followsForm w (.wk (.wk hx)) .top))

theorem successor (S : Collapse.Sets r) (s : SerialSet r w A v) (u : Picks r v f) :
    ∃ g, Maps r g v v ∧ ∀ x y, At r g x y → Follows r w x y := by
  have all (x) (m : r x v) : ∃ y, r y v ∧ PickNext r w v f x y := by
    obtain ⟨U,h⟩ := S.sep _ (Coding.followsForm w (.param x) .root) v
    obtain ⟨y,k,b⟩ := s.2.2 _ m
    obtain ⟨z,l,t⟩ := u.1 U (fun a p => ((h a).mp p).1) ⟨y,(h y).mpr ⟨k,b⟩⟩
    exact ⟨z,((h z).mp l).1,U,h,t⟩
  have unique (x) (_ : r x v) y z (_ : r y v) (_ : r z v)
      (l : PickNext r w v f x y) (t : PickNext r w v f x z) : y = z := by
    obtain ⟨a,b,c⟩ := l
    obtain ⟨p,q,k⟩ := t
    have eq := S.ext a p (fun i => (b i).trans (q i).symm)
    subst p
    exact u.2 _ _ _ c k
  obtain ⟨g,t,h⟩ := S.collect (nextForm w v f) all unique
  refine ⟨g,maps.mpr t,?_⟩
  intro x y k
  obtain ⟨m,_,b,bf,atb⟩ := (h x y).mp k
  obtain ⟨z,l,c⟩ := s.2.2 _ m
  obtain ⟨p,a,ap⟩ := u.1 b (fun i v => ((bf i).mp v).1) ⟨z,(bf z).mpr ⟨l,c⟩⟩
  have eq := u.2 _ _ _ ap atb
  subst p
  exact ((bf _).mp a).2

end Tree

end
end YarnBridge
