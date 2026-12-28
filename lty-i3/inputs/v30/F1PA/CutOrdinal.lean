import F1PA.CutTranslation
namespace F1PA.Labels
open F1PA.Sets Board
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200
variable {X Z M : Type} {x y z a b c d e u v p q t j : X}
variable {r : Z → Z → Prop} {D E U V F Y W : Z}

variable {Y' : Type} {B : Board X} {C : Board Y'} {f : X → Y'}
variable {P : X → X → Prop} {Q : Y' → Y' → Prop}

namespace Board
def ClosedMem (B : Board X) (x : X) :=
  ∀ y, B.W y → B.Member y x → ∀ z, B.W z → B.Member z y → B.Member z x
def OrdCode (B : Board X) (x : X) :=
  B.ClosedMem x ∧ (∀ y, B.W y → B.Member y x → B.ClosedMem y) ∧
  ∀ y, B.W y → B.Member y x → ∀ z, B.W z → B.Member z x →
    B.Member y z ∨ B.Sim y z ∨ B.Member z y

namespace Mirror
variable {n : Nat} {i : Vars X n → X} {k : Vars Y' n → Y'}

theorem closedMem (p : Parallel f i k) :
    B.Mirror C f P Q (fun e => B.ClosedMem (i e)) (fun e => C.ClosedMem (k e)) := by
  unfold ClosedMem
  apply Mirror.all
  apply Mirror.arr (good (.pos 0))
  apply Mirror.arr (member (.pos 0) (wk p))
  apply Mirror.all
  apply Mirror.arr (good (.pos 0))
  exact Mirror.arr (member (.pos 0) (.pos 1)) (member (.pos 0) (wk (wk p)))

theorem ordCode (p : Parallel f i k) :
    B.Mirror C f P Q (fun e => B.OrdCode (i e)) (fun e => C.OrdCode (k e)) := by
  unfold OrdCode
  apply Mirror.both (closedMem p)
  apply Mirror.both
  · apply Mirror.all
    apply Mirror.arr (good (.pos 0))
    exact Mirror.arr (member (.pos 0) (wk p)) (closedMem (.pos 0))
  apply Mirror.all
  apply Mirror.arr (good (.pos 0))
  apply Mirror.arr (member (.pos 0) (wk p))
  apply Mirror.all
  apply Mirror.arr (good (.pos 0))
  apply Mirror.arr (member (.pos 0) (wk (wk p)))
  exact Mirror.either (member (.pos 1) (.pos 0))
    (Mirror.either (same (.pos 1) (.pos 0)) (member (.pos 0) (.pos 1)))
end Mirror
end Board

namespace Segment
variable (L : Segment B r U)
theorem closedMem (p : B.W x) : B.ClosedMem x ↔ Trans r (L.val x) := by
  constructor
  · intro h y m z n
    obtain ⟨u,a,rfl⟩ := L.child p m
    obtain ⟨v,b,rfl⟩ := L.child a n
    exact (L.mem b p).mpr (h _ a ((L.mem a p).mp m) _ b ((L.mem b a).mp n))
  intro h y a m z b n
  exact (L.mem b p).mp (h _ ((L.mem a p).mpr m) _ ((L.mem b a).mpr n))

theorem ordCode (p : B.W x) : B.OrdCode x ↔ Ordinal r (L.val x) := by
  constructor
  · rintro ⟨h,j,k⟩
    refine ⟨(L.closedMem p).mp h,?_,?_⟩
    · intro y m
      obtain ⟨u,a,rfl⟩ := L.child p m
      exact (L.closedMem a).mp (j _ a ((L.mem a p).mp m))
    intro y m z n
    obtain ⟨u,a,rfl⟩ := L.child p m
    obtain ⟨v,b,rfl⟩ := L.child p n
    rw [L.mem a b,L.eq a b,L.mem b a]
    exact k _ a ((L.mem a p).mp m) _ b ((L.mem b p).mp n)
  intro h
  refine ⟨(L.closedMem p).mpr h.1,fun _ a m =>
    (L.closedMem a).mpr (h.2.1 _ ((L.mem a p).mpr m)),?_⟩
  intro y a m z b n
  rw [← L.mem a b,← L.eq a b,← L.mem b a]
  exact h.2.2 _ ((L.mem a p).mpr m) _ ((L.mem b p).mpr n)
end Segment
end
end F1PA.Labels
