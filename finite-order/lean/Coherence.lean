import Hierarchy

/-! Guarded comparison of a reading and the rejection of the same sign at
    a smaller input. A uniform finite bound is obtained before defining
    a name by comprehension. -/
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P X Y : Dom}

theorem Ty.extensional {a b : Ty P} (hr : a.r = b.r)
    (he : ∀ w p t, a.holds w p t ↔ b.holds w p t) : a = b := by
  have eq : a.holds = b.holds := funext fun w => funext fun p => funext fun t => propext (he w p t)
  cases a; cases b
  simp only at hr eq
  cases hr; cases eq; rfl

theorem Ty.sub_neg (a : Ty X) (f : Map P X) : (¬ₜ a).sub f = ¬ₜ (a.sub f) := by
  refine Ty.extensional rfl ?_
  intro w p t
  simp only [Ty.sub,Ty.neg,RejectAt,Map.act]

def Map.lift (f : Map P X) (Y : Dom) : Map (P ⋄ Y) (X ⋄ Y) :=
  (f.comp (fst P Y)).pair (snd P Y)

theorem Ty.sub_bind (a : Ty (X ⋄ Y)) (f : Map P X) :
    a.bind.sub f = (a.sub (f.lift Y)).bind := by
  refine Ty.extensional rfl ?_
  intro w p t
  simp only [Ty.sub,Ty.bind,Map.lift,Map.pair,Map.comp,fst,snd,Map.act]

theorem Signs.sub_meet (a b : Signs X) (f : Map P X) :
    (a.meet b).sub f = (a.sub f).meet (b.sub f) := by
  simp only [Signs.meet, Signs.sub, Ty.sub_neg]
  have eq (a b : Ty X) : (a ⊓ₜ b).sub f = a.sub f ⊓ₜ b.sub f := rfl
  rw [eq,eq,Ty.sub_neg,Ty.sub_neg]

theorem Signs.sub_some (a : Signs (X ⋄ Y)) (g : Ty Y) (f : Map P X) :
    (a.some g).sub f = (a.sub (f.lift Y)).some g := by
  simp only [Signs.some,Signs.sub,Ty.sub_neg,Ty.sub_bind]
  have eq (a b : Ty (X ⋄ Y)) : (a ⊓ₜ b).sub (f.lift Y) =
      a.sub (f.lift Y) ⊓ₜ b.sub (f.lift Y) := rfl
  rw [eq,eq,Ty.sub_neg]
  rfl


def guarded (G : Ty P) (g : Ty X) := G.wk X ⊓ₜ g.sub (snd P X)

def dropY (P X Y : Dom) : Map (P ⋄ Y ⋄ X) (P ⋄ X) := (fst P Y).lift X

def Signs.side (A : Signs P) (b : Bool) : Ty P := if b then A.a else A.b

def Increasing (X : Stage) (A : Signs (P ⋄ X.P)) : Prop :=
  ∀ b w p x y t, X.le w x y → (A.side b).holds w (p,x) t → (A.side b).holds w (p,y) t

namespace Test
variable {X : Stage} {A : Signs (P ⋄ X.P)} {G : Ty P}

def smaller (P : Dom) (X : Stage) : Ty (P ⋄ X.P ⋄ X.P) where
  r := 0
  ok := .inl rfl
  holds w p _ := X.le w p.2 p.1.2
  reg w := ⟨fun _ _ j => X.act w j _ _, fun _ _ _ _ _ h => h⟩

def discrepancy (G : Ty P) (X : Stage) (a : Ty (P ⋄ X.P)) :=
  (guarded G X.g).wk X.P ⊓ₜ X.g.sub (snd (P ⋄ X.P) X.P) ⊓ₜ
  smaller P X ⊓ₜ a.wk X.P ⊓ₜ ¬ₜ (a.sub (dropY P X.P X.P))

theorem noDiscrepancy (h : Signs.Good (guarded G X.g) A)
    (inc : ∀ w p x y t, X.le w x y → A.b.holds w (p,x) t → A.b.holds w (p,y) t) :
    ¬ Sat (discrepancy G X A.a) := by
  intro s
  let m := dropY P X.P X.P
  rcases s.branch (A.b.sub m) with l|l
  · apply h.1
    exact l.forget fun w p t hp v =>
      ⟨p.1,(avPair.mp hp).1,v.1.1.1.1.1,v.1.1.2,inc _ _ _ _ _ v.1.1.1.2 v.2⟩
  · apply h.2
    exact l.forget fun w p t hp v =>
      ⟨m.f w p,Nat.lt_of_le_of_lt (m.bound w p) hp,⟨v.1.1.1.1.1.1,v.1.1.1.1.2⟩,
        unSubK _ m v.1.2, unSubK _ m v.2⟩

theorem noSide (h : Signs.Good (guarded G X.g) A) (inc : Increasing X A) (b : Bool) :
    ¬ Sat (discrepancy G X (A.side b)) := by
  cases b
  · exact noDiscrepancy h.flip (inc true)
  · exact noDiscrepancy h (inc false)

def Pays (G : Ty P) (X : Stage) (a : Ty (P ⋄ X.P)) (n : Nat) : Prop :=
  ∀ (w : Frame), n ≤ w.h → ∀ (Y : Path w n) (p : El P w) (x y : El X.P w),
    Av P w p (Y.y 0) → Av X.P w x (Y.y 0) → Av X.P w y (Y.y 0) →
    G.holds w p (Y.y 0) → X.g.holds w x (Y.y 0) → X.g.holds w y (Y.y 0) →
    X.le w y x → a.holds w (p,x) (Y.y 0) → (¬ₜ a).holds w (p,y) (Y.y 0) →
    w.C (Y.y n w.h)

theorem cost (h : Signs.Good (guarded G X.g) A) (inc : Increasing X A) (b : Bool) :
    ∃ n, Pays G X (A.side b) n := by
  obtain ⟨n,hn⟩ := Classical.not_forall.mp (noSide h inc b)
  refine ⟨n,?_⟩
  intro w hw Y p x y hp hx hy g gx gy le a k
  apply Classical.byContradiction
  intro f
  apply hn
  refine ⟨w,hw,Y,((p,x),y),avPair.mpr ⟨avPair.mpr ⟨hp,hx⟩,hy⟩,
    ⟨⟨⟨⟨⟨g,gx⟩,gy⟩,le⟩,a⟩,?_⟩,f⟩
  exact k

theorem Pays.extend {a : Ty (P ⋄ X.P)} {n m : Nat} (h : Pays G X a n)
    (le : n ≤ m) : Pays G X a m := by
  intro w hw Y p x y hp hx hy g gx gy e v k
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact h w hw Y p x y hp hx hy g gx gy e v k
  let U : Path w n := ⟨Y.y,fun i hi => Y.good i (Nat.le_trans hi le),
    fun i j l b => Y.step i j l (Nat.le_trans b le)⟩
  exact w.up _ _ (Nat.le_trans (Nat.le_of_lt (Y.gap lt (Nat.le_refl _) (Nat.le_refl _)))
    (Y.first (Nat.le_refl _))) (h w (Nat.le_trans le hw) U p x y hp hx hy g gx gy e v k)

theorem both (h : Signs.Good (guarded G X.g) A) (inc : Increasing X A) :
    ∃ n, ∀ b, Pays G X (A.side b) n := by
  obtain ⟨n,u⟩ := cost h inc true
  obtain ⟨m,v⟩ := cost h inc false
  refine ⟨max n m,?_⟩
  intro b
  cases b
  · exact v.extend (Nat.le_max_right ..)
  · exact u.extend (Nat.le_max_left ..)

end Test
end LaverCPS
