import ZGuard
import Transport
/-! Specialization of the finite-order Coherence.Test comparison to a
    preorder restricted to one cell. No global rollback hypothesis. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {P : Dom}
def Varies (A : Signs (P ⋄ Lab)) : Prop :=
  ∀ b w p x y t, LEq x y → (A.side b).holds w (p,x) t → (A.side b).holds w (p,y) t

namespace Compare
variable {A : Signs (P ⋄ Lab)} {G : Ty P}

def smaller (P : Dom) : Ty (P ⋄ Lab ⋄ Lab) where
  r := 0
  ok := .inl rfl
  holds _ p _ := LEq p.2 p.1.2
  reg _ := ⟨fun _ _ j => fun h => LEq.act h j, fun _ _ _ _ _ h => h⟩

def discrepancy (G : Ty P) (a : Ty (P ⋄ Lab)) :=
  (guarded G guardTy).wk Lab ⊓ₜ guardTy.sub (snd (P ⋄ Lab) Lab) ⊓ₜ
  smaller P ⊓ₜ a.wk Lab ⊓ₜ ¬ₜ (a.sub (dropY P Lab Lab))

theorem noDiscrepancy (h : Signs.Good (guarded G guardTy) A)
    (inc : ∀ w p x y t, LEq x y → A.b.holds w (p,x) t → A.b.holds w (p,y) t) :
    ¬ Sat (discrepancy G A.a) := by
  intro s
  let m := dropY P Lab Lab
  rcases s.branch (A.b.sub m) with l|l
  · apply h.1
    exact l.forget fun w p t hp v =>
      ⟨p.1,(avPair.mp hp).1,v.1.1.1.1.1,v.1.1.2,inc _ _ _ _ _ v.1.1.1.2 v.2⟩
  · apply h.2
    exact l.forget fun w p t hp v =>
      ⟨m.f w p,Nat.lt_of_le_of_lt (m.bound w p) hp,⟨v.1.1.1.1.1.1,v.1.1.1.1.2⟩,
        unSubK _ m v.1.2, unSubK _ m v.2⟩

theorem noSide (h : Signs.Good (guarded G guardTy) A) (inc : Varies A) (b : Bool) :
    ¬ Sat (discrepancy G (A.side b)) := by
  cases b
  · exact noDiscrepancy h.flip (inc true)
  · exact noDiscrepancy h (inc false)

def Pays (G : Ty P) (a : Ty (P ⋄ Lab)) (n : Nat) : Prop :=
  ∀ (w : Frame), n ≤ w.h → ∀ (Y : Path w n) (p : El P w) (x y : El Lab w),
    Av P w p (Y.y 0) → Av Lab w x (Y.y 0) → Av Lab w y (Y.y 0) →
    G.holds w p (Y.y 0) → guardTy.holds w x (Y.y 0) → guardTy.holds w y (Y.y 0) →
    LEq y x → a.holds w (p,x) (Y.y 0) → (¬ₜ a).holds w (p,y) (Y.y 0) →
    w.C (Y.y n w.h)

theorem cost (h : Signs.Good (guarded G guardTy) A) (inc : Varies A) (b : Bool) :
    ∃ n, Pays G (A.side b) n := by
  obtain ⟨n,hn⟩ := Classical.not_forall.mp (noSide h inc b)
  refine ⟨n,?_⟩
  intro w hw Y p x y hp hx hy g gx gy le a k
  apply Classical.byContradiction
  intro f
  apply hn
  refine ⟨w,hw,Y,((p,x),y),avPair.mpr ⟨avPair.mpr ⟨hp,hx⟩,hy⟩,
    ⟨⟨⟨⟨⟨g,gx⟩,gy⟩,le⟩,a⟩,?_⟩,f⟩
  exact k

theorem Pays.extend {a : Ty (P ⋄ Lab)} {n m : Nat} (h : Pays G a n)
    (le : n ≤ m) : Pays G a m := by
  intro w hw Y p x y hp hx hy g gx gy e v k
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact h w hw Y p x y hp hx hy g gx gy e v k
  let U : Path w n := ⟨Y.y,fun i hi => Y.good i (Nat.le_trans hi le),
    fun i j l b => Y.step i j l (Nat.le_trans b le)⟩
  exact w.up _ _ (Nat.le_trans (Nat.le_of_lt (Y.gap lt (Nat.le_refl _) (Nat.le_refl _)))
    (Y.first (Nat.le_refl _))) (h w (Nat.le_trans le hw) U p x y hp hx hy g gx gy e v k)

theorem both (h : Signs.Good (guarded G guardTy) A) (inc : Varies A) :
    ∃ n, ∀ b, Pays G (A.side b) n := by
  obtain ⟨n,u⟩ := cost h inc true
  obtain ⟨m,v⟩ := cost h inc false
  refine ⟨max n m,?_⟩
  intro b
  cases b
  · exact v.extend (Nat.le_max_right ..)
  · exact u.extend (Nat.le_max_left ..)

end Compare
end Zerm
