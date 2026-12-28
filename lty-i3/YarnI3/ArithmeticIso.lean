import YarnI3.Stream

/-! Arithmetic isomorphisms preserve the full semantics of every fixed formula, even for nonstandard inputs. -/
namespace YarnI3.Universal
open LTF.A.Model
open Laver.Arith (Term Form)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {X Y : Type} [Ops X] [Ops Y] {n : Nat}

structure ArithIso (X Y : Type) [Ops X] [Ops Y] where
  f : X → Y
  g : Y → X
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x
  number : ∀ n, f (num n) = num n
  plus : ∀ x y, f (add x y) = add (f x) (f y)
  times : ∀ x y, f (mul x y) = mul (f x) (f y)
  power : ∀ x y, f (pow x y) = pow (f x) (f y)
  order : ∀ x y, lt (f x) (f y) ↔ lt x y

namespace ArithIso
variable (D : ArithIso X Y)

theorem inj {x y} (e : D.f x = D.f y) : x = y :=
  (D.left x).symm.trans ((congrArg D.g e).trans (D.left y))

theorem ginj {x y} (e : D.g x = D.g y) : x = y :=
  (D.right x).symm.trans ((congrArg D.f e).trans (D.right y))

theorem next (x : X) : D.f (S x) = S (D.f x) := by
  unfold S; rw [D.plus,D.number]

theorem back (y : Y) : D.g (S y) = S (D.g y) := by
  apply D.inj
  rw [D.right,D.next,D.right]

theorem term {s : Fin n → X} {t : Fin n → Y} (e : ∀ i, D.f (s i) = t i) (a : Term n) :
    D.f (val s a) = val t a := by
  induction a with
  | var i => exact e i
  | num i => exact D.number i
  | add _ _ u v => simp only [val,D.plus,u,v]
  | mul _ _ u v => simp only [val,D.times,u,v]
  | pow _ _ u v => simp only [val,D.power,u,v]

theorem transfer {s : Fin n → X} {t : Fin n → Y} (e : ∀ i, D.f (s i) = t i) (p : Form n) :
    sat s p ↔ sat t p := by
  induction p with
  | eq a b =>
    change val s a = val s b ↔ val t a = val t b
    rw [← D.term e,← D.term e]
    exact ⟨congrArg _,D.inj⟩
  | lt a b =>
    change lt (val s a) (val s b) ↔ lt (val t a) (val t b)
    rw [← D.term e,← D.term e,D.order]
  | neg _ ih => exact not_congr (ih e)
  | imp _ _ ih jh => exact imp_congr (ih e) (jh e)
  | all a ih =>
    have k (x : X) : sat (ext x s) a ↔ sat (ext (D.f x) t) a :=
      ih (fun i => Fin.cases rfl (fun j => e j) i)
    constructor
    · intro h y
      have w := (k (D.g y)).mp (h _)
      rwa [D.right] at w
    exact fun h x => (k x).mpr (h _)

end ArithIso

end
end YarnI3.Universal
