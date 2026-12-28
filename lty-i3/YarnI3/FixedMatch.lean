import YarnI3.FixedEvaluation
import YarnI3.GoodTransport
import YarnI3.Stream

/-! Transport fixed verification conditions through the filter and to the internal natural numbers. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Fixed
open LTF.A.Model (Ops IsPA num S le lt add pair bit mark sat val val_lift sat_ex sat_and)
open Laver.Arith (Term Form)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] {n k : Nat}

local infixr:42 " ⋏ " => Form.and
local infixr:37 " ⟹ " => Form.imp
local infix:50 " ≐ " => Form.eq
local infix:50 " ≺ₙ " => Form.lt
local postfix:max " ↑ₜ" => Term.lift

open YarnI3.Dyadic
variable {H : Periods} {D : YarnI3.Presentation}

theorem match_nat {w : Nat} (t : D.Match w) : Packet.Match D w := by
  obtain ⟨x,_,y,_,b,_,p⟩ := t
  have h : (LTF.A.Model.le : Nat → Nat → Prop) = (· ≤ ·) :=
    funext fun _ => funext fun _ => propext Dyadic.pa_le
  unfold Packet.Match
  rw [h]
  exact ⟨x,y,b,p⟩

theorem link_nat {w v : Nat} (t : Presentation.Link w v) : Packet.Link w v := by
  obtain ⟨x,_,y,_,z,_,⟨_,_,p,_,a⟩,_,_,q,_,b⟩ := t
  exact ⟨x,y,z,⟨p,a⟩,q,b⟩

variable {P : Domain H} (A : Arithmetic P)
theorem passed (w : A.X) : Packet.Match D w ↔ A.u.yes (fun r => Packet.Match D (A.atN w r)) :=
  (read_passing D w).symm.trans
    ((((Arithmetic.Env.nil A).extend (A.refl w)).transfer (passing D)).trans
      (A.u.congr fun _ => read_passing D _))

theorem linked_at (w v : A.X) :
    Packet.Link w v ↔ A.u.yes (fun r => Packet.Link (A.atN w r) (A.atN v r)) :=
  (read_linked w v).symm.trans
    (((((Arithmetic.Env.nil A).extend (A.refl w)).extend (A.refl v)).transfer linked).trans
      (A.u.congr fun _ => read_linked _ _))

variable [Ops X] [Ops Y] (I : Universal.ArithIso X Y)
theorem passed_image (x : X) : Packet.Match D x ↔ Packet.Match D (I.f x) :=
  (read_passing D x).symm.trans
    ((I.transfer (s := cons x Fin.elim0) (t := cons (I.f x) Fin.elim0)
      (fun i => Fin.cases rfl (fun j => j.elim0) i) (passing D)).trans
      (read_passing D (I.f x)))

theorem linked_image (x y : X) : Packet.Link x y ↔ Packet.Link (I.f x) (I.f y) :=
  (read_linked x y).symm.trans
    ((I.transfer (s := cons y (cons x Fin.elim0)) (t := cons (I.f y) (cons (I.f x) Fin.elim0))
      (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i) linked).trans
      (read_linked (I.f x) (I.f y)))

theorem good_image {R : X → X → Prop} (e : Packet.Good D R) : Packet.Good D (I.pull R) where
  total := by
    intro i
    obtain ⟨a,h⟩ := e.total (I.g i)
    exact ⟨I.f a,by unfold Universal.ArithIso.pull; rwa [I.left]⟩
  single := fun _ _ _ a b => I.ginj (e.single _ _ _ a b)
  ok := by
    intro i x h
    have t := (passed_image I _).mp (e.ok _ _ h)
    rwa [I.right] at t
  link := by
    intro i x y h k
    unfold Universal.ArithIso.pull at k
    rw [I.back] at k
    have t := (linked_image I _ _).mp (e.link _ _ _ h k)
    rwa [I.right,I.right] at t

end Fixed

end
end YarnI3
