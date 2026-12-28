import YarnI3.FixedForm

/-! Compositional correctness for a complete evaluation certificate, including nested primitive recursion. -/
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

def check : {n k : Nat} → PR n → (Fin n → Term k) → Term k → Term k → Form k
  | _,_,.zero,_,y,_ => y ≐ .num 0
  | _,_,.arg i,x,y,_ => y ≐ x i
  | _,_,.succ p,x,y,b => Form.ex (leF (.var 0) b↑ₜ ⋏ y↑ₜ ≐ inc (.var 0) ⋏
      check p (fun i => (x i)↑ₜ) (.var 0) b↑ₜ)
  | _,_,.loop p q r,x,y,b =>
    Form.ex (leF (.var 0) b↑ₜ ⋏ Form.ex (leF (.var 0) b↑ₜ↑ₜ ⋏ Form.ex (leF (.var 0) b↑ₜ↑ₜ↑ₜ ⋏
      check p (fun i => (x i)↑ₜ↑ₜ↑ₜ) (.var 2) b↑ₜ↑ₜ↑ₜ ⋏
      check q (fun i => (x i)↑ₜ↑ₜ↑ₜ) (.var 1) b↑ₜ↑ₜ↑ₜ ⋏
      marked (.var 0) (.num 0) (.var 1) ⋏ allDigits (.var 0) (.var 2) ⋏
      uniqueDigits (.var 0) (.var 2) ⋏ followDigits (.var 0) (.var 2)
        (check r (cons (.var 2) (cons (.var 1) (fun i => (x i)↑ₜ↑ₜ↑ₜ↑ₜ↑ₜ↑ₜ))) (.var 0) b↑ₜ↑ₜ↑ₜ↑ₜ↑ₜ↑ₜ) ⋏
      endDigit (.var 0) (.var 2) y↑ₜ↑ₜ↑ₜ)))

theorem projected (e : Fin k → M) (t : Term k) (x : Fin n → Term k) :
    (fun i => val e (cons t x i)) = cons (val e t) (fun i => val e (x i)) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem read_check (p : PR n) (e : Fin k → M) (x : Fin n → Term k) (y b : Term k) :
    sat e (check p x y b) ↔ p.Test le (fun i => val e (x i)) (val e y) (val e b) := by
  induction p generalizing k with
  | zero | arg => rfl
  | succ p ih =>
    simp only [check,sat_ex,sat_and,sat,read_le,ih,val,val_lift]
    exact Iff.rfl
  | loop p q r hp hq hr =>
    simp only [check,sat_ex,sat_and,read_le,read_all,read_unique,read_follow,read_end,read_marked,
      hp,hq,hr,projected,val,val_lift,← show @LTF.A.Model.ext M = @YarnI3.cons M from rfl]
    exact Iff.rfl

def passing (D : YarnI3.Presentation) : Form 1 :=
  Form.ex (Form.ex (Form.ex (.var 3 ≐ couple (.var 2) (couple (.var 1) (.var 0)) ⋏
    check D.domain (cons (.var 2) Fin.elim0) (.num 0) (.var 0) ⋏
    check D.domain (cons (.var 1) Fin.elim0) (.num 0) (.var 0) ⋏
    check D.compare (cons (.var 1) (cons (.var 2) Fin.elim0)) (.num 0) (.var 0))))

theorem projected_nil (e : Fin k → M) :
    (fun i => val e (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → M) := funext fun i => i.elim0

theorem read_passing (D : YarnI3.Presentation) (w : M) :
    sat (cons w Fin.elim0) (passing D) ↔ Packet.Match D w := by
  simp only [passing,sat_ex,sat_and,sat,read_couple,read_check,projected,projected_nil,val]
  exact Iff.rfl

def linked : Form 2 := Form.ex (Form.ex (Form.ex (Form.ex (Form.ex
  (.var 6 ≐ couple (.var 4) (couple (.var 3) (.var 1)) ⋏
   .var 5 ≐ couple (.var 3) (couple (.var 2) (.var 0)))))))

theorem read_linked (w v : M) :
    sat (cons v (cons w Fin.elim0)) linked ↔ Packet.Link w v := by
  simp only [linked,sat_ex,sat_and,sat,read_couple,val]
  constructor
  · exact fun ⟨x,y,z,p,q,a,b⟩ => ⟨x,y,z,⟨p,a⟩,q,b⟩
  exact fun ⟨x,y,z,⟨p,a⟩,q,b⟩ => ⟨x,y,z,p,q,a,b⟩

end Fixed

end
end YarnI3
