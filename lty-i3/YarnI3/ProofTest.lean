import YarnI3.PlainTest
import YarnI3.Transfer

/-! The first-order test for a bounded proof, including all of its
nonstandard rows. The bound and final row occupy slots 0 and 1. -/
namespace YarnI3.PlainTest
open LaverReflection
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E V e_some e_each e_and e_lt e_eq e_imp)
open LTF.B.FromTape.Readers (references)
open LTF.HUGE.Finite
open YarnI3.Universal
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

local infix:50 " ≐ " => eqn
local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both

def bounded : F :=
  let b := slot 0
  let z := slot 1
  someLt b fun B => someLt b fun l => someLt b fun c =>
    (N 1 ≺ₐ B ⋏ c ≺ₐ power B l ⋏
      everyLt l fun i => someF fun r => digit B c i r ⋏ rules references (slot 6)) ⋏
    someLt l fun i => inc i ≐ l ⋏ digit B c i z

theorem read {M : Type} [Ops M] (e : Fin 2 → M) :
    E e bounded ↔ ProofAt (e 1) (e 0) := by
  simp only [bounded,someLt,everyLt,digit,e_some,e_each,e_and,e_lt,e_eq,e_imp,read_step]
  exact Iff.rfl

end
end YarnI3.PlainTest

namespace YarnI3.Arithmetic
open YarnI3.Dyadic Universal LTF.A.Model LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {H : Periods} {P : Domain H} {A : Arithmetic P}

theorem Env.nil (A : Arithmetic P) : A.Env Fin.elim0 (fun _ => Fin.elim0) :=
  fun i => i.elim0

theorem Real.proof {b r : A.X} {f g} (l : A.Real b f) (h : A.Real r g) :
    ProofAt b r ↔ A.u.yes (fun a => ProofAt (f a) (g a)) := by
  have t := ((Env.nil A).extend l).extend h
  exact (PlainTest.read (ext r (ext b Fin.elim0))).symm.trans
    ((t.transfer (PlainTest.bounded 2)).trans (A.u.congr fun a =>
      PlainTest.read (ext (g a) (ext (f a) Fin.elim0))))

end
end YarnI3.Arithmetic
