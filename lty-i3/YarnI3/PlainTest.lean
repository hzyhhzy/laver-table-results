import YarnI3.UniversalPacket

/-! Uniform first-order formula reading just the pure ZF tape rule.
The two unused disjuncts of the upstream rule are both false. -/
namespace YarnI3.PlainTest
open LaverReflection
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E V Seen Prov e_tape stack stable_slot e_or e_eq e_some e_and e_lt)
open LTF.B.FromTape.Readers
open LTF.HUGE.Rows (row plain justZF)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 13000
variable {M : Type} [Ops M]

local infix:50 " ≐ " => eqn
local infixr:40 " ⋏ " => both
local infixr:35 " ⋎ " => eitherF

def derivation : Rule := fun H r => someF fun q =>
  let proved := fun p => H 5 [p]
  r ≐ tag 5 [q] ⋏ (someF fun h => H 0 [q,h]) ⋏
    (logical H q ⋎ zfAxiom H q ⋎
      (someF fun p => proved p ⋏ proved (impS p q)) ⋎
      (two fun x p => proved p ⋏ q ≐ allS x p))

def rules : Rule := fun H r =>
  wfRule H r ⋎ absentRule H r ⋎ replaceRule H r ⋎ closureRule H r ⋎
    numeralRule H r ⋎ derivation H r

theorem read_derivation (e : Fin 7 → M) :
    E e (derivation references (slot 6)) ↔
      ∃ q, V e (slot 6) = LTF.H.pack 5 [q] ∧ justZF (Seen (e 4) (e 2) (e 1)) q := by
  simp only [derivation,e_some,e_and,e_or,e_eq,read_logical,read_zf,
    justZF,false_or]
  simp only [two,references,someLt,digit,e_some,e_and,e_eq,e_lt]
  exact Iff.rfl

theorem read_step (e : Fin 7 → M) :
    E e (rules references (slot 6)) ↔ row plain (Seen (e 4) (e 2) (e 1)) (e 0) := by
  simp only [rules,e_or,read_wf,read_absent,read_replace,read_closure,read_numeral,
    read_derivation,row,F1PA.ZF.syntaxRow,or_false,or_assoc]
  exact Iff.rfl

theorem read_tape (e : Fin 1 → M) :
    E e (someF fun d => tape rules d (slot 0)) ↔ Prov (row plain) (e 0) := by
  rw [e_tape e (stable_slot (by decide : 0 < 1))]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    refine ⟨b,l,c,⟨hb,hc,?_⟩,last⟩
    intro i hi
    obtain ⟨r,hr,s⟩ := rows i hi
    exact ⟨r,hr,(read_step (stack (ext d e) b l c i r)).mp s⟩
  rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
  let d := pair b (pair l c)
  refine ⟨d,b,l,c,rfl,hb,hc,last,?_⟩
  intro i hi
  obtain ⟨r,hr,s⟩ := rows i hi
  exact ⟨r,hr,(read_step (stack (ext d e) b l c i r)).mpr s⟩

end
end YarnI3.PlainTest
