import YarnI3.ProofTest

/-! Fixed formulae for validity, equal proof tags and consecutive
certificates. Substitution reuses the same bounded proof check at any
number of surrounding binders. -/
namespace YarnI3.PlainTest
open LaverReflection
open LTF.A.Model (Ops ext sat_sub)
open LTF.A.Model.Sequence (E V e_some e_each e_and e_lt e_eq e_imp)
open YarnI3.Universal (Match Matches Same Link ProofAt head guard)
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
variable {M : Type} [Ops M]

local infix:50 " ≐ " => eqn
local infixr:40 " ⋏ " => both

def checkAt (b t : T) : F := fun n =>
  (bounded 2).sub (ext (t n) (ext (b n) Fin.elim0))

theorem read_check {n : Nat} (e : Fin n → M) (b t : T) :
    E e (checkAt b t) ↔ ProofAt (V e b) (V e t) := by
  unfold E checkAt
  rw [sat_sub]
  exact read _

def denialFor (P : LTF.B.Fm) (q : T) :=
  impS (N P.code) (negS (allS (N 4) (allS (N 5)
    (allS (N 0) (allS (N 1) (impS (N guard.code) q))))))

def testFor (P : LTF.B.Fm) : F := four fun q x y b =>
  slot 0 ≐ LaverReflection.cons x (LaverReflection.cons q (LaverReflection.cons y b)) ⋏
    someLt b fun c => someLt b fun d =>
      checkAt b (tag 5 [denialFor P q]) ⋏ checkAt b (tag 4 [x,N 0,c]) ⋏
        checkAt b (tag 4 [y,N 1,d]) ⋏ checkAt b (tag 5 [impS c (impS d q)])

def fields (w q x y : T) : F := someF fun b => w ≐ LaverReflection.cons x (LaverReflection.cons q (LaverReflection.cons y b))

def common : F := someF fun q => four fun x y u v =>
  fields (slot 0) q x y ⋏ fields (slot 1) q u v

def consecutive : F := four fun q x y z =>
  fields (slot 0) q x y ⋏ fields (slot 1) q y z

theorem test_iff (P : LTF.B.Fm) (e : Fin 1 → M) : E e (testFor P) ↔ Matches P (e 0) := by
  simp only [testFor,four,three,two,someLt,e_some,e_eq,e_and,e_lt,read_check]
  exact Iff.rfl

abbrev good := testFor head
theorem good_iff (e : Fin 1 → M) : E e good ↔ Match (e 0) := test_iff head e

theorem common_iff (e : Fin 2 → M) : E e common ↔ Same (e 1) (e 0) := by
  simp only [common,fields,four,three,two,e_some,e_eq,e_and]
  exact Iff.rfl

theorem consecutive_iff (e : Fin 2 → M) : E e consecutive ↔ Link (e 1) (e 0) := by
  simp only [consecutive,fields,four,three,two,e_some,e_eq,e_and]
  exact Iff.rfl

end
end YarnI3.PlainTest
