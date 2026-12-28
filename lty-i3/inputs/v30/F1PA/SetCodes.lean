import F1PA.Instance

/-! Evaluating pure set-formula templates. The original arithmetic terms
are used verbatim. In particular iterate, addition, multiplication and
power have no new uninterpreted function symbols in the object language. -/
namespace F1PA.ZCode
open LTF.A.Model
open LTF.A.Model.Sequence (V tag)
open LaverReflection (T inc emptyZ succZ natZ addZ mulZ powZ)
noncomputable section
variable {M : Type} [Ops M] {n : Nat}

def eq (x y : M) := tag 0 [x,y]
def mem (x y : M) := tag 1 [x,y]
def neg (p : M) := tag 2 [p]
def imp (p q : M) := tag 3 [p,q]
def all (x p : M) := tag 4 [x,p]
def conj (p q : M) := neg (imp p (neg q))
def ex (x p : M) := neg (all x (neg p))

theorem v_eq (ρ : Fin n → M) (x y) : V ρ (LaverReflection.equal x y) = eq (V ρ x) (V ρ y) := rfl
theorem v_mem (ρ : Fin n → M) (x y) : V ρ (LaverReflection.member x y) = mem (V ρ x) (V ρ y) := rfl
theorem v_neg (ρ : Fin n → M) (p) : V ρ (LaverReflection.negS p) = neg (V ρ p) := rfl
theorem v_imp (ρ : Fin n → M) (p q) : V ρ (LaverReflection.impS p q) = imp (V ρ p) (V ρ q) := rfl
theorem v_all (ρ : Fin n → M) (x p) : V ρ (LaverReflection.allS x p) = all (V ρ x) (V ρ p) := rfl
theorem v_and (ρ : Fin n → M) (p q) : V ρ (LaverReflection.andS p q) = conj (V ρ p) (V ρ q) := rfl
theorem v_ex (ρ : Fin n → M) (x p) : V ρ (LaverReflection.exS x p) = ex (V ρ x) (V ρ p) := rfl

def atOne (x : M) (t : T → T) : M := V (ext x Fin.elim0) (t (LaverReflection.slot 0))
def empty (x : M) := atOne x (fun z => emptyZ z (inc z))
def succ (x : M) := atOne x (fun z => succZ (inc z) z (inc (inc z)))
def isNat (x : M) := atOne x (fun z => natZ z (inc z))
def guardNat (x : M) := atOne x (fun z => natZ z (inc (inc z)))
def op (r : T → T → T → T → T) (x : M) :=
  atOne x (fun z => r (inc z) (inc (inc z)) z (inc (inc (inc z))))

set_option maxHeartbeats 4000000
open LaverReflection (inductiveSet iterateZ functionOn onSet inSet ordered pairZ atZ eqZ memZ joinZ notZ allZ exZ ex₂ ex₃ orS iffS)
open LTF.A.Model.Sequence (v_inc v_top)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
theorem v_empty (ρ : Fin n → M) (z) : V ρ (emptyZ z (inc z)) = empty (V ρ z) := by
  simp only [atOne,empty,succ,isNat,guardNat,natZ,inductiveSet,emptyZ,succZ,onSet,inSet,
    eqZ,memZ,joinZ,notZ,allZ,exZ,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,v_all,v_and,v_inc,v_top]
theorem v_succ (ρ : Fin n → M) (z) : V ρ (succZ (inc z) z (inc (inc z))) = succ (V ρ z) := by
  simp only [atOne,empty,succ,isNat,guardNat,natZ,inductiveSet,emptyZ,succZ,onSet,inSet,
    eqZ,memZ,joinZ,notZ,allZ,exZ,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,v_all,v_and,v_inc,v_top]
theorem v_nat (ρ : Fin n → M) (z) : V ρ (natZ z (inc z)) = isNat (V ρ z) := by
  simp only [atOne,empty,succ,isNat,guardNat,natZ,inductiveSet,emptyZ,succZ,onSet,inSet,
    eqZ,memZ,joinZ,notZ,allZ,exZ,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,v_all,v_and,v_inc,v_top]
theorem v_guard (ρ : Fin n → M) (z) :
    V ρ (natZ z (inc (inc z))) = guardNat (V ρ z) := by
  simp only [atOne,empty,succ,isNat,guardNat,natZ,inductiveSet,emptyZ,succZ,onSet,inSet,
    eqZ,memZ,joinZ,notZ,allZ,exZ,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,v_all,v_and,v_inc,v_top]
theorem v_add (ρ : Fin n → M) (z) :
    V ρ (addZ (inc z) (inc (inc z)) z (inc (inc (inc z)))) = op addZ (V ρ z) := by
  simp only [op,atOne,powZ,mulZ,addZ,iterateZ,emptyZ,succZ,functionOn,onSet,inSet,ordered,
    pairZ,atZ,eqZ,memZ,joinZ,notZ,allZ,exZ,ex₂,ex₃,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,
    v_all,v_and,v_inc,v_top]
theorem v_mul (ρ : Fin n → M) (z) :
    V ρ (mulZ (inc z) (inc (inc z)) z (inc (inc (inc z)))) = op mulZ (V ρ z) := by
  simp only [op,atOne,powZ,mulZ,addZ,iterateZ,emptyZ,succZ,functionOn,onSet,inSet,ordered,
    pairZ,atZ,eqZ,memZ,joinZ,notZ,allZ,exZ,ex₂,ex₃,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,
    v_all,v_and,v_inc,v_top]
theorem v_pow (ρ : Fin n → M) (z) :
    V ρ (powZ (inc z) (inc (inc z)) z (inc (inc (inc z)))) = op powZ (V ρ z) := by
  simp only [op,atOne,powZ,mulZ,addZ,iterateZ,emptyZ,succZ,functionOn,onSet,inSet,ordered,
    pairZ,atZ,eqZ,memZ,joinZ,notZ,allZ,exZ,ex₂,ex₃,orS,iffS,v_eq,v_mem,v_neg,v_ex,v_imp,
    v_all,v_and,v_inc,v_top]

end
end F1PA.ZCode
