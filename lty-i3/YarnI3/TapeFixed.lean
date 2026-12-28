import YarnI3.TapeEquivalence

/-! Prove the seven fixed numerical axioms. The infinity line uses the opposite order of two conjuncts. -/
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

namespace Hilbert
open LTF.B.ZFHelpers
open scoped LTF.HUGE.Finite
variable {a b c d : Fm} {x y i j : Nat}

def emptyBody (i j : Nat) : Fm := all j (neg (mem j i))
def sucBody (i j k : Nat) : Fm := all k (iffF (mem k j) (orF (mem k i) (eq k i)))
def infinityBody (i j k l t : Nat) : Fm :=
  exF i (andF (exF j (andF (emptyBody j k) (mem j i)))
    (all j (imp (mem j i) (exF l (andF (sucBody j l t) (mem l i))))))
def infLine : Fm :=
  exF 0 (andF (exF 1 (andF (mem 1 0) (emptyBody 1 2)))
    (all 1 (imp (mem 1 0) (exF 2 (andF (mem 2 0) (sucBody 1 2 3))))))

theorem infProof : Der infLine := by
  have t : Eqv (infinityBody 6 4 7 5 7) (infinityBody 0 4 7 5 7) := by
    apply Eqv.existsBind <;> decide
  have u : Eqv (infinityBody 0 4 7 5 7) (infinityBody 0 1 7 5 7) := by
    apply Eqv.ex
    apply Eqv.both
    · apply Eqv.existsBind <;> decide
    apply Eqv.bind <;> decide
  have v : Eqv (infinityBody 0 1 7 5 7) (infinityBody 0 1 2 2 7) := by
    apply Eqv.ex
    apply Eqv.both
    · apply Eqv.ex
      apply Eqv.both _ (Eqv.refl _)
      apply Eqv.bind <;> decide
    apply Eqv.all
    apply Eqv.imp (Eqv.refl _)
    apply Eqv.existsBind <;> decide
  have w : Eqv (infinityBody 0 1 2 2 7) infLine := by
    apply Eqv.ex
    apply Eqv.both
    · apply Eqv.ex
      apply Eqv.commute
    apply Eqv.all
    apply Eqv.imp (Eqv.refl _)
    apply Eqv.ex
    refine (Eqv.commute _ _).trans ((Eqv.refl _).both ?_)
    apply Eqv.bind <;> decide
  exact (t.trans (u.trans (v.trans w))).f.mp (zax .infinity)

def foundationLine : Fm := all 0 (imp (neg (emptyBody 0 1))
  (exF 1 (andF (mem 1 0) (all 2 (imp (mem 2 1) (neg (mem 2 0)))))))

theorem foundationProof : Der foundationLine := by
  have e : Eqv ZAx.foundation.form foundationLine := by
    apply Eqv.all
    apply Eqv.imp _ (Eqv.refl _)
    apply Eqv.neg
    apply Eqv.bind <;> decide
  exact e.f.mp (zax .foundation)

theorem emptyProof : Der (exF 0 (emptyBody 0 1)) := by
  have e : Eqv ZAx.empty.form (exF 0 (emptyBody 0 1)) := by
    apply Eqv.ex
    apply Eqv.bind <;> decide
  exact e.f.mp (zax .empty)

open LTF.A.Model.Sequence (V)
open Plain

def read (p : T) := Plain.parse (V (Fin.elim0 : Fin 0 → Nat) p)
def idx (p : T) := V (Fin.elim0 : Fin 0 → Nat) p
theorem readAll (i p : T) : read (LaverReflection.allS i p) = all (idx i) (read p) :=
  parse_all _ _
theorem readImp (p q : T) : read (LaverReflection.impS p q) = imp (read p) (read q) :=
  parse_imp _ _
theorem readNeg (p : T) : read (LaverReflection.negS p) = neg (read p) :=
  parse_neg _
theorem readMem (i j : T) : read (LaverReflection.member i j) = mem (idx i) (idx j) :=
  parse_member _ _
theorem readEq (i j : T) : read (LaverReflection.equal i j) = eq (idx i) (idx j) :=
  parse_equal _ _

theorem fixed {q : Nat} (h : LTF.B.FromTape.Source.Fixed q) : Der (Plain.parse q) := by
  obtain ⟨z,t,rfl⟩ := h
  change Der (read (z (N 0)))
  simp only [LaverReflection.fixedZF,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [LaverReflection.all₂,LaverReflection.allZ,LaverReflection.exZ,
      LaverReflection.emptyZ,LaverReflection.pairZ,LaverReflection.onSet,LaverReflection.inSet,
      LaverReflection.subSet,LaverReflection.succZ,LaverReflection.inductiveSet,
      LaverReflection.joinZ,LaverReflection.eqZ,LaverReflection.memZ,LaverReflection.notZ,
      LaverReflection.iffS,LaverReflection.orS,LaverReflection.andS,LaverReflection.exS,
      readAll,readImp,readNeg,readMem,readEq]
  · exact zax .ext
  · exact emptyProof
  · exact zax .pair
  · exact zax .union
  · exact zax .power
  · exact infProof
  exact foundationProof

end Hilbert

end
end YarnI3
