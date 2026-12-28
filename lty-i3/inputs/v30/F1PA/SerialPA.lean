import F1PA.FiberMinimum

/-! Pure ZF proves the single implication from Seg(m) to the
nonexistence of a serial relation of states. This theorem can be applied
uniformly to external numeral instances in any model of PA. -/
namespace F1PA
open LaverReflection (T N exS andS)
noncomputable section
namespace Sets
open LTF.HUGE.Standard.Template
open LTF.HUGE.Standard (Proved completeness)

def serialBody := noSerialZ (N 0) (N 1)

def universal (t : T) :=
  LaverReflection.allS (N 0) (LaverReflection.impS (extra .seg (N 0) (N 1)) t)

theorem serial_derivation :
    ∃ A : LTF.B.Fm, A.code = StdN.val StdN.empty (universal serialBody 0) ∧ Proved A := by
  have v {X : Type} (r : X → X → Prop) (s : Nat → X) (m : X) :
      View r (N 1) (LTF.B.Fm.setAt s 0 m)
        (LaverReflection.joinZ LaverReflection.impS (extra .seg (N 0)) (noSerialZ (N 0)))
        (HasSeg r m → NoSerial r m) := by
    have h : Slot (N 1) (LTF.B.Fm.setAt s 0 m) (N 0) m := ⟨by decide,rfl⟩
    exact (view_HasSeg h).imp (view_NoSerial h)
  obtain ⟨A,c,_⟩ := v (fun _ _ : Unit => False) (fun _ => ()) ()
  refine ⟨.all 0 A,ixAll c,completeness ?_⟩
  intro X r U s m
  exact ((v r s m).atForm c).mpr (no_serial U m)

end Sets

namespace ZF
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (V Prov)
open LTF.B.FromTape.Source (closedCode allS impS)
open LaverReflection (tag inc slot)
open Laver.Arith (PA Form)
variable {M : Type} [Ops M] [IsPA M] {x a : M}

def guarded (a : M) (t : T) :=
  LTF.B.FromTape.Source.exS (num 0)
    (LTF.B.FromTape.Source.andS a (closedCode t))

def PureConsequence (t : T) :=
  ∃ A : LTF.B.Fm, A.code = StdN.val StdN.empty (Sets.universal t 0) ∧ LTF.HUGE.Standard.Proved A

theorem instance_of_pure {t : T} (g : PureConsequence t) (d : Name .seg (S x) (num 0) a) :
    TheoremOf .seg (guarded a t) := by
  obtain ⟨A,c,D⟩ := g
  have u := lift_pure (M:=M) .seg D
  have e : Ground.emb (M:=M) StdN.empty = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [c,← Ground.value,e] at u
  have H : TheoremOf .seg (allS (num 0 : M) (impS (body .seg) (closedCode t))) := by
    change TheoremOf .seg (V (Fin.elim0 : Fin 0 → M) (Sets.universal t)) at u
    rw [Sets.universal,LTF.B.FromTape.Readers.v_all,LTF.B.FromTape.Readers.v_imp] at u
    exact u
  let p : Formula M .seg := ⟨body .seg,formed_body .seg⟩
  let q : Formula M .seg := ⟨closedCode t,(of_imp (of_all (typed H))).2⟩
  let name : Formula M .seg := ⟨a,d.2⟩
  have arrow : Formula.Pr (p.imp q) := Formula.MP (Formula.univ (p.imp q) (num 0)) H
  have instanceArrow := Formula.under_ex (Formula.under_conj arrow name) (num 0)
  exact Formula.MP instanceArrow (use_name d)

def consequenceLine (t : T) : Form 1 :=
  let q : T := fun _ => .num (StdN.val StdN.empty (t 0))
  Form.ex ((hasRow .seg (tag 4 [inc (slot 0),N 0,slot 1] 2)).and
    (hasRow .seg (tag 5 [exS (N 0) (andS (slot 1) q)] 2)))

theorem consequence_pa {t : T} (g : PureConsequence t) :
    PA (.all (consequenceLine t)) := by
  apply completeness
  intro A _ _ x
  obtain ⟨a,d⟩ := (both_names .seg (S x)).1
  have h : TheoremOf .seg (guarded a t) := instance_of_pure g d
  change sat (Internal.push Internal.empty x) (consequenceLine t)
  rw [consequenceLine,sat_ex]
  refine ⟨a,?_⟩
  rw [sat_and,hasRow_iff,hasRow_iff]
  have e : (closedCode t : A) = num (StdN.val StdN.empty (t 0)) := by
    rw [← Ground.value]
    have eq : Ground.emb (M:=A) StdN.empty = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [eq]; rfl
  unfold guarded at h
  rw [e] at h
  exact ⟨d.1,h⟩

theorem no_serial_pa : PA (.all (consequenceLine Sets.serialBody)) :=
  consequence_pa Sets.serial_derivation

end ZF
end
end F1PA
