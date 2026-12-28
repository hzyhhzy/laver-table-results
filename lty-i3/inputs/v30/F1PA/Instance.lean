import F1PA.InternalDecode
import LTF.A.SlotLaws

/-! Construction of parameter-substitution tapes for arbitrary elements of
a PA model. The code substituted for the last slot may be nonstandard. -/
namespace F1PA.Internal
open Laver.Arith (Term Form Proof PA)
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Rule close)
noncomputable section
variable {M : Type} [Ops M] {n : Nat}

def Written (x u : M) := Prov Rule (tag 1 [x,u])
def SubT (x : M) (h : Nat) (t u : M) :=
  Prov Rule (tag 2 [pair x (num 0),num h,t,u])
def SubP (x : M) (h : Nat) (p q : M) :=
  Prov Rule (tag 3 [pair x (num 0),num h,p,q])

def fillTerm (u : M) (h : Nat) : Term n → M
  | .var k => if k.val < h then node 0 (num k.val) (num 0) else u
  | .num i => number i
  | .add t r => node 3 (fillTerm u h t) (fillTerm u h r)
  | .mul t r => node 4 (fillTerm u h t) (fillTerm u h r)
  | .pow t r => node 5 (fillTerm u h t) (fillTerm u h r)

def fill (u : M) : {n : Nat} → Nat → Matrix n → M
  | _,h,.eq t r => node 6 (fillTerm u h t) (fillTerm u h r)
  | _,h,.lt t r => node 7 (fillTerm u h t) (fillTerm u h r)
  | _,h,.both p q => node 9 (fill u h p) (fill u h q)
  | _,h,.either p q => node 8 (node 8 (fill u h p) (node 10 (num 0) (num 0))) (fill u h q)
  | _,h,.some t p => node 12 (fillTerm u h t) (fill u (h+1) p)
  | _,h,.every t p => node 11 (fillTerm u h t) (fill u (h+1) p)

def filled (u : M) (p : Matrix 2) := pair (num 1) (fill u 1 p)
def named (x : M) := pair x (num 0)

theorem instance_iff (b a u : M) :
    sat (push (values b a) u) Instance ↔ Sequence.Instance b a u :=
  Sequence.e_inst (push (values b a) u) (Sequence.stable_slot (by decide : 0 < 3))
    (Sequence.stable_slot (by decide : 1 < 3)) (Sequence.stable_slot (by decide : 2 < 3))

theorem dt_pair {a b : Env M n → M} (l : DT a) (r : DT b) :
    DT (fun e => pair (a e) (b e)) :=
  dt_mul (dt_pow (dt_const _) l) (dt_add (dt_mul (dt_const _) r) (dt_const _))

theorem dt_tag2 (k : Nat) {a b : Env M n → M} (l : DT a) (r : DT b) :
    DT (fun e => tag k [a e,b e]) :=
  dt_pair (dt_const _) (dt_pair l (dt_pair r (dt_const _)))

theorem dt_tag4 (k : Nat) {a b c d : Env M n → M} (p : DT a) (q : DT b)
    (r : DT c) (s : DT d) : DT (fun e => tag k [a e,b e,c e,d e]) :=
  dt_pair (dt_const _) (dt_pair p (dt_pair q (dt_pair r (dt_pair s (dt_const _)))))

theorem written_def : Definable₂ (Written (M := M)) :=
  app₁ Sequence.prov_def (dt_tag2 1 (dt_var 0) (dt_var 1))

variable [IsPA M] {x u : M} {h : Nat}

theorem written_zero : Written (num 0 : M) z :=
  close _ (.inr (.inl ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩))

theorem Written.next (g : Written x u) : Written (S x) (suc u) :=
  close _ (.inr (.inl ⟨_,_,rfl,.inr ⟨x,u,rfl,rfl,g⟩⟩))

theorem written_total (x : M) : ∃ u, Written x u := by
  apply induction_on (P := fun x => ∃ u, Written x u) x
  · unfold Definable; apply dp_ex; exact app₂ written_def (dt_var 1) (dt_var 0)
  · exact ⟨z,written_zero⟩
  · rintro _ ⟨u,a⟩; exact ⟨_,a.next⟩

theorem sub_num (x : M) (h k : Nat) : SubT x h (number k) (number k) := by
  induction k with
  | zero => exact close _ (.inr (.inr (.inl ⟨_,_,_,_,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)))
  | succ k ih =>
    exact close _ (.inr (.inr (.inl ⟨_,_,_,_,rfl,
      .inr (.inr (.inl ⟨_,_,rfl,rfl,ih⟩))⟩)))

theorem sub_term (g : Written x u) (t : Term n) (hn : n = h+1) :
    SubT x h (code t) (fillTerm u h t) := by
  induction t with
  | var k =>
    apply close
    refine .inr (.inr (.inl ⟨_,_,_,_,rfl,.inl ⟨num k.val,rfl,?_⟩⟩))
    by_cases a : k.val < h
    · exact .inl ⟨num_lt.mpr a,by rw [fillTerm,ite_eq_left a]; rfl⟩
    · have e : k.val = h := by omega
      rw [fillTerm,ite_eq_right a]
      refine .inr ⟨num 0,x,by rw [e,add_zero],⟨num 0,?_⟩,g⟩
      exact close _ (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩)
  | num k => exact sub_num _ _ _
  | add t r a b | mul t r a b | pow t r a b =>
    apply close
    refine .inr (.inr (.inl ⟨_,_,_,_,rfl,.inr (.inr (.inr ⟨_,_,_,_,a,b,?_⟩))⟩))
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl⟩) | exact .inr (.inr ⟨rfl,rfl⟩)

theorem sub_imp {p q r s : M} (a : SubP x h p r) (b : SubP x h q s) :
    SubP x h (node 8 p q) (node 8 r s) :=
  close _ (.inr (.inr (.inr ⟨_,_,_,_,rfl,
    .inr ⟨_,_,_,_,.inr (.inl ⟨.inl ⟨rfl,rfl⟩,a,b⟩)⟩⟩)))

theorem sub_false (x : M) (h : Nat) :
    SubP x h (node 10 (num 0) (num 0)) (node 10 (num 0) (num 0)) :=
  close _ (.inr (.inr (.inr ⟨_,_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩)))

theorem sub_matrix (g : Written x u) (p : Matrix n) (hn : n = h+1) :
    SubP x h (matrix p) (fill u h p) := by
  induction p generalizing h with
  | eq t r | lt t r =>
    apply close
    refine .inr (.inr (.inr ⟨_,_,_,_,rfl,
      .inr ⟨_,_,_,_,.inl ⟨?_,sub_term g t hn,sub_term g r hn⟩⟩⟩))
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  | both p q a b =>
    exact close _ (.inr (.inr (.inr ⟨_,_,_,_,rfl,
      .inr ⟨_,_,_,_,.inr (.inl ⟨.inr ⟨rfl,rfl⟩,a hn,b hn⟩)⟩⟩)))
  | either p q a b => exact sub_imp (sub_imp (a hn) (sub_false _ _)) (b hn)
  | some t p ih | every t p ih =>
    have d := ih (h:=h+1) (congrArg Nat.succ hn)
    unfold SubP at d
    rw [numeral h] at d
    apply close
    refine .inr (.inr (.inr ⟨_,_,_,_,rfl,
      .inr ⟨_,_,_,_,.inr (.inr ⟨?_,sub_term g t hn,d⟩)⟩⟩))
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem fill_instance (p : Matrix 2) (g : Written x u) :
    sat (push (values (val empty (Matrix.quote1 p)) (named x)) (filled u p)) Instance := by
  rw [instance_iff,enc_block]
  exact ⟨_,_,_,rfl,rfl,sub_matrix g p rfl⟩

theorem legal_model (p : Matrix 2) (x : M) :
    sat (values (val empty (Matrix.quote1 p)) (named x)) Legal := by
  obtain ⟨u,g⟩ := written_total x
  exact (sat_ex ..).mpr ⟨_,fill_instance p g⟩

end
end F1PA.Internal

namespace F1PA
open Laver.Arith (Proof PA Form)
open LTF.A.Model
noncomputable section

theorem legal_quote (p : Matrix 2) :
    Proof [] (specialize2 Legal (Matrix.quote1 p).lift args) := by
  apply Internal.complete₁
  intro M _ _ x
  rw [Internal.specialization,Internal.val_push]
  exact Internal.legal_model p x

theorem calculation_legal : PA (.all (specialize2 Legal calculationCode.lift args)) :=
  .gen (legal_quote calculationMatrix)

end
end F1PA
