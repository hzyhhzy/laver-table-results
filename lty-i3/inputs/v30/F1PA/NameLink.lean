import F1PA.MoveNumber

/-! The induction producing the two numeral tapes and the proof relating
their respective formulas is internal to PA. -/
namespace F1PA.ZF
open LTF.A.Model
open LTF.B.FromTape.Source
open Formula
noncomputable section
set_option maxHeartbeats 1100000
variable {M : Type} [Ops M] {k : Kind} {x y i j u v p q r t z : M}
local infixr:40 " ⇒ " => Formula.imp

open LTF.A.Model.Sequence (tag Prov emit emitOne)
open F1PA.Internal (dt_tag2 dt_tag4 Written)
open Reading (dt_tag3)
variable {n : Nat} {a b : (Fin n → M) → M}

theorem dt_one (j : Nat) (d : DT a) : DT (fun e => tag j [a e]) :=
  dt_pair (dt_const _) (dt_pair d (dt_const _))

def Link (x i z : M) := ∃ a u g,
  Name .seg x i a ∧ onlyAt .seg i a ∧ Written x u ∧
  Prov Tr.rules (tag 0 [num 1,u,z,g]) ∧ Formed .seg g ∧ onlyAt .seg z g ∧
  TheoremOf .seg (impS a (impS (equal i z) g))

def Wide (x i : M) := ∀ z, ¬ lt z (num 2) → Link x i z

theorem only_def (k : Kind) : Definable₂ (onlyAt (M:=M) k) := by
  unfold Definable₂ onlyAt
  apply dp_all
  exact dp_imp (dp_not (dp_eq (dt_var 1) (dt_var 0)))
    (app₁ (defProv k) (dt_tag2 1 (dt_var 2) (dt_var 0)))

theorem wide_def (i : M) : Definable (fun x => Wide x i) := by
  unfold Definable Wide Link Name Formed
  apply dp_all
  apply dp_imp (dp_not (dp_lt (dt_var 0) (dt_const _)))
  apply dp_ex; apply dp_ex; apply dp_ex
  apply dp_and
  · apply dp_and
    · exact app₁ (defProv .seg) (dt_tag3 4 (dt_var 4) (dt_const i) (dt_var 2))
    apply dp_ex
    exact app₁ (defProv .seg) (dt_tag2 0 (dt_var 3) (dt_var 0))
  apply dp_and (app₂ (only_def .seg) (dt_const _) (dt_var 2))
  apply dp_and (app₂ Internal.written_def (dt_var 4) (dt_var 1))
  apply dp_and (app₁ Tr.prov_def (dt_tag4 0 (dt_const _) (dt_var 1) (dt_var 3) (dt_var 0)))
  apply dp_and
  · apply dp_ex; exact app₁ (defProv .seg) (dt_tag2 0 (dt_var 1) (dt_var 0))
  apply dp_and (app₂ (only_def .seg) (dt_var 3) (dt_var 0))
  unfold TheoremOf Row
  exact app₁ (defProv .seg) (dt_one 5 (dt_tag2 3 (dt_var 2)
    (dt_tag2 3 (dt_tag2 0 (dt_const _) (dt_var 3)) (dt_var 0))))

variable [IsPA M]
theorem one_lower (gz : le (num 2) z) : ¬ lt z (num 1) :=
  not_lt_of_le (le_trans (le_of_lt (num_lt.mpr (by decide : 1 < 2))) gz)

theorem wide_zero (hi : lt i (num 2)) : Wide (num 0) i := by
  intro z h
  have g := le_of_not_lt h
  refine ⟨_,Internal.z,ZCode.empty z,name_zero .seg hi,only_empty _ _ _,Internal.written_zero,
    emit Tr.mono (.inl ⟨_,_,_,_,rfl,one_lower g,.inr (.inl ⟨rfl,rfl⟩)⟩),
    (blank .seg z (S z)).wf,only_empty _ _ _,move_zero _ hi g⟩

theorem raise_link {A B : Formula M .seg} (hi : lt i (num 2)) (hj : lt j (num 2))
    (ne : i ≠ j) (gz : le (num 2) z)
    (fa : onlyAt .seg j A.code) (fb : onlyAt .seg (S z) B.code)
    (d : Pr (A ⇒ eqn .seg j (S z) ⇒ B)) :
    Pr (ex j (conj A (nextAt .seg j i (num 2))) ⇒ eqn .seg i z ⇒
      ex (S z) (conj B (nextAt .seg (S z) z (S (S z))))) := by
  let l := conj A (nextAt .seg j i (num 2))
  let e := eqn Kind.seg i z
  let c := conj B (nextAt .seg (S z) z (S (S z)))
  let r := ex (S z) c
  have fr : onlyAt .seg z r.code := only_succ fb z (S (S z))
  have ji := small_big hj gz
  have jn := small_big hj (big_step gz)
  have it := small_big hi (big_step gz)
  have fl : Fresh .seg (S z) l.code := (fa _ jn).both (fresh_succ jn it)
  have fe : Fresh .seg (S z) e.code := Fresh.eq it (different (lt_succ_self _))
  have h : Pr (conj l e ⇒ r) := by
    apply with_eq (i:=j) (j:=S z) _ (fl.both fe) (Fresh.binder _ _ _) jn
    apply Local.close; apply Local.discharge; apply Local.discharge
    have eq := Local.first (eqn .seg j (S z)) [conj l e]
    have allh := (Local.first (conj l e) []).add (eqn .seg j (S z))
    have f := Local.mp (.mp (.known d) allh.left.left) eq
    have g := Local.mp (.mp (.mp (.known (move_next .seg hi hj ne gz)) allh.left.right) allh.right) eq
    exact .mp (.known (introEx c (S z))) (Local.pair f g)
  apply elimEx _ ((Fresh.eq ne ji.symm).imp (fr j ji.symm))
  apply Local.close; apply Local.discharge; apply Local.discharge
  exact .mp (.known h) (.pair ((Local.first _ _).add _) (.first _ _))

theorem wide_next (h : Wide x j) (hi : lt i (num 2)) (hj : lt j (num 2))
    (ne : i ≠ j) (sum : add i j = num 1) : Wide (S x) i := by
  intro z hz
  have gz := le_of_not_lt hz
  obtain ⟨a,u,g,na,fa,w,tr,fg,f,d⟩ := h (S z) (not_lt_of_le (big_step gz))
  let A : Formula M .seg := ⟨_,na.2⟩
  let B : Formula M .seg := ⟨_,fg⟩
  let C := ex (S z) (conj B (nextAt .seg (S z) z (S (S z))))
  refine ⟨_,_,C.code,na.succ hi sum,only_succ fa _ _,w.next,?_,C.wf,only_succ f _ _,
    raise_link (A:=A) (B:=B) hi hj ne gz fa f d⟩
  exact emitOne Tr.mono tr (.inl ⟨_,_,_,_,rfl,one_lower gz,
    .inr (.inr (.inl ⟨u,g,rfl,rfl,rfl⟩))⟩)

theorem link (x : M) : Link x (num 0) (num 2) := by
  have a := zero_lt_two (M:=M)
  have b : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  have ne := different (zero_lt_one (M:=M))
  have h : Wide x (num 0) ∧ Wide x (num 1) := by
    apply induction_on (P:=fun t => Wide t (num 0) ∧ Wide t (num 1)) x (dp_and (wide_def (num 0 : M)) (wide_def (num 1 : M)))
    · exact ⟨wide_zero a,wide_zero b⟩
    · rintro i ⟨d,f⟩
      exact ⟨wide_next f a b ne (zero_add _),wide_next d b a ne.symm (add_zero _)⟩
  exact h.1 _ (lt_irrefl _)

end
end F1PA.ZF
