import F1PA.Render

/-! Emit the precise rows for a bounded matrix. The term representing m
belongs to the ambient PA model and need not be a standard term. -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {M : Type} [Ops M] {n h : Nat}
open LaverReflection (T N inc exS andS impS negS allS equal member natZ
  addZ mulZ powZ finiteZ)
open LTF.A.Model.Sequence (Prov tag emit emitOne emitTwo V v_inc)
open ZCode (v_ex v_and v_eq v_mem v_neg v_imp v_all v_guard v_add v_mul v_pow)
open F1PA.Internal (fill fillTerm)

variable [IsPA M]
theorem false_line (h : Nat) :
    Prov Tr.rules (tag 1 [(num h : M),node 10 (num 0) (num 0),value (bot h)]) := by
  rw [value,bot,v_neg,v_all,v_eq,vN]
  exact emit Tr.mono (.inr (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))

theorem matrix_line (u : M) (p : Matrix n) (g : ok h p = true) : MatLine h u p := by
  induction p generalizing h with
  | eq p q =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := term_line u p h (Nat.le_refl h) x
    have b := term_line u q (h+1) (Nat.le_succ h) y
    unfold ValLine value at a b
    rw [numeral h] at b
    rw [MatLine,fill,value,mat,atom,v_ex,v_ex,v_and,v_and,v_eq,v_inc,vN]
    exact emitTwo Tr.mono a b (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩))
  | lt p q =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := term_line u p h (Nat.le_refl h) x
    have b := term_line u q (h+1) (Nat.le_succ h) y
    unfold ValLine value at a b
    rw [numeral h] at b
    rw [MatLine,fill,value,mat,atom,v_ex,v_ex,v_and,v_and,v_mem,v_inc,vN]
    exact emitTwo Tr.mono a b (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩))
  | both p q l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    rw [MatLine,fill,value,mat,v_and]
    exact emitTwo Tr.mono (l x) (r y) (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inr (.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))
  | either p q l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    have a : Prov Tr.rules (tag 1 [num h,node 8 (fill u h p) (node 10 (num 0) (num 0)),
        ZCode.imp (value (mat h p)) (value (bot h))]) :=
      emitTwo Tr.mono (l x) (false_line h) (.inr (.inl ⟨_,_,_,rfl,.inr
        ⟨_,_,_,_,.inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))
    rw [MatLine,fill,value,mat,v_imp,v_imp]
    exact emitTwo Tr.mono a (r y) (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))
  | some p q r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := term_line u p (h+1) (Nat.le_succ h) x
    have b := r (h:=h+1) y
    unfold ValLine at a
    unfold MatLine at b
    rw [numeral h] at a b
    rw [MatLine,fill,value,mat,quant,tailSome,v_ex,v_and,v_ex,v_and,v_guarded,v_inc,vN]
    exact emitTwo Tr.mono a b (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inr (.inr ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))
  | every p q r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := term_line u p (h+1) (Nat.le_succ h) x
    have b := r (h:=h+1) y
    unfold ValLine at a
    unfold MatLine at b
    rw [numeral h] at a b
    rw [MatLine,fill,value,mat,quant,tailAll,v_ex,v_and,v_all,v_imp,v_guarded,v_inc,vN]
    exact emitTwo Tr.mono a b (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))

def output (g : M) := ZCode.ex (num 0) (ZCode.conj (value nat0)
    (ZCode.ex (num 2) (ZCode.conj g (value rest))))

theorem result {u g : M} (t : Prov Tr.rules (tag 0 [num 1,u,num 2,g])) :
    sat (values (Internal.filled u interval) (output g)) Translation := by
  have d := matrix_line u inner inner_ok
  let f := ZCode.ex (num 2) (ZCode.conj g (value rest))
  have v : Prov Tr.rules (tag 1 [num 1,fill u 1 interval,f]) := by
    have a : fill u 1 interval = node 11 u (fill u 2 inner) := by rfl
    rw [a]
    unfold MatLine at d
    have e : (num 2 : M) = S (num 1) := numeral 1
    rw [e] at d t
    unfold f rest value
    rw [tailAll,v_all,v_imp,v_guarded,vN,e]
    exact emitTwo Tr.mono t d (.inr (.inl ⟨_,_,_,rfl,.inr
      ⟨_,_,_,_,.inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))
  have a : Prov Tr.rules (tag 2 [num 1,pair (num 0) (fill u 1 interval),f]) :=
    emitOne Tr.mono v (.inr (.inr ⟨_,_,_,rfl,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))
  have e : (value nat0 : M) = ZCode.isNat (num 0) := ZCode.v_nat empty (N 0)
  rw [output,e]
  apply (Tr.translate_iff ..).mpr
  refine emitOne Tr.mono a (.inr (.inr ⟨_,_,_,rfl,num 1,fill u 1 interval,rfl,
    .inr ⟨num 0,f,numeral 0,?_,rfl⟩⟩))
  rw [← numeral]

end
end F1PA.Span
