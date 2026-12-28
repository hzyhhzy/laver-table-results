import F1PA.Interval

/-! The actual layout used in the translation tape, also as a standard
closed template. Subterms can reuse the slots of disjoint subformulas. -/
namespace F1PA.Span
open LTF.A.Model
open Laver.Arith (Term Form Sub)
open F1PA.Internal (empty push values)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 310000
variable {M : Type} [Ops M] {n h : Nat}
open LaverReflection (T N inc exS andS impS negS allS equal member natZ
  addZ mulZ powZ finiteZ)

def index (h j : Nat) := h - (j+1)
def bin (z : Nat) (g l : T) (op : T → T → T → T → T) :=
  let t := N z
  exS (inc t) (exS (inc (inc t)) (andS g
    (andS l (op (inc t) (inc (inc t)) t (inc (inc (inc t)))))))
def tm (h : Nat) : Nat → Term n → T
  | z,.var j => equal (N z) (N (index h j.val))
  | z,.num k => finiteZ k (N z) (inc (N z))
  | z,.add t u => bin z (tm h (z+1) t) (tm h (z+2) u) addZ
  | z,.mul t u => bin z (tm h (z+1) t) (tm h (z+2) u) mulZ
  | z,.pow t u => bin z (tm h (z+1) t) (tm h (z+2) u) powZ

def atom (h : Nat) (g l : T) (op : T → T → T) :=
  exS (N h) (exS (inc (N h)) (andS g (andS l (op (N h) (inc (N h))))))
def guard (h : Nat) :=
  andS (natZ (N h) (inc (inc (N h)))) (member (N h) (inc (N h)))
def bot (h : Nat) := negS (allS (N h) (equal (N h) (N h)))
def tailAll (h : Nat) (p : T) := allS (N h) (impS (guard h) p)
def tailSome (h : Nat) (p : T) := exS (N h) (andS (guard h) p)
def quant (h : Nat) (g p : T) := exS (inc (N h)) (andS g p)
def mat : {n : Nat} → Nat → Matrix n → T
  | _,h,.eq t u => atom h (tm h h t) (tm h (h+1) u) equal
  | _,h,.lt t u => atom h (tm h h t) (tm h (h+1) u) member
  | _,h,.both p q => andS (mat h p) (mat h q)
  | _,h,.either p q => impS (impS (mat h p) (bot h)) (mat h q)
  | _,h,.some t p => quant h (tm h (h+1) t) (tailSome h (mat (h+1) p))
  | _,h,.every t p => quant h (tm h (h+1) t) (tailAll h (mat (h+1) p))

def rest := tailAll 1 (mat 2 inner)
def nat0 := natZ (N 0) (inc (N 0))
def shifted := exS (N 2) (andS (equal (N 0) (N 2)) (exS (N 0) (andS nat0 rest)))

open LTF.A.Model.Sequence (Prov tag emit emitOne emitTwo V v_inc)
open ZCode (v_ex v_and v_eq v_mem v_neg v_imp v_all v_guard v_add v_mul v_pow)
open F1PA.Internal (fill fillTerm)
def value (p : T) : M := V empty p
def ValLine (h z : Nat) (u : M) (t : Term n) :=
  Prov Tr.rules (tag 0 [num h,fillTerm u h t,num z,value (tm h z t)])
def MatLine (h : Nat) (u : M) (p : Matrix n) :=
  Prov Tr.rules (tag 1 [num h,fill u h p,value (mat h p)])

theorem vN (z : Nat) : V (empty (M:=M)) (N z) = num z := rfl
theorem v_bin (z : Nat) (g l : T) (op : T → T → T → T → T) (e : op = addZ ∨ op = mulZ ∨ op = powZ) :
    V (empty (M:=M)) (bin z g l op) =
    Tr.bin (num z) (value g) (value l) (ZCode.op op (num z)) := by
  rcases e with rfl|rfl|rfl <;>
    simp only [bin,v_ex,v_and,v_inc,v_add,v_mul,v_pow,vN,Tr.bin,value]
theorem v_guarded (h : Nat) : V (empty (M:=M)) (guard h) = Tr.guardF (num h) := by
  rw [guard,v_and,v_guard,v_mem,v_inc,vN]; rfl

variable [IsPA M]
theorem v_lit (h k : Nat) (z : T) (d : ¬ lt (value z : M) (num h)) :
    Prov Tr.rules (tag 0 [(num h : M),Internal.number k,value z,value (finiteZ k z (inc z))]) := by
  induction k generalizing z with
  | zero =>
    change Prov Tr.rules (tag 0 [(num h : M),Internal.z,value z,V empty (LaverReflection.emptyZ z (inc z))])
    rw [ZCode.v_empty]
    exact emit Tr.mono (.inl ⟨_,_,_,_,rfl,d,.inr (.inl ⟨rfl,rfl⟩)⟩)
  | succ k ih =>
    have p := ih (inc z) (Tr.up d)
    unfold value at p ⊢
    rw [finiteZ,LaverReflection.exZ,LaverReflection.joinZ,v_ex,v_and,ZCode.v_succ,v_inc]
    exact emitOne Tr.mono p (.inl ⟨_,_,_,_,rfl,d,.inr (.inr (.inl ⟨_,_,rfl,rfl,rfl⟩))⟩)

theorem term_line (u : M) (t : Term n) (z : Nat) (hz : h ≤ z) (g : okTerm h t = true) :
    ValLine h z u t := by
  induction t generalizing z with
  | var j =>
    have l := of_decide_eq_true g
    rw [ValLine,fillTerm,ite_eq_left l,value,tm,v_eq,vN,vN]
    refine emit Tr.mono (.inl ⟨_,_,_,_,rfl,?_,.inl ⟨_,_,rfl,?_,rfl⟩⟩)
    · intro e; exact Nat.not_lt.mpr hz (num_lt.mp e)
    · rw [← num_add,← numeral,show j.val + index h j.val + 1 = h by unfold index; omega]
  | num k =>
    exact v_lit h k (N z) (fun e => Nat.not_lt.mpr hz (num_lt.mp e))
  | add t r l q =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := l (z+1) (by omega) g₁
    have b := q (z+2) (by omega) g₂
    unfold ValLine value at *
    rw [numeral z] at a
    rw [numeral (z+1),numeral z] at b
    rw [fillTerm,tm,v_bin _ _ _ addZ (by simp)]
    refine emitTwo Tr.mono a b (.inl ⟨_,_,_,_,rfl,?_,.inr (.inr (.inr
      ⟨_,_,_,_,.inl rfl,.inr rfl,?_⟩))⟩)
    · exact fun e => Nat.not_lt.mpr hz (num_lt.mp e)
    exact .inl ⟨rfl,rfl⟩
  | mul t r l q =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := l (z+1) (by omega) g₁
    have b := q (z+2) (by omega) g₂
    unfold ValLine value at *
    rw [numeral z] at a
    rw [numeral (z+1),numeral z] at b
    rw [fillTerm,tm,v_bin _ _ _ mulZ (by simp)]
    refine emitTwo Tr.mono a b (.inl ⟨_,_,_,_,rfl,?_,.inr (.inr (.inr
      ⟨_,_,_,_,.inl rfl,.inr rfl,?_⟩))⟩)
    · exact fun e => Nat.not_lt.mpr hz (num_lt.mp e)
    exact .inr (.inl ⟨rfl,rfl⟩)
  | pow t r l q =>
    obtain ⟨g₁,g₂⟩ := Bool.and_eq_true _ _ |>.mp g
    have a := l (z+1) (by omega) g₁
    have b := q (z+2) (by omega) g₂
    unfold ValLine value at *
    rw [numeral z] at a
    rw [numeral (z+1),numeral z] at b
    rw [fillTerm,tm,v_bin _ _ _ powZ (by simp)]
    refine emitTwo Tr.mono a b (.inl ⟨_,_,_,_,rfl,?_,.inr (.inr (.inr
      ⟨_,_,_,_,.inl rfl,.inr rfl,?_⟩))⟩)
    · exact fun e => Nat.not_lt.mpr hz (num_lt.mp e)
    exact .inr (.inr ⟨rfl,rfl⟩)

end
end F1PA.Span
