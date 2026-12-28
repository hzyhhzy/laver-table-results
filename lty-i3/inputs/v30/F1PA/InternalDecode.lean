import F1PA.InternalEval
import F1PA.Bounded

/-! Soundness of all evaluation rows for externally specified finite syntax.
The indices, numeral values, environments and witnesses range over M. -/
namespace F1PA.Internal
open Laver.Arith (Term Form Sub Proof PA)
open LTF.A.Model
noncomputable section
variable {M : Type} [Ops M] [IsPA M] {B c l i a d t v : M} {n : Nat}

theorem Good.cut (h : Good B c l) (u : le i l) : Good B c i :=
  fun _ e => h _ (lt_of_lt_of_le e u)

theorem past.increase {k xs} (u : le i l) (g : past B c i k xs) : past B c l k xs := by
  obtain ⟨j,e,t⟩ := g
  exact ⟨j,lt_of_lt_of_le e u,t⟩

theorem prior_rule (h : Good B c l) {k xs} (g : past B c l k xs) :
    ∃ i, lt i l ∧ rule (past B c i) (tag k xs) := by
  obtain ⟨i,p,r⟩ := g
  obtain ⟨w,q,e⟩ := h i p
  rw [Sequence.Read.unique q r] at e
  exact ⟨i,p,e⟩

theorem prior_drop (h : Good B c l) (g : past B c l 0 [a,i,d]) :
    ∃ j, lt j l ∧ dropAt (past B c j) a i d := by
  obtain ⟨j,p,e⟩ := prior_rule h g
  refine ⟨j,p,?_⟩
  simpa [rule,tag,pair_eq,num_inj,and_assoc] using e

theorem prior_term (h : Good B c l) (g : past B c l 1 [a,t,v]) :
    ∃ j, lt j l ∧ termAt (past B c j) a t v := by
  obtain ⟨j,p,e⟩ := prior_rule h g
  refine ⟨j,p,?_⟩
  simpa [rule,tag,pair_eq,num_inj,and_assoc] using e

theorem prior_matrix (h : Good B c l) (g : past B c l 2 [a,t,v]) :
    ∃ j, lt j l ∧ matrixAt (past B c j) a t v := by
  obtain ⟨j,p,e⟩ := prior_rule h g
  refine ⟨j,p,?_⟩
  simpa [rule,tag,pair_eq,num_inj,and_assoc] using e

theorem prior_final (h : Good B c l) (g : past B c l 3 [a,d]) :
    ∃ j, lt j l ∧ finalAt (past B c j) a d := by
  obtain ⟨j,p,e⟩ := prior_rule h g
  refine ⟨j,p,?_⟩
  simpa [rule,tag,pair_eq,num_inj,and_assoc] using e

def listCode : {n : Nat} → Env M n → M
  | 0,_ => num 0
  | _+1,ρ => pair (ρ 0) (listCode (pop ρ))

omit [IsPA M] in
theorem list_push (ρ : Env M n) (x) : listCode (push ρ x) = pair x (listCode ρ) := rfl

theorem drop0 (h : Good B c l) (g : past B c l 0 [a,num 0,d]) : a = d := by
  obtain ⟨_,_,e⟩ := prior_drop h g
  rcases e with ⟨_,f⟩|⟨_,_,j,_,p,_⟩
  · exact f
  · exact (succ_ne_zero j p.symm).elim

theorem drop1 (h : Good B c l) (g : past B c l 0 [a,num 1,d]) : ∃ x, a = pair x d := by
  obtain ⟨j,p,e⟩ := prior_drop h g
  rcases e with ⟨a,_⟩|⟨x,y,k,rfl,u,f⟩
  · exact (zero_ne_one a.symm).elim
  · have : k = num 0 := succ_inj (u.symm.trans (numeral 0))
    subst k; rw [drop0 (h.cut (le_of_lt p)) f]; exact ⟨x,rfl⟩

theorem lookup (ρ : Env M n) (k : Fin n) (h : Good B c l)
    (g : past B c l 0 [listCode ρ,num k.val,pair v d]) : v = ρ k := by
  induction n generalizing d l with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero => exact (pair_eq.mp (drop0 h g)).1.symm
    | succ k =>
      obtain ⟨j,p,e⟩ := prior_drop h g
      rcases e with ⟨a,_⟩|⟨x,y,m,r,u,f⟩
      · exact (succ_ne_zero _ ((numeral k.val).symm.trans a)).elim
      · have a := (pair_eq.mp (show pair (ρ 0) (listCode (pop ρ)) = _ from r)).2
        have b : num k.val = m := succ_inj ((numeral k.val).symm.trans u)
        rw [← a,← b] at f
        exact ih (pop ρ) k (h.cut (le_of_lt p)) f

def number : Nat → M
  | 0 => z
  | n+1 => suc (number n)
def code : Term n → M
  | .var j => node 0 (num j.val) (num 0)
  | .num j => number j
  | .add x y => node 3 (code x) (code y)
  | .mul x y => node 4 (code x) (code y)
  | .pow x y => node 5 (code x) (code y)

theorem value_number (h : Good B c l) (g : past B c l 1 [a,number n,v]) : v = num n := by
  induction n generalizing l v with
  | zero =>
    obtain ⟨j,p,e⟩ := prior_term h g
    simpa [number,termAt,suc,z] using e
  | succ n ih =>
    obtain ⟨j,p,e⟩ := prior_term h g
    simp [number,termAt,suc,z] at e
    obtain ⟨t,q,rfl⟩ := e
    exact (congrArg S (ih (h.cut (le_of_lt p)) q)).trans (numeral n).symm

theorem term_correct (ρ : Env M n) (t : Term n) (h : Good B c l)
    (g : past B c l 1 [listCode ρ,code t,v]) : v = val ρ t := by
  induction t generalizing l v with
  | var k =>
    obtain ⟨j,p,e⟩ := prior_term h g
    simp [code,termAt,z,suc] at e
    obtain ⟨d,r⟩ := e
    exact lookup ρ k (h.cut (le_of_lt p)) r
  | num => exact value_number h g
  | add x y a b | mul x y a b | pow x y a b =>
    obtain ⟨j,p,e⟩ := prior_term h g
    simp [code,termAt,z,suc,and_assoc] at e
    obtain ⟨x',y',u,d,w,f,rfl,rfl,rfl⟩ := e
    have t := h.cut (le_of_lt p)
    rw [a t d,b t f]; rfl

def matrix : {n : Nat} → Matrix n → M
  | _,.eq a b => node 6 (code a) (code b)
  | _,.lt a b => node 7 (code a) (code b)
  | _,.both p q => node 9 (matrix p) (matrix q)
  | _,.either p q => node 8 (node 8 (matrix p) (node 10 (num 0) (num 0))) (matrix q)
  | _,.some t p => node 12 (code t) (matrix p)
  | _,.every t p => node 11 (code t) (matrix p)

theorem implication (h : Good B c l) {x y}
    (g : past B c l 2 [a,node 8 x y,v]) :
    ∃ u w, past B c l 2 [a,x,u] ∧ past B c l 2 [a,y,w] ∧ (v = num 1 ↔ (u = num 1 → w = num 1)) := by
  obtain ⟨j,p,e⟩ := prior_matrix h g
  simp [matrixAt,and_assoc] at e
  obtain ⟨x',y',u,d,w,f,rfl,rfl,b⟩ := e
  exact ⟨u,w,d.increase (le_of_lt p),f.increase (le_of_lt p),b.2⟩

theorem bottom (h : Good B c l) (g : past B c l 2 [a,node 10 (num 0) (num 0),v]) : v = num 0 := by
  obtain ⟨j,p,e⟩ := prior_matrix h g
  simpa [matrixAt] using e

theorem matrix_correct (ρ : Env M n) (t : Matrix n) (h : Good B c l)
    (g : past B c l 2 [listCode ρ,matrix t,v]) : v = num 1 ↔ sat ρ t.form := by
  induction t generalizing l v with
  | eq a b | lt a b =>
    obtain ⟨j,p,e⟩ := prior_matrix h g
    simp [matrix,matrixAt,and_assoc] at e
    obtain ⟨x,y,u,d,w,f,rfl,rfl,r⟩ := e
    have q := h.cut (le_of_lt p)
    rw [term_correct ρ a q d,term_correct ρ b q f] at r
    exact r.2
  | both a b ha hb =>
    obtain ⟨j,p,e⟩ := prior_matrix h g
    simp [matrix,matrixAt,and_assoc] at e
    obtain ⟨x,y,u,d,w,f,rfl,rfl,r⟩ := e
    have q := h.cut (le_of_lt p)
    rw [Matrix.form,sat_and,← ha _ q d,← hb _ q f]; exact r.2
  | either a b ha hb =>
    obtain ⟨u,w,d,f,r⟩ := implication (x := node 8 (matrix a) (node 10 (num 0) (num 0)))
      (y := matrix b) h g
    obtain ⟨i,j,a',b',s⟩ := implication h d
    rw [bottom h b',ha _ h a'] at s
    rw [r,s,hb _ h f]
    simp [Matrix.form,sat,num_inj]
  | some t p ih | every t p ih =>
    obtain ⟨j,u,e⟩ := prior_matrix h g
    simp [matrix,matrixAt,and_assoc] at e
    obtain ⟨r,q,k,d,f,rfl,rfl,w⟩ := e
    have z := h.cut (le_of_lt u)
    have k' := term_correct ρ t z d
    subst k
    have eq (x) (lt : LTF.A.Model.lt x (val ρ t)) :
        past B c j 2 [pair x (listCode ρ),matrix p,num 1] ↔ sat (push ρ x) p.form := by
      constructor
      · exact fun g => (ih (push ρ x) z g).mp rfl
      · intro b
        rcases f x lt with y|n
        · exact y
        · exact False.elim (zero_ne_one ((ih (push ρ x) z n).mpr b))
    rw [w.2,Matrix.form]
    first
    | rw [sat_ex]; apply exists_congr; intro x
      rw [sat_and,sat,val_push]
      exact and_congr_right (eq x)
    | rw [every_iff]; exact forall_congr' (fun x => imp_congr_ctx Iff.rfl (eq x))

omit [IsPA M] in
theorem enc_num (k : Nat) : val (empty (M:=M)) (Matrix.numeral k 0) = number k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change suc (val (empty (M:=M)) (Matrix.numeral k 0)) = _
    rw [ih]; rfl

omit [IsPA M] in
theorem enc_term (t : Term n) : val (empty (M:=M)) (Matrix.term t 0) = code t := by
  induction t with
  | var => rfl
  | num k => exact enc_num k
  | add x y a b | mul x y a b | pow x y a b =>
    simp only [Matrix.term,LaverReflection.node,LaverReflection.cons,LaverReflection.N,
      LaverReflection.power,LaverReflection.inc,LaverReflection.plus,LaverReflection.times,val,a,b]
    rfl

omit [IsPA M] in
theorem enc_matrix (p : Matrix n) : val (empty (M:=M)) (Matrix.encode p 0) = matrix p := by
  induction p with
  | eq | lt =>
    simp only [Matrix.encode,LaverReflection.node,LaverReflection.cons,LaverReflection.N,
      LaverReflection.power,LaverReflection.inc,LaverReflection.plus,LaverReflection.times,val,enc_term]
    rfl
  | both _ _ a b | either _ _ a b =>
    simp only [Matrix.encode,LaverReflection.node,LaverReflection.cons,LaverReflection.N,
      LaverReflection.power,LaverReflection.inc,LaverReflection.plus,LaverReflection.times,val,a,b]
    rfl
  | some _ _ a | every _ _ a =>
    simp only [Matrix.encode,LaverReflection.node,LaverReflection.cons,LaverReflection.N,
      LaverReflection.power,LaverReflection.inc,LaverReflection.plus,LaverReflection.times,val,enc_term,a]
    rfl

omit [IsPA M] in
theorem enc_block (p : Matrix 2) : val (empty (M:=M)) (Matrix.quote1 p) = pair (num 1) (matrix p) := by
  change pair (num 1) (val (empty (M:=M)) (p.encode 0)) = _
  rw [enc_matrix]

/-- Decode any one-witness block with one named parameter. -/
theorem decode_block (p : Matrix 2) (x : M)
    (h : sat (values (val (empty (M:=M)) (Matrix.quote1 p)) (pair x (num 0))) Eval) :
    sat (push empty x) (.ex p.form) := by
  rw [enc_block p] at h
  obtain ⟨B,c,l,t,g⟩ := unpack _ _ h
  obtain ⟨j,r,k,q,s,u,d,w⟩ := prior_final t g
  obtain ⟨rfl,rfl⟩ := pair_eq.mp u
  have a := t.cut (le_of_lt r)
  obtain ⟨y,rfl⟩ := drop1 a d
  exact (sat_ex ..).mpr ⟨y,(matrix_correct (values x y) p a w).mp rfl⟩

omit [IsPA M] in
theorem specialization (p : Form 2) (b a : Term 1) (x : M) :
    sat (push empty x) (specialize2 p b a) ↔
      sat (values (val (push empty x) b) (val (push empty x) a)) p := by
  rw [specialize2,sat_inst,sat_sub,sat_sub]
  have e : (fun i => val (fun i =>
      val (push (push empty x) (val (push empty x) a)) ((Sub.plug b).up i))
        ((Sub.shift 0).up.up i)) =
      values (val (push empty x) b) (val (push empty x) a) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact val_push _ _ _
      | succ i => exact Fin.elim0 i
  change sat (fun i => val (fun i => val (push (push empty x) (val (push empty x) a)) ((Sub.plug b).up i)) ((Sub.shift 0).up.up i)) p ↔ _
  rw [e]

theorem decode_model (x : M) :
    sat (push empty x) ((specialize2 Eval calculationCode.lift args).imp certificate) := by
  rw [sat,specialization,val_push]
  exact decode_block calculationMatrix x

end
end F1PA.Internal

namespace F1PA
open Laver.Arith (Proof PA Form)
noncomputable section

/-- An object-level proof in PA, with a free input variable. -/
theorem proof_decoded : decoded :=
  Internal.complete₁ (p := (specialize2 Eval calculationCode.lift args).imp certificate)
    (fun _ _ _ x => Internal.decode_model x)

theorem read_certificate :
    Proof [] ((specialize2 Eval calculationCode.lift args).imp Halt) :=
  compose proof_decoded forget_bound

theorem from_three (e : Refute .cone) (t : PA ProofTranslation) (g : generated) :
    Target := reduced e t g proof_decoded

theorem from_two (e : Refute .seg) (g : generated) :
    Target := direct e (concreteRun g proof_decoded)

end
end F1PA
