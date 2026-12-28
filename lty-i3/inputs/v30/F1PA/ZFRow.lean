import F1PA.Stable
import F1PA.Model
import LTF.Transfer.Finite

/-! The ZF rule has exactly seven fixed axioms, separation, replacement,
and the external positive-numeral scheme. No other branch is present. -/
namespace F1PA.ZF
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence (E V Prov Seen Read Good e_tape stack stable_slot stable_tag st_more
  st_nil e_or e_eq e_some e_and e_lt)
open LTF.B.FromTape.Source
open LTF.B.FromTape.Readers
open LaverReflection (N slot someF two someLt digit tape)
noncomputable section
variable {M : Type} [Ops M] {n : Nat}

def body (k : Kind) : M := closedCode (extra k (N 0) (N 1))
def sentence (k : Kind) (a : M) := exS (num 0) (andS a (body k))
def refs (P : M → Prop) : LTF.H.Prior M := fun i l => P (LTF.H.pack i l)

def syntaxRow (R : LTF.H.Prior M) (r : M) :=
  (∃ p h, r = LTF.H.pack 0 [p,h] ∧ WF R p h) ∨
  (∃ p x, r = LTF.H.pack 1 [p,x] ∧ Absent R p x) ∨
  (∃ p x y q, r = LTF.H.pack 2 [p,x,y,q] ∧ Replace R p x y q) ∨
  (∃ p h q, r = LTF.H.pack 3 [p,h,q] ∧ Closure R p h q) ∨
  (∃ m x p, r = LTF.H.pack 4 [m,x,p] ∧ Numeral R m x p)

def ax (k : Kind) (R : LTF.H.Prior M) (q : M) :=
  ∃ m a, lt (num 0) m ∧ R 4 [m,num 0,a] ∧ q = sentence k a

def derive (k : Kind) (R : LTF.H.Prior M) (q : M) :=
  (∃ h, R 0 [q,h]) ∧ (Logical R q ∨ LTF.B.FromTape.Source.ZF R q ∨ ax k R q ∨
    (∃ p, R 5 [p] ∧ R 5 [impS p q]) ∨ (∃ x p, R 5 [p] ∧ q = allS x p))

def step (k : Kind) (P : M → Prop) (r : M) :=
  syntaxRow (refs P) r ∨ ∃ q, r = LTF.H.pack 5 [q] ∧ derive k (refs P) q

abbrev Row (k : Kind) (i : Nat) (l : List M) := Prov (step k) (LTF.H.pack i l)
abbrev TheoremOf (k : Kind) (p : M) := Row k 5 [p]

theorem same_body (k : Kind) (e : Fin n → M) :
    V e (extra k (N 0) (N 1)) = body k := Fixed.stable k M e

theorem read_scheme (k : Kind) (e : Fin 8 → M) :
    E e (numeralScheme k references (slot 7)) ↔ ax k (prior e) (V e (slot 7)) := by
  simp only [numeralScheme,two,references,someLt,digit,e_some,e_and,e_eq,e_lt,
    v_ex,v_and,same_body]
  exact Iff.rfl

theorem read_derivation (k : Kind) (e : Fin 7 → M) :
    E e (derivationRow k references (slot 6)) ↔
      ∃ q, V e (slot 6) = LTF.H.pack 5 [q] ∧ derive k (prior e) q := by
  simp only [derivationRow,e_some,e_and,e_or,e_eq,read_logical,read_zf,read_scheme]
  simp only [two,references,someLt,digit,e_some,e_and,e_eq,e_lt]
  exact Iff.rfl

theorem read_step (k : Kind) (e : Fin 7 → M) :
    E e (rules k references (slot 6)) ↔
    step k (Seen (e 4) (e 2) (e 1)) (e 0) := by
  simp only [rules,e_or,read_wf,read_absent,read_replace,read_closure,read_numeral,
    read_derivation,step,syntaxRow,or_assoc]
  exact Iff.rfl

theorem tape_iff (k : Kind) (e : Fin 1 → M) {t : LaverReflection.T}
    (ht : Sequence.Stable 1 t) :
    E e (someF fun d => tape (rules k) d t) ↔ Prov (step k) (V e t) := by
  rw [e_tape e ht]
  constructor
  · rintro ⟨d,b,l,c,_,hb,hc,last,rows⟩
    refine ⟨b,l,c,⟨hb,hc,?_⟩,last⟩
    intro i hi
    obtain ⟨r,hr,s⟩ := rows i hi
    exact ⟨r,hr,(read_step k (stack (ext d e) b l c i r)).mp s⟩
  · rintro ⟨b,l,c,⟨hb,hc,rows⟩,last⟩
    let d := pair b (pair l c)
    refine ⟨d,b,l,c,rfl,hb,hc,last,?_⟩
    intro i hi
    obtain ⟨r,hr,s⟩ := rows i hi
    exact ⟨r,hr,(read_step k (stack (ext d e) b l c i r)).mpr s⟩

theorem defProv (k : Kind) : Definable (Prov (step k (M := M))) := by
  let p := (someF fun d => tape (rules k) d (slot 0)) 1
  have eq : (fun e : Fin 1 → M => Prov (step k) (e 0)) = (fun e => sat e p) :=
    funext fun e => propext (tape_iff k e (stable_slot (by decide : 0 < 1))).symm
  unfold Definable; rw [eq]
  exact Cutoff.dp_sat p (fun e : Fin 1 → M => e) (fun i => dt_var i)

theorem code_iff (k : Kind) (q : M) :
    (∃ d, sat (Internal.values q d) (Prf k)) ↔ TheoremOf k q := by
  let e := ext q Fin.elim0
  have h := tape_iff k e (t := LaverReflection.tag 5 [slot 0])
    (stable_tag 5 (st_more (stable_slot (by decide)) st_nil))
  exact (sat_ex e (Prf k)).symm.trans h

end
end F1PA.ZF
