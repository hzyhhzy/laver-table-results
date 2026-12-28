import F1PA.Model
import F1PA.Semantics

/-! Upward absoluteness for a syntactically checked existential fragment.
Only the universal clauses need the initial-segment property of numerals.
This is not an unrestricted converse to soundness. -/
namespace F1PA.Ground
open LTF.A.Model
open Laver.Arith (Term Form Proof PA)
noncomputable section
variable {n : Nat} {M : Type} [Ops M] [IsPA M]

def old : Term (n+1) → Bool
  | .var i => decide (i ≠ 0)
  | .num _ => true
  | .add a b | .mul a b | .pow a b => old a && old b

def good : {n : Nat} → Form n → Bool
  | _,.eq _ _ => true
  | _,.lt _ _ => true
  | _,.neg (.eq _ _) => true
  | _,.neg (.lt _ _) => true
  | _,.neg (.imp p (.neg q)) => good p && good q
  | _,.neg (.all (.neg p)) => good p
  | _,.imp (.neg p) q => good p && good q
  | _,.all (.imp (.lt (.var i) t) p) => decide (i = 0) && old t && good p
  | _,_ => false

def emb (ρ : StdN.Env n) : Fin n → M := fun i => num (ρ i)

omit [IsPA M] in
theorem emb_ext (ρ : StdN.Env n) (x : Nat) :
    emb (M:=M) (StdN.push ρ x) = ext (num x) (emb ρ) := by
  funext i; cases i using Fin.cases <;> rfl

theorem value (ρ : StdN.Env n) (t : Term n) :
    val (emb (M:=M) ρ) t = num (StdN.val ρ t) := by
  induction t with
  | var | num => rfl
  | add _ _ l r => rw [val,StdN.val,l,r,num_add]
  | mul _ _ l r => rw [val,StdN.val,l,r,num_mul]
  | pow _ _ l r => rw [val,StdN.val,l,r,num_pow]

omit [IsPA M] in
theorem no_zero (t : Term (n+1)) (h : old t = true) (ρ : Fin n → M) (x y : M) :
    val (ext x ρ) t = val (ext y ρ) t := by
  induction t with
  | var i =>
    cases i using Fin.cases with
    | zero => simp [old] at h
    | succ i => rfl
  | num => rfl
  | add _ _ l r | mul _ _ l r | pow _ _ l r =>
    simp only [old,Bool.and_eq_true] at h
    rw [val,val,l h.1,r h.2]

theorem lift (p : Form n) (ρ : StdN.Env n) (h : good p = true) (d : StdN.sat ρ p) :
    sat (emb (M:=M) ρ) p := by
  induction p using good.induct with
  | case1 | case2 | case3 | case4 =>
    simp only [sat,value,num_inj,num_lt]
    exact d
  | case5 n p q l r =>
    simp only [good,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := (StdN.sat_and ρ p q).mp d
    exact (sat_and ..).mpr ⟨l ρ h.1 a,r ρ h.2 b⟩
  | case6 n p ih =>
    obtain ⟨x,hx⟩ := (StdN.sat_ex ρ p).mp d
    refine (sat_ex ..).mpr ⟨num x,?_⟩
    rw [← emb_ext]
    exact ih _ h hx
  | case7 n p q l r =>
    simp only [good,Bool.and_eq_true] at h
    by_cases a : StdN.sat ρ p
    · exact fun hn => False.elim (hn (l ρ h.1 a))
    · exact fun _ => r ρ h.2 (d a)
  | case8 n i t p ih =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,ot⟩,hp⟩ := h
    intro y hy
    have he (z : M) : val (ext z (emb ρ)) t = num (StdN.val (StdN.push ρ 0) t) := by
      rw [no_zero t ot _ z (num 0),← emb_ext,value]
    change lt y (val (ext y (emb ρ)) t) at hy
    rw [he] at hy
    obtain ⟨j,hj,rfl⟩ := lt_num_iff.mp hy
    rw [← emb_ext]
    apply ih _ hp
    apply d j
    change j < StdN.val (StdN.push ρ j) t
    apply (num_lt (M:=M)).mp
    rw [← value,emb_ext,he]
    exact num_lt.mpr hj
  | case9 n p a b c e f g i j =>
    simp only [good] at h
    contradiction

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem proof_good (k : Kind) : good (Prf k) = true := by rfl

theorem sentence {p : Form 0} (h : good p = true) (d : StdN.sat StdN.empty p) :
    PA p := by
  apply completeness
  intro A _ _
  have eq : emb (M:=A) StdN.empty = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [← eq]
  exact lift p _ h d

end
end F1PA.Ground
