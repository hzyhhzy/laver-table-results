import Hub.CodeLogicRowEquality
import Hub.CodeSetExtractInput
import Hub.CodeUnionAgreement
import Hub.CodeNumeralMove
import Hub.CodeEquationForward
import Hub.CodeRowTheory
import Hub.CodeChainActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizePacket
section



/-! # Opening the unpaired fields and using the screening hypothesis -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Quantified (separate)

def triple (a b c : HF.Formula n) := andF a (andF b c)

def fields : HF.Formula 17 :=
  triple
    (triple (VonNeumannArithmetic.number 6) (VonNeumannArithmetic.number 5)
      (VonNeumannArithmetic.number 4))
    (triple (shape 11 6 5 4) (numeralF 3 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (VonNeumannArithmetic.number 0))

def packet : HF.Formula 10 := bindSlots 7 fields
def whereAt (Ξ : List (HF.Formula 5)) := inside (opened Ξ) 7 fields
def site : Fin 6 → Fin 17 := up 7 ∘ placement

theorem fieldsDepth : depth fields ≤ 950 := by decide +kernel

private theorem project {a b c : HF.Formula n}
    (z : D Γ (triple a b c) d) (low : depth (triple a b c) ≤ 950) :
    D Γ a (d+48) ∧ D Γ b (d+48) ∧ D Γ c (d+48) := by
  obtain ⟨u,v,i⟩ := separate z low
  obtain ⟨x,y,_⟩ := separate v i
  exact ⟨u.enlarge le_rfl (by omega),x,y⟩

private theorem sizes {a b c : HF.Formula n} (low : depth (triple a b c) ≤ 950) :
    depth a ≤ 950 ∧ depth b ≤ 950 ∧ depth c ≤ 950 := by
  simp only [triple,depth_and] at low
  omega

structure Numbers (Δ : List (HF.Formula 17)) : Prop where
  header : D Δ (VonNeumannArithmetic.number 6) 96
  tag : D Δ (VonNeumannArithmetic.number 5) 96
  payload : D Δ (VonNeumannArithmetic.number 4) 96
  node : D Δ (shape 11 6 5 4) 96
  base : D Δ (numeralF 3 28) 96
  ab : D Δ (successor 3 2) 96
  bc : D Δ (successor 2 1) 96
  cu : D Δ (successor 1 0) 96
  last : D Δ (VonNeumannArithmetic.number 0) 96

theorem numbers (Ξ : List (HF.Formula 5)) : Numbers (whereAt Ξ) := by
  have h := topField (opened Ξ) 7 fields
  obtain ⟨a,b,c⟩ := project h fieldsDepth
  obtain ⟨ha,hb,hc⟩ := sizes fieldsDepth
  obtain ⟨u,v,w⟩ := project a ha
  obtain ⟨i,j,k⟩ := project b hb
  obtain ⟨l,m,t⟩ := project c hc
  exact ⟨u,v,w,i,j,k,l,m,t⟩

theorem Numbers.bound {Δ : List (HF.Formula 17)} (a : Numbers Δ) :
    D Δ (numeralF 0 31) 204 := by
  have x := nextNumeral (by decide) a.base a.ab
  have y := nextNumeral (by decide) x (a.bc.enlarge le_rfl (by decide))
  exact nextNumeral (k:=30) (by decide) y (a.cu.enlarge le_rfl (by decide))

theorem anchor (Ξ : List (HF.Formula 5)) : Anchor (whereAt Ξ) site 9 8 7 96 := by
  have a := Row.details Ξ
  have b : Anchor (opened Ξ) placement 2 1 0 96 := ⟨a.table,a.key,a.assigned⟩
  exact b.map (into (opened Ξ) 7 fields)

def rejectAt (i : Fin n) := rename (fun _ => i) (Line.searchF MatrixEval.reject)

private theorem denyClause (i : Fin n) (u v : HF.Formula 1)
    (a : D Γ (rename (fun _ => i) (andF u (.imp v .bot))) 0)
    (b : depth (andF u (.imp v .bot)) ≤ 2^245) :
    D Γ ((rename (fun _ => i) v).imp .bot) 24 := by
  have small : price (rename (fun _ => i) (andF u (.imp v .bot))) ≤ cap := by
    rw [price,depth_rename,cap]
    omega
  rw [Line.rename_and] at a small
  exact a.right small

private theorem deny (a : Children.Frame Γ s) : D Γ ((rejectAt (s 1)).imp .bot) 24 :=
  denyClause (s 1) (VonNeumannArithmetic.number 0) (Line.searchF MatrixEval.reject)
    a.checked Line.acceptable_depth245

theorem noReject (Ξ : List (HF.Formula 5)) :
    D (whereAt Ξ) ((rejectAt 12).imp .bot) 24 := by
  have f : Children.Frame (whereAt Ξ) site := (Row.frame Ξ).map (into (opened Ξ) 7 fields)
  have t := deny f
  rw [show site 1 = 12 from rfl] at t
  exact t

def overflow : HF.Formula 17 :=
  (numeralF 0 31).imp ((HF.Formula.mem 0 5).imp (rejectAt 12))

theorem notLarge {Ξ : List (HF.Formula 5)} (h : D (whereAt Ξ) overflow d) :
    D (.mem 0 5 :: whereAt Ξ) .bot (max d 204 + 3) := by
  have f := ap h (numbers Ξ).bound
  have t := ap (Quantified.push (.mem 0 5) f) (ax List.mem_cons_self)
  exact (ap (Quantified.push (.mem 0 5) (noReject Ξ)) t).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizePacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeCases
section



/-! # Injecting the three reconstructed branches into the original row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def move (p : HF.Formula 10) : HF.Formula 17 := rename (up 7) p
def mpCase := Children.appCase placement 3 2
def genCase := Children.genCase placement 3 2
def shiftCase := Children.shiftCase placement 3 2
end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeRow
section


/-! # Deriving the rule classification from arithmetic and child data -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

abbrev budget := H-4096

/-- These inputs are separate from the initial-line and propagation rules.
The three unary tags use the change-of-assignment route. -/
structure Inputs (Ξ : List (HF.Formula 5)) : Prop where
  unpack : D (opened Ξ) packet budget
  order : D (whereAt Ξ) (comparison 17) budget
  self : D (whereAt Ξ) (Quantified.reflexive 17) budget
  reject : D (whereAt Ξ) overflow budget
  mp : D (.eq 5 3 :: whereAt Ξ) (twoChildren site 10 9 7) budget
  generalize : D (.eq 5 2 :: whereAt Ξ) (oneChild site 10 9 8 7) budget
  weaken : D (.eq 5 1 :: whereAt Ξ) (oneChild site 10 9 8 7) budget
  substitute : D (.eq 5 0 :: whereAt Ξ) (oneChild site 10 9 8 7) budget

variable {Ξ : List (HF.Formula 5)}

private theorem added (Ξ : List (HF.Formula 5)) (q : HF.Formula 17) :
    Anchor (q :: whereAt Ξ) site 9 8 7 budget := by
  have x := (anchor Ξ).grow (show 96 ≤ budget by decide)
  exact ⟨Quantified.push q x.table,Quantified.push q x.key,Quantified.push q x.assigned⟩

end Row.Recognize

namespace Row
open Children (D)

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalMove
section


/-! # Transporting numerical tags by equality of sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_num from Hub.ClassCost

def sameMembers (x y z : Fin n) : HF.Formula n :=
  andF ((HF.Formula.mem z x).imp (.mem z y)) ((HF.Formula.mem z y).imp (.mem z x))

def membershipLaw (n : Nat) : HF.Formula n :=
  .all (.all ((HF.Formula.eq 1 0).imp (.all (sameMembers 2 1 0))))

theorem numeralSize {i : Nat} (hi : i ≤ 30) (x : Fin n) :
    depth (numeralF x i) ≤ 800 := by
  have b : ∀ k : Fin 31, depth (numeralF (0 : Fin 1) k) ≤ 800 := by decide +kernel
  have c := depth_rename (fun _ : Fin 1 => x) (numeralF 0 i)
  rw [Line.rename_num] at c
  exact c.le.trans (b ⟨i,by omega⟩)

variable {x y : Fin n}

private theorem same (law : D Γ (membershipLaw n) d) (h : D Γ (.eq x y) d) (z : Fin n) :
    D Γ (sameMembers x y z) (d+7) := by
  have a : D Γ ((HF.Formula.eq x y).imp (.all (sameMembers x.succ y.succ 0))) (d+4) :=
    ((law.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact ((ap a h).allE z).enlarge (of_decide_eq_true rfl) (by omega)

private theorem composeSmall (hp : depth p ≤ 32) (hr : depth r ≤ 32)
    (a : D Γ (p.imp q) d) (b : D Γ (q.imp r) e) : D Γ (p.imp r) (max d e+4) := by
  have u := ap (Quantified.push p a) (ax List.mem_cons_self)
  exact (close (hp.trans (by decide)) (hr.trans (by decide))
    (ap (Quantified.push p b) u)).enlarge le_rfl (by omega)

private theorem moveEmpty (law : D Γ (membershipLaw n) d) (h : D Γ (.eq x y) d)
    (a : D Γ (empty y) d) : D Γ (empty x) (d+64) := by
  let Δ := Γ.map (rename Fin.succ)
  have f : D Δ (sameMembers x.succ y.succ 0) (d+7) :=
    same (law.subst Fin.succ) (x:=x.succ) (y:=y.succ) (h.subst Fin.succ) 0
  have b : D Δ ((HF.Formula.mem 0 y.succ).imp .bot) (d+2) :=
    ((a.subst Fin.succ).allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have c := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (f.left (of_decide_eq_true rfl)) b
  exact (c.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) (by omega)

private theorem moveSuccessor {u : Fin n} (law : D Γ (membershipLaw n) d)
    (h : D Γ (.eq x y) d) (a : D Γ (successor u y) d) : D Γ (successor u x) (d+64) := by
  let Δ := Γ.map (rename Fin.succ)
  let Q := orF (.mem 0 u.succ) (.eq 0 u.succ)
  let Y := HF.Formula.mem 0 y.succ
  have f : D Δ (sameMembers x.succ y.succ 0) (d+7) :=
    same (law.subst Fin.succ) (x:=x.succ) (y:=y.succ) (h.subst Fin.succ) 0
  have b : D Δ (andF (Y.imp Q) (Q.imp Y)) (d+2) :=
    ((a.subst Fin.succ).allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have l := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (f.left (of_decide_eq_true rfl)) (b.left (of_decide_eq_true rfl))
  have r := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (b.right (of_decide_eq_true rfl)) (f.right (of_decide_eq_true rfl))
  exact ((l.andI r (of_decide_eq_true rfl)).allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) (by omega)

/-- Only the outside of a numerical witness needs to change. -/
theorem moveNumber {i : Nat} (hi : i ≤ 30) (law : D Γ (membershipLaw n) d)
    (h : D Γ (.eq x y) d) (a : D Γ (numeralF y i) d) :
    D Γ (numeralF x i) (d+180) := by
  cases i with
  | zero =>
    rw [numeralF] at a ⊢
    exact (moveEmpty law h a).enlarge le_rfl (by omega)
  | succ i =>
    have l := numeralSize hi y
    have r := numeralSize hi x
    rw [numeralF] at a l r ⊢
    refine (a.exE (q:=ex (andF (numeralF 0 i) (successor 0 x.succ))) (e:=d+124)
      ?_ (safe (l.trans (by decide))) (safe (r.trans (by decide)))).enlarge le_rfl (by omega)
    let P := andF (numeralF 0 i) (successor 0 y.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have z : D Δ P 0 := ax List.mem_cons_self
    rw [depth_ex] at l
    have bp : price P ≤ cap := room (by unfold P; omega)
    have e : D Δ (membershipLaw (n+1)) (d+24) :=
      (Quantified.push P (law.subst Fin.succ)).enlarge le_rfl (by omega)
    have g : D Δ (.eq x.succ y.succ) (d+24) :=
      (Quantified.push P (h.subst Fin.succ)).enlarge le_rfl (by omega)
    have t := moveSuccessor e g ((z.right bp).enlarge le_rfl (by omega))
    refine Deriv.exFresh ?_ (room (r.trans (by decide)))
    rw [depth_ex] at r
    exact ((z.left bp).andI t (room (by omega))).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalMove

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalSplit
section


/-! # Exhaustive internal elimination below a bounded numeral -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_num from Hub.ClassCost

theorem belowNumeral {a k : Fin n} {t : Nat} (ht : t ≤ 28) (hd : 32 ≤ d)
    (hr : depth r ≤ 2000) (law : D Γ (membershipLaw n) d)
    (num : D Γ (numeralF a t) d) (mem : D Γ (.mem k a) d)
    (hits : ∀ i : Nat, i < t → D Γ ((numeralF k i).imp r) d) :
    D Γ r (d+80*t+200) := by
  induction t generalizing n with
  | zero =>
    rw [numeralF] at num
    have bad : D Γ ((HF.Formula.mem k a).imp .bot) (d+2) :=
      (num.allE k).enlarge (of_decide_eq_true rfl) le_rfl
    apply (Quantified.push (r.imp .bot) (ap bad mem)).impI.classical.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  | succ t ih =>
    have small := numeralSize (i:=t+1) (by omega) a
    rw [numeralF] at num small
    let P := andF (numeralF 0 t) (successor 0 a.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let R := rename Fin.succ r
    let A := HF.Formula.mem k.succ 0
    let B := HF.Formula.eq k.succ 0
    have low : depth R ≤ 2000 := (depth_rename ..).le.trans hr
    have u : D Δ P 0 := ax List.mem_cons_self
    have size : price P ≤ cap := room (by rw [depth_ex] at small; unfold P; omega)
    have base : D Δ (numeralF 0 t) d := (u.left size).enlarge le_rfl (by omega)
    have edge := u.right size
    have split : D Δ (andF ((HF.Formula.mem k.succ a.succ).imp (orF A B))
        ((orF A B).imp (.mem k.succ a.succ))) 26 :=
      (edge.allE k.succ).enlarge (of_decide_eq_true rfl) le_rfl
    have test : D Δ (orF A B) (d+51) :=
      (ap (split.left (of_decide_eq_true rfl)) (Quantified.push P (mem.subst Fin.succ))).enlarge
        le_rfl (by omega)
    have keep : D Δ (membershipLaw (n+1)) d := Quantified.push P (law.subst Fin.succ)
    have fire (i : Nat) (bound : i < t+1) : D Δ ((numeralF k.succ i).imp R) d := by
      have g := Quantified.push P ((hits i bound).subst Fin.succ)
      rw [rename,Line.rename_num] at g
      exact g
    have left : D (A :: Δ) R (d+80*t+200) :=
      ih (a:=0) (k:=k.succ) (by omega) low (Quantified.push A keep)
        (Quantified.push A base) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
        (fun i h => Quantified.push A (fire i (by omega)))
    have refl : D (B :: Δ) B d := (ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)
    have right := ap (Quantified.push B (fire t (by omega)))
      (moveNumber (by omega) (Quantified.push B keep) refl (Quantified.push B base))
    have elim := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) low
      (close (of_decide_eq_true rfl) low left) (close (of_decide_eq_true rfl) low right)
    exact (num.exE (q:=r) (ap elim test) (safe (small.trans (by decide)))
      (safe hr)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalSplit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalTheory
section


/-! # Recovering the excluded theory leaf from the actual packet -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_num from Hub.ClassCost
open private someAt from Hub.CodeLogicRowEquality

private def Replace (k : Fin n) (p q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {Γ : List (HF.Formula n)} {e : Nat}, depth p ≤ 2000 → depth q ≤ 2000 →
    D Γ (membershipLaw n) e → D Γ (numeralF k 27) e → D Γ p e → D Γ q (e+d)

variable {k : Fin n}

private theorem Replace.left (a : Replace k p q d) :
    Replace k (andF p r) (andF q r) (d+48) := by
  intro Γ e hp hq l num z
  have bp := room hp
  have bq := room hq
  rw [depth_and] at hp hq
  have u := a (by omega) (by omega) (l.enlarge le_rfl (Nat.le_add_right _ 24))
    (num.enlarge le_rfl (Nat.le_add_right _ 24)) (z.left bp)
  exact (u.andI (z.right bp) bq).enlarge le_rfl (by omega)

private theorem Replace.right (a : Replace k p q d) :
    Replace k (andF r p) (andF r q) (d+48) := by
  intro Γ e hp hq l num z
  have bp := room hp
  have bq := room hq
  rw [depth_and] at hp hq
  have u := a (by omega) (by omega) (l.enlarge le_rfl (Nat.le_add_right _ 24))
    (num.enlarge le_rfl (Nat.le_add_right _ 24)) (z.right bp)
  exact ((z.left bp).andI u bq).enlarge le_rfl (by omega)

private theorem Replace.bind {p q : HF.Formula (n+1)} (a : Replace k.succ p q d) :
    Replace k (ex p) (ex q) (d+60) := by
  intro Γ e hp hq l num z
  have x : depth p ≤ 2000 := by rw [depth_ex] at hp; omega
  have y : depth q ≤ 2000 := by rw [depth_ex] at hq; omega
  have v := Quantified.push p (num.subst Fin.succ)
  rw [Line.rename_num] at v
  have u := a x y (Quantified.push p (l.subst Fin.succ)) v
    ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
  exact (z.exE (q:=ex q) (u.exFresh (room hq)) (safe hp) (safe hq)).enlarge le_rfl (by omega)

private theorem Replace.tag (k x : Fin n) : Replace k (.eq x k) (numeralF x 27) 180 := by
  intro Γ e _ _ l num z
  exact moveNumber (by decide) l z num

private def fixedBody : Definable.Formula 3 :=
  .eq (.var 2) (.pair (.var 1) (.pair (.lit 27) (.var 0)))

private theorem turn (i t k v : Fin n) : Replace k (shape i t k v)
    (fixedBody.compile (Fin.cases v (Fin.cases t (fun _ => i)))) 672 := by
  simp only [shape,parts,fixedBody,Definable.Formula.compile,Definable.Term.compile]
  refine Replace.bind (d:=612) ?_
  refine Replace.right (d:=564) ?_
  refine Replace.bind (d:=504) ?_
  refine Replace.bind (d:=444) ?_
  refine Replace.right (d:=396) ?_
  refine Replace.left (d:=348) ?_
  refine Replace.bind (d:=288) ?_
  refine Replace.bind (d:=228) ?_
  refine Replace.left (d:=180) ?_
  exact Replace.tag _ _

theorem fixedTag {i t k v : Fin n}
    (l : D Γ (membershipLaw n) d) (num : D Γ (numeralF k 27) d)
    (header : D Γ (VonNeumannArithmetic.number t) d)
    (payload : D Γ (VonNeumannArithmetic.number v) d)
    (node : D Γ (shape i t k v) d) :
    D Γ (Line.theoryNode.compile (fun _ => i)) (d+744) := by
  let η : Fin 1 → Fin n := fun _ => i
  let θ : Fin 2 → Fin n := Fin.cases t η
  let ρ : Fin 3 → Fin n := Fin.cases v θ
  have b : depth (fixedBody.compile ρ) ≤ 800 := by
    have u := depth_rename ρ (fixedBody.compile id)
    rw [Children.renameFormula] at u
    exact u.le.trans (by decide +kernel)
  have start := turn i t k v ((shapeDepth i t k v).trans (by decide))
    (b.trans (by decide)) l num node
  obtain ⟨h₁,b₁⟩ := someAt (f:=fixedBody) (j:=800) (x:=v) θ
    (payload.enlarge le_rfl (Nat.le_add_right _ 672)) start b (by decide) (by decide)
  exact (someAt (f:=.some fixedBody) (j:=806) (x:=t) η
    (header.enlarge le_rfl (Nat.le_add_right _ 708)) h₁ b₁ (by decide) (by decide)).1

theorem noTheoryTag {Ξ : List (HF.Formula 5)}
    (l : D (whereAt Ξ) (membershipLaw 17) budget) :
    D (numeralF 5 27 :: whereAt Ξ) .bot (budget+745) := by
  let P := numeralF (5 : Fin 17) 27
  have add {w : HF.Formula 17} (h : D (whereAt Ξ) w 96) :
      D (P :: whereAt Ξ) w budget :=
    (Quantified.push P h).enlarge le_rfl (by decide)
  have t := numbers Ξ
  have a := fixedTag (k:=5) (Quantified.push P l)
    ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
    (add t.header) (add t.payload) (add t.node)
  have h := carry (into (opened Ξ) 7 fields) (nonTheory Ξ)
  rw [rename,Children.theoryTag,Line.rename_comp,Children.renameFormula,rename] at h
  exact (ap (Quantified.push P h) a).enlarge le_rfl (by decide)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalTheory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogical
section



/-! # A single packet for classification, logical decoding and propagation

The logical cases only need the untagged matrices under their own numeral
hypothesis. All tests refer to the same tag, payload, line and formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}



def conclusion := move (Children.answer placement 3 2)

theorem conclusionSize : depth conclusion ≤ 2000 := by
  rw [conclusion,move,depth_rename]
  exact (Children.answerDepth placement 3 2).trans (by decide)

variable {Ξ : List (HF.Formula 5)}

private theorem useAt {tag : HF.Formula 17} {test : HF.Formula 10} {b : Nat}
    (rule : Children.Solves placement 3 2 test b d) (small : b ≤ 2000)
    (a : D (tag :: whereAt Ξ) (move test) e) :
    D (tag :: whereAt Ξ) conclusion (max (d+2) e + 1) := by
  have g := carry (into (opened Ξ) 7 fields) (rule.arrow (frame Ξ) small)
  rw [rename] at g
  exact ap (Quantified.push tag g) a

private theorem useUnary {tag : HF.Formula 17}
    (a : D (tag :: whereAt Ξ) (oneChild site 10 9 8 7) budget) :
    D (tag :: whereAt Ξ) conclusion (budget+3336) := by
  have f : D (tag :: whereAt Ξ) (move shiftCase) (budget+540) := by
    rw [move,shiftCase,moveShift]
    exact (shiftMap site 10 9 8 7).run (added Ξ tag) a
  exact (useAt (Children.shiftRule placement 3 2) (by decide) f).enlarge le_rfl (by decide)

private theorem useMP (a : Inputs Ξ) :
    D (.eq 5 3 :: whereAt Ξ) conclusion (budget+3336) := by
  have f : D (.eq 5 3 :: whereAt Ξ) (move mpCase) (budget+648) := by
    rw [move,mpCase,moveApp]
    exact (appMap site 10 9 8 7).run (added Ξ (.eq 5 3)) a.mp
  exact (useAt (Children.appRule placement 3 2) (by decide) f).enlarge le_rfl (by decide)

private theorem finishPacket (a : Inputs Ξ)
    (logical : D (.mem 5 3 :: whereAt Ξ) conclusion (budget+3336)) :
    D (whereAt Ξ) conclusion (budget+3504) := by
  have t := numbers Ξ
  have large {p : HF.Formula 17} (f : D (whereAt Ξ) p 96) :
      D (whereAt Ξ) p (budget+3336) := f.enlarge le_rfl (by decide)
  exact finiteTag (k:=5) (a:=3) (b:=2) (c:=1) (u:=0) (d:=budget+3336)
    conclusionSize (a.order.enlarge le_rfl (by decide)) (large t.tag) (large t.last)
    (large t.ab) (large t.bc) (large t.cu) ((notLarge a.reject).enlarge le_rfl (by decide))
    logical (useMP a) (useUnary a.generalize) (useUnary a.weaken) (useUnary a.substitute)

end Row.Recognize

namespace Row
open Children (D bindSlots)
open Recognize
open Quantified (ax)

structure Shared (Ξ : List (HF.Formula 5)) : Prop where
  rules : Inputs Ξ
  membership : D (whereAt Ξ) (membershipLaw 17) budget
  prop : ∀ i : Nat, i < 20 →
    D (numeralF 5 i :: whereAt Ξ) (move (Propositional.test Propositional.Layout.canonical i)) budget
  quant : ∀ i : Nat, i < 7 →
    D (numeralF 5 (20+i) :: whereAt Ξ) (move (bindSlots 8 (Quantified.matrix i))) budget

variable {Ξ : List (HF.Formula 5)}

private theorem propRule (w : Propositional.Layout) (i : Nat) (hi : i < 20) :
    Children.Solves placement 3 2 (Propositional.test w i) 887 972 :=
  Children.Solves.bindSlotsAt (b:=851) (d:=396) 12 (Propositional.localTag w i hi) (by decide)

private theorem quantRule (j : Nat) (hj : j < 7) :
    Children.Solves placement 3 2 (bindSlots 8 (Quantified.matrix j)) 974 984 :=
  Children.Solves.bindSlotsAt (b:=950) (d:=600) 8 (Quantified.checkedMatrix j hj) (by decide)

private theorem tagRange {T : Nat → Prop}
    (low : ∀ i, i < 20 → T i) (mid : ∀ j, j < 7 → T (20+j)) (top : T 27)
    (i : Nat) (hi : i < 28) : T i := by
  by_cases a : i < 20
  · exact low i a
  by_cases b : i < 27
  · rw [show i = 20+(i-20) by omega]
    exact mid (i-20) (by omega)
  rw [show i = 27 by omega]
  exact top

private theorem outOfFalse {p : HF.Formula n} (hp : depth p ≤ 2000)
    (bad : D Γ .bot d) : D Γ p (d+10) := by
  apply (Quantified.push (p.imp .bot) bad).impI.classical.enlarge
  · simp only [price,depth,Children.cap]
    omega
  · omega

private theorem Shared.one (a : Shared Ξ) (i : Nat) (hi : i < 28) :
    D (numeralF 5 i :: whereAt Ξ) conclusion (budget+894) := by
  refine tagRange (T:=fun j => D (numeralF 5 j :: whereAt Ξ) conclusion (budget+894)) ?_ ?_ ?_ i hi
  · intro j hj
    exact (useAt (propRule Propositional.Layout.canonical j hj) (by decide) (a.prop j hj)).enlarge
      le_rfl (by decide)
  · intro j hj
    exact (useAt (quantRule j hj) (by decide) (a.quant j hj)).enlarge le_rfl (by decide)
  · exact (outOfFalse conclusionSize (noTheoryTag a.membership)).enlarge le_rfl (by decide)

theorem Shared.logical (a : Shared Ξ) :
    D (.mem 5 3 :: whereAt Ξ) conclusion (budget+3336) := by
  let P := HF.Formula.mem (5 : Fin 17) 3
  have base := Quantified.push P (numbers Ξ).base
  refine belowNumeral (t:=28) (d:=budget+896) (k:=5) (a:=3) (by decide) (by decide) conclusionSize
    ((Quantified.push P a.membership).enlarge le_rfl (by decide))
    (base.enlarge le_rfl (by decide)) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)) ?_
  intro i hi
  exact Quantified.push P (Recognize.close ((numeralSize (i:=i) (by omega) (5 : Fin 17)).trans (by decide : 800 ≤ 2000))
    conclusionSize (a.one i hi))

theorem ofShared (a : Shared Ξ) : Deriv (context Ξ) response K H := by
  have fieldSize : depth fields + 3*7 ≤ 2000 :=
    Nat.le_trans (Nat.add_le_add_right fieldsDepth _) (by decide)
  have small := (Children.answerDepth placement 3 2).trans (by decide : 800 ≤ 2000)
  exact ofOpened ((openFields (t:=fields) 7 a.rules.unpack fieldSize small
    (finishPacket a.rules a.logical)).enlarge le_rfl (by decide))

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogical

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup
section



/-! # Two closed ground facts for decomposition of a number -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open RawAccessibleNames (guard)
open VonNeumannArithmetic (andF ex)
open GraphKit (depth)
open Proof
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Positive.closedRank from Hub.CodeCheckChild
open private Line.Ground.shiftRead from Hub.CodeForcedFinish

namespace NumberSetup

def predicate : HF.Formula 5 :=
  andF ((HF.Formula.eq 0 1).imp .bot) ((HF.Formula.mem 1 0).imp .bot)

def separation := RawSeparate.sepF predicate
def seed : HF.Formula 0 := ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)

theorem separationAtSetup : Deduction start (read separation Fin.elim0) (2^256) 16323 :=
  closedAtSetup (p:=separation) (RawSeparate.sepGround (P:=predicate) (by decide))

theorem seedDepth : depth seed = 20 := by decide +kernel

private theorem branch {F : Ctx} (Γ : Assumptions F) :
    Deduction (Positive.slice F :: liftHyps .raw Γ)
      ((read seed Fin.elim0).weakenFree Kind.raw) 32768 7 := by
  let Δ := Positive.slice F :: liftHyps .raw Γ
  have a : Deduction Δ (Positive.slice F) 0 0 := .hyp .here
  have c := Positive.closedRank (top : Raw (.raw :: F))
  have s := Positive.namesRank (top : Raw (.raw :: F))
  have g : Deduction Δ (guard top) 32768 1 := by
    apply a.left.enlarge _ le_rfl
    simp only [formulaRank,rank_guard]; omega
  have h : Deduction Δ (Positive.closed top) 32768 2 := by
    apply a.right.left.enlarge _ le_rfl
    simp only [formulaRank,rank_guard]; omega
  rw [Line.Ground.shiftRead,show Line.Ground.old ∘ (Fin.elim0 : Fin 0 → Raw F) = Fin.elim0
    from funext (fun i => i.elim0)]
  refine Line.CheckChild.exI (p:=LaverWA0.VonNeumannArithmetic.inductiveSet 0)
    (d:=1) (e:=2) (by decide +kernel) g ?_
  rw [show Fin.cases (top : Raw (.raw :: F)) (Fin.elim0 : Fin 0 → Raw (.raw :: F)) =
    (fun _ : Fin 1 => top) from funext (Fin.cases rfl fun i => i.elim0)]
  exact h

theorem seedAtSetup : Deduction start (read seed Fin.elim0) (2^253) (2^253) := by
  apply (numeralSet.exE (b:=Positive.slice base) (q:=read seed Fin.elim0)
    (branch start)).enlarge _ (by decide)
  have c := Positive.closedRank (top : Raw (.raw :: base))
  have s := Positive.namesRank (top : Raw (.raw :: base))
  have r : formulaRank (read seed (Fin.elim0 : Fin 0 → Raw base)) ≤ 98 :=
    (Line.read_rank ..).trans (by rw [seedDepth])
  simp only [Positive.slice,formulaRank,rank_guard]; omega

end NumberSetup

variable {Ω : List (HF.Formula 1)}

def withNumbers (Ω : List (HF.Formula 1)) :=
  closedAtInput NumberSetup.separation :: closedAtInput NumberSetup.seed :: Ω

theorem Background.withNumbers (h : Background Ω) : Background (SetProof.withNumbers Ω) :=
  (h.consClosed NumberSetup.seedAtSetup (by decide) (by decide)).consClosed
    NumberSetup.separationAtSetup le_rfl (by decide)

theorem numbersKept {q : HF.Formula 1} (h : q ∈ Ω) : q ∈ withNumbers Ω :=
  .tail _ (.tail _ h)

theorem numberSeparation (Ω : List (HF.Formula 1)) :
    closedAtInput NumberSetup.separation ∈ withNumbers Ω := .head _

theorem numberSeed (Ω : List (HF.Formula 1)) :
    closedAtInput NumberSetup.seed ∈ withNumbers Ω := .tail _ (.head _)

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecidePack
section



/-! # Introducing the three witnesses of a numeral decision -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt active carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Prepared (closeBlock shiftSlots telescope)
open private Prepared.one Prepared.both from Hub.CodeRowTheory
open private Force.mapSelection from Hub.CodeEquationForward
open private Force.selectionDepth from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock
open private Line.rename_ex from Hub.ClassCost

theorem renameDecision (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (decision w p x) = decision (w.map f) (f p) (f x) := by
  rw [decision,Line.rename_ex,Line.rename_ex,Line.rename_ex,Force.mapSelection]
  rfl

theorem pack (v : Pf Γ (valid w t) d) (l : Pf Γ (edge w t p) d)
    (num : Pf Γ (number a) d) (c : Pf Γ (checkAt y a) d) (live : Pf Γ (named w y) d)
    (eq : Pf Γ (eqAt w t x y) d) :
    Pf Γ (decision w p x) (d+156) := by
  let h : Fin (n+3) → Fin n := Fin.cases t (Fin.cases y (Fin.cases a id))
  let g := shiftSlots n 3
  let body := selection (w.map g) (g p) (g x) 0 1 2
  have cap : price (selection w p x t y a) ≤ K := by
    have s := Force.selectionDepth w p x t y a
    unfold K price
    omega
  have sel : Pf Γ (rename h body) (d+120) := by
    rw [show body = selection (w.map g) (g p) (g x) 0 1 2 from rfl,Force.mapSelection]
    exact Prepared.both (Prepared.one v) (Prepared.both (Prepared.one l)
      (Prepared.both (Prepared.one num) (Prepared.both (Prepared.one c)
        (Prepared.both (Prepared.one live) (Prepared.one eq))))) cap
  have sm : price (decision w p x) ≤ K := by
    have := decisionDepth w p x
    unfold K price
    omega
  have r := closeBlock (r:=n) (m:=3) (f:=h) (u:=body) sel sm
  rw [show h ∘ shiftSlots n 3 = id from rfl,renameId] at r
  exact r

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecidePack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideRead
section



/-! # Reading the check attached to an active child of the family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_number from Hub.ClassCost

/-- No forced formula is involved in a label. -/
def label (w : Site n) (y : Fin n) :=
  ex (andF (number 0) (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)))

def Decoder (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (valid (w.map f) t) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t y (f U)) 512 →
    Pf Δ (label (w.map f) y) (2^246)

theorem Decoder.map (r : Decoder Γ w U) (i : Force.extend f Γ Δ) :
    Decoder Δ (w.map f) (f U) :=
  fun j => r (comp i j)

theorem deny (i : Force.extend f Γ Δ) (h : Pf Γ (N (decision w p x)) d) :
    Pf Δ (N (decision (w.map f) (f p) (f x))) d := by
  have a := carry i h
  rw [N,rename,renameDecision] at a
  exact a

private theorem small (w : Site n) (y : Fin n) : depth (label w y) ≤ 1100 := by
  have d : depth (number (0 : Fin (n+1))) ≤ 1000 := by
    have s := depth_rename (fun _ : Fin 1 => (0 : Fin (n+1))) (number 0)
    rw [Line.rename_number] at s
    exact s.le.trans (by decide +kernel)
  have l : depth (checkAt y.succ 0) ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  rw [label,depth_ex,depth_and,depth_and,named,depth]
  omega

theorem read (v : Pf Γ (valid w t) 512) (l : Pf Γ (edge w t p) 512)
    (h : Pf Γ (label w y) (2^246)) (eq : Pf Γ (eqAt w t x y) 512)
    (no : Pf Γ (N (decision w p x)) 512) :
    Pf Γ .bot (2^246+48) := by
  let c := andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)
  let b := andF (number 0) c
  have room : price (label w y)+64 ≤ K := by
    have := small w y
    unfold K price
    omega
  have cap : price b ≤ K ∧ price c ≤ K := by
    simp only [label,b,c,price,depth_ex,depth_and] at room ⊢
    omega
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=b)
  have a : Pf (b :: Γ.map (rename Fin.succ)) b 0 := get List.mem_cons_self
  have g := a.right cap.1
  have sel := pack (carryValid i v) (carryEdge i l) (pad (a.left cap.1) (by decide))
    (pad (g.left cap.2) (by decide)) (pad (g.right cap.2) (by decide)) (carryEq i eq)
  exact pad (h.exE (q:=.bot) (ap (deny i no) sel) room (by change 24+64 ≤ K; decide)) (by decide)

theorem fromMember (L : Laws Γ w) (r : Decoder Γ w U) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (memAt w p x U) (2^247+16)) : Pf Γ (decision w p x) (2^247+200) := by
  have i := addContext Γ (N (decision w p x))
  have no : Pf (N (decision w p x) :: Γ) (N (decision w p x)) 512 := get List.mem_cons_self
  have s := self L (pad v (by decide))
  have bad := Foundation.witness (k:=2^246+48) (Foundation.carryMem i h)
    (pad (carryValid i v) (by decide)) (carryEdge i s) (by
      intro m Δ f j t y vt tp act eq
      exact read vt tp (r (comp i j) t y vt act) eq (deny j no))
  apply bad.impI.classical.enlarge _ (by decide)
  have := decisionDepth w p x
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideLaw
section


/-! # Applying numericity to a live forced-inductive family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.Ground.depth_bound from Hub.ClassCost

/-- Retain the otherwise unused name slot of the numericity test. -/
def ind : HF.Formula 2 := LaverWA0.VonNeumannArithmetic.inductiveSet 0

def env (U x : Fin n) : Fin 2 → Fin n := Fin.cases U (fun _ : Fin 1 => x)

def numeric (w : Site n) (p x : Fin n) := tr w p (fun _ : Fin 1 => x) (number 0)

theorem numericDepth (w : Site n) (p x : Fin n) : depth (numeric w p x) ≤ 4086 :=
  (Line.Ground.depth_bound (number 0) p w.carrier w.order w.names
    (fun _ : Fin 1 => x)).trans (by decide +kernel)

theorem atFamily (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (numeric w p x) 512) (a : Pf Γ (named w U) (2^246))
    (family : Pf Γ (tr w p (env U x) ind) (2^247)) :
    Pf Γ (memAt w p x U) (2^247+16) := by
  have b : depth (number (0 : Fin 1)) ≤ B + 4 := by decide +kernel
  have c : depth (ind.imp (.mem 1 0)) ≤ B+4 := by decide +kernel
  have test := Force.allE (u:=ind.imp (.mem 1 0)) b h a
  have l := self L (pad v (by decide))
  have m := Force.mp (e:=2^247) c test (pad v (by decide)) (pad l (by decide)) family
  exact pad m (by decide)

def InductiveAt (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (tr (w.map f) p (env (f U) x) ind) (2^247)

theorem lawDepth (w : Site n) (p x : Fin n) : depth (decisionLaw w p x) ≤ 4096 := by
  have h := numericDepth w p x
  have d := decisionDepth w p x
  unfold numeric at h
  simp only [decisionLaw,valid,named,depth]
  omega

theorem law (p x : Fin n) (L : Laws Γ w) (live : Pf Γ (named w U) (2^246))
    (dec : Decoder Γ w U) (fam : InductiveAt Γ w U) :
    Pf Γ (decisionLaw w p x) (2^247+206) := by
  let Δ := numeric w p x :: named w x :: valid w p :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep
    (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have v : Pf Δ (valid w p) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Δ (numeric w p x) 512 := get List.mem_cons_self
  have l : Pf Δ (named w U) (2^246) := carry i live
  have h : Pf Δ (decision w p x) (2^247+200) := fromMember (Force.Laws.map L i) (dec.map i) v
    (atFamily (Force.Laws.map L i) v a l (fam i p x v))
  apply h.impI.impI.impI.enlarge _ le_rfl
  have s := lawDepth w p x
  simp only [decisionLaw,numeric,price,depth,K] at s ⊢
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideLogic
section


/-! # Small-height forcing rules for the inductive-set test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}

/-- Use the implication clause with the three new hypotheses at height 512. -/
theorem belowI (bound : depth (.imp a b) ≤ B+4)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (tr (w.map f) q (f ∘ σ) a) 512 →
        Pf Δ (tr (w.map f) q (f ∘ σ) b) d) :
    Pf Γ (tr w p σ (.imp a b)) (d+10) :=
  Force.impI bound (step (intoBelow Γ w p σ a) 0
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self))

theorem forallI (bound : depth (.all u) ≤ B+4)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ y, Pf Δ (named (w.map f) y) 512 →
        Pf Δ (tr (w.map f) (f p) (Fin.cases y (f ∘ σ)) u) d) :
    Pf Γ (tr w p σ (.all u)) (d+6) :=
  Force.allI bound (step (intoBinder Γ w) 0 (get List.mem_cons_self))

theorem both (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (sa : depth a ≤ 1000) (sb : depth b ≤ 1000)
    (h : Pf Γ (tr w p σ a) d) (g : Pf Γ (tr w p σ b) d) :
    Pf Γ (tr w p σ (andF a b)) (max d T + 9100) := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; omega
  apply pad (belowI (a:=a.imp (N b)) (b:=.bot) (d:=max d T+9080)
    (by rw [depth,depth]; omega) ?_) (by omega)
  intro m Δ f i t vt tp test
  have laws : Laws Δ (w.map f) := Force.Laws.map L i
  have move {c : HF.Formula r} (sc : depth c ≤ 1000) (a : Pf Γ (tr w p σ c) d) :
      Pf Δ (tr (w.map f) t (f ∘ σ) c) (max d T + 9020) := by
    have l := down laws (sc.trans (by decide)) (pad (carryValid i v) (by decide))
      (pad vt (by decide)) (pad tp (by decide)) (carryTr i a)
    exact pad l (by omega)
  have refl := Force.self laws (pad vt (by decide))
  have big : 512 ≤ max d T + 9020 := by unfold T; omega
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega)) test
    (pad vt big) (pad refl (by omega)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad vt big) (pad refl (by omega)) (move sb g)
  exact pad bad (by omega)

theorem forbid (sm : depth u ≤ 1000)
    (h : Pf Γ (tr w p σ (.all (N u))) 512) (live : Pf Γ (named w y) 512)
    (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) e)
    (g : Pf Γ (tr w q (Fin.cases y σ) u) d) :
    Pf Γ .bot (max (max d e) 512 + 10) := by
  have c : depth (N u) ≤ B+3 := by simp only [depth]; unfold B; omega
  have no := Force.allE (u:=N u) (by rw [depth]; omega) h live
  have bad := Force.mp (a:=u) (b:=.bot) (c.trans (by omega)) no
    (pad v (by omega : 512 ≤ max (max d e) 512)) (pad l (by omega)) (pad g (by omega))
  exact pad bad (by omega)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideMember
section



/-! # Short atomic substitutions in the numeral decision proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Atoms.EqLogic (eqDepth activeDepth keep)
open Atoms.Mem (memDepth)
abbrev H : Nat := 2^246

theorem transport {h : Nat} (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (xy : Pf Γ (eqAt w p x y) d) (zt : Pf Γ (eqAt w p z t) e)
    (xz : Pf Γ (memAt w p x z) h) :
    Pf Γ (memAt w p y t) (max (max d e) (max h T) + 650) := by
  let D := memAt w p x z :: eqAt w p z t :: eqAt w p x y :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ (.tail _ g))
  have b : Pf D (memAt w p y t) (T+630) :=
    (A.map i).member (carryValid i v) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (((b.impI.impI.impI.mp xy).mp zt).mp xz).enlarge _ (by omega)
  have r := eqDepth w p x y
  have s := eqDepth w p z t
  have u : depth (memAt w p x z) ≤ 86 := memDepth ..
  have j : depth (memAt w p y t) ≤ 86 := memDepth ..
  simp only [price,depth,K]; omega

set_option maxHeartbeats 500000 in
theorem childMember (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p x y) d) :
    Pf Γ (memAt w p x y) (max d T + 24) := by
  let D := Atoms.EqLogic.active w p x y :: eqAt w p y y :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ g)
  have a : Foundation.Data D w := A.map i
  have v' : Pf D (valid w p) 512 := carryValid i v
  have l := self a.order (pad v' (by decide))
  have h : Pf D (eqAt w p y y) 512 := get (.tail _ List.mem_cons_self)
  have g : Pf D (Atoms.EqLogic.active w p x y) 512 := get List.mem_cons_self
  have b := Foundation.includeChild a v' v' l h g
  have b' : Pf Γ ((eqAt w p y y).imp ((Atoms.EqLogic.active w p x y).imp
      (memAt w p x y))) (T+14) := by
    apply b.impI.impI.enlarge _ (by omega)
    have r := eqDepth w p y y
    have s := activeDepth w p x y
    have u : depth (memAt w p x y) ≤ 86 := memDepth ..
    simp only [price,depth,K]; omega
  exact pad (ap (ap b' (ap (A.here.refl p y) v)) c) (by unfold T; omega)

theorem assignChild (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p y z) H) (eq : Pf Γ (eqAt w p x y) d) :
    Pf Γ (memAt w p x z) (max d H + 700) := by
  let D := eqAt w p x y :: Γ
  have i := addContext Γ (eqAt w p x y)
  have b : Pf D (eqAt w p y x) T := (A.map i).symmetry (carryValid i v)
    (get List.mem_cons_self)
  have m : Pf Γ (eqAt w p y x) (max d T+4) := by
    apply (eq.cut b).enlarge _ (by omega)
    have r := eqDepth w p x y
    have s := eqDepth w p y x
    simp only [price,depth,K]; omega
  exact pad (transport A v m (ap (A.here.refl p z) v) (childMember A v c))
    (by unfold H T; omega)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideZero
section


/-! # Forced emptiness and the initial member of the family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

abbrev child := @Atoms.EqLogic.active n

def EmptyAt (Γ : List (HF.Formula n)) (w : Site n) (z : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ t b, Pf Δ (valid (w.map f) t) 512 →
      Pf Δ (child (w.map f) t b (f z)) 512 → Pf Δ .bot H

def Initial (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d : Nat},
    Force.extend f Γ Δ → ∀ p, Pf Δ (valid (w.map f) p) 512 →
      (∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin m → Fin j},
        Force.extend g Δ Λ → ∀ z, Pf Λ (named ((w.map f).map g) z) 512 →
          Pf Λ (child ((w.map f).map g) (g p) z (g (f U))) 512 →
          EmptyAt Λ ((w.map f).map g) z → Pf Λ .bot d) →
      Pf Δ .bot (max d H+200)

theorem forceEmpty (σ : Fin 3 → Fin n) (A : Foundation.Data Γ w)
    (p : Fin n) (zero : EmptyAt Γ w (σ 0)) :
    Pf Γ (tr w p σ (empty 0)) (H+200) := by
  apply pad (forallI (u:=.imp (.mem 0 (Fin.succ 0)) .bot) (d:=H+180)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i b _
  apply pad (belowI (a:=.mem 0 (Fin.succ 0)) (b:=.bot) (d:=H+160)
    (by decide +kernel) ?_) (by omega)
  intro l Λ g j t vt _ mem
  have h : Pf Λ (memAt ((w.map f).map g) t (g b) (g (f (σ 0)))) 512 := mem
  have s := self ((A.map i).map j).order (pad vt (by decide))
  apply pad (Foundation.witness (k:=H) h (pad vt (by decide)) s ?_) (by decide)
  intro k Θ l' r a c va _ act _
  exact zero (comp (comp i j) r) a c va act

def first : HF.Formula 3 := andF (empty 0) (.mem 0 1)

theorem initial (A : Foundation.Data Γ w) (p : Fin n)
    (h : Initial Γ w U) (x : Fin n) : Pf Γ (tr w p (env U x) (ex first)) (H+11000) := by
  apply pad (belowI (a:=.all (N first)) (b:=.bot) (d:=H+10500)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i q vq _ no
  apply pad (h (d:=H+10000) i q vq ?_) (by omega)
  intro l Λ g j z live act zero
  have D := (A.map i).map j
  have u := carryValid j vq
  let σ : Fin 3 → Fin l := Fin.cases z (g ∘ f ∘ env U x)
  have a : Pf Λ (tr ((w.map f).map g) (g q) σ (empty 0)) (H+200) :=
    forceEmpty σ D (g q) zero
  have b : Pf Λ (tr ((w.map f).map g) (g q) σ (.mem 0 1)) (H+200) :=
    pad (childMember D u act) (by decide)
  have c := both D.order u (by decide +kernel) (by decide +kernel) a b
  have l' := self D.order (pad u (by decide))
  exact pad (forbid (u:=first) (by decide +kernel) (carryTr j no) live u l' c) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideZero

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideInput
section


/-! # Reducing the site decision input to the check of the ground numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Prepared (openBlock shiftSlots telescope)
open private Line.rename_number from Hub.ClassCost

def numbers (W : Fin n) : HF.Formula n :=
  .all (andF (.imp (.mem 0 W.succ) (number 0)) (.imp (number 0) (.mem 0 W.succ)))

def site : Site 18 := Atoms.site.map (shiftSlots 16 2)

/-- Fresh slots for U and W, respectively. -/
def checked : HF.Formula 18 :=
  andF (named site 0) (andF (numbers 1) (checkAt 0 1))

def family : HF.Formula 16 := telescope 16 2 checked

def scope (Ω : List (HF.Formula 1)) :=
  checked :: (Atoms.context Ω).map (rename (shiftSlots 16 2))

theorem familyDepth : depth family ≤ 1100 := by
  have b : depth (number (0 : Fin 19)) ≤ 1000 := by decide +kernel
  have c : depth (checkAt (0 : Fin 18) 1) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  rw [family,Prepared.telescopeDepth]
  simp only [checked,numbers,named,depth_and,depth]
  omega

variable {Ω : List (HF.Formula 1)}

theorem data (s : SiteInfo Ω) : Foundation.Data (scope Ω) site := by
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (shiftSlots 16 2) (Atoms.context Ω) (scope Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  exact (s.data.map i).map j

theorem input (s : SiteInfo Ω) (h : Pf (Atoms.context Ω) family (2^247))
    (read : Decoder (scope Ω) site 0) (forced : InductiveAt (scope Ω) site 0) :
    DecisionInput Ω := by
  have c : price checked ≤ K := by
    have sm := familyDepth
    rw [family,Prepared.telescopeDepth] at sm
    unfold price K
    omega
  have b : Pf (scope Ω) checked 0 := get List.mem_cons_self
  have live : Pf (scope Ω) (named site 0) (2^246) := pad (b.left c) (by decide)
  have m : Pf (scope Ω) (rename (shiftSlots 16 2) (decisionLaw Atoms.site 0 2))
      (2^247+206) := by
    rw [mapDecision]
    exact law _ _ (data s).order live read forced
  have a : price family+64 ≤ K := by
    have sm := familyDepth
    unfold price K
    omega
  have t : price (decisionLaw Atoms.site 0 2)+64 ≤ K := by
    have sm := lawDepth Atoms.site 0 2
    unfold price K
    omega
  exact pad (openBlock (u:=checked) (m:=2) (v:=decisionLaw Atoms.site 0 2) h m a t)
    (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideStep
section



/-! # Building a forced inductive family from two ground child constructions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

/-- Local equations for the children of a successor check. -/
structure Step (Γ : List (HF.Formula n)) (w : Site n) (y z : Fin n) : Prop where
  own (s : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s y z) H
  incl (s b : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s b y) 512 →
    Pf Γ (child w s b z) H
  split (s b : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s b z) 512 →
    Pf Γ (orF (child w s b y) (eqAt w s b y)) H

def Extension (Γ : List (HF.Formula n)) (w : Site n) (y z : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Step Δ (w.map f) (f y) (f z)

theorem Extension.map (h : Extension Γ w y z) (i : Force.extend f Γ Δ) :
    Extension Δ (w.map f) (f y) (f z) :=
  fun j => h (comp i j)

def Next (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d : Nat},
    Force.extend f Γ Δ → ∀ t y, Pf Δ (valid (w.map f) t) 512 →
      Pf Δ (child (w.map f) t y (f U)) 512 →
      (∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin m → Fin j},
        Force.extend g Δ Λ → ∀ z, Pf Λ (named ((w.map f).map g) z) 512 →
          Pf Λ (child ((w.map f).map g) (g t) z (g (f U))) 512 →
          Extension Λ ((w.map f).map g) (g y) z → Pf Λ .bot d) →
      Pf Δ .bot (max d H+200)

def SuccLaw : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {t y : Fin n}
    (σ : Fin 4 → Fin n), Foundation.Data Γ w → Extension Γ w y (σ 0) →
      Pf Γ (valid w t) 512 → Pf Γ (eqAt w t (σ 1) y) 512 →
      Pf Γ (tr w t σ (successor 1 0)) (H+50000)

def pair : HF.Formula 4 := andF (successor 1 0) (.mem 0 2)

def clause : HF.Formula 2 := .all (.imp (.mem 0 1) (ex pair))

private theorem atChild (S : SuccLaw) (A : Foundation.Data Γ w)
    (h : Next Γ w U) (x : Fin n)
    (m : Pf Γ (memAt w p a U) 512) (vp : Pf Γ (valid w q) 512)
    (l : Pf Γ (edge w q p) 512)
    (no : Pf Γ (tr w q (Fin.cases a (env U x)) (.all (N pair))) 512) :
    Pf Γ .bot (H+61000) := by
  apply pad (Foundation.witness (k:=H+60500) m vp l ?_) (by unfold H; omega)
  intro r Δ f i t y vt tq act eq
  apply pad (h (d:=H+60000) i t y vt act ?_) (by omega)
  intro k Λ g j z live zu ext
  have D := (A.map i).map j
  have u := carryValid j vt
  let σ : Fin 4 → Fin k := Fin.cases z (g ∘ f ∘ Fin.cases a (env U x))
  have s := S σ D ext u (carryEq j eq)
  have b : Pf Λ (tr ((w.map f).map g) (g t) σ (.mem 0 2)) (H+50000) :=
    pad (childMember D u zu) (by decide)
  have c := both D.order u (by decide +kernel) (by decide +kernel) s b
  exact pad (forbid (u:=pair) (by decide +kernel) (carryTr (comp i j) no)
    live u (carryEdge j tq) c) (by decide)

theorem closure (S : SuccLaw) (A : Foundation.Data Γ w)
    (h : Next Γ w U) (p x : Fin n) :
    Pf Γ (tr w p (env U x) clause) (H+62000) := by
  apply pad (forallI (u:=.imp (.mem 0 1) (ex pair)) (d:=H+61500)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i a _
  apply pad (belowI (a:=.mem 0 1) (b:=ex pair) (d:=H+61200)
    (by decide +kernel) ?_) (by omega)
  intro k Λ g j t _ _ mem
  apply pad (belowI (a:=.all (N pair)) (b:=.bot) (d:=H+61000)
    (by decide +kernel) ?_) (by omega)
  intro l Θ k' r q vq qt no
  have old := comp (comp i j) r
  have b : Pf Λ (memAt ((w.map f).map g) t (g a) (g (f U))) 512 := mem
  have u : Next Θ (w.map (k' ∘ g ∘ f)) (k' (g (f U))) := fun j' => h (comp old j')
  have mem' := Foundation.carryMem r b
  have s := atChild S (A.map old) u (k' (g (f x))) mem' vq qt
  apply s
  have e : (k' ∘ g ∘ Fin.cases a (f ∘ env U x) : Fin 3 → Fin l) =
      Fin.cases (k' (g a)) (env (k' (g (f U))) (k' (g (f x)))) := by
    exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [← e]
  exact no

theorem forceInd (S : SuccLaw) (A : Foundation.Data Γ w)
    (b : Initial Γ w U) (s : Next Γ w U) : InductiveAt Γ w U := by
  intro m Δ f i p x v
  have a := initial (A.map i) p (U:=f U) (fun j => b (comp i j)) x
  have c := closure S (A.map i) (U:=f U) (fun j => s (comp i j)) p x
  have u := both (A.map i).order v (by decide +kernel) (by decide +kernel)
    (pad a (by omega : H+11000 ≤ H+62000)) c
  exact pad u (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideRegular
section


/-! # Atomic regularity and denial at low height -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {u : HF.Formula r}

/-- A denial is impossible at any condition that has a refinement forcing the atom. -/
theorem contradict (sm : depth u ≤ 1000) (v : Pf Γ (valid w q) 512)
    (l : Pf Γ (edge w q p) d) (no : Pf Γ (tr w p σ (N u)) 512)
    (h : Pf Γ (tr w q σ u) e) :
    Pf Γ .bot (max (max d e) 512+5) := by
  have cap : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have step := Force.mp (a:=u) (b:=.bot) (e:=max (max d e) 512) cap no
    (pad v (by omega)) (pad l (by omega)) (pad h (by omega))
  exact pad step (by omega)

theorem regular (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (atU : Atom u) (sm : depth u ≤ 1000)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (tr (w.map f) q (f ∘ σ) (N u)) 512 →
        Pf Δ .bot d) :
    Pf Γ (tr w p σ u) (max d T+16) := by
  have cap : depth (N (N u)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have nn := belowI (w:=w) (p:=p) (Γ:=Γ) (σ:=σ) (a:=N u) (b:=.bot) (d:=d) cap bad
  exact pad (ap (ap ((Laws.here A.order).regular atU p σ) v) nn) (by unfold T; omega)

def notMem (w : Site n) (p b x : Fin n) := tr w p (two b x) (N (.mem 0 1))
def notEq (w : Site n) (p b x : Fin n) := tr w p (two b x) (N (.eq 0 1))
def either (w : Site n) (p b x : Fin n) := tr w p (two b x) (orF (.mem 0 1) (.eq 0 1))

theorem carryNotMem (i : Force.extend f Γ Δ) (h : Pf Γ (notMem w p x y) d) :
    Pf Δ (notMem (w.map f) (f p) (f x) (f y)) d := by
  have a := carryTr i h
  rw [SetArithmetic.two_map] at a
  exact a

theorem carryNotEq (i : Force.extend f Γ Δ) (h : Pf Γ (notEq w p x y) d) :
    Pf Δ (notEq (w.map f) (f p) (f x) (f y)) d := by
  have a := carryTr i h
  rw [SetArithmetic.two_map] at a
  exact a

theorem denyMem (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) d)
    (no : Pf Γ (notMem w p x y) 512) (h : Pf Γ (memAt w q x y) e) :
    Pf Γ .bot (max (max d e) 512+5) :=
  contradict (σ:=two x y) (u:=.mem 0 1) (by decide) v l no h

theorem denyEq (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) d)
    (no : Pf Γ (notEq w p x y) 512) (h : Pf Γ (eqAt w q x y) e) :
    Pf Γ .bot (max (max d e) 512+5) :=
  contradict (σ:=two x y) (u:=.eq 0 1) (by decide) v l no h

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideRegular

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideForward
section


/-! # Forward half of forced successor, using equality regularity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {s b c : Fin n}

private theorem oldChild (A : Foundation.Data Γ w) (vs : Pf Γ (valid w s) 512)
    (sq : Pf Γ (edge w s q) H) (bc : Pf Γ (eqAt w s b c) 512)
    (yx : Pf Γ (eqAt w s y x) H) (no : Pf Γ (notMem w q b x) 512) :
    Pf Γ (N (child w s c y)) (H+1500) := by
  have i := addContext Γ (child w s c y)
  have a : Pf (child w s c y :: Γ) (child w s c y) H := get List.mem_cons_self
  have v := carryValid i vs
  have m := assignChild (A.map i) v a (carryEq i bc)
  have g := transport (A.map i) v (ap ((A.map i).here.refl s b) v) (carryEq i yx) m
  have bad := denyMem v (carryEdge i sq) (carryNotMem i no) g
  apply bad.impI.enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth w s c y
  simp only [price,child,depth,K]; omega

private theorem impossible (A : Foundation.Data Γ w) (E : Step Γ w y z)
    (vs : Pf Γ (valid w s) 512) (sq : Pf Γ (edge w s q) H) (sp : Pf Γ (edge w s p) 512)
    (act : Pf Γ (child w s c z) 512) (bc : Pf Γ (eqAt w s b c) 512)
    (yx : Pf Γ (eqAt w s y x) H) (no : Pf Γ (notMem w q b x) 512)
    (ne : Pf Γ (notEq w p b x) 512) : Pf Γ .bot (H+1600) := by
  have cy := ap (E.split s c vs act) (oldChild A vs sq bc yx no)
  have by' := ap (ap (ap (A.here.trans s b c y) vs) bc) cy
  have bx := ap (ap (ap (A.here.trans s b y x) vs) by') yx
  exact pad (denyEq vs sp ne bx) (by decide)

theorem forward (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vt : Pf Γ (valid w t) 512) (yx : Pf Γ (eqAt w t y x) (T+20))
    (m : Pf Γ (memAt w t b z) 512) :
    Pf Γ (either w t b x) (H+2000) := by
  apply pad (belowI (σ:=two b x) (a:=N (.mem 0 1)) (b:=.eq 0 1)
    (d:=H+1900) (by decide) ?_) (by omega)
  intro l Λ g j q vq qt no
  rw [SetArithmetic.two_map] at no ⊢
  apply pad (regular (d:=H+1800) (A.map j) vq (.eq 0 1) (by decide) ?_) (by decide)
  intro r Θ h k p vp pq ne
  rw [SetArithmetic.two_map] at ne
  have a := (A.map j).map k
  have vv := carryValid k vq
  have tt := carryValid (comp j k) vt
  have pt := Foundation.chain a (pad tt (by decide)) (pad vv (by decide))
    (pad vp (by decide)) pq (carryEdge k qt)
  have m' := Foundation.carryMem (comp j k) m
  apply pad (Foundation.witness (k:=H+1600) m' (pad vp (by decide)) pt ?_) (by decide)
  intro u Ξ f i s c vs sp act bc
  have d := a.map i
  have sq := Foundation.chain d (pad (carryValid i vv) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pq)
  have st := Foundation.chain d (pad (carryValid i tt) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pt)
  have yx' := carryEq (comp (comp j k) i) yx
  have syx := d.lowerEq (carryValid i tt) vs st yx'
  have n : Pf Λ (notMem (w.map g) q (g b) (g x)) 512 := no
  have n' : Pf Θ (notEq ((w.map g).map h) p (h (g b)) (h (g x))) 512 := ne
  have e := E (comp (comp j k) i)
  have nm := carryNotMem (comp k i) n
  have nq := carryNotEq i n'
  exact impossible d e vs (pad sq (by decide)) sp act bc (pad syx (by decide)) nm nq

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideBackward
section


/-! # Reverse half of forced successor, using membership regularity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {b : Fin n}

private theorem avoid (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vq : Pf Γ (valid w q) 512) (xy : Pf Γ (eqAt w q x y) (T+32))
    (no : Pf Γ (notMem w q b z) 512) :
    Pf Γ (notMem w q b x) (H+1100) := by
  apply pad (belowI (σ:=two b x) (a:=.mem 0 1) (b:=.bot)
    (d:=H+1000) (by decide) ?_) (by omega)
  intro m Δ f i p vp pq mem
  rw [SetArithmetic.two_map] at mem
  have d := A.map i
  have xy' := d.lowerEq (carryValid i vq) vp pq (carryEq i xy)
  have h : Pf Δ (memAt (w.map f) p (f b) (f x)) 512 := mem
  have m' := transport d vp (ap (d.here.refl p (f b)) vp) xy' h
  have l := self d.order (pad vp (by decide))
  apply pad (Foundation.witness (k:=H+800) m' (pad vp (by decide)) l ?_) (by decide)
  intro r Λ g j s c vs sp act bc
  have a := d.map j
  have q' := carryValid (comp i j) vq
  have sq := Foundation.chain a (pad q' (by decide))
    (pad (carryValid j vp) (by decide)) (pad vs (by decide)) sp (carryEdge j pq)
  have e := E (comp i j)
  have cz := e.incl s c vs act
  have bz := assignChild a vs cz bc
  have n := carryNotMem (comp i j) no
  exact pad (denyMem vs sq n bz) (by decide)

theorem backward (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vt : Pf Γ (valid w t) 512) (xy : Pf Γ (eqAt w t x y) (T+20))
    (h : Pf Γ (either w t b x) 512) :
    Pf Γ (memAt w t b z) (H+2100) := by
  apply pad (regular (σ:=two b z) (d:=H+2000) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qt no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f b) (f z)) 512 := no
  have d := A.map i
  have eq := d.lowerEq (carryValid i vt) vq qt (carryEq i xy)
  have a := avoid d (E.map i) vq (pad eq (by decide)) n
  have u := carryTr i h
  rw [SetArithmetic.two_map] at u
  have bx := Force.mp (σ:=two (f b) (f x)) (a:=N (.mem 0 1)) (b:=.eq 0 1)
    (e:=H+1100) (by decide) u (pad vq (by decide)) (pad qt (by decide)) a
  have by' := ap (ap (ap (d.here.trans q (f b) (f x) (f y)) vq) bx) eq
  have bz := assignChild d vq ((E i).own q vq) by'
  have qq := self d.order (pad vq (by decide))
  exact pad (denyMem vq qq n bz) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideBackward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecide
section



/-! # Numeral decisions from ground checks and their active children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

private def left : HF.Formula 5 := .mem 0 1
private def right : HF.Formula 5 := orF (.mem 0 2) (.eq 0 2)

private theorem atName (σ : Fin 5 → Fin n) (A : Foundation.Data Γ w)
    (E : Extension Γ w y (σ 1)) (vt : Pf Γ (valid w t) 512)
    (xy : Pf Γ (eqAt w t (σ 2) y) 512) :
    Pf Γ (tr w t σ (andF (left.imp right) (right.imp left))) (H+13000) := by
  have a : Pf Γ (tr w t σ (left.imp right)) (H+2200) := by
    apply pad (belowI (d:=H+2000) (by decide +kernel) ?_) (by omega)
    intro m Δ f i p vp pt mem
    have v := carryValid i vt
    have eq := (A.map i).lowerEq v vp pt (carryEq i (A.symmetry vt xy))
    have l : Pf Δ (memAt (w.map f) p (f (σ 0)) (f (σ 1))) 512 := mem
    exact forward (A.map i) (E.map i) vp (pad eq (by decide)) l
  have b : Pf Γ (tr w t σ (right.imp left)) (H+2200) := by
    apply pad (belowI (d:=H+2100) (by decide +kernel) ?_) (by omega)
    intro m Δ f i p vp pt or'
    have eq := (A.map i).lowerEq (carryValid i vt) vp pt (carryEq i xy)
    have l : Pf Δ (either (w.map f) p (f (σ 0)) (f (σ 2))) 512 := or'
    exact backward (A.map i) (E.map i) vp (pad eq (by decide)) l
  exact pad (both A.order vt (by decide +kernel) (by decide +kernel) a b) (by decide)

private theorem succEq : successor (1 : Fin 4) 0 =
    .all (andF (left.imp right) (right.imp left)) := rfl

set_option maxHeartbeats 650000 in
theorem successorLaw : SuccLaw := by
  intro n Γ w t y σ A E vt xy
  rw [succEq]
  apply pad (forallI (u:=andF (left.imp right) (right.imp left)) (d:=H+13000)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i b _
  let τ : Fin 5 → Fin m := Fin.cases b (f ∘ σ)
  have e : Extension Δ (w.map f) (f y) (τ 1) := E.map i
  have a : Pf Δ (eqAt (w.map f) (f t) (τ 2) (f y)) 512 := carryEq i xy
  exact atName τ (A.map i) e (carryValid i vt) a

/-- The remaining obligations are all about the ground family of checks.
The successor argument uses only the atomic laws of the supplied site. -/
theorem decisionInput {Ω : List (HF.Formula 1)} (s : SiteInfo Ω)
    (h : Pf (Atoms.context Ω) family (2^247))
    (read : Decoder (scope Ω) site 0) (zero : Initial (scope Ω) site 0)
    (step : Next (scope Ω) site 0) :
    DecisionInput Ω :=
  input s h read (forceInd successorLaw (data s) zero step)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecide
