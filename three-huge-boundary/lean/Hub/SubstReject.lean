import Hub.RejectPath
import Hub.MatrixEvalTable
import Hub.LogicCost
import Two.Theory

-- BEGIN Q5Bounds.Q5.Lower.SubstReject
section



/-! # Rejection of ill-scoped expressions and invalid logical substitutions -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term)
open Coding (pair)
variable {L f p k u : Nat} {T : Theory lang}

def want (a b z w p k u t r x y : Nat) : Prop :=
  (r = 1 ∧ t = 0 ∧ x = p ∧ y = p) ∨
  ((k = 20 ∨ k = 23) ∧ r = 0 ∧ t = 0 ∧ x = u ∧ y = u) ∨
  (r = 1 ∧ t = u ∧
    ((k = 20 ∧ p = join 7 (join (join 9 x) y)) ∨ (k = 23 ∧ p = join 7 (join y (join 10 x))))) ∨
  (k = 25 ∧ p = join 7 (join (join 3 (join a b)) (join 7 (join z w))) ∧
    ((r = 0 ∧ t = 0 ∧ x = y ∧ (x = a ∨ x = b)) ∨
     (r = 1 ∧ x = u ∧ ((t = a ∧ y = z) ∨ (t = b ∧ y = w)))))

def request (p k u t r x y : Nat) : Prop := ∃ a b z w, want a b z w p k u t r x y

/-- `r` selects either term or formula membership in the substitution table. -/
def required (f p k u : Nat) : Prop :=
  ∀ t r x y, request p k u t r x y →
    (if r = 0 then Terms f t else Forms f t) 0 x y

theorem request_of_ok (scope : Forms f 0 0 p p) (ok : Check f p k u) :
    required f p k u := by
  rintro t r x y ⟨a,b,z,w,req⟩
  rcases req with ⟨rfl,rfl,rfl,rfl⟩ | ⟨e,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,alt⟩ |
    ⟨e,eq,alt⟩
  · exact scope
  · rcases e with e|e
    · exact (ok.1 e).1
    · exact (ok.2.1 e).1
  · rcases alt with ⟨e,h⟩|⟨e,h⟩
    · obtain ⟨_,i,j,g,s⟩ := ok.1 e
      have same := g.symm.trans h
      simp only [join_eq] at same
      rw [← same.2.1.2,← same.2.2]
      exact s
    · obtain ⟨_,i,j,g,s⟩ := ok.2.1 e
      have same := g.symm.trans h
      simp only [join_eq] at same
      rw [← same.2.2.2,← same.2.1]
      exact s
  · obtain ⟨a',b',z',w',g,ta,tb,fz,fw⟩ := ok.2.2 e
    have same := g.symm.trans eq
    simp only [join_eq] at same
    obtain ⟨_,⟨_,rfl,rfl⟩,_,rfl,rfl⟩ := same
    rcases alt with ⟨rfl,rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ta
    · exact tb
    · exact fz
    · exact fw

def ask : P :=
  let a := E.var 23
  let b := E.var 24
  let z := E.var 25
  let w := E.var 26
  let p := E.var 10
  let k := E.var 7
  let u := E.var 8
  let t := E.var 12
  let r := E.var 22
  let x := E.var 13
  let y := E.var 21
  let j := fun (u v : E) => pair u v
  let imp := fun u v => j (.lit 7) (j u v)
  let kind := fun i => P.eq r (.lit i)
  let tag := fun i => P.eq k (.lit i)
  let zero := P.eq t (.lit 0)
  .either (.both (kind 1) (.both zero (.both (.eq x p) (.eq y p)))) <|
  .either (.both (.either (tag 20) (tag 23)) (.both (kind 0) (.both zero (.both (.eq x u) (.eq y u))))) <|
  .either (.both (kind 1) (.both (.eq t u)
    (.either (.both (tag 20) (.eq p (imp (j (.lit 9) x) y)))
      (.both (tag 23) (.eq p (imp y (j (.lit 10) x))))))) <|
  .both (tag 25) (.both (.eq p (imp (j (.lit 3) (j a b)) (imp z w)))
    (.either (.both (kind 0) (.both zero (.both (.eq x y) (.either (.eq x a) (.eq x b)))))
      (.both (kind 1) (.both (.eq x u)
        (.either (.both (.eq t a) (.eq y z)) (.both (.eq t b) (.eq y w)))))))

def probe : P :=
  .both ask (.either (.both (.eq (.var 22) (.lit 0)) (missing 0))
    (.both (.eq (.var 22) (.lit 1)) (missing 1)))

theorem probe_iff (ρ : Nat → Nat) :
    probe.limited L ρ ↔
    want (ρ 23) (ρ 24) (ρ 25) (ρ 26) (ρ 10) (ρ 7) (ρ 8) (ρ 12) (ρ 22) (ρ 13) (ρ 21) ∧
    ((ρ 22 = 0 ∧ Absent L (ρ 9) (ρ 12) 0 (ρ 13) (ρ 21)) ∨
     (ρ 22 = 1 ∧ Absent L (ρ 9) (ρ 12) 1 (ρ 13) (ρ 21))) :=
  and_congr Iff.rfl (or_congr (and_congr Iff.rfl (missing_iff ρ 0))
    (and_congr Iff.rfl (missing_iff ρ 1)))

def bad : P :=
  .ex 9 <| .ex 10 <| .both (.eq (.var 6) (pair (E.var 9) (.var 10))) <|
  .ex 12 <| .ex 22 <| .ex 13 <| .ex 21 <| .ex 23 <| .ex 24 <| .ex 25 <| .ex 26 probe

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ∃ f, f < L ∧ ∃ p, p < L ∧ ρ 6 = join f p ∧
    ∃ t, t < L ∧ ∃ r, r < L ∧ ∃ x, x < L ∧ ∃ y, y < L ∧
    ∃ a, a < L ∧ ∃ b, b < L ∧ ∃ z, z < L ∧ ∃ w, w < L ∧
    want a b z w p (ρ 7) (ρ 8) t r x y ∧
    ((r = 0 ∧ Absent L f t 0 x y) ∨ (r = 1 ∧ Absent L f t 1 x y)) := by
  let env := fun f p t r x y a b z w =>
    extend (extend (extend (extend (extend (extend (extend (extend (extend
      (extend ρ 9 f) 10 p) 12 t) 22 r) 13 x) 21 y) 23 a) 24 b) 25 z) 26 w
  change (∃ f, f < L ∧ ∃ p, p < L ∧ ρ 6 = join f p ∧
    ∃ t, t < L ∧ ∃ r, r < L ∧ ∃ x, x < L ∧ ∃ y, y < L ∧
    ∃ a, a < L ∧ ∃ b, b < L ∧ ∃ z, z < L ∧ ∃ w, w < L ∧
    probe.limited L (env f p t r x y a b z w)) ↔ _
  simp only [probe_iff]
  rfl

theorem no_report {ρ : Nat → Nat} (e : ρ 6 = join f p) (ok : required f p (ρ 7) (ρ 8)) :
    ¬ bad.limited L ρ := by
  intro s
  obtain ⟨f',_,p',_,g,t,_,r,_,x,_,y,_,a,_,b,_,z,_,w,_,req,h⟩ := (bad_iff ρ).mp s
  obtain ⟨rfl,rfl⟩ := join_eq.mp (e.symm.trans g)
  have seen := ok t r x y ⟨a,b,z,w,req⟩
  rcases h with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact absent_term seen m
  · exact absent_form seen m

theorem safe : Safe T bad := by
  intro G b D L ρ node fields
  have eq := node.symm.trans fields
  rw [ProofCode.tree.eq_def,join_eq] at eq
  apply no_report eq.1.symm
  apply request_of_ok (formula_iff.mpr ⟨b,rfl⟩)
  cases D <;> simp only [join_eq] at eq
  case logical_axiom ax =>
    rw [← eq.2.1,← eq.2.2]
    exact checked ax
  all_goals exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega⟩

theorem rejector : Rejector T (report bad) := RejectPath.rejector safe

theorem depth : Q5Bounds.Frontend.Uniform.testDepth (report bad) = 42 := rfl

/-- A single verifier includes the root, rule shape, term scope,
formula scope and the full substitutions for the three annotated tags. -/
def combined : P := .either RejectChecks.plain (report bad)

theorem combined_safe : Rejector T combined := RejectChecks.plain_safe.either rejector
theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,RejectChecks.plain_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst
end
-- END Q5Bounds.Q5.Lower.SubstReject

-- BEGIN Q5Bounds.Q5.Lower.TheoryCheck
section



/-! # Running the ZF schema check inside the arithmetic verifier

The inner table shadows the proof path in registers 2–4. It checks the
sentence in register 10. Its window ends at register 14. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open Inst (seen)
variable {L : Nat}

def slots (n k d i j : E) : P :=
  .either (.both (.lt i (Table.plus (Table.plus d k) (.lit 1))) (.eq j i))
    (.both (.neg (.lt i (Table.plus d (.lit 3)))) (.both
      (.lt i (Table.plus (Table.plus d (.lit 3)) n)) (.eq j (Table.plus i k))))

def rules (k : Nat) : P :=
  let n := E.var 15
  let d := E.var 16
  let i := E.var 17
  let j := E.var 18
  let u := E.var 19
  let v := E.var 20
  let body := fun t => Table.row 0 (pair (E.lit k) (pair n t))
  let small := fun x => P.lt (Table.plus (Table.plus n d) x) (.var 14)
  let add := fun x y => P.imp (small x) (.imp (small y) (body d x y))
  let slot := slots n (.lit k) d
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <| .all 20 <|
  .both (add (.lit 0) (.lit 0)) <|
  .both (.imp (slot i j) (.imp (slot u v)
    (.both (add (eqAt i u) (eqAt j v)) (add (memAt i u) (memAt j v))))) <|
  .both (.imp (body d i j) (.imp (body d u v) (add (op 7 i u) (op 7 j v)))) <|
  .imp (body (Table.plus d (.lit 1)) i j) (add (allAt i) (allAt j))

def closeRules : P :=
  let n := E.var 15
  let p := E.var 16
  let q := E.var 17
  let body := fun k => Table.row 0 (pair (E.lit k) (pair n (.lit 0)))
  let axiomAt := fun m x => Table.row 1 m x (.lit 0)
  let add := fun x => P.imp (.lt (Table.plus n x) (.var 14)) (axiomAt n x)
  .all 15 <| .all 16 <| .all 17 <|
  .both (.imp (body 0 p p) (add (sepAt p))) <|
  .both (.imp (body 1 p q) (add (collAt p q)))
    (.imp (axiomAt (Table.plus n (.lit 1)) p) (add (allAt p)))

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
    .both (.lt (.var 10) (.var 14)) <|
    .both (.both (rules 0) (.both (rules 1) closeRules))
      (.neg (Table.row 1 (.lit 0) (.var 10) (.lit 0)))

private theorem slot_iff (ρ : Nat → Nat) (n k d i j : E) :
    (slots n k d i j).limited L ρ ↔
      Slot (n.eval ρ) (k.eval ρ) (d.eval ρ) (i.eval ρ) (j.eval ρ) :=
  or_congr Iff.rfl (and_congr not_lt Iff.rfl)

open private Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row
  from Hub.MatrixEvalTable
private theorem aval (ρ : Nat → Nat) (i j : E) :
    (Table.plus i j).eval ρ = i.eval ρ + j.eval ρ := rfl
private theorem atSeen (L l c m k d x y : Nat) :
    (pair k (pair d (pair x y)) < l ∧
      ∃ q, q < L ∧ c = q * (m * (pair k (pair d (pair x y)) + 1) + 1) + 1) ↔
    seen L l c m k d x y := Iff.rfl

private theorem natPair (a b : Nat) : pair a b = join a b := rfl
private theorem natNum (i : Nat) : num i = i := rfl

set_option maxHeartbeats 280000 in
private theorem rules_iff (ρ : Nat → Nat) (k : Nat) :
    (rules k).limited L ρ ↔ Rules L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0) k := by
  simp (config := {decide := true}) only [Rules,force,rel,rules,eqAt,memAt,bvar,op,allAt,P.limited,
    slot_iff,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

set_option maxHeartbeats 280000 in
private theorem close_iff (ρ : Nat → Nat) :
    closeRules.limited L ρ ↔ Close L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0)
      (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [Close,flag,rel,ax,closeRules,sepAt,collAt,someAt,memAt,bvar,op,allAt,
    P.limited,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

theorem missing_iff (ρ : Nat → Nat) : missing.limited L ρ ↔ Missing L (ρ 10) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ ρ 10 < M ∧
    ((rules 0).limited L (S M l c m) ∧ (rules 1).limited L (S M l c m) ∧
      closeRules.limited L (S M l c m)) ∧ ¬ seen L l c m 1 0 (ρ 10) 0) ↔ _
  simp only [rules_iff,close_iff]
  rfl
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
end
-- END Q5Bounds.Q5.Lower.TheoryCheck

-- BEGIN Q5Bounds.Q5.Lower.RootBounded
section




/-! # Finite, unbounded-depth rejection certificate for malformed bounded matrices -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open CodePair (join)
open RejectPath

open Inst (seen force)

variable {L M n d x y : Nat} {T A : Rows}

def Closed (L M : Nat) (T A : Rows) : Prop :=
  ∀ n, n < L → ∀ d, d < L → ∀ x, x < L → ∀ y, y < L →
    (x < n → force M T n d (bvar (x+d))) ∧
    force M T n d (zero Nat) ∧
    (T n d x → force M T n d (succ x)) ∧
    (T n d x → T n d y → force M T n d (binary 2 x y) ∧ force M T n d (binary 3 x y)) ∧
    force M A n 0 (join 0 0) ∧ force M A n 0 (join 1 0) ∧
    (T n 0 x → T n 0 y → force M A n 0 (equal x y)) ∧
    (T n 1 x → T n 1 y → force M A n 0 (ltCode x y)) ∧
    (A n 0 x → force M A n 0 (join 4 x)) ∧
    (4 < d → d < 9 → A n 0 x → A n 0 y → force M A n 0 (op d x y)) ∧
    (T n 2 x → A (n+1) 0 y → force M A n 0 (exCode x y) ∧ force M A n 0 (allCode x y))

private theorem pair (a b : Nat) : a+b ≤ join a b := Nat.add_le_pair ..
private theorem bin (k x y : Nat) : x+y+2 ≤ binary k x y := by
  have := pair 2 (join k (join x (join y 0)))
  have := pair k (join x (join y 0))
  have := pair x (join y 0)
  have := pair y 0
  change _ ≤ join 2 (join k (join x (join y 0)))
  omega
private theorem atom (x y : Nat) : x+y ≤ equal x y :=
  (pair ..).trans ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))
private theorem quantBd (k x : Nat) : k+x ≤ quant k x :=
  (Nat.add_le_add_left (Nat.right_le_pair 0 x) k).trans (pair ..)
private theorem lessBd (x y : Nat) : x+y+2 ≤ ltCode x y := by
  let e := succ (bvar 0)
  change _ ≤ quant 10 (equal (binary 2 x e) y)
  have := quantBd 10 (equal (binary 2 x e) y)
  have := atom (binary 2 x e) y
  have := bin 2 x e
  omega
private theorem opBd (k x y : Nat) : k+x+y ≤ op k x y := by
  change _ ≤ join k (join x y)
  have := pair k (join x y)
  have := pair x y
  omega
private theorem guards (k j x y : Nat) :
    x+y+2 ≤ quant k (op j (ltCode (bvar 1) x) y) := by
  have := quantBd k (op j (ltCode (bvar 1) x) y)
  have := opBd j (ltCode (bvar 1) x) y
  have := lessBd (bvar 1) x
  omega

theorem Closed.terms (c : Closed L M T A) (hl : M < L) (h : Num n d x)
    (size : n+d+x < M) : T n d x := by
  have hn : n < L := by omega
  have hd : d < L := by omega
  have z : 0 < L := by omega
  induction h with
  | @var i lt => exact (c n hn d hd i (by omega) 0 z).1 lt size
  | nil => exact (c n hn d hd 0 z 0 z).2.1 size
  | @next x _ ih =>
    have : x ≤ succ x := by
      change x ≤ join 2 (join 1 (join x 0))
      exact (Nat.left_le_pair x 0).trans
        ((Nat.right_le_pair 1 _).trans (Nat.right_le_pair 2 _))
    exact (c n hn d hd x (by omega) 0 z).2.2.1 (ih (by omega)) size
  | @bin k x y hk _ _ ih jh =>
    have := bin k x y
    have r := (c n hn d hd x (by omega) y (by omega)).2.2.2.1 (ih (by omega)) (jh (by omega))
    rcases hk with rfl|rfl
    · exact r.1 size
    · exact r.2 size

theorem Closed.forms (c : Closed L M T A) (hl : M < L) (h : Valid n x)
    (size : n+0+x < M) : A n 0 x := by
  have z : 0 < L := by omega
  induction h with
  | @bot n => exact (c n (by omega) 0 z 0 z 0 z).2.2.2.2.1 size
  | @top n => exact (c n (by omega) 0 z 0 z 0 z).2.2.2.2.2.1 size
  | @eq n x y a b =>
    have := atom x y
    exact (c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.1
      (c.terms hl a (by omega)) (c.terms hl b (by omega)) size
  | @less n x y a b =>
    have := lessBd x y
    exact (c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.1
      (c.terms hl a (by omega)) (c.terms hl b (by omega)) size
  | @neg n x _ ih =>
    have := pair 4 x
    exact (c n (by omega) 0 z x (by omega) 0 z).2.2.2.2.2.2.2.2.1 (ih (by omega)) size
  | @bin n k x y lo hi _ _ ih jh =>
    have := opBd k x y
    exact (c n (by omega) k (by omega) x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.1
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) (jh (by omega)) size
  | @ex n x y a _ ih =>
    have : x+y+2 ≤ exCode x y := guards 10 5 x y
    exact ((c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.2
      (c.terms hl a (by omega)) (ih (by omega))).1 size
  | @all n x y a _ ih =>
    have : x+y+2 ≤ allCode x y := guards 9 7 x y
    exact ((c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.2
      (c.terms hl a (by omega)) (ih (by omega))).2 size

def rules : P :=
  let n := E.var 15
  let d := E.var 16
  let x := E.var 17
  let y := E.var 18
  let z := E.lit 0
  let j := fun (a b : E) => Coding.pair a b
  let T := fun e => Table.row 0 n e
  let A := Table.row 1 n z
  let hit := fun k d a => P.imp (.lt (Table.plus (Table.plus n d) a) (.var 14)) (Table.row k n d a)
  let f := hit 1 z
  let u := hit 0 d
  .all 15 <| .all 16 <| .all 17 <| .all 18 <|
  .both (.imp (.lt x n) (u (bvar (Table.plus x d)))) <|
  .both (u (zero E)) <|
  .both (.imp (T d x) (u (succ x))) <|
  .both (.imp (T d x) (.imp (T d y) (.both (u (binary 2 x y)) (u (binary 3 x y))))) <|
  .both (f (j z z)) <| .both (f (j (.lit 1) z)) <|
  .both (.imp (T z x) (.imp (T z y) (f (equal x y)))) <|
  .both (.imp (T (.lit 1) x) (.imp (T (.lit 1) y) (f (ltCode x y)))) <|
  .both (.imp (A x) (f (j (.lit 4) x))) <|
  .both (.imp (.lt (.lit 4) d) (.imp (.lt d (.lit 9)) (.imp (A x) (.imp (A y) (f (j d (j x y))))))) <|
  .imp (T (.lit 2) x) (.imp (Table.row 1 (Table.plus n (.lit 1)) z y)
    (.both (f (exCode x y)) (f (allCode x y))))

open private Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row from Hub.MatrixEvalTable

open TheoryCode (aval atSeen natPair natNum)
set_option maxHeartbeats 480000 in
theorem rules_iff (ρ : Nat → Nat) : rules.limited L ρ ↔
    Closed L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [Closed,force,rules,bvar,op,zero,succ,app,binary,
    equal,ltCode,exCode,allCode,quant,P.limited,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,
    Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

def Miss (L x : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    1+0+x < M ∧ Closed L M (seen L l c m 0) (seen L l c m 1) ∧ ¬ seen L l c m 1 1 0 x

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (.lit 1) (.var 9)) (.var 14)) <|
  .both rules (.neg (Table.row 1 (.lit 1) (.lit 0) (.var 9)))

theorem missing_iff (ρ : Nat → Nat) : missing.limited L ρ ↔ Miss L (ρ 9) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    1+0+ρ 9 < M ∧ rules.limited L (S M l c m) ∧ ¬ seen L l c m 1 1 0 (ρ 9)) ↔ _
  simp only [rules_iff]
  rfl

theorem no_miss (ok : Valid 1 x) : ¬ Miss L x := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,h,miss⟩
  exact miss (h.forms hl ok size)

def bad : P := .ex 9 (.ex 10 (.both (.eq (.var 1) (Coding.pair (E.var 9) (.var 10))) missing))

theorem bad_iff {z t : Nat} :
    bad.limited L (data z (join x t)) ↔ x < L ∧ t < L ∧ Miss L x := by
  change (∃ i, i < L ∧ ∃ j, j < L ∧ join x t = join i j ∧
    missing.limited L (extend (extend (data z (join x t)) 9 i) 10 j)) ↔ _
  simp only [missing_iff,CodePair.join_eq]
  constructor
  · rintro ⟨_,lt,_,ht,⟨rfl,rfl⟩,r⟩; exact ⟨lt,ht,r⟩
  · rintro ⟨lt,ht,r⟩; exact ⟨_,lt,_,ht,⟨rfl,rfl⟩,r⟩

theorem safe {T : YesMetaZFC.Logic.FirstOrder.Theory LaverWA0.WholenessProof.lang} :
    Rejector T bad := by
  intro p hp D z L hit
  exact no_miss (valid hp) (bad_iff.mp hit).2.2

theorem depth : Q5Bounds.Frontend.Uniform.testDepth bad = 28 := rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
end
-- END Q5Bounds.Q5.Lower.RootBounded

-- BEGIN Q5Bounds.Q5.Lower.SubstUnarySyntax
section


/-! # Numerical translation rules for the unary Hilbert inferences

Generalisation changes the newest free variable into a bound one at
the traversal depth. Strengthening compares the conclusion with its
weakened copy in the premise. A free substitution traverses a coded
list of open terms with one field for each premise variable.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open VariableSubstitution (liftBound weakenBound boundId freeId)
open Inst
open private Rigid Rigid.free rigid index_lt Fits Fits.mk Fits.forms Fits.readForm from Hub.MatrixEvalTable

inductive Entry : Nat → Nat → Nat → Prop
  | head {x s} : Entry (join 1 (join x s)) 0 x
  | tail {x s i y} (h : Entry s i y) : Entry (join 1 (join x s)) (i+1) y

inductive Scoped (f : Nat) : Nat → Prop
  | free {i} (lt : i < f) : Scoped f (join 1 i)
  | app {x} (h : Scoped f x) : Scoped f (join 2 (join x 0))

inductive ArrayOf (f : Nat) : Nat → Nat → Prop
  | empty : ArrayOf f 0 0
  | cons {n s x} (h : Scoped f x) (r : ArrayOf f n s) : ArrayOf f (n+1) (join 1 (join x s))

inductive Image : Nat → Nat → Nat → Nat → Nat → Prop
  | top {s d} : Image 29 s d 0 (join 0 d)
  | drop {s d i} : Image 29 s d (i+1) (join 1 i)
  | push {s d i} : Image 30 s d i (join 1 (i+1))
  | get {s d i y} (h : Entry s i y) : Image 31 s d i y

def Terms (f k₀ s d x y : Nat) : Prop := ∃ c, Cert.MappedTerms (Image k₀ s) f 0 d x y c
def Forms (f k₀ s d x y : Nat) : Prop := ∃ c, Cert.MappedForms (Image k₀ s) f 0 d x y c

variable {B C F G : SortContext lang} {s : lang.SortSymbol} {k₀ v d i x y : Nat}

theorem Entry.unique (a : Entry v i x) (b : Entry v i y) : x = y := by
  induction a generalizing y with
  | @head x s =>
    generalize e : join 1 (join x s) = j at b
    cases b
    exact (join_eq.mp (join_eq.mp e).2).1
  | @tail x s i z _ ih =>
    generalize e : join 1 (join x s) = j at b
    cases b with
    | tail h =>
      obtain ⟨_,rfl⟩ := join_eq.mp (join_eq.mp e).2
      exact ih h

theorem Image.unique (a : Image k₀ v d i x) (b : Image k₀ v d i y) : x = y := by
  cases a <;> cases b <;> first | rfl | exact Entry.unique (by assumption) (by assumption)

private theorem entry (σ : VariableSubstitution lang F [] G) (i : Variable F s) :
    Entry (LineCode.subst σ) i.index (term (σ i)) := by
  induction i with
  | here => rw [LineCode.subst]; exact .head
  | there i ih =>
    rw [LineCode.subst]
    exact .tail (ih (fun j => σ (.there j)))

private theorem scope (a : OpenTerm lang F ()) : Scoped F.length (term a) := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact .free (index_lt i)
  | .app () (.cons x .nil) => exact .app (scope x)
termination_by termSize a
decreasing_by simp [termSize,argsSize]

theorem array_of (σ : VariableSubstitution lang F [] G) :
    ArrayOf G.length F.length (LineCode.subst σ) := by
  induction F with
  | nil => exact .empty
  | cons s F ih =>
    rw [LineCode.subst]
    exact .cons (scope (σ .here)) (ih (fun j => σ (.there j)))

theorem from_array (a : ArrayOf G.length F.length v) :
    ∃ σ : VariableSubstitution lang F [] G, LineCode.subst σ = v := by
  have read {i} (s : Scoped G.length i) : ∃ x : OpenTerm lang G (), term x = i := by
    apply Inst.term_iff.mp
    induction s with
    | free lt => exact ⟨_,.free lt rfl⟩
    | app _ ih =>
      obtain ⟨_,e⟩ := ih
      exact ⟨_,.app e⟩
  induction F generalizing v with
  | nil => cases a; exact ⟨(fun i => nomatch i),rfl⟩
  | cons s F ih =>
    cases a with
    | cons p r =>
      obtain ⟨t,rfl⟩ := read p
      obtain ⟨σ,rfl⟩ := ih r
      refine ⟨VariableSubstitution.cons t σ,?_⟩
      rw [LineCode.subst]
      rfl

private theorem mapped {β : VariableSubstitution lang [] C G} {σ : VariableSubstitution lang F C G}
    (h : ∀ i : Variable F (),
      (Rigid (σ i) ∧ ∀ e, Image k₀ v e i.index (term (σ i))) ∨
      ∃ j, σ i = .bvar j ∧ j.index = 0 ∧ ∀ e, Image k₀ v e i.index (join 0 e))
    (p : OpenFormula lang F) :
    Forms F.length k₀ v 0 (formula p) y ↔ formula (p.substituteMapped β σ) = y := by
  have fit := Fits.mk (I := Image k₀ v) (t := 0) (d := 0) (β := β) (σ := σ) Image.unique (fun _ lt => by omega) (fun nz => (nz rfl).elim) (fun i => nomatch i) h
  constructor
  · rintro ⟨_,r⟩
    obtain ⟨a,e,b⟩ := Fits.readForm fit r
    rw [LineCode.formula_injective e] at b
    exact b
  · rintro rfl
    exact Fits.forms fit p

theorem generalize_iff (a : OpenFormula lang (() :: F)) :
    Forms (F.length+1) 29 0 0 (formula a) y ↔ formula a.abstractFreeTop = y := by
  apply mapped (β := VariableSubstitution.abstractBound (σ := lang) (bound := []) ())
    (σ := VariableSubstitution.abstractFreeTop)
  intro i
  cases i with
  | here => exact .inr ⟨.here,rfl,rfl,fun _ => .top⟩
  | there i => exact .inl ⟨Rigid.free i,fun _ => .drop⟩

theorem strengthen_iff (a : OpenFormula lang F) :
    Forms F.length 30 0 0 (formula a) y ↔ formula (a.weakenFree ()) = y := by
  have e : a.weakenFree () = a.substituteMapped boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken (Γ := F) ())) :=
    (Formula.substituteMapped_of_renaming _ a).symm
  rw [e]
  apply mapped
  exact fun i => .inl ⟨Rigid.free (.there i),fun _ => .push⟩

theorem substitute_iff (a : OpenFormula lang F) (σ : VariableSubstitution lang F [] G) :
    Forms F.length 31 (LineCode.subst σ) 0 (formula a) y ↔ formula (a.substituteFree σ) = y := by
  apply mapped (β := boundId) (σ := σ)
  exact fun i => .inl ⟨rigid (σ i),fun _ => .get (entry σ i)⟩

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnarySyntax

-- BEGIN Q5Bounds.Q5.Lower.SubstUnaryClosure
section




/-! # Finite closure for the three unary transformations

Rows for list lookup, term scope and list typing share the search
limit with the comparison of formulas. A sublist can be much larger
than an individual field. Its bound is kept separate.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open CodePair (join)
open Inst (force)
variable {M L f k₀ v d x y : Nat} {J T A S V : Rows}

def Closed (L M f k₀ v : Nat) (J T A : Rows) : Prop :=
  Inst.Rules L M
    (fun d a _ => (k₀ = 29 → 0 < f → force M T d (join 1 0) (join 0 d)) ∧
      (k₀ = 29 → a+1 < f → force M T d (join 1 (a+1)) (join 1 a)))
    (fun d a y => (k₀ = 30 → a < f → force M T d (join 1 a) (join 1 (a+1))) ∧
      (k₀ = 31 → a < f → J v a y → force M T d (join 1 a) y)) T A

private theorem pair (a b : Nat) : a + b ≤ join a b := Nat.add_le_pair ..

theorem Closed.terms (h : Closed L M f k₀ v J T A) (hl : M < L)
    (look : ∀ i y, i < M → y < M → Entry v i y → J v i y) (s : Terms f k₀ v d x y)
    (size : d+x+y < M) : T d x y := by
  have z : 0 < L := by omega
  have hd : d < L := by omega
  obtain ⟨_,s⟩ := s
  induction s with
  | insert nz => exact (nz rfl).elim
  | @bound i lt => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).1 lt size
  | @free i y lt m =>
    have := pair 1 i
    cases m with
    | top => exact (h d hd 0 z 0 z 0 z 0 z 0 z).2.1.1 rfl lt size
    | @drop _ _ a => exact (h d hd a (by omega) 0 z 0 z 0 z 0 z).2.1.2 rfl lt size
    | push => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).2.2.1.1 rfl lt size
    | get e =>
      exact (h d hd i (by omega) 0 z 0 z y (by omega) 0 z).2.2.1.2 rfl lt
        (look i y (by omega) (by omega) e) size
  | @app a b _ _ ih =>
    have := pair a 0
    have := pair b 0
    have := pair 2 (join a 0)
    have := pair 2 (join b 0)
    exact (h d hd a (by omega) 0 z b (by omega) 0 z 0 z).2.2.2.1 (ih (by omega)) size

theorem Closed.forms (h : Closed L M f k₀ v J T A) (hl : M < L)
    (look : ∀ i y, i < M → y < M → Entry v i y → J v i y) (s : Forms f k₀ v d x y)
    (size : d+x+y < M) : A d x y :=
  Inst.Rules.complete (I := Image k₀ v) (f := f) (t := 0) h hl
    (fun m => h.terms hl look m) s size

def Extra (L M f : Nat) (J S V : Rows) : Prop :=
  ∀ a, a < L → ∀ b, b < L → ∀ x, x < L → ∀ y, y < L →
    (join 1 (join a b) < M → J (join 1 (join a b)) 0 a) ∧
    (J b x y → join 1 (join a b) < M → x+1 < M → y < M → J (join 1 (join a b)) (x+1) y) ∧
    (a < f → join 1 a < M → S 0 (join 1 a) 0) ∧
    (S 0 a 0 → join 2 (join a 0) < M → S 0 (join 2 (join a 0)) 0) ∧
    (0 < M → V 0 0 0) ∧
    (S 0 a 0 → V x b 0 → x+1 < M → join 1 (join a b) < M → V (x+1) (join 1 (join a b)) 0)

theorem Extra.look (h : Extra L M f J S V) (hl : M < L) (hv : v < M)
    (i y : Nat) (hi : i < M) (hy : y < M) (e : Entry v i y) : J v i y := by
  have z : 0 < L := by omega
  induction e with
  | @head a b =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) 0 z 0 z).1 hv
  | @tail a b x y _ ih =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) x (by omega) y (by omega)).2.1
      (ih (by omega) (by omega) hy) hv hi hy

theorem Extra.scope (h : Extra L M f J S V) (hl : M < L) (a : Scoped f x) (hx : x < M) :
    S 0 x 0 := by
  have z : 0 < L := by omega
  induction a with
  | @free i lt =>
    have := pair 1 i
    exact (h i (by omega) 0 z 0 z 0 z).2.2.1 lt hx
  | @app i _ ih =>
    have := pair 2 (join i 0)
    have := pair i 0
    exact (h i (by omega) 0 z 0 z 0 z).2.2.2.1 (ih (by omega)) hx

theorem Extra.array (h : Extra L M f J S V) (hl : M < L) (r : ArrayOf f x y)
    (hx : x < M) (hy : y < M) : V x y 0 := by
  have z : 0 < L := by omega
  induction r with
  | empty => exact (h 0 z 0 z 0 z 0 z).2.2.2.2.1 hx
  | @cons n b a first _ ih =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) n (by omega) 0 z).2.2.2.2.2
      (h.scope hl first (by omega)) (ih (by omega) (by omega)) hx hy

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnaryClosure

-- BEGIN Q5Bounds.Q5.Lower.SubstUnaryRows
section



/-! # One finite certificate handling all three unary rules -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open Inst (seen)

variable {M L f n k v x y : Nat}

def Good (f n k v x y : Nat) : Prop :=
  Forms n k v 0 x y ∧ (k = 31 → ArrayOf f n v)

def Miss (L f n k v x y : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    0+x+y < M ∧ v < M ∧ n < M ∧
    Extra L M f (seen L l c m 2) (seen L l c m 3) (seen L l c m 4) ∧
    Closed L M n k v (seen L l c m 2) (seen L l c m 0) (seen L l c m 1) ∧
    (¬ seen L l c m 1 0 x y ∨ (k = 31 ∧ ¬ seen L l c m 4 n v 0))

theorem no_miss (g : Good f n k v x y) : ¬ Miss L f n k v x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,hv,hn,aux,h,miss|⟨e,miss⟩⟩
  · exact miss (h.forms hl (aux.look hl hv) g.1 size)
  · exact miss (aux.array hl (g.2 e) hn hv)

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnaryRows

-- BEGIN Q5Bounds.Q5.Lower.SubstUnaryCode
section


/-! # Arithmetic compilation of the unary comparison table -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
open CodePair (join)
open Inst (seen)
variable {L : Nat}

/-- Table lookup uses tag 2, free term scope tag 3 and the
substitution list tag 4. -/
def extraCheck : P :=
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let f := E.var 9
  let small := fun p => P.lt p (.var 14)
  let z := E.lit 0
  let i := Table.plus x (.lit 1)
  let cons := op 1 a b
  let fr := Coding.pair (E.lit 1) a
  let app := op 2 a z
  let J := Table.row 2
  let S := fun p => Table.row 3 z p z
  let V := fun n s => Table.row 4 n s z
  .all 16 <| .all 17 <| .all 18 <| .all 19 <|
  .both (.imp (small cons) (J cons z a)) <|
  .both (.imp (J b x y) (.imp (small cons) (.imp (small i) (.imp (small y) (J cons i y))))) <|
  .both (.imp (.lt a f) (.imp (small fr) (S fr))) <|
  .both (.imp (S a) (.imp (small app) (S app))) <|
  .both (.imp (small z) (V z z)) <|
  .imp (S a) (.imp (V x b) (.imp (small i) (.imp (small cons) (V i cons))))

private theorem extra_iff (ρ : Nat → Nat) :
    extraCheck.limited L ρ ↔ Extra L (ρ 14) (ρ 9)
      (seen L (ρ 2) (ρ 3) (ρ 4) 2) (seen L (ρ 2) (ρ 3) (ρ 4) 3)
      (seen L (ρ 2) (ρ 3) (ρ 4) 4) := Iff.rfl

def closeCheck : P :=
  let d := E.var 15
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let k := E.var 20
  let f := E.var 10
  let tag := E.var 7
  let is := fun i => P.eq tag (.lit i)
  let succ := fun a => Table.plus a (.lit 1)
  let t := E.var 12
  let atD := fun i u v => Table.row i d u v
  let T := atD 0
  let A := atD 1
  let hit := fun (R : E → E → P) u v =>
    P.imp (.lt (Table.plus (Table.plus d u) v) (.var 14)) (R u v)
  let j := fun (u v : E) => Coding.pair u v
  let bnd := j (.lit 0)
  let fr := j (.lit 1)
  let app := fun u => j (.lit 2) (j u (.lit 0))
  let rel := fun u v => j (.lit 2) (j u (j v (.lit 0)))
  let eq := fun u v => j (.lit 3) (j u v)
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <| .all 20 <|
  .both (.imp (.lt a d) (hit T (bnd a) (bnd a))) <|
  .both (.both (.imp (is 29) (.imp (.lt (.lit 0) f) (hit T (fr (.lit 0)) (bnd d))))
               (.imp (is 29) (.imp (.lt (succ a) f) (hit T (fr (succ a)) (fr a))))) <|
  .both (.both (.imp (is 30) (.imp (.lt a f) (hit T (fr a) (fr (succ a)))))
               (.imp (is 31) (.imp (.lt a f) (.imp (Table.row 2 t a y) (hit T (fr a) y))))) <|
  .both (.imp (T a x) (hit T (app a) (app x))) <|
  .both (hit A (bnd (.lit 0)) (bnd (.lit 0))) <|
  .both (hit A (fr (.lit 0)) (fr (.lit 0))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (rel a b) (rel x y)))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (eq a b) (eq x y)))) <|
  .both (.imp (A a x) (hit A (j (.lit 4) a) (j (.lit 4) x))) <|
  .both (.imp (.lt (.lit 4) k) (.imp (.lt k (.lit 9))
    (.imp (A a x) (.imp (A b y) (hit A (j k (j a b)) (j k (j x y))))))) <|
  .imp (.lt (.lit 8) k) (.imp (.lt k (.lit 11))
    (.imp (Table.row 1 (Table.plus d (.lit 1)) a x) (hit A (j k a) (j k x))))

set_option maxHeartbeats 1000000 in
private theorem close_iff (ρ : Nat → Nat) :
    closeCheck.limited L ρ ↔ Closed L (ρ 14) (ρ 10) (ρ 7) (ρ 12)
      (seen L (ρ 2) (ρ 3) (ρ 4) 2)
      (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [closeCheck,P.limited,Table.row,Table.plus,Table.times,
    Table.one,Table.pair_eval,E.eval,Op.eval,extend,if_true,if_false]
  rfl

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (Table.plus (.lit 0) (.var 13)) (.var 21)) (.var 14)) <|
  .both (.lt (.var 12) (.var 14)) <|
  .both (.lt (.var 10) (.var 14)) <|
  .both extraCheck <| .both closeCheck <|
  .either (.neg (Table.row 1 (.lit 0) (.var 13) (.var 21)))
    (.both (.eq (.var 7) (.lit 31)) (.neg (Table.row 4 (.var 10) (.var 12) (.lit 0))))

theorem missing_iff (ρ : Nat → Nat) :
    missing.limited L ρ ↔ Miss L (ρ 9) (ρ 10) (ρ 7) (ρ 12) (ρ 13) (ρ 21) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+ρ 13+ρ 21 < M ∧
    ρ 12 < M ∧ ρ 10 < M ∧ extraCheck.limited L (S M l c m) ∧ closeCheck.limited L (S M l c m) ∧
      (¬ seen L l c m 1 0 (ρ 13) (ρ 21) ∨ (ρ 7 = 31 ∧ ¬ seen L l c m 4 (ρ 10) (ρ 12) 0))) ↔ _
  simp only [close_iff,extra_iff]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnaryCode

-- BEGIN Q5Bounds.Q5.Lower.SubstUnaryReject
section



/-! # The arithmetic test on actual unary proof nodes -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open Coding (pair)
open LineCode (formula term)
open ProofCode (tree)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header Q5Bounds.Q5.Lower.MatrixEval.RejectPath.logicalTag from Hub.RejectPath

variable {T : Theory lang} {L h k u f n v x y a l : Nat}

def Select (h k u f n v x y a l : Nat) : Prop :=
  (k = 29 ∧ h = join f (join a y) ∧ u = join (join n x) l ∧ v = 0) ∨
  (k = 30 ∧ h = join f x ∧ u = join (join a y) l ∧ n = f ∧ v = 0) ∨
  (k = 31 ∧ h = join f y ∧ u = join v (join (join n x) l))

def Shape (k f n a : Nat) : Prop :=
  (k = 29 → n = f+1 ∧ a = 9) ∧ (k = 30 → a = f+1)

def selectTest : P :=
  let j := fun (a b : E) => Coding.pair a b
  let h := E.var 6
  let k := E.var 7
  let u := E.var 8
  let f := E.var 9
  let n := E.var 10
  let v := E.var 12
  let x := E.var 13
  let y := E.var 21
  let a := E.var 22
  let l := E.var 23
  let zero := P.eq v (.lit 0)
  let tag := fun i => P.eq k (.lit i)
  .either (.both (tag 29) (.both (.eq h (j f (j a y))) (.both (.eq u (j (j n x) l)) zero))) <|
  .either (.both (tag 30) (.both (.eq h (j f x)) (.both (.eq u (j (j a y) l))
    (.both (.eq n f) zero)))) <|
  .both (tag 31) (.both (.eq h (j f y)) (.eq u (j v (j (j n x) l))))

def shapeTest : P :=
  let succ := Table.plus (.var 9) (.lit 1)
  .both (.imp (.eq (.var 7) (.lit 29)) (.both (.eq (.var 10) succ) (.eq (.var 22) (.lit 9))))
    (.imp (.eq (.var 7) (.lit 30)) (.eq (.var 22) succ))

def inspect : P := .both selectTest (.either (.neg shapeTest) missing)

def bad : P :=
  .ex 9 <| .ex 10 <| .ex 12 <| .ex 13 <| .ex 21 <| .ex 22 <| .ex 23 inspect

theorem inspect_iff (ρ : Nat → Nat) :
    inspect.limited L ρ ↔ Select (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 12) (ρ 13) (ρ 21) (ρ 22) (ρ 23) ∧
    (¬ Shape (ρ 7) (ρ 9) (ρ 10) (ρ 22) ∨ Miss L (ρ 9) (ρ 10) (ρ 7) (ρ 12) (ρ 13) (ρ 21)) :=
  and_congr Iff.rfl (or_congr Iff.rfl (missing_iff ρ))

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ∃ f, f < L ∧ ∃ n, n < L ∧ ∃ v, v < L ∧ ∃ x, x < L ∧
      ∃ y, y < L ∧ ∃ a, a < L ∧ ∃ l, l < L ∧ Select (ρ 6) (ρ 7) (ρ 8) f n v x y a l ∧
      (¬ Shape (ρ 7) f n a ∨ Miss L f n (ρ 7) v x y) := by
  let env := fun f n v x y a l =>
    extend (extend (extend (extend (extend (extend (extend ρ 9 f) 10 n) 12 v) 13 x) 21 y) 22 a) 23 l
  change (∃ f, f < L ∧ ∃ n, n < L ∧ ∃ v, v < L ∧ ∃ x, x < L ∧
    ∃ y, y < L ∧ ∃ a, a < L ∧ ∃ l, l < L ∧ inspect.limited L (env f n v x y a l)) ↔ _
  simp only [inspect_iff]
  rfl

theorem good_node {F : SortContext lang} {p : OpenFormula lang F}
    (D : HilbertDerivation T F p) (e : tree D = join h (join k u))
    (read : Select h k u f n v x y a l) :
    Shape k f n a ∧ Good f n k v x y := by
  have ge : 29 ≤ k := by rcases read with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩ <;> omega
  rw [tree.eq_def,join_eq] at e
  obtain ⟨rfl,e⟩ := e
  cases D <;> simp only [join_eq] at e <;> obtain ⟨rfl,rfl⟩ := e
  case logical_axiom ax =>
    have := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.logicalTag ax
    omega
  case modus_ponens => omega
  case theory_axiom => omega
  case forall_generalization D =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨_,hp,hu,rfl⟩|⟨no,_⟩|⟨no,_⟩
    · rw [Formula.forallFreeTop,formula,join_eq,join_eq] at hp
      rw [he,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl,rfl⟩ := hp
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun _ => ⟨rfl,rfl⟩,fun e => by omega⟩,(generalize_iff _).mpr rfl,fun e => by omega⟩
    all_goals cases no
  case free_strengthening D =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨no,_⟩|⟨_,hp,hu,rfl,rfl⟩|⟨no,_⟩
    · cases no
    · rw [join_eq] at hp
      rw [he,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl⟩ := hp
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun e => by omega,fun _ => rfl⟩,(strengthen_iff _).mpr rfl,fun e => by omega⟩
    · cases no
  case free_substitution D σ =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨no,_⟩|⟨no,_⟩|⟨_,hp,hu⟩
    · cases no
    · cases no
    · rw [join_eq] at hp
      rw [he,join_eq,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl⟩ := hp
      obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun e => by omega,fun e => by omega⟩,
        (substitute_iff _ σ).mpr rfl,fun _ => array_of σ⟩

theorem safe : Safe T bad := by
  intro G b D L ρ node fields hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,no⟩ := (bad_iff ρ).mp hit
  obtain ⟨shape,ok⟩ := good_node D (node.symm.trans fields) read
  exact no.elim (fun x => x shape) (no_miss ok)

def combined : P := .either Inst.combined (report bad)

theorem combined_safe : Rejector T combined := Inst.combined_safe.either (rejector safe)

theorem depth : Q5Bounds.Frontend.Uniform.testDepth (report bad) = 42 := rfl

theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,Inst.combined_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnaryReject

-- BEGIN Q5Bounds.Q5.Lower.TheoryReject
section





/-! # The theory-axiom tag in the arithmetic checker

Closed axioms are matched by traversing a fixed term built from pairs.
The two infinite schemas use their own finite rejection table. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.read_fixed
  from Hub.RejectPath
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern.eval_read
  from Hub.RejectPath

variable {L n b t f p k u : Nat}

private def matchesCode (s : Sentence lang) : P :=
  let z := E.lit 0
  .eq (.var 10) ((Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed s).read z z z z)

private theorem matchesCode_iff (s : Sentence lang) (ρ : Nat → Nat) :
    (matchesCode s).limited L ρ ↔ ρ 10 = formula s := by
  simp only [matchesCode,P.limited,Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern.eval_read,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.read_fixed,E.eval]

private def coreList : List PureZFCore.Axiom :=
  [.extensionality,.pairing,.union,.powerSet,.infinity,.foundation]

private def anyCore : List PureZFCore.Axiom → P
  | [] => .lt (.lit 0) (.lit 0)
  | a::as => .either (matchesCode (pureSentence (PureZFCore.sentence a))) (anyCore as)

private theorem core_iff (as : List PureZFCore.Axiom) (ρ : Nat → Nat) :
    (anyCore as).limited L ρ ↔ ∃ a ∈ as, ρ 10 = formula (pureSentence (PureZFCore.sentence a)) := by
  induction as with
  | nil => simp [anyCore,P.limited,E.eval]
  | cons a as ih =>
    simp only [anyCore,P.limited,matchesCode_iff,ih,List.mem_cons,or_and_right,exists_or,
      exists_eq_left]

def fixed : P := .either (anyCore coreList)
  (.either (matchesCode choice) (matchesCode threeHugeSentence))

private theorem fixed_iff (ρ : Nat → Nat) :
    fixed.limited L ρ ↔ FixedAxiom (ρ 10) := by
  have every (a : PureZFCore.Axiom) : a ∈ coreList := by cases a <;> simp [coreList]
  simp only [fixed,P.limited,core_iff,matchesCode_iff,every,true_and,FixedAxiom]

def bad : P :=
  .both (.eq (.var 7) (.lit 27))
    (.either (.neg (.eq (.var 8) (.lit 0)))
      (.ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
        (.both (.neg fixed) missing)))))

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ρ 7 = 27 ∧
      (ρ 8 ≠ 0 ∨ ∃ i, i < L ∧ ∃ p, p < L ∧ ρ 6 = join i p ∧ ¬FixedAxiom p ∧ Missing L p) := by
  simp only [bad,P.limited,fixed_iff,missing_iff]
  rfl

theorem safe : Safe ZFCthreeHuge bad := by
  intro F a D L ρ node fields hit
  obtain ⟨tag,fail⟩ := (bad_iff ρ).mp hit
  have e := node.symm.trans fields
  cases D <;> rw [ProofCode.tree,join_eq,join_eq] at e
  case logical_axiom ax =>
    have : ProofCode.tag ax < 27 := by cases ax <;> simp [ProofCode.tag]
    omega
  case theory_axiom h =>
    rcases fail with u | ⟨i,_,p,_,head,hf,hs⟩
    · exact u e.2.2.symm
    have eq := (join_eq.mp (e.1.trans head)).2
    have ok : Accepted p := by
      rw [← eq,fromSentence]
      exact (accepted_iff _).mpr ⟨_,h,rfl⟩
    exact ok.elim hf (fun g => protected_schema g hs)
  all_goals omega

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
end
-- END Q5Bounds.Q5.Lower.TheoryReject

-- BEGIN Q5Bounds.Q5.Lower.SubstUnaryRecover
section




/-! Combine unary rejection checks with the test for theory axioms. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

def full : P := .either combined (report TheoryCode.bad)

theorem full_safe : Rejector ZFCthreeHuge full :=
  combined_safe.either (rejector TheoryCode.safe)

theorem full_depth : Q5Bounds.Frontend.Uniform.testDepth full = 42 := by
  rw [full,Q5Bounds.Frontend.Uniform.testDepth,combined_depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
end
-- END Q5Bounds.Q5.Lower.SubstUnaryRecover

-- BEGIN Q5Bounds.Q5.Lower.RootReject
section




/-! Combine the proof and numerical grammar tests. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric

open RejectPath

def combined : P := .either Unary.full bad

theorem combined_safe : Rejector ZFCthreeHuge combined := Unary.full_safe.either safe

theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,Unary.full_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
end
-- END Q5Bounds.Q5.Lower.RootReject

-- BEGIN Q5Bounds.Q5.Lower.RootTranslate
section



/-! # Numerical codes for the pure set-theoretic translation

Fresh variables for graph outputs affect the index of every source
variable. In a binary operation the left and right subterms use
different graph targets but both see two new variables.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CodePair (join)
open MatrixCode (term form)
open SetArithmetic (Symbols Slots)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.mem from Q5Bounds.Theory.WholenessProof
open private LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.conj LaverWA0.SetArithmetic.neg
  from Q5Bounds.Theory.Arithmetic
open WholenessProof (onTuple wk)
open SetArithmetic (noSlots)

namespace Code
def bot := join 0 0
def arr (p q : Nat) := join 7 (join p q)
def neg (p : Nat) := arr p bot
def conj (p q : Nat) := neg (arr p (neg q))
def all (p : Nat) := join 9 p
def ex (p : Nat) := neg (all (neg p))
def eq (i j : Nat) := join 3 (join (bvar i) (bvar j))
def mem (i j : Nat) := join 2 (join (bvar i) (join (bvar j) 0))

def pure {n} (ρ : Fin n → Nat) : HF.Formula n → Nat
  | .bot => bot
  | .eq i j => eq (ρ i) (ρ j)
  | .mem i j => mem (ρ i) (ρ j)
  | .imp p q => arr (pure ρ p) (pure ρ q)
  | .all p => all (pure (Fin.cases 0 (Nat.succ ∘ ρ)) p)

variable {m n : Nat} {B : SortContext lang}
private theorem rename (ρ : Fin n → Fin m) (f : Fin m → Nat) (φ : HF.Formula n) :
    pure f (SetArithmetic.rename ρ φ) = pure (f ∘ ρ) φ := by
  induction φ generalizing m with
  | bot | eq | mem => rfl
  | imp _ _ ih jh => rw [SetArithmetic.rename,pure,pure,ih,jh]
  | all p ih =>
    rw [SetArithmetic.rename,pure,pure,ih]
    congr 2
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

def read {n} := @pure n (fun i => i.val)

private theorem rn (ρ : Fin n → Fin m) (φ : HF.Formula n) :
    read (SetArithmetic.rename ρ φ) = pure (fun i => (ρ i).val) φ := rename ρ _ φ

private theorem under (p : HF.Formula (n+1)) : read (.all p) = all (read p) := by
  unfold read
  rw [pure]
  congr 2
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem ex_read (p : HF.Formula (n+1)) :
    read (LaverWA0.SetArithmetic.ex p) = ex (read p) := by
  change neg (read (.all (LaverWA0.SetArithmetic.neg p))) = _
  rw [under]
  rfl

private theorem conj_read (p q : HF.Formula n) :
    read (LaverWA0.SetArithmetic.conj p q) = conj (read p) (read q) := rfl

private theorem line (p : HF.Formula n) (s : Fin n → Term lang B [] ())
    (hs : ∀ i, ∃ v : Variable B (), s i = .bvar v ∧ v.index = i.val) :
    LineCode.formula (onTuple p s) = read p := by
  induction p generalizing B with
  | bot => rfl
  | eq i j | mem i j =>
    obtain ⟨a,ha,ia⟩ := hs i
    obtain ⟨b,hb,ib⟩ := hs j
    simp only [onTuple,LaverWA0.WholenessProof.mem,LineCode.formula,LineCode.args,ha,hb,LineCode.term,ia,ib]
    rfl
  | imp p q ih jh =>
    rw [onTuple,LineCode.formula,ih _ hs,jh _ hs]
    rfl
  | all p ih =>
    rw [under,onTuple,LineCode.formula,ih]
    · rfl
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨.here,rfl,rfl⟩
    | succ k =>
      obtain ⟨v,h,e⟩ := hs k
      exact ⟨.there v,congrArg (LaverWA0.WholenessProof.wk (B := B)) h,congrArg Nat.succ e⟩

theorem sentence (p : HF.Formula 0) :
    LineCode.formula (WholenessProof.pureSentence p) = read p :=
  line p Fin.elim0 (fun i => i.elim0)

end Code

namespace Code

def dom (S : Symbols) := pure (fun _ => 0) S.domain
def base (S : Symbols) (z : Nat) := pure (fun _ => z) S.zero
def next (S : Symbols) (z : Nat) := pure (SetArithmetic.two 0 (z+1)) S.succ
def sum (S : Symbols) (z : Nat) := pure (SetArithmetic.three 1 0 (z+2)) S.add
def prod (S : Symbols) (z : Nat) := pure (SetArithmetic.three 1 0 (z+2)) S.mul

variable {B : SortContext sig} {n d : Nat}

def unary (S : Symbols) (z a : Nat) := ex (conj a (next S z))
def double (a b c : Nat) := ex (ex (conj a (conj b c)))

inductive Graph (S : Symbols) : Nat → Nat → Nat → Nat → Prop
  | var {d z i} : Graph S d z (bvar i) (eq z (i+d))
  | nil {d z} : Graph S d z (zero Nat) (base S z)
  | step {d z x a} (g : Graph S (d+1) 0 x a) : Graph S d z (succ x) (unary S z a)
  | add {d z x y a b} (l : Graph S (d+2) 1 x a) (r : Graph S (d+2) 0 y b) :
      Graph S d z (binary 2 x y) (double a b (sum S z))
  | mul {d z x y a b} (l : Graph S (d+2) 1 x a) (r : Graph S (d+2) 0 y b) :
      Graph S d z (binary 3 x y) (double a b (prod S z))

def bi : Nat → Nat → Nat → Nat
  | 5,a,b => conj a b
  | 6,a,b => arr (neg a) b
  | 7,a,b => arr a b
  | _,a,b => conj (arr a b) (arr b a)

inductive Match (S : Symbols) : Nat → Nat → Prop
  | low : Match S (join 0 0) bot
  | high : Match S (join 1 0) (arr bot bot)
  | eq {x y a b} (l : Graph S 1 0 x a) (r : Graph S 1 0 y b) : Match S (equal x y) (ex (conj a b))
  | neg {x a} (l : Match S x a) : Match S (join 4 x) (Code.neg a)
  | bin {k x y a b} (lo : 5 ≤ k) (hi : k ≤ 8) (l : Match S x a) (r : Match S y b) :
      Match S (op k x y) (bi k a b)
  | all {x a} (l : Match S x a) : Match S (quant 9 x) (Code.all (arr (dom S) a))
  | ex {x a} (l : Match S x a) : Match S (quant 10 x) (Code.ex (conj (dom S) a))

private def Ok (s : Slots B [] n) (d : Nat) :=
  ∀ i, (s.bound i).val = i.index + d

private theorem Ok.raise {s : Slots B [] n} (h : Ok s d) :
    Ok (LaverWA0.SetArithmetic.Slots.up s) (d+1) := fun i => congrArg Nat.succ (h i)

private theorem Ok.bind {s : Slots B [] n} (h : Ok s 0) :
    Ok s.bind 0 := by
  intro i
  cases i with
  | here => rfl
  | there i => exact congrArg Nat.succ (h i)

private theorem two {x y : Fin n} :
    (fun i => (SetArithmetic.two x y i).val) = SetArithmetic.two x.val y.val :=
  SetArithmetic.two_map Fin.val _ _

private theorem three {x y z : Fin n} :
    (fun i => (SetArithmetic.three x y z i).val) = SetArithmetic.three x.val y.val z.val :=
  SetArithmetic.three_map Fin.val _ _ _

set_option maxHeartbeats 550000 in
private theorem graph_read {n d : Nat} (S : Symbols) (s : Slots B [] n) (ok : Ok s d) (z : Fin n) :
    (a : Arg B) → Graph S d z.val (term a) (read (SetArithmetic.graph S s z a))
  | .bvar i => by
    rw [SetArithmetic.graph]
    change Graph S d z.val _ (eq z.val (s.bound i).val)
    rw [ok]; exact .var
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [SetArithmetic.graph,rn]
    exact .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [SetArithmetic.graph,ex_read,conj_read,rn,two]
    exact .step (graph_read S _ ok.raise 0 a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [SetArithmetic.graph,ex_read,ex_read,conj_read,conj_read,rn,three]
    exact .add (graph_read S _ ok.raise.raise 1 a) (graph_read S _ ok.raise.raise 0 b)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [SetArithmetic.graph,ex_read,ex_read,conj_read,conj_read,rn,three]
    exact .mul (graph_read S _ ok.raise.raise 1 a) (graph_read S _ ok.raise.raise 0 b)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private theorem arr_read {m} (a b : HF.Formula m) : read (a.imp b) = arr (read a) (read b) := rfl
private theorem neg_read {m} (a : HF.Formula m) : read (LaverWA0.SetArithmetic.neg a) = neg (read a) := rfl

private def wt : {B : SortContext sig} → Formula sig B [] → Nat
  | _, .neg a | _, .forallE _ a | _, .existsE _ a => wt a + 1
  | _, .conj a b | _, .imp a b | _, .disj a b | _, .iff a b => wt a + wt b + 1
  | _, _ => 1

private theorem trans_read {B : SortContext sig} {n : Nat} (S : Symbols) (s : Slots B [] n) (ok : Ok s 0)
    (p : Formula sig B []) (arith : Arithmetic p) :
    Match S (form p) (read (SetArithmetic.formula S s p)) := by
  cases e : p with
  | falsum => exact .low
  | truth => exact .high
  | rel => rw [e] at arith; exact arith.elim
  | @equal _ _ i x y =>
    rw [e] at arith
    change i = N at arith
    subst i
    rw [SetArithmetic.formula,ex_read,conj_read]
    exact .eq (graph_read S _ ok.raise 0 x) (graph_read S _ ok.raise 0 y)
  | neg a =>
    rw [e] at arith
    rw [SetArithmetic.formula,neg_read]
    exact .neg (trans_read S s ok a arith)
  | imp a b | conj a b | disj a b | iff a b =>
    rw [e] at arith
    have l := trans_read S s ok a arith.1
    have r := trans_read S s ok b arith.2
    simp only [SetArithmetic.formula,arr_read,conj_read,neg_read]
    first | exact .bin (k := 5) (by decide) (by decide) l r
          | exact .bin (k := 6) (by decide) (by decide) l r
          | exact .bin (k := 7) (by decide) (by decide) l r
          | exact .bin (k := 8) (by decide) (by decide) l r
  | existsE i a | forallE i a =>
    rw [e] at arith
    obtain ⟨rfl,b⟩ := arith
    have l := trans_read S _ ok.bind a b
    simp only [SetArithmetic.formula,arr_read,conj_read,ex_read,under,rn]
    first | exact .ex l | exact .all l
termination_by wt p
decreasing_by all_goals subst_vars; simp only [wt]; omega

theorem translated (S : Symbols) (p : Matrix) (h : Arithmetic p) :
    Match S (MatrixCode.encode p) (part S p) := by
  unfold part
  rw [line _ _ (fun i => Fin.cases ⟨.here,rfl,rfl⟩ (fun k => k.elim0) i)]
  have ok : Ok noSlots 0 := fun i => nomatch i
  exact trans_read S _ ok.bind p h

end Code

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
end
-- END Q5Bounds.Q5.Lower.RootTranslate
