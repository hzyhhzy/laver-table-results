import Hub.CodeSiteMeasureFiber
import Hub.CodeSiteNumericProject
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicOpen
import Hub.CodeRowLogicSpecialKind
import Hub.CodeSiteNumericBinderRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectInput
section



/-! # Local form of one row rule

The assumptions are the actual antecedents of the closed row test
up to its parent entry. The table slot occurs afterwards.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open SetArithmetic (rename)
open Strong (Pf carry)
open private Line.rename_comp from Hub.ClassCost
variable {n m j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {p : Policy} {ρ : Fin (1+p.width) → Fin n}

def assumptions (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) :
    Nat → HF.Formula m → Prop
  | 0, _ => True
  | i+1, .imp a b => Pf Γ (rename ρ a) 0 ∧ assumptions Γ ρ i b
  | _, _ => False

def conclusion : Nat → HF.Formula m → HF.Formula m
  | 0, .imp _ b => b
  | i+1, .imp _ b => conclusion i b
  | _, q => q

abbrev Input (p : Policy) (Γ : List (HF.Formula n)) (ρ : Fin (1+p.width) → Fin n) :=
  assumptions Γ ρ p.count p.body

def result (p : Policy) := conclusion p.count p.body

private theorem mapUnder {k : Nat} {f : Fin k → Fin n} {q : HF.Formula k}
    (s : assumptions Γ f j q) (e : Force.extend g Γ Δ) : assumptions Δ (g ∘ f) j q := by
  induction j generalizing q with
  | zero => trivial
  | succ j ih =>
    cases q with
    | imp a b =>
      rw [assumptions] at s ⊢
      exact ⟨by rw [← Line.rename_comp]; exact carry e s.1, ih s.2⟩
    | _ => exact False.elim s

theorem Input.map (s : Input p Γ ρ) (e : Force.extend g Γ Δ) : Input p Δ (g ∘ ρ) :=
  mapUnder s e

def kind : Policy → Nat
  | .head | .tail | .zero | .next | .add | .mul => 0
  | _ => 1

theorem kindSmall (p : Policy) : p.kind ≤ 1 := by cases p <;> simp [kind]

private structure Slots (n : Nat) where
  code : Fin n
  stack : Fin n
  out : Fin n

private def slots : (p : Policy) → Slots (1+p.width)
  | .head => ⟨1,0,3⟩
  | .zero => ⟨2,1,0⟩
  | .constant _ => ⟨2,1,0⟩
  | .tail => ⟨5,1,0⟩
  | .next => ⟨2,1,0⟩
  | .neg => ⟨3,2,1⟩
  | .gate _ => ⟨3,2,1⟩
  | .add => ⟨0,7,6⟩
  | .mul => ⟨0,8,7⟩
  | .eq => ⟨0,7,6⟩
  | .lt => ⟨1,20,19⟩
  | .some => ⟨0,25,24⟩
  | .all => ⟨0,26,25⟩

def code (p : Policy) := p.slots.code
def stack (p : Policy) := p.slots.stack
def out (p : Policy) := p.slots.out

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectRoles
section


/-! # Variables sufficient to state each row conclusion

The seven positions are the table, two children, child assignment,
result, zero and one. A child's assignment can be the tail of a
stack or a freshly extended stack. Vacant slots use the result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open LaverWA0 CodeInduction

def roles {n : Nat} (W x y a b z o : Fin n) : Fin 7 → Fin n :=
  Fin.cases W <| Fin.cases x <| Fin.cases y <| Fin.cases a <|
    Fin.cases b <| Fin.cases z (fun _ => o)

def role : (p : Policy) → Fin 7 → Fin (1+p.width)
  | .head => roles 6 5 3 0 3 3 3
  | .zero => roles 5 0 0 1 0 4 0
  | .constant _ => roles 6 0 0 1 0 0 4
  | .tail => roles 10 4 0 2 0 0 0
  | .next => roles 9 5 0 1 0 0 7
  | .neg => roles 6 4 1 2 1 1 0
  | .gate _ => roles 8 6 5 2 1 1 0
  | .add => roles 10 9 8 7 6 6 6
  | .mul => roles 11 10 9 8 7 7 7
  | .eq => roles 10 9 8 7 6 6 4
  | .lt => roles 23 22 21 0 19 19 17
  | .some => roles 28 27 26 25 24 23 22
  | .all => roles 29 28 27 26 25 24 23

theorem table (p : Policy) : p.role 0 = shiftSlots 1 p.width 0 := by cases p <;> rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectRoles

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
section



/-! # Arithmetic facts in the exact guard slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}

def nth : Nat → HF.Formula m → HF.Formula m
  | 0, .imp a _ => a
  | j+1, .imp _ b => nth j b
  | _, q => q

private theorem extract {s : Fin m → Fin n} {P : HF.Formula m}
    (H : assumptions Γ s k P) (r : Nat) (hr : r < k) : Pf Γ (rename s (nth r P)) 0 := by
  induction r generalizing k P with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      cases P with
      | imp a b => exact H.1
      | _ => exact False.elim H
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases P with
      | imp a b => exact ih (k:=k) (P:=b) H.2 (by omega)
      | _ => exact False.elim H

theorem Input.lit (s : Input p Γ ρ) (r : Nat) (x : Fin (1+p.width)) (w : Nat)
    (h : nth r p.body = numeralF x w) (hr : r < p.count := by decide) :
    Pf Γ (numeralF (ρ x) w) 0 := by
  have u := extract s r hr
  rw [h, Line.rename_num] at u
  exact u

theorem Input.node (s : Input p Γ ρ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z) (hr : r < p.count := by decide) :
    Pf Γ (pairF (ρ x) (ρ y) (ρ z)) 0 := by
  have u := extract s r hr
  rw [h, Line.rename_pair] at u
  exact u

theorem Input.sum {f : Fin (1+Policy.tail.width) → Fin n}
    (s : Input .tail Γ f) : Pf Γ (plus (f 7) (f 8) (f 6)) 0 := by
  have t := extract (k:=6) (P:=Policy.tail.body) s 2 (by decide)
  change Pf Γ (rename f (plus 7 8 6)) 0 at t
  rw [Line.rename_plus] at t
  exact t

theorem sameLit (A : Base Γ) (bound : k ≤ 31) (u : Pf Γ (numeralF a k) 0)
    (v : Pf Γ (numeralF b k) 0) : Pf Γ (.eq a b) 70000 := by
  let P := numeralF a k
  let Q := numeralF b k
  have e := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have t := Row.Rejection.Probe.Logic.Special.Counter.literalIdentity (x:=a) (y:=b)
    (A.map e) bound (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have w := t.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad ((w.inlineProof (extra P v)).inlineProof u) (by omega)

theorem buildPair (A : Base Γ) (ex : Pf Γ (.eq x u) d) (ey : Pf Γ (.eq y v) d)
    (p : Pf Γ (pairF x y c) 0) (q : Pf Γ (pairF u v h) 0) :
    Pf Γ (.eq c h) (2*d+400000) := by
  let P := pairF x y c
  let Q := pairF u v h
  let X := HF.Formula.eq x u
  let Y := HF.Formula.eq y v
  have i := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have j := Force.comp (Force.comp i (Force.addContext _ X)) (Force.addContext _ Y)
  have t := Row.MP.Witness.Reach.Pure.pairFunctional (d:=0) (x:=x) (i:=u)
    (y:=y) (j:=v) (z:=c) (w:=h) (A.map j)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
  have r := t.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have a := (r.inlineProof (extra X (extra Q (extra P ey)))).inlineProof
    (extra Q (extra P ex))
  exact pad ((a.inlineProof (extra P q)).inlineProof p) (by omega)

theorem zeroNode (A : Base Γ) (s : Pf Γ (numeralF x 0) 0) :
    Pf Γ (pairF x x x) 6200 := by
  have i := Force.addContext Γ (numeralF x 0)
  have j := Force.comp i (Force.addContext _ (number x))
  have h := Row.Rejection.Probe.literalNumber (x:=x) (j:=0) (A.map i).facts
    (by decide) (AddSeed.get List.mem_cons_self)
  have t := Tag.Scheme.zeroPair (x:=x) (A.map j)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  exact (t.inlineProof (h.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).inlineProof s

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectTail
section




/-! # Distinctness and cancellation for assignment tails

An input at the head has index zero. For tails the final summand is
a literal one, whose two representatives need not be the same slot.
The arithmetic cancellation takes place after identifying those slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (three)
open Strong (Pf K pad ap get extra carry)
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic
open private Row.Unary.Alignment.oneSame from Hub.CodeRowLogicReflCode
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y z u v r s : Fin n}

theorem tailNe (A : Base Γ) (one : Pf Γ (numeralF u 1) 0) (sum : Pf Γ (plus x u r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (eq : Pf Γ (.eq r z) d) : Pf Γ .bot (d+2^227) := by
  have size := Row.Recognize.numeralSize (i:=1) (by decide) u
  rw [numeralF] at one size
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=d+2^226)
    one (size.trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ e _ succ
  have D := A.map e
  have pos := AddAdvance.selfMember D.facts.data.basis.env (a:=0) (b:=u.succ)
    succ.arithmetic
  have add := carry e sum
  rw [Line.rename_plus] at add
  have lt := Row.MP.Strict.positive D.facts pos add.arithmetic
  have inc := Order.AtRank.mem (k:=K) (by decide) D.eq
    (Order.AtRank.refl (by decide) D.eq x.succ) (carry e eq)
  have small := ap inc (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
  have vac := carry e zero
  rw [numeralF] at vac
  have no : Pf Δ ((HF.Formula.mem x.succ z.succ).imp .bot) 2 :=
    (vac.allE x.succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap no small) (by omega)

private theorem swap (A : Base Γ) (sum : Pf Γ (plus x u r) 0) :
    Pf Γ (plus u x r) (2^220) := by
  let F := A.facts
  have p : AddSeed.Pf Γ (plus x u r) 48 := sum.arithmetic
  have g := Difference.guards p
  exact (Commutative.add F.data F.compare F.left F.addInd F.ind g.1 g.2 p).enlarge
    (by decide) le_rfl

theorem tailSame (A : Base Γ) (one : Pf Γ (numeralF u 1) 0)
    (plus1 : Pf Γ (plus x u r) 0) (one' : Pf Γ (numeralF v 1) 0)
    (plus2 : Pf Γ (plus y v s) 0) (eq : Pf Γ (.eq r s) d) :
    Pf Γ (.eq x y) (d+2^227) := by
  have same : Pf Γ (.eq u v) 1800 :=
    (Row.Unary.Alignment.oneSame A.facts.data.basis.env one.arithmetic one'.arithmetic).enlarge
      (by decide) le_rfl
  have change : Order.AtRank.Agree K Γ (three u x r) (three v x s) (d+1900) := by
    have refl := pad (Order.AtRank.refl (k:=K) (by decide) A.eq x) (by omega : 2 ≤ d+1900)
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad same (by omega),pad (Order.AtRank.symm (by decide) A.eq same) (by omega)⟩
    · exact ⟨refl,refl⟩
    · exact ⟨pad eq (by omega),pad (Order.AtRank.symm (by decide) A.eq eq) (by omega)⟩
  have m := Order.AtRank.congr A.eq (plus (0 : Fin 3) 1 2)
    (by rw [Unpair.plusDepth];decide) _ _ change (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at m
  let P := plus v x s
  let Q := plus v y s
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext _ Q))
  have c := Row.MP.Tag.Sum.cancel (x:=v) (i:=x) (j:=y) (u:=s)
    ⟨B.facts,Row.MP.Witness.Reach.Grow.laws B⟩
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := (c.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof (extra P (swap A plus2))
  exact pad (t.inlineProof (ap m (swap A plus1))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectTail

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectKey
section



/-! # Distinguishing the seventeen guard patterns

Use three numbers. The kind is part of the address. The next is the
first projection of the program. Only three combinations need a third
test, for variables, applications and existential roots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
open private Initial.project from Hub.CodeSiteNumericTailRead

def primary : Policy → Nat
  | .head | .tail => 0
  | .zero | .next | .add | .mul => 2
  | .constant v => truthTag v
  | .neg => 4 | .gate g => g.tag | .eq => 3 | .lt | .some => 10 | .all => 9

def secondary : Policy → Nat
  | .tail => 1
  | .next => 1 | .add => 2 | .mul => 3
  | .lt => 3 | .some => 5
  | _ => 0

private def read : Nat → Nat → Nat → Policy
  | 0, 0, 0 => .head | 0, 0, _ => .tail
  | 0, 2, 0 => .zero | 0, 2, 1 => .next | 0, 2, 2 => .add | 0, 2, _ => .mul
  | 1, 0, _ => .constant false | 1, 1, _ => .constant true
  | 1, 4, _ => .neg | 1, 3, _ => .eq
  | 1, 5, _ => .gate .both | 1, 6, _ => .gate .either
  | 1, 7, _ => .gate .arrow | 1, 8, _ => .gate .iff
  | 1, 10, 3 => .lt | 1, 10, _ => .some
  | _, _, _ => .all

private theorem read_stamp (p : Policy) : read p.kind p.primary p.secondary = p := by
  cases p with
  | constant v => cases v <;> rfl
  | gate g => cases g <;> rfl
  | _ => rfl

private inductive Mode where
  | flat | variableIndex | app | quant

private def mode : Nat → Nat → Mode
  | 0, 0 => .variableIndex
  | 0, 2 => .app
  | 1, 10 => .quant
  | _, _ => .flat

private def Tag (Γ : List (HF.Formula n)) (x : Fin n) (k : Nat) :=
  ∃ h v, Pf Γ (numeralF h k) 0 ∧ Pf Γ (pairF h v x) 6200

private def Inner (Γ : List (HF.Formula n)) (x : Fin n) (s : Nat) : Mode → Prop
  | .flat => s = 0
  | .variableIndex => (s = 0 ∧ Pf Γ (numeralF x 0) 0) ∨
      (s = 1 ∧ ∃ i o, Pf Γ (numeralF o 1) 0 ∧ Pf Γ (plus i o x) 0)
  | .app => Tag Γ x s
  | .quant => ∃ b v, Pf Γ (pairF b v x) 0 ∧ Tag Γ v s

private def Stamp (Γ : List (HF.Formula n)) (p : Policy) (x : Fin n) :=
  ∃ h u, Pf Γ (numeralF h p.primary) 0 ∧ Pf Γ (pairF h u x) 0 ∧
    Inner Γ u p.secondary (mode p.kind p.primary)

private theorem small (p : Policy) : p.primary ≤ 31 ∧ p.secondary ≤ 31 := by
  cases p with
  | constant v => cases v <;> decide
  | gate g => cases g <;> decide
  | _ => decide

private theorem tagConflict (A : Base Γ) (eq : Pf Γ (.eq c x) d)
    (a : Tag Γ c k) (b : Tag Γ x t) (hk : k ≤ 31) (ht : t ≤ 31) (ne : k ≠ t) :
    Pf Γ .bot (d+2^226) := by
  obtain ⟨h,r,lit,node⟩ := a
  obtain ⟨u,v,label,built⟩ := b
  have y := Initial.project A eq node built h u (.inl ⟨rfl,rfl⟩)
  exact pad (distinct A ht hk ne (pad label (by decide)) (pad lit (by decide)) y) (by omega)

private theorem conflict (A : Base Γ) (eq : Pf Γ (.eq c x) d) (m : Mode)
    (a : Inner Γ c k m) (b : Inner Γ x t m) (hk : k ≤ 31) (ht : t ≤ 31) (ne : k ≠ t) :
    Pf Γ .bot (d+2^228) := by
  cases m with
  | flat => exact False.elim (ne (Eq.trans a (Eq.symm b)))
  | app => exact pad (tagConflict A eq a b hk ht ne) (by omega)
  | quant =>
    obtain ⟨z,r,h,a'⟩ := a
    obtain ⟨w,v,g,b'⟩ := b
    exact pad (tagConflict A (projectPair A eq h g).2 a' b' hk ht ne) (by omega)
  | variableIndex =>
    rcases a with ⟨rfl,h⟩|⟨rfl,i,o,h,f⟩ <;> rcases b with ⟨rfl,l⟩|⟨rfl,j,v,l,g⟩
    · exact False.elim (ne rfl)
    · exact pad (tailNe A l g h (Order.AtRank.symm (by decide) A.eq eq)) (by omega)
    · exact pad (tailNe A h f l eq) (by omega)
    exact False.elim (ne rfl)

private theorem incompatible (A : Base Γ) (eq : Pf Γ (.eq c x) d)
    (ps : Stamp Γ p c) (qs : Stamp Γ q x) (same : p.kind = q.kind) (ne : p ≠ q) :
    Pf Γ .bot (d+2^229) := by
  obtain ⟨h,r,t,u,v⟩ := ps
  obtain ⟨l,y,s,g,w⟩ := qs
  have a := projectPair A eq u g
  by_cases hp : p.primary = q.primary
  · have diff : p.secondary ≠ q.secondary := by
      intro i
      apply ne
      exact (read_stamp p).symm.trans (by rw [same,hp,i,read_stamp])
    rw [same,hp] at v
    exact pad (conflict A a.2 _ v w (small p).2 (small q).2 diff) (by omega)
  exact pad (distinct A (small q).1 (small p).1 hp (pad s (by decide)) (pad t (by decide)) a.1)
    (by omega)

private theorem stamp (A : Base Γ) (s : Input p Γ ρ) : Stamp Γ p (ρ p.code) := by
  cases p with
  | head =>
    exact ⟨ρ 2,ρ 2,s.lit 0 2 0 rfl,s.node 1 2 2 1 rfl,.inl ⟨rfl,s.lit 0 2 0 rfl⟩⟩
  | tail =>
    exact ⟨ρ 9,ρ 6,s.lit 0 9 0 rfl,s.node 3 9 6 5 rfl,
      .inr ⟨rfl,ρ 7,ρ 8,s.lit 1 8 1 rfl,s.sum⟩⟩
  | zero =>
    have l := s.lit 0 4 0 rfl
    exact ⟨ρ 3,ρ 4,s.lit 1 3 2 rfl,s.node 2 3 4 2 rfl,ρ 4,ρ 4,l,zeroNode A l⟩
  | next =>
    exact ⟨ρ 6,ρ 3,s.lit 2 6 2 rfl,s.node 5 6 3 2 rfl,ρ 7,ρ 4,s.lit 1 7 1 rfl,
      pad (s.node 4 7 4 3 rfl) (by decide)⟩
  | constant v =>
    exact ⟨ρ 3,ρ 5,s.lit 2 3 (truthTag v) rfl (by simp [count]),
      s.node 3 3 5 2 rfl (by simp [count]),by cases v <;> rfl⟩
  | neg => exact ⟨ρ 5,ρ 4,s.lit 1 5 4 rfl,s.node 2 5 4 3 rfl,rfl⟩
  | gate g =>
    exact ⟨ρ 7,ρ 4,s.lit 1 7 g.tag rfl (by simp [count]),
      s.node 3 7 4 3 rfl (by simp [count]),by cases g <;> rfl⟩
  | add =>
    exact ⟨ρ 4,ρ 1,s.lit 1 4 2 rfl,s.node 5 4 1 0 rfl,ρ 4,ρ 2,s.lit 1 4 2 rfl,
      pad (s.node 4 4 2 1 rfl) (by decide)⟩
  | mul =>
    exact ⟨ρ 5,ρ 1,s.lit 1 5 2 rfl,s.node 6 5 1 0 rfl,ρ 4,ρ 2,s.lit 2 4 3 rfl,
      pad (s.node 5 4 2 1 rfl) (by decide)⟩
  | eq => exact ⟨ρ 3,ρ 1,s.lit 2 3 3 rfl,s.node 5 3 1 0 rfl,rfl⟩
  | lt =>
    exact ⟨ρ 14,ρ 2,s.lit 4 14 10 rfl,s.node 17 14 2 1 rfl,ρ 18,ρ 3,s.node 16 18 3 2 rfl,
      ρ 15,ρ 4,s.lit 3 15 3 rfl,pad (s.node 15 15 4 3 rfl) (by decide)⟩
  | some =>
    exact ⟨ρ 18,ρ 1,s.lit 5 18 10 rfl,s.node 23 18 1 0 rfl,ρ 23,ρ 2,s.node 22 23 2 1 rfl,
      ρ 19,ρ 3,s.lit 4 19 5 rfl,pad (s.node 21 19 3 2 rfl) (by decide)⟩
  | all => exact ⟨ρ 19,ρ 1,s.lit 5 19 9 rfl,s.node 24 19 1 0 rfl,rfl⟩

theorem exclude (A : Base Γ) (a : Input p Γ ρ) (b : Input q Γ σ) (same : p.kind = q.kind)
    (ne : p ≠ q) (eq : Pf Γ (.eq (ρ p.code) (σ q.code)) d) : Pf Γ .bot (d+2^229) :=
  incompatible A eq (stamp A a) (stamp A b) same ne

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectKey

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectMatch
section


/-! # Equality of the seven arguments determining a row answer

A code projection costs less than one unit of 2^225. Equality of the
derived stack in the less-than test and of the smaller variable in
the tail test follow instead by functionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
variable {τ : Fin (1+p.width) → Fin n}

structure Match (p : Policy) (Γ : List (HF.Formula n)) (ρ τ : Fin (1+p.width) → Fin n) :
    Prop where
  base : Base Γ
  left : Input p Γ ρ
  right : Input p Γ τ
  shared : ρ (shiftSlots 1 p.width 0) = τ (shiftSlots 1 p.width 0)
  code : Pf Γ (.eq (ρ p.code) (τ p.code)) (2^229)
  stack : Pf Γ (.eq (ρ p.stack) (τ p.stack)) (2^229)
  value : Pf Γ (.eq (ρ p.out) (τ p.out)) (2^229)

namespace Match

abbrev Agree (_M : Match p Γ ρ τ) :=
  ∀ i : Fin 7, Pf Γ (.eq (ρ (p.role i)) (τ (p.role i))) (2^234)

theorem finish (M : Match p Γ ρ τ)
    (x : Pf Γ (.eq (ρ (p.role 1)) (τ (p.role 1))) (2^234))
    (y : Pf Γ (.eq (ρ (p.role 2)) (τ (p.role 2))) (2^234))
    (a : Pf Γ (.eq (ρ (p.role 3)) (τ (p.role 3))) (2^234))
    (z : Pf Γ (.eq (ρ (p.role 5)) (τ (p.role 5))) (2^234))
    (o : Pf Γ (.eq (ρ (p.role 6)) (τ (p.role 6))) (2^234)) : M.Agree := by
  have out : p.role 4 = p.out := by cases p <;> rfl
  have h : Pf Γ (.eq (ρ (p.role 0)) (τ (p.role 0))) (2^234) := by
    rw [table,M.shared]
    exact pad (Order.AtRank.refl (by decide) M.base.eq _) (by decide)
  have b : Pf Γ (.eq (ρ (p.role 4)) (τ (p.role 4))) (2^234) := by
    rw [out]; exact pad M.value (by decide)
  exact Fin.cases h (Fin.cases x (Fin.cases y (Fin.cases a (Fin.cases b
    (Fin.cases z (Fin.cases o fun i => i.elim0))))))

theorem split (M : Match p Γ ρ τ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z)
    (eq : Pf Γ (.eq (ρ z) (τ z)) d) (hr : r < p.count := by decide) :
    Pf Γ (.eq (ρ x) (τ x)) (d+2^225) ∧ Pf Γ (.eq (ρ y) (τ y)) (d+2^225) :=
  projectPair M.base eq (M.left.node r x y z h hr) (M.right.node r x y z h hr)

theorem lit (M : Match p Γ ρ τ) (r : Nat) (x : Fin (1+p.width)) (j : Nat)
    (h : nth r p.body = numeralF x j) (hr : r < p.count := by decide) (hj : j ≤ 31 := by decide) :
    Pf Γ (.eq (ρ x) (τ x)) 70000 :=
  sameLit M.base hj (M.left.lit r x j h hr) (M.right.lit r x j h hr)

theorem build (M : Match p Γ ρ τ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z)
    (a : Pf Γ (.eq (ρ x) (τ x)) d) (b : Pf Γ (.eq (ρ y) (τ y)) e)
    (hr : r < p.count := by decide) :
    Pf Γ (.eq (ρ z) (τ z)) (2 * max d e + 400000) :=
  buildPair M.base (pad a (le_max_left ..)) (pad b (le_max_right ..))
    (M.left.node r x y z h hr) (M.right.node r x y z h hr)

private theorem tailAgree {ρ τ : Fin (1+Policy.tail.width) → Fin n} (M : Match .tail Γ ρ τ) :
    M.Agree := by
  have u := (M.split 3 9 6 5 rfl M.code).2
  have t := tailSame M.base (M.left.lit 1 8 1 rfl) M.left.sum
     (M.right.lit 1 8 1 rfl) M.right.sum u
  have addr := M.build 4 9 7 4 rfl (M.lit 0 9 0 rfl) t
  have child := (M.split 5 3 2 1 rfl M.stack).2
  exact M.finish (pad addr (by decide)) (pad M.value (by decide))
    (pad child (by decide)) (pad M.value (by decide)) (pad M.value (by decide))

private theorem orderAgree {ρ τ : Fin (1+Policy.lt.width) → Fin n} (M : Match .lt Γ ρ τ) :
    M.Agree := by
  have s := (M.split 17 14 2 1 rfl M.code).2
  have t := (M.split 16 18 3 2 rfl s).2
  have u := (M.split 15 15 4 3 rfl t).2
  have v := (M.split 14 18 5 4 rfl u).2
  have args := M.split 13 6 21 5 rfl v
  have p := (M.split 12 16 7 6 rfl args.1).2
  have q := (M.split 11 16 8 7 rfl p).2
  have x := (M.split 10 22 9 8 rfl q).1
  have st := M.build 18 18 20 0 rfl (M.lit 0 18 0 rfl) M.stack
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad st (by decide))
    (pad M.value (by decide)) (pad (M.lit 1 17 1 rfl) (by decide))

private theorem someAgree {ρ τ : Fin (1+Policy.some.width) → Fin n} (M : Match .some Γ ρ τ) :
    M.Agree := by
  have p := (M.split 23 18 1 0 rfl M.code).2
  have q := (M.split 22 23 2 1 rfl p).2
  have t := (M.split 21 19 3 2 rfl q).2
  have args := M.split 20 4 26 3 rfl t
  have u := (M.split 19 18 5 4 rfl args.1).2
  have v := (M.split 18 23 6 5 rfl u).2
  have r := (M.split 17 20 7 6 rfl v).2
  have s := (M.split 16 23 8 7 rfl r).2
  have x := (M.split 15 9 27 8 rfl s).2
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
    (pad (M.lit 0 23 0 rfl) (by decide)) (pad (M.lit 1 22 1 rfl) (by decide))

private theorem allAgree {ρ τ : Fin (1+Policy.all.width) → Fin n} (M : Match .all Γ ρ τ) :
    M.Agree := by
  have p := (M.split 24 19 1 0 rfl M.code).2
  have q := (M.split 23 24 2 1 rfl p).2
  have t := (M.split 22 20 3 2 rfl q).2
  have args := M.split 21 4 27 3 rfl t
  have u := (M.split 20 18 5 4 rfl args.1).2
  have v := (M.split 19 24 6 5 rfl u).2
  have r := (M.split 18 21 7 6 rfl v).2
  have s := (M.split 17 24 8 7 rfl r).2
  have x := (M.split 16 9 28 8 rfl s).2
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
    (pad (M.lit 0 24 0 rfl) (by decide)) (pad (M.lit 1 23 1 rfl) (by decide))

theorem agree (M : Match p Γ ρ τ) : M.Agree := by
  cases p with
  | head =>
    have t := (M.split 2 5 4 0 rfl M.stack).1
    exact M.finish (pad t (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | zero =>
    exact M.finish (pad M.value (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad (M.lit 0 4 0 rfl) (by decide)) (pad M.value (by decide))
  | constant v =>
    exact M.finish (pad M.value (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 4 1 rfl (by simp [count])) (by decide))
  | neg =>
    have x := (M.split 2 5 4 3 rfl M.code).2
    exact M.finish (pad x (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 0 0 1 rfl) (by decide))
  | gate g =>
    have t := (M.split 3 7 4 3 rfl M.code (by simp [count])).2
    have args := M.split 2 6 5 4 rfl t (by simp [count])
    exact M.finish (pad args.1 (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 0 0 1 rfl (by simp [count])) (by decide))
  | next =>
    have t := (M.split 5 6 3 2 rfl M.code).2
    have u := (M.split 4 7 4 3 rfl t).2
    have x := (M.split 3 5 8 4 rfl u).1
    exact M.finish (pad x (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 7 1 rfl) (by decide))
  | add =>
    have t := (M.split 5 4 1 0 rfl M.code).2
    have u := (M.split 4 4 2 1 rfl t).2
    have args := M.split 3 9 3 2 rfl u
    have y := (M.split 2 8 5 3 rfl args.2).1
    exact M.finish (pad args.1 (by decide)) (pad y (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | mul =>
    have t := (M.split 6 5 1 0 rfl M.code).2
    have u := (M.split 5 4 2 1 rfl t).2
    have args := M.split 4 10 3 2 rfl u
    have y := (M.split 3 9 6 3 rfl args.2).1
    exact M.finish (pad args.1 (by decide)) (pad y (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | eq =>
    have t := (M.split 5 3 1 0 rfl M.code).2
    have u := (M.split 4 5 2 1 rfl t).2
    have args := M.split 3 9 8 2 rfl u
    exact M.finish (pad args.1 (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 4 1 rfl) (by decide))
  | tail => exact M.tailAgree
  | lt => exact M.orderAgree
  | some => exact M.someAgree
  | all => exact M.allAgree

end Match

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectCongr
section


/-! # Transport of row conclusions on the seven output variables

The slots used to build the parent code disappear after the guards.
The two interpretations need only agree on the arguments of the result,
even when that result quantifies over further child rows.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad ap)
open GraphKit (depth depth_and depth_ex)
open Row.MP.Witness.Reach (Base)
open private Line.rename_comp from Hub.ClassCost
open private negMap from Hub.CodeSiteMeasureFiber
open private resultMap from Hub.CodeSiteMeasureFiber
variable {n d : Nat} {Γ : List (HF.Formula n)}

private def template : Policy → HF.Formula 7
  | .head => .eq 4 1
  | .zero => .eq 4 5
  | .constant v => sign v 4 6
  | .tail => entryF 0 0 1 3 4
  | .next => nextResult 0 1 3 4 6
  | .neg => negResult 0 1 3 4 6
  | .gate g => g.result 0 1 2 3 4 6
  | .add => Rest.Kind.add.two 0 1 2 3 4 6
  | .mul => Rest.Kind.mul.two 0 1 2 3 4 6
  | .eq => Rest.Kind.eq.two 0 1 2 3 4 6
  | .lt => Rest.Kind.lt.two 0 1 2 3 4 6
  | .some => Rest.bindResult false 0 1 2 3 4 5 6
  | .all => Rest.bindResult true 0 1 2 3 4 5 6

private theorem shape (p : Policy) : p.result = rename p.role p.template := by
  cases p with
  | head | zero => rfl
  | constant v => cases v <;> rfl
  | tail => rw [template,entryMap]; rfl
  | next => rw [template,nextResultMap]; rfl
  | neg => rw [template,negMap]; rfl
  | gate g => rw [template,resultMap]; rfl
  | add | mul | eq | lt => rw [template,Rest.Kind.twoMap]; rfl
  | some | all => rw [template,Rest.bindMap]; rfl

private theorem templateSize (p : Policy) : depth p.template ≤ 227 := by
  cases p with
  | head | zero => decide
  | constant v => cases v <;> decide
  | tail => exact (entrySize (by decide : 0 ≤ 1) (0 : Fin 7) 1 3 4).trans (by decide)
  | next => exact (nextResultSize (0 : Fin 7) 1 3 4 6).trans (by decide)
  | neg =>
    have r := entrySize (k:=1) (by decide) (0 : Fin 7).succ (1 : Fin 7).succ (3 : Fin 7).succ 0
    have sm : depth (Row.Propositional.law (HF.Formula.eq (4 : Fin 7).succ (6 : Fin 7).succ)
        (.imp (.eq 0 (6 : Fin 7).succ) .bot)) ≤ 30 := of_decide_eq_true rfl
    rw [template,negResult,depth_ex,depth_and]
    omega
  | gate g => exact (g.resultSize (0 : Fin 7) 1 2 3 4 6).trans (by decide)
  | add | mul | eq | lt =>
    rw [template]
    exact (Rest.Kind.twoSize ..).trans (by decide)
  | some | all => rw [template]; exact Rest.bindSize ..

theorem congr (A : Base Γ) (p : Policy) (ρ σ : Fin (1+p.width) → Fin n)
    (agree : ∀ i : Fin 7, Pf Γ (.eq (ρ (p.role i)) (σ (p.role i))) (2^234))
    (h : Pf Γ (rename ρ p.result) d) : Pf Γ (rename σ p.result) (d+2^235) := by
  have e : Order.AtRank.Agree K Γ (ρ ∘ p.role) (σ ∘ p.role) (2^234+5) :=
    fun i => ⟨pad (agree i) (by decide), pad (Order.AtRank.symm (by decide) A.eq (agree i)) (by decide)⟩
  have sz := templateSize p
  have step := Order.AtRank.congr A.eq p.template (by unfold K; omega) _ _ e (by decide)
  rw [shape p, Line.rename_comp] at h ⊢
  exact pad (ap step h) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectCongr

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBase
section


/-! # Changing a parent slot while retaining its child table

The guards and result use the old table assignment. Only the parent
premise uses the singleton assignment. On the last premise split the
address, apply the corresponding implication, and lift the common
result through the inclusion into the new table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Hub.ClassCost
variable {n m j k : Nat} {t a b x : Fin n} {p q : HF.Formula n}

open private bySource from Hub.CodeSiteMeasureFiber
open private independent from Hub.CodeSiteMeasureFiber
open private Line.rename_pair Line.rename_num
  from Hub.ClassCost

/-- After j guard premises use g for the parent and f for its children. -/
def mixed (f g : Fin n → Fin m) : Nat → HF.Formula n → HF.Formula m
  | 0, .imp a b => .imp (rename g a) (rename f b)
  | j+1, .imp a b => .imp (rename f a) (mixed f g j b)
  | _, r => rename f r

def Overlay (t : Fin n) (j : Nat) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (mixed f g j p) d →
    Pf Γ (rename h p) (d+324010+depth p*64)

theorem Overlay.imp (fixed : ∀ {m} (f g : Fin n → Fin m),
    (∀ i, i ≠ t → f i = g i) → rename f p = rename g p)
    (inside : Overlay t j q) : Overlay t (j+1) (.imp p q) := by
  intro m d Γ f g h l r u sm a b
  have cost := fit ((depth_rename h (p.imp q)).le.trans sm)
  rw [rename, fixed f h l] at a
  rw [mixed, fixed f h l] at b
  rw [rename] at cost ⊢
  rw [depth] at sm ⊢
  have arg : Pf (rename h p :: Γ) (rename h p) 0 := get List.mem_cons_self
  have out := inside f g h l r (u.map (Force.addContext _ _)) (by omega)
    (ap (extra _ a) arg) (ap (extra _ b) arg)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

theorem Overlay.row (hk : k ≤ 1) (tx : x ≠ t) (ta : a ≠ t) (tb : b ≠ t)
    (chg : ∀ {m} (f g : Fin n → Fin m), (∀ i, i ≠ t → f i = g i) →
      Change (f t) (g t) (rename f q) (rename g q)) :
    Overlay t 0 ((entryF k t x a b).imp q) := by
  intro m d Γ f g h l r u sm L R
  have cost := fit ((depth_rename h ((entryF k t x a b).imp q)).le.trans sm)
  rw [rename,entryMap,l x tx,l a ta,l b tb] at L
  rw [mixed,entryMap,r x tx,r a ta,r b tb] at R
  rw [rename,entryMap] at cost ⊢
  rw [depth] at sm ⊢
  let E := fun t' => entryF k t' (h x) (h a) (h b)
  have arg : Pf (E (h t) :: Γ) (E (h t)) 0 := get List.mem_cons_self
  have left : Pf (E (f t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (f t)) (extra (E (h t)) L)) (get (d:=0) List.mem_cons_self)) (by omega)
  have right : Pf (E (g t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (g t)) (extra (E (h t)) R)) (get (d:=0) List.mem_cons_self)) (by omega)
  have s (z : Fin n → Fin m) : depth (rename z q) ≤ 4000 := by rw [depth_rename]; omega
  have u' := u.map (Force.addContext Γ (E (h t)))
  have cases := splitEntry (d:=200) hk u'.split arg
  have chosen := bySource cases left right (entrySize hk ..) (entrySize hk ..) (s f)
  have moved := (chg f h l).move u'.left chosen (s f) (s h)
  exact moved.impI.enlarge (max_le le_rfl cost) (by rw [depth_rename]; omega)

theorem Overlay.guards (gs : List (Rest.Guard n)) (ok : gs.all (independent t))
    (src : Overlay t j p) : Overlay t (j+gs.length) (Rest.guard gs p) := by
  induction gs with
  | nil => exact src
  | cons a gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change Overlay t (j + gs.length + 1) (a.test.imp (Rest.guard gs p))
    refine Overlay.imp ?_ (ih ok.2)
    intro m f g h
    cases a with
    | lit i j =>
      have ht : i ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_num,Line.rename_num,h i ht]
    | pair i j r =>
      have ht : i ≠ t ∧ j ≠ t ∧ r ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_pair,Line.rename_pair,h i ht.1,h j ht.2.1,h r ht.2.2]

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBlock
section



/-! # A one-row justification under arbitrary future assignments

The new parent is always tested in S. All its required child entries
are in W. Both the old table and the singleton travel under the same
renaming while guards and quantifiers are introduced.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Hub.ClassCost
open private extendMap extendAway from Hub.CodeSiteMeasureFiber
variable {n m k d e : Nat} {t S W : Fin n} {p q : HF.Formula n}
  {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

def Policy.Satisfied (u : Policy) (Γ : List (HF.Formula n)) (S W : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ (f h : Fin (1+u.width) → Fin m), f (shiftSlots 1 u.width 0) = g W →
      h (shiftSlots 1 u.width 0) = g S →
      (∀ i, i ≠ shiftSlots 1 u.width 0 → f i = h i) → Pf Δ (mixed f h u.count u.body) d

def Supports (Γ : List (HF.Formula n)) (S W : Fin n) (d : Nat) : Prop :=
  ∀ u : Policy, u.Satisfied Γ S W d

theorem Supports.map (a : Supports Γ S W d) (i : Force.extend g Γ Δ) :
    Supports Δ (g S) (g W) d := fun u _ _ _ j => a u (Force.comp i j)

theorem Supports.pad (a : Supports Γ S W d) (h : d ≤ e) : Supports Γ S W e := by
  intro u k Δ g j f y x z w
  exact Strong.pad (a u j f y x z w) h

def Attach (t : Fin n) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → Supports Γ (g t) (f t) d → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (rename h p) (d+324010+depth p*64)

theorem Attach.all {p : HF.Formula (n+1)} (inside : Attach t.succ p) : Attach t (.all p) := by
  intro m d Γ f g h l r u s sm a
  have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  have priceAt (z : Fin n → Fin m) := fit ((depth_rename z (.all p)).le.trans sm)
  have sf := priceAt f
  have sh := priceAt h
  rw [rename] at a sf sh ⊢
  rw [depth] at sm ⊢
  have z := inside (extendMap f) (extendMap g) (extendMap h)
    (extendAway l) (extendAway r) (u.map lift) ((s.map lift).pad (Nat.le_add_right d 2)) (by omega)
    (a.fresh.enlarge (max_le le_rfl sf) le_rfl)
  exact z.allI.enlarge (max_le le_rfl sh) (by omega)

theorem Attach.block {p : HF.Formula (1+k)} (h : Attach (shiftSlots 1 k 0) p) :
    Attach (0 : Fin 1) (universals 1 k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [universals]
    exact ih (Attach.all h)

theorem Attach.policy (u : Policy) (active : Overlay (shiftSlots 1 u.width 0) u.count u.body) :
    Attach 0 u.law := by
  refine Attach.block (k:=u.width) ?_
  intro m d Γ f g h l r a s sm b
  exact active f g h l r a sm b (s u (Force.sameContext Γ) f g rfl rfl
    (fun i w => (l i w).trans (r i w).symm))

theorem Attach.both (hp : Attach t p) (hq : Attach t q) : Attach t (andF p q) := by
  intro m d Γ f g h l r u s sm a
  have sf := fit ((depth_rename f (andF p q)).le.trans sm)
  have sh := fit ((depth_rename h (andF p q)).le.trans sm)
  rw [Line.rename_and] at a sf sh ⊢
  rw [depth_and] at sm ⊢
  have x := hp f g h l r u (s.pad (Nat.le_add_right d 24)) (by omega) (a.left sf)
  have y := hq f g h l r u (s.pad (Nat.le_add_right d 24)) (by omega) (a.right sf)
  exact pad (x.andI y sh) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinRules
section


/-! # The parent in each of the seventeen concrete rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open private Line.rename_and Line.rename_plus Line.rename_ex
  from Hub.ClassCost
open private independent from Hub.CodeSiteMeasureFiber
open private negMap from Hub.CodeSiteMeasureFiber
open private resultMap from Hub.CodeSiteMeasureFiber
variable {n m k : Nat} {t p a b x y z o s w : Fin n}

attribute [local irreducible] Overlay Attach entryF

private theorem overlayHead : Attach 0 headLaw := by
  refine Attach.policy (.head) ?_
  let guards : List (Rest.Guard 7) := [.lit 2 0,.pair 2 2 1,.pair 5 4 0]
  change Overlay 6 3 (Rest.guard guards ((entryF 0 6 1 0 3).imp (.eq 3 5)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 3 (by decide),h 5 (by decide)]
  exact .same

private theorem overlayZero : Attach 0 zeroLaw := by
  refine Attach.policy (.zero) ?_
  let guards : List (Rest.Guard 6) := [.lit 4 0,.lit 3 2,.pair 3 4 2]
  change Overlay 5 3 (Rest.guard guards ((entryF 0 5 2 1 0).imp (.eq 0 4)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 0 (by decide),h 4 (by decide)]
  exact .same

private theorem overlayConst (v : Bool) : Attach 0 (constLaw v) := by
  refine Attach.policy (.constant v) ?_
  let guards : List (Rest.Guard 7) :=
    [.lit 5 0,.lit 4 1,.lit 3 ⟨truthTag v,by cases v <;> decide⟩,.pair 3 5 2]
  change Overlay 6 4 (Rest.guard guards ((entryF 1 6 2 1 0).imp (sign v 0 4)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  cases v <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,rename,
    h 0 (by decide),h 4 (by decide)] <;> exact .same

private theorem overlayTail : Attach 0 tailLaw := by
  refine Attach.policy (.tail) ?_
  let nums : List (Rest.Guard 11) := [.lit 9 0,.lit 8 1]
  let pairs : List (Rest.Guard 11) := [.pair 9 6 5,.pair 9 7 4,.pair 3 2 1]
  change Overlay 10 6 (Rest.guard nums ((plus 7 8 6).imp
    (Rest.guard pairs ((entryF 0 10 5 1 0).imp (entryF 0 10 4 2 0)))))
  refine Overlay.guards (j:=4) nums rfl ?_
  refine Overlay.imp ?_ (Overlay.guards (j:=0) pairs rfl ?_)
  · intro m f g h
    rw [Line.rename_plus,Line.rename_plus,h 7 (by decide),h 8 (by decide),h 6 (by decide)]
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [entryMap,entryMap,h 4 (by decide),h 2 (by decide),h 0 (by decide)]
  exact .entry (by decide)

private theorem overlayNext : Attach 0 nextLaw := by
  refine Attach.policy (.next) ?_
  let guards : List (Rest.Guard 10) :=
    [.lit 8 0,.lit 7 1,.lit 6 2,.pair 5 8 4,.pair 7 4 3,.pair 6 3 2]
  change Overlay 9 6 (Rest.guard guards ((entryF 0 9 2 1 0).imp (nextResult 9 5 1 0 7)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [nextResultMap,nextResultMap,h 5 (by decide),h 1 (by decide),h 0 (by decide),h 7 (by decide)]
  exact .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

private theorem overlayNeg : Attach 0 negLaw := by
  refine Attach.policy (.neg) ?_
  let guards : List (Rest.Guard 7) := [.lit 0 1,.lit 5 4,.pair 5 4 3]
  change Overlay 6 3 (Rest.guard guards ((entryF 1 6 3 2 1).imp (negResult 6 4 2 1 0)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [negMap,negMap,h 4 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1)) .same)

private theorem overlayGate (s : GateKind) : Attach 0 s.rowLaw := by
  refine Attach.policy (.gate s) ?_
  let guards : List (Rest.Guard 9) :=
    [.lit 0 1, .lit 7 ⟨s.tag, by cases s <;> decide⟩, .pair 6 5 4, .pair 7 4 3]
  change Overlay 8 4 (Rest.guard guards ((entryF 1 8 3 2 1).imp (s.result 8 6 5 2 1 0)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [resultMap,resultMap,h 6 (by decide),h 5 (by decide),h 2 (by decide),
    h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1))
    (.ex (.both (.entry (by decide : 1 ≤ 1)) .same)))

private theorem overlayTwo (kind : Rest.Kind) (hk : k ≤ 1)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ s ≠ t ∧ o ≠ t) :
    Overlay t 0 ((entryF k t p a b).imp (kind.two t x y s b o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hs,ho⟩ := away
  refine Overlay.row hk hp ha hb ?_
  intro m f g h
  rw [Rest.Kind.twoMap,Rest.Kind.twoMap,h x hx,h y hy,h s hs,h b hb,h o ho]
  exact Change.two kind

private theorem overlayBinder (every : Bool)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ o ≠ t) :
    Overlay t 0 ((entryF 1 t p a b).imp (Rest.bindResult every t x y a b z o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hz,ho⟩ := away
  refine Overlay.row (by decide : 1 ≤ 1) hp ha hb ?_
  intro m f g h
  rw [Rest.bindMap,Rest.bindMap,h x hx,h y hy,h a ha,h b hb,h z hz,h o ho]
  exact Change.bindResult every

private theorem onGuards {Q : HF.Formula n} (gs : List (Rest.Guard n))
    (ok : gs.all (independent t)) (count : 0 + gs.length = k)
    (h : Overlay t 0 Q) : Overlay t k (Rest.guard gs Q) := by
  rw [← count]
  exact Overlay.guards gs ok h

private theorem overlayAdd : Attach 0 Rest.addLaw := by
  refine Attach.policy .add ?_
  change Overlay 10 6 Rest.addBody
  unfold Rest.addBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayMul : Attach 0 Rest.mulLaw := by
  refine Attach.policy .mul ?_
  change Overlay 11 7 Rest.mulBody
  unfold Rest.mulBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayEq : Attach 0 Rest.eqLaw := by
  refine Attach.policy .eq ?_
  change Overlay 10 6 Rest.eqBody
  unfold Rest.eqBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayLt : Attach 0 Rest.ltLaw := by
  refine Attach.policy .lt ?_
  change Overlay 23 19 Rest.ltBody
  unfold Rest.ltBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlaySome : Attach 0 Rest.someLaw := by
  refine Attach.policy .some ?_
  change Overlay 28 24 Rest.someBody
  unfold Rest.someBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayBinder
  decide

private theorem overlayAll : Attach 0 Rest.allLaw := by
  refine Attach.policy .all ?_
  change Overlay 29 25 Rest.allBody
  unfold Rest.allBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayBinder
  decide

private theorem trivialRow : Attach 0 (.imp .bot .bot : HF.Formula 1) := by
  unfold Attach
  intro m d Γ f g h l r u v sm a
  exact Strong.pad a (by omega)

theorem attachSeventeen : Attach 0 (combined Rest.rest) := by
  have basic' : Attach 0 basic :=
    (overlayHead.both overlayZero).both ((overlayConst true).both (overlayConst false))
  have rest' : Attach 0 Rest.rest := overlayAdd.both (overlayMul.both (overlayEq.both
    (overlayLt.both (overlaySome.both (overlayAll.both trivialRow)))))
  exact basic'.both (overlayTail.both (overlayNext.both (overlayNeg.both ((overlayGate .both).both
    ((overlayGate .either).both ((overlayGate .arrow).both ((overlayGate .iff).both rest')))))))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinInput
section



/-! # From local constructor checks to the mixed row implications -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K get pad)
open Row.Rejection.Trail (Fits done)
open private renameId from Hub.CodeSetBlock
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {p a b : HF.Formula m}
  {f g : Fin m → Fin n} {S W : Fin n}

private def terminal : Nat → HF.Formula m → HF.Formula m
  | 0, q => q
  | j+1, .imp _ q => terminal j q
  | _, _ => .bot

private theorem introMixed (spine : terminal j p = .imp a b)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Policy.assumptions Δ f j p → Pf Δ (rename g a) 0 → Pf Δ (rename f b) d) :
    Fits Γ (mixed f g j p) (d+2*j+2) := by
  induction j generalizing Γ p with
  | zero =>
    rw [terminal] at spine
    subst p
    rw [mixed]
    exact (done (run (Force.addContext Γ _) trivial (get List.mem_cons_self))).imp
  | succ j ih =>
    cases p with
    | imp l r =>
      rw [terminal] at spine
      rw [mixed]
      have z := Force.addContext Γ (rename f l)
      refine Fits.pad (Fits.imp (ih (Γ:=rename f l::Γ) spine ?_)) (by omega)
      intro Δ e assm hit
      apply run (Force.comp z e) _ hit
      rw [Policy.assumptions]
      have h := e _ List.mem_cons_self
      rw [renameId] at h
      exact ⟨get h,assm⟩
    | _ => cases spine

private theorem mixedSize (f g : Fin m → Fin n) (j : Nat) (p : HF.Formula m) :
    depth (mixed f g j p) = depth p := by
  induction j generalizing p with
  | zero => cases p <;> simp only [mixed,depth,depth_rename]
  | succ j ih => cases p <;> simp only [mixed,depth,depth_rename,ih]

theorem Policy.bodySize (p : Policy) : depth p.body ≤ 282 := by
  have h : depth p.law ≤ 282 := by
    cases p with
    | head => exact headSize.trans (by decide)
    | zero => exact zeroSize.trans (by decide)
    | constant v => exact (constSize v).trans (by decide)
    | tail => exact tailSize.trans (by decide)
    | next => exact nextSize.trans (by decide)
    | neg => exact negSize.trans (by decide)
    | gate g => exact (GateKind.rowSize g).trans (by decide)
    | add => exact Rest.addSize
    | mul => exact Rest.mulSize
    | eq => exact Rest.eqSize
    | lt => exact Rest.ltSize
    | some => exact Rest.someSize
    | all => exact Rest.allSize
  rw [Policy.law,universalsDepth] at h
  omega

private theorem terminalOf (p : Policy) :
    terminal p.count p.body =
    (entryF p.kind (shiftSlots 1 p.width 0) p.code p.stack p.out).imp p.result := by
  cases p <;> rfl

theorem supportedOfInput (rule : ∀ (p : Policy) {m} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m}, Force.extend g Γ Δ → ∀ ρ : Fin (1+p.width) → Fin m,
      ρ (shiftSlots 1 p.width 0) = g W → p.Input Δ ρ →
      Pf Δ (entryF p.kind (g S) (ρ p.code) (ρ p.stack) (ρ p.out)) 0 →
      Pf Δ (rename ρ p.result) d) : Supports Γ S W (d+200) := by
  intro p m Δ g i ρ τ w s same
  have small : depth (mixed ρ τ p.count p.body) ≤ 2^245 := by
    rw [mixedSize]
    exact p.bodySize.trans (by decide)
  have width : p.count ≤ 25 := by cases p <;> exact of_decide_eq_true rfl
  refine pad (introMixed (d:=d) (terminalOf p) ?_ small) (by omega)
  intro Θ e args hit
  apply rule p (Force.comp i e) ρ w args
  have far : p.code ≠ shiftSlots 1 p.width 0 ∧ p.stack ≠ shiftSlots 1 p.width 0 ∧
      p.out ≠ shiftSlots 1 p.width 0 := by cases p <;> exact of_decide_eq_true rfl
  rw [entryMap,s,←same p.code far.1,←same p.stack far.2.1,←same p.out far.2.2] at hit
  exact hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoin
section



/-! # Adjoining one justified address to a finite accepted table

The premise for the extra row is relative to the old table. No
assumption of acceptance is made about the singleton itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad get)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {A B C : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open DecoderArithmetic.Values (num)
open private Line.rename_comp from Hub.ClassCost
private theorem acceptanceDepth : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem attach (u : Union Γ A B C)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Supports Γ B A d) :
    Pf Γ (accepts (combined Rest.rest) C) (d+400000) := by
  have away (i : Fin 1) (h : i ≠ 0) : False := h (Subsingleton.elim ..)
  have out := attachSeventeen (fun _ => A) (fun _ => B) (fun _ => C)
    (fun i h => (away i h).elim) (fun i h => (away i h).elim)
    u r (acceptanceDepth.trans (by decide)) l
  exact pad out (by have := acceptanceDepth; omega)

theorem withSupport (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (fa : Pf Γ (finite A) d) (fb : Pf Γ (finite B) d)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Supports Γ B A d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 1000) := by
  refine pad (withFiniteUnion (e:=max (d+400000) e + 10) h paid fa fb sz ?_) (by omega)
  intro m Δ f j W u ft
  have l' := Strong.carry j l
  have r' := r.map j
  rw [renameAccepts] at l'
  let law := accepts (combined Rest.rest) W
  have a := Force.addContext Δ law
  have out := go (Force.comp j a) W (u.map a) (Strong.extra law ft) (get List.mem_cons_self)
  apply ((attach u l' r').cut out).enlarge
  · have sm : depth law ≤ 1000 := by unfold law accepts; rw [depth_rename]; exact acceptanceDepth
    change _ ≤ K
    unfold law at sm
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

variable {i W : Fin n} {k : Nat}

/-- The continuation receives the same old addresses, the new address,
and the finite and accepted laws of the extended table, all in one context. -/
theorem withAdjoin (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (add : adjoinF ∈ Λ) (ni : AddSeed.Pf Γ (number i) 0)
    (fw : Pf Γ (finite W) d) (ok : Pf Γ (accepts (combined Rest.rest) W) d)
    (justified : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, SingleRow Δ S (f i) → Supports Δ S (f W) k)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Included Δ (f W) V 200 → Pf Δ (.mem (f i) V) 0 → Pf Δ (finite V) 0 →
      Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max d k) e + 2^227) := by
  let b := max (max d k) 1327
  refine pad (withSingle (d:=max (b+2^225) (e+500) + 1000)
    h.basis (h.laws _ add) i sz ?_) (by unfold b; omega)
  intro m Δ f j S row
  have f₀ := Strong.carry j fw
  have a₀ := Strong.carry j ok
  rw [renameFinite] at f₀
  rw [renameAccepts] at a₀
  have ss := row.bounded (h.basis.map j) (num j ni)
  refine withSupport (d:=b) (e:=e+500) (h.map j) paid
    (pad f₀ (by unfold b;omega)) (pad ss (by unfold b;omega))
    (pad a₀ (by unfold b;omega)) ((justified j S row).pad (by unfold b;omega))
    (by rw [depth_rename];exact sz) ?_
  intro m' Θ g l V u fv valid
  rw [Line.rename_comp]
  let N := HF.Formula.mem (g (f i)) (g S)
  have t := Force.addContext Θ N
  have joined := Force.comp j l
  have ni' := num joined ni
  have here := u.right.use t (g (f i)) (AddSeed.extra N ni') (get List.mem_cons_self)
  have hit : Pf Θ (.mem (g (f i)) V) 227 :=
    here.inlineProof ((row.map l).enter (h.basis.map joined))
  let H := HF.Formula.mem (g (f i)) V
  let w := Force.addContext Θ H
  have out := go (Force.comp joined w) V (u.left.map w) (get List.mem_cons_self)
    (Strong.extra H fv) (Strong.extra H valid)
  exact pad (out.inlineProof hit) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectSupport
section




/-! # An arbitrary locally justified row supports all seventeen tests

A second reading of the singleton either has an incompatible header or
recovers all seven arguments of the original answer. The argument applies
to bounded quantifier rows with universal children.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
open GraphKit (depth depth_rename)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_comp from Hub.ClassCost

variable {W S : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem resultDepth (p : Policy) : depth p.result ≤ 227 := by
  rw [shape,depth_rename]
  exact templateSize p

private theorem reverse (A : Base Γ) (h : Pf Γ (.eq x y) (2^228)) :
    Pf Γ (.eq y x) (2^229) := pad (Order.AtRank.symm (by decide) A.eq h) (by decide)

theorem replay (A : Base Γ) (paid : Input p Γ ρ) (other : Input q Γ σ)
    (shared : σ (shiftSlots 1 q.width 0) = ρ (shiftSlots 1 p.width 0))
    (out : Pf Γ (rename ρ p.result) d)
    (same : q.kind = p.kind) (c : Pf Γ (.eq (σ q.code) (ρ p.code)) (2^228))
    (a : Pf Γ (.eq (σ q.stack) (ρ p.stack)) (2^228))
    (b : Pf Γ (.eq (σ q.out) (ρ p.out)) (2^228)) :
    Pf Γ (rename σ q.result) (d+2^235) := by
  by_cases h : q = p
  · subst q
    have M : Match p Γ ρ σ := ⟨A,paid,other,shared.symm,reverse A c,reverse A a,reverse A b⟩
    exact congr A p ρ σ M.agree out
  have no := exclude A other paid same h c
  have size := q.resultDepth
  apply (extra ((rename σ q.result).imp .bot) no).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

theorem Input.supports (u : Input p Γ ρ) (A : Base Γ) (row : SingleRow Γ S i)
    (addr : Address Γ p.kind i (ρ p.code) (ρ p.stack) (ρ p.out) h r w)
    (out : Pf Γ (rename ρ p.result) d) :
    Supports Γ S (ρ (shiftSlots 1 p.width 0)) (d+2^236) := by
  refine Supports.pad (supportedOfInput (d:=d+2^235+3000) ?_) (by omega)
  intro q m Δ g j τ shared other hit
  refine pad (readSingle (d:=d+2^235) (A.map j) (row.map j) (addr.map j) p.kindSmall
    q.kindSmall hit ?_ ?_) (by omega)
  · rw [depth_rename]
    exact q.resultDepth.trans (by decide)
  intro k Θ f i same ce ae be
  rw [Line.rename_comp]
  have t := carry (Force.comp j i) out
  rw [Line.rename_comp] at t
  exact replay (A.map (Force.comp j i)) (u.map (Force.comp j i)) (other.map i)
    (congrArg f shared) t same ce ae be

theorem Input.withRow (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (ni : AddSeed.Pf Γ (number i) 0)
    (addr : Address Γ p.kind i (ρ p.code) (ρ p.stack) (ρ p.out) h r w)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Included Δ (f W) V 200 → Pf Δ (.mem (f i) V) 0 → Pf Δ (finite V) 0 →
      Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max k (d+2^236)) e + 2^227) := by
  refine withAdjoin h₀ paid add ni fw ok ?_ sz go
  intro m Δ f j S row
  have h := carry j out
  rw [Line.rename_comp] at h
  rw [← atTable]
  exact (u.map j).supports (h₀.basis.map j) row (addr.map j) h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectSupport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectAllocate
section



/-! # Allocate a fresh numerical answer from a justified rule

The chosen policy supplies the literal kind. The three pair operations
use the actual program, assignment and result. Consequently the caller
can request the enlarged table or hide its address in CanHit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.Rejection.Trail (Fits done)
open DecoderArithmetic.Values (num)
open private Row.Rejection.Probe.Calc.literalChoice
  from Hub.CodeRowLogicSpecialKind
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost
variable {W : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem Input.allocate (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (nc : AddSeed.Pf Γ (number (ρ p.code)) 0)
    (na : AddSeed.Pf Γ (number (ρ p.stack)) 0)
    (nb : AddSeed.Pf Γ (number (ρ p.out)) 0)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V i h r w, Included Δ (f W) V 200 → AddSeed.Pf Δ (number i) 0 →
        Address Δ p.kind i (f (ρ p.code)) (f (ρ p.stack)) (f (ρ p.out)) h r w →
        Pf Δ (.mem i V) 0 → Pf Δ (finite V) 0 →
        Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max k (d+2^236)) e + 2^228) := by
  let N := Q.imp .bot
  let D := max (max k (d+2^236)) e
  have i := Force.addContext Γ N
  have small := p.kindSmall
  have bad : Pf (N :: Γ) .bot (D+2^227+17000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=D+2^227+9901)
      (j:=p.kind) (h₀.basis.map i) (by omega) ?_) (by omega)
    intro m Δ f j t nt lab
    have k₁ := Force.comp i j
    refine withNumericAddress (d:=D+2^227+1) (h₀.basis.map k₁) nt lab
      (num k₁ nc) (num k₁ na) (num k₁ nb) ?_
    intro o Θ g l ix r w ni addr
    have k₂ := Force.comp k₁ l
    have ft := carry k₂ fw
    have va := carry k₂ ok
    have ans := carry k₂ out
    rw [renameFinite] at ft
    rw [renameAccepts] at va
    rw [Line.rename_comp] at ans
    have tab := congrArg (g ∘ f) atTable
    have result := (u.map k₂).withRow (e:=e) (Q:=rename (g ∘ f) Q) (h₀.map k₂)
      paid add tab ni addr ft va ans (by rw [depth_rename]; exact sz) (by
        intro m' Ξ a b V incl hit fin valid
        rw [Line.rename_comp]
        exact go (Force.comp k₂ b) V (a ix) (a (g t)) (a r) (a w) incl
          (num b ni) (addr.map b) hit fin valid)
    have no := carry (Force.comp j l) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    exact pad (ap no result) (by unfold D; omega)
  apply bad.impI.classical.enlarge _ (by unfold D; omega)
  simp only [N,price,K,depth]; omega

private theorem canOfMembership (sm : depth (combined Rest.rest) ≤ 1000)
    (member : Pf Γ (.mem i W) 0) (fw : Pf Γ (finite W) 0)
    (ok : Pf Γ (accepts (combined Rest.rest) W) 0) :
    Pf Γ (can (combined Rest.rest) i) 60 := by
  refine Fits.some (d:=48) W ?_ ((canSize sm i).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,renameAccepts]
  exact (done member).and ((done fw).and (done ok))

theorem Input.hit (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (nc : AddSeed.Pf Γ (number (ρ p.code)) 0)
    (na : AddSeed.Pf Γ (number (ρ p.stack)) 0)
    (nb : AddSeed.Pf Γ (number (ρ p.out)) 0)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d) :
    Pf Γ (CanHit (combined Rest.rest) p.kind (ρ p.code) (ρ p.stack) (ρ p.out))
      (max k d + 2^237) := by
  have sm : depth (combined Rest.rest) ≤ 1000 := combinedSize (Rest.small.trans (by decide))
  refine pad (u.allocate (e:=168) h₀ paid add atTable nc na nb fw ok out
    ((canHitSize sm p.kindSmall ..).trans (by decide)) ?_) (by omega)
  intro m Δ f i V ix h r w _ _ addr hit fin valid
  rw [canHitMap]
  exact hitAtAddress sm p.kindSmall addr (canOfMembership sm hit fin valid)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectAllocate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialBase
section



/-! # One bounded answer table for a partial family

A packet witnesses a finite accepted table for one child or for all
children below an internal bound. No size bound on the table is fixed
until after its existential elimination.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

theorem sizeGood : depth (combined Rest.rest) ≤ 330 := by
  have each : ∀ p ∈ rows, depth p ≤ 300 := by
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tailSize.trans (by decide)
    · exact nextSize.trans (by decide)
    · exact negSize.trans (by decide)
    all_goals exact (GateKind.rowSize _).trans (by decide)
  have t : depth (bundle rows Rest.rest) ≤ 321 := bundleSize each Rest.small
  have h := basicSize
  rw [combined,specification,depth_and]
  omega

attribute [local irreducible] combined Rest.rest

def result (many : Bool) (W y a i b : Fin n) :=
  if many then Rest.children true W y a i b else child W y a i b

def fields (many : Bool) (W y a i b : Fin n) :=
  andF (finite W) (andF (accepts (combined Rest.rest) W) (result many W y a i b))

def packet (many : Bool) (y a i b : Fin n) :=
  ex (fields many 0 y.succ a.succ i.succ b.succ)

theorem resultMap (f : Fin n → Fin m) :
    rename f (result many W y a i b) = result many (f W) (f y) (f a) (f i) (f b) := by
  cases many
  · exact childMap ..
  simp only [result,Rest.children,if_true,rename,Line.rename_number,childMap]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields many W y a i b) = fields many (f W) (f y) (f a) (f i) (f b) := by
  rw [fields,Line.rename_and,Line.rename_and,renameFinite,renameAccepts,resultMap]
  rfl

theorem packetMap (f : Fin n → Fin m) :
    rename f (packet many y a i b) = packet many (f y) (f a) (f i) (f b) := by
  rw [packet,Line.rename_ex,fieldsMap]
  rfl

theorem resultSize (many : Bool) (W y a i b : Fin n) :
    depth (result many W y a i b) ≤ 205 := by
  cases many
  · exact (childSize ..).trans (by decide)
  · exact childrenSize true ..

theorem fieldsSize (many : Bool) (W y a i b : Fin n) :
    depth (fields many W y a i b) ≤ 350 := by
  have f : depth (finite W) ≤ 100 := of_decide_eq_true rfl
  have r := resultSize many W y a i b
  have g := sizeGood
  rw [fields,depth_and,depth_and,accepts,depth_rename]
  omega

theorem packetSize (many : Bool) (y a i b : Fin n) :
    depth (packet many y a i b) ≤ 353 := by
  rw [packet,depth_ex]
  exact Nat.add_le_add_right (fieldsSize ..) _

theorem pack (ft : Pf Γ (finite W) d)
    (ok : Pf Γ (accepts (combined Rest.rest) W) d)
    (out : Pf Γ (result many W y a i b) e) :
    Pf Γ (packet many y a i b) (max d e+60) := by
  have p : Fits Γ (packet many y a i b) (max d e+60) := by
    unfold packet
    refine Fits.some (d:=max d e+48) W ?_
    rw [fieldsMap]
    exact ((done ft).and ((done ok).and (done out))).pad (by omega)
  exact p ((packetSize ..).trans (by decide))

theorem unpack (w : Pf Γ (packet many y a i b) d) (sq : depth Q ≤ 4000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ W, Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (result many W (f y) (f a) (f i) (f b)) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+300) := by
  let F := finite (0 : Fin (n+1))
  let A := accepts (combined Rest.rest) (0 : Fin (n+1))
  let O := result many 0 y.succ a.succ i.succ b.succ
  let H := andF F (andF A O)
  let Θ := H :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ H) (Force.comp (Force.addContext Θ F)
    (Force.comp (Force.addContext _ A) (Force.addContext _ O)))
  have h : Pf Θ H 0 := get List.mem_cons_self
  have u := go j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sm : depth H ≤ 350 := fieldsSize ..
  have z := h.right (fit (sm.trans (by decide)))
  have c : price (andF A O) ≤ K := fit (by unfold H at sm; rw [depth_and] at sm;omega)
  have v := ((u.inlineProof (extra A (extra F (z.right c)))).inlineProof
    (extra F (z.left c))).inlineProof (h.left (fit (sm.trans (by decide))))
  exact pad (w.exE (p:=H) (q:=Q) v (room (by rw [depth_ex];omega)) (room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialStep
section


/-! # Appending the next obligation to a finite block of children

At a successor, membership in the new prefix is an old membership or
equality with the previous bound. In the second branch substitute in
the entire child formula, so the stack witness remains the same.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open private Row.Rejection.Trail.casesOr from Hub.CodeRowTrailEnter

attribute [local irreducible] combined Rest.rest

private theorem substChild (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq r i) 0) (p : Pf Γ (child W y a i b) d) :
    Pf Γ (child W y a r b) (d+3000) := by
  let s := Source.Forcing.Decoder.four W y a b
  have agree : Order.AtRank.Agree K Γ (Fin.cases i s) (Fin.cases r s) 5 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · intro k
      have self := pad (Order.AtRank.refl (k:=K) (by decide) E (s k)) (by decide : 2 ≤ 5)
      exact ⟨self,self⟩
  have size := childSize (1 : Fin 5) 2 3 0 4
  have move := Order.AtRank.congr E (child (1 : Fin 5) 2 3 0 4)
    (by unfold K;omega) _ _ agree (by decide)
  rw [childMap,childMap] at move
  exact pad (ap move p) (by omega)

private theorem member (E : Order.EqEnv Γ)
    (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (Rest.children true W y a i b) d)
    (last : Pf Γ (child W y a i b) d) (nr : Pf Γ (number r) 0)
    (now : Pf Γ (.mem r j) 0) : Pf Γ (child W y a r b) (d+3100) := by
  have sm := childrenSize true W y a i b
  have old : Pf Γ ((HF.Formula.mem r i).imp (child W y a r b)) (d+3) := by
    have t := (prev.allE r).enlarge (max_le le_rfl (fit (sm.trans (by decide)))) le_rfl
    rw [rename,Line.rename_number,rename,rename,childMap] at t
    exact ap t nr
  let H := HF.Formula.mem r i
  let J := HF.Formula.eq r i
  have test := (AddAdvance.successorTest (AddSeed.pad succ (by decide)) r).1
  have cases := ap (test.enlarge (show AddSeed.K ≤ K by decide) le_rfl) now
  have l := ap (extra H old) (get (d:=0) List.mem_cons_self)
  have h := substChild (r:=r) (E.push J) (get List.mem_cons_self) (extra J last)
  exact pad (Row.Rejection.Trail.casesOr cases (pad l (by omega : d+4 ≤ d+3000)) h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((childSize ..).trans (by decide))) (by omega)

private theorem appendAt (E : Order.EqEnv Γ) (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (Rest.children true W y a i b) d) (last : Pf Γ (child W y a i b) d) :
    Pf Γ (Rest.children true W y a j b) (d+3200) := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem (0 : Fin (n+1)) j.succ
  have ext := Force.comp (Strong.bind Γ N) (Force.addContext _ H)
  have p := carry ext (show Pf Γ (result true W y a i b) d from prev)
  have q := carry ext last
  rw [resultMap] at p
  rw [childMap] at q
  have t := member (W:=W.succ) (y:=y.succ) (a:=a.succ) (b:=b.succ) (r:=0)
    ((E.next N).push H) (DecoderArithmetic.Values.succMap ext succ) p q
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((done t).imp.imp.all ((childrenSize true W y a j b).trans (by decide))) (by omega)

private theorem appendMerged (E : Order.EqEnv Γ) (succ : AddSeed.Pf Γ (successor i j) 24)
    (m : Union Γ A B C)
    (prev : Pf Γ (result true A y a i b) 0) (last : Pf Γ (result false B y a i b) 0) :
    Pf Γ (result true C y a j b) 30000 := by
  have size := childrenSize true A y a i b
  have sm := childSize B y a i b
  have p := (Change.children true).move m.left prev (size.trans (by decide))
    ((childrenSize ..).trans (by decide))
  have q := Change.child.move m.right last (sm.trans (by decide)) ((childSize ..).trans (by decide))
  exact pad (appendAt (d:=25000) E succ (pad p (by omega)) (pad q (by omega))) (by decide)

/-- Union is constructed in the context containing both of the actual
tables. Each side supplies a proof of the same positive child predicate. -/
theorem append (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (succ : AddSeed.Pf Γ (successor i j) 24)
    (prev : Pf Γ (packet true y a i b) d) (last : Pf Γ (packet false y a i b) e) :
    Pf Γ (packet true y a j b) (max (max d e) (2^225)+5000) := by
  have sz := packetSize true y a j b
  refine pad (unpack (e:=max e (2^225)+3000) (Q:=packet true y a j b)
    prev (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f p A fa va oa
  rw [packetMap]
  have q := carry p last
  rw [packetMap] at q
  refine pad (unpack (e:=2^225+1000) (Q:=packet true (f y) (f a) (f j) (f b))
    q ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro k Θ g t B fb vb ob
  rw [packetMap]
  have gp := Force.comp p t
  have ft := carry t fa
  have vt := carry t va
  have ot := carry t oa
  rw [renameFinite] at ft
  rw [renameAccepts] at vt
  rw [resultMap] at ot
  let H := h.map gp
  refine pad (withMerge (e:=30060) H paid ft fb vt vb ((packetSize ..).trans (by decide)) ?_)
    (by decide)
  intro r Ξ w ext C join fc vc
  rw [packetMap]
  have a₀ := carry ext ot
  have b₀ := carry ext ob
  rw [resultMap] at a₀ b₀
  have u := appendMerged (H.basis.map ext).facts.data.basis.env.toEqEnv
    (DecoderArithmetic.Values.succMap (Force.comp gp ext) succ) join a₀ b₀
  exact pack fc vc u

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialStep
