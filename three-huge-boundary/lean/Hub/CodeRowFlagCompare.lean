import Hub.CodeRowMPReachModulusOpen
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPContext
import Hub.CodeRowMPReachSyntax
import Hub.CodeSetExtractInput
import Hub.CodeLogicRowEquality
import Hub.CodeRecognizePacket
import Hub.CodeSetOrderPairs
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare
section



/-! # Arithmetic for reporting a marked address

The two comparisons have no global search quantifier left. The
quotient comparison is requested at the stage where the witness
has already been supplied in register 11. The unused registers
need no hypotheses on their values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

def Register (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) (x : Fin n) : Prop :=
  ∃ i, t.reg k = .bvar i ∧ ρ (t.slots.bound i) = x

theorem Register.map {p : Nat} (f : Fin n → Fin p)
    (c : Register t ρ k x) : Register t (f ∘ ρ) k (f x) := by
  obtain ⟨i,h,rfl⟩ := c
  exact ⟨i,h,rfl⟩

theorem Register.push {u : Nat} (c : Register t ρ k x) (y : Fin n) (neq : k ≠ u) :
    Register (t.push u) (Fin.cases y ρ) k x := by
  obtain ⟨i,h,rfl⟩ := c
  refine ⟨.there i,?_,rfl⟩
  change MatrixEval.Limited.assign t.reg u k = _
  rw [MatrixEval.Limited.assign,if_neg neq,h]
  rfl

structure Registers (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) (a l D M : Fin n) : Prop where
  len : Register t ρ 2 l
  dividend : Register t ρ 3 D
  factor : Register t ρ 4 M
  index : Register t ρ k a
  keep : k ≠ 11

def extend (ρ : Fin m → Fin n) : Fin (m+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ ρ)

theorem Registers.push (c : Registers t ρ k a l D M) :
    Registers (t.push 11) (extend ρ) k a.succ l.succ D.succ M.succ :=
  ⟨(c.len.map Fin.succ).push 0 (by decide), (c.dividend.map Fin.succ).push 0 (by decide),
    (c.factor.map Fin.succ).push 0 (by decide), (c.index.map Fin.succ).push 0 c.keep,c.keep⟩

structure Values (Γ : List (HF.Formula n)) (a l w D M : Fin n) : Prop where
  na : Pf Γ (number a) 512
  nl : Pf Γ (number l) 512
  nw : Pf Γ (number w) 512
  nd : Pf Γ (number D) 512
  nm : Pf Γ (number M) 512
  step : Pf Γ (successor w D) 48

theorem Values.map {p : Nat} {Δ : List (HF.Formula p)} {f : Fin n → Fin p}
    (s : Values Γ a l w D M) (g : Force.extend f Γ Δ) : Values Δ (f a) (f l) (f w) (f D) (f M) :=
  ⟨MP.Witness.Reach.num g s.na, MP.Witness.Reach.num g s.nl, MP.Witness.Reach.num g s.nw,
    MP.Witness.Reach.num g s.nd, MP.Witness.Reach.num g s.nm, Strong.carry g s.step⟩

structure Comparison (Γ : List (HF.Formula n)) (p q : HF.Formula n) : Prop where
  write : Pf Γ p 536 → Pf Γ q (2^233)
  read : Pf Γ q 48 → Pf Γ p (2^233)

/-- These are the two remaining tests on arithmetic expressions. Neither
mentions a path, an existential quotient nor a compound report. -/
structure Arithmetic : Prop where
  index {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l : Fin n} :
    Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 2 l →
    Pf Γ (number a) 512 → Pf Γ (number l) 512 →
    Comparison Γ (DecoderArithmetic.Path.bound a l) (t.view ρ (low k))
  product {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l w D M q : Fin n} :
    Base Γ → Trail.Prepared t → Registers t ρ k a l D M → Register t ρ 11 q →
    Values Γ a l w D M → Pf Γ (number q) 48 →
    Comparison Γ (result a M w q) (t.view ρ (equality k))

private theorem entered (t : Stage B m) (ρ : Fin m → Fin n) :
    Register (t.push 11) (extend ρ) 11 0 := ⟨.here,rfl,rfl⟩

theorem report (ar : Arithmetic) (A : Base Γ)
    (reg : Registers t ρ k a l D M) (c : Trail.Prepared t) (lim : t.Limit ρ L)
    (s : Values Γ a l w D M) (b : Limit Γ w D L)
    (p : Pf Γ (DecoderArithmetic.Path.point a l M w) (2^55)) :
    Pf Γ (t.view ρ (flag k)) (2^234) := by
  let z := DecoderArithmetic.Path.point a l M w
  have g := Force.addContext Γ z
  have i := ar.index (A.map g) c reg.index reg.len (Strong.extra z s.na) (Strong.extra z s.nl)
  have o : Pf (z :: Γ) (t.view ρ (flag k)) (max (2^233) (2^224) + 400) := by
    refine forward (a:=a) (l:=l) (M:=M) (A.map g) (b.map g) c lim
      (Strong.get List.mem_cons_self) i.write ?_
    intro Δ f y h
    have j := Force.comp g f
    have e := ar.product (A.map j) (c.push 11) reg.push (entered t ρ) (s.map j) y.num
    exact e.write (pad h (by decide))
  exact pad (o.inlineProof p) (by decide)

theorem read (ar : Arithmetic) (A : Base Γ)
    (reg : Registers t ρ k a l D M) (c : Trail.Prepared t) (lim : t.Limit ρ L)
    (s : Values Γ a l w D M) (p : Pf Γ (t.view ρ (flag k)) 0) :
    Pf Γ (DecoderArithmetic.Path.point a l M w) (2^234) := by
  have i := ar.index A c reg.index reg.len s.na s.nl
  refine pad (backward (d:=2^233) A c lim p (fun test => i.read (pad test (by decide))) ?_)
    (by decide)
  intro Δ f y h
  exact (ar.product (A.map f) (c.push 11) reg.push (entered t ρ) (s.map f) y.num).read h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct
section


/-! # Comparing the entire successor expression in a flag

A compiler for bounded arithmetic can work directly on the graph of
q * modulus + 1 at D. When D is S(w), regularity proves that the
intermediate product was w. No separate numerical assumption on this
intermediate witness is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

open GraphKit (depth depth_ex depth_and)
open SetArithmetic (rename three)
open DecoderArithmetic
open private Line.rename_ex Line.rename_and from Hub.ClassCost
variable {q : Fin n}

def value (a M q D : Fin n) :=
  ex (andF (result a.succ M.succ 0 q.succ) (successor 0 D.succ))

theorem valueSize (a M q D : Fin n) : depth (value a M q D) ≤ 600 := by
  have s := resultSize a.succ M.succ 0 q.succ
  rw [value,depth_ex,depth_and,AddAdvance.succDepth]
  omega

theorem writeValue (step : Pf Γ (successor w D) 48)
    (r : Pf Γ (result a M w q) d) : Pf Γ (value a M q D) (max d 48+36) := by
  refine Deriv.exI w ?_ (Strong.fit ((valueSize ..).trans (by decide)))
  rw [Line.rename_and,resultMap]
  have s := resultSize a M w q
  have k : price (andF (result a M w q) (successor w D)) ≤ Strong.K := by
    apply Strong.fit
    rw [depth_and,AddAdvance.succDepth]; omega
  exact r.andI step k

private theorem predecessor (A : Base Γ) (p : AddSeed.Pf Γ (successor x D) 0)
    (q : AddSeed.Pf Γ (successor y D) 0) : AddSeed.Pf Γ (.eq x y) 600 := by
  have E := A.facts.data.basis.env
  have a := AddSeed.pad p (show 0 ≤ 256 by decide)
  have b := AddSeed.pad q (show 0 ≤ 256 by decide)
  have left := AddSeed.ap (AddAdvance.successorTest b x).1 (AddAdvance.selfMember E a)
  have right := AddSeed.ap (AddAdvance.successorTest a y).1 (AddAdvance.selfMember E b)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have clash : AddSeed.Pf Γ (.imp (.mem x y) (.imp (.mem y x) .bot)) 4 :=
    ((no.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  let P := HF.Formula.mem x y
  have stop := AddSeed.ap (AddSeed.extra P clash) (AddSeed.get (d:=0) List.mem_cons_self)
  have back := AddSeed.ap (AddSeed.extra P right) stop
  exact AddSeed.pad (Unpair.splitAt left ((E.push P).symm back)
    (AddSeed.get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem samePred (A : Base Γ) (p : Pf Γ (successor x D) 24)
    (q : Pf Γ (successor y D) 48) : Pf Γ (.eq x y) 672 := by
  let U := successor x D
  let V := successor y D
  let j := Force.comp (Force.addContext Γ U) (Force.addContext (U :: Γ) V)
  have z := predecessor (x:=x) (y:=y) (D:=D) (A.map j)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact ((z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (Strong.extra U q)).inlineProof p

private def four (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases c (three a b d)

private theorem replaceProduct (A : Base Γ) (e : Pf Γ (.eq x w) 672)
    (r : Pf Γ (result a M x q) 24) : Pf Γ (result a M w q) 7400 := by
  have agree : Order.AtRank.Agree Strong.K Γ (four a M x q) (four a M w q) 677 := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
    · have z := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq (three a M q j)
      exact ⟨pad z (by decide),pad z (by decide)⟩
  have sm := resultSize (1 : Fin 4) 2 0 3
  have z := Order.AtRank.congr A.eq (result 1 2 0 3) (by unfold Strong.K;omega)
    _ _ agree (by decide)
  rw [resultMap,resultMap] at z
  exact pad (Strong.ap z r) (by omega)

theorem readValue (A : Base Γ) (step : Pf Γ (successor w D) 48)
    (r : Pf Γ (value a M q D) d) : Pf Γ (result a M w q) (max d 7400+48) := by
  let U := andF (result a.succ M.succ 0 q.succ) (successor 0 D.succ)
  have j := Strong.bind Γ U
  have z : Pf (U :: Γ.map (rename Fin.succ)) U 0 := Strong.get List.mem_cons_self
  have c : price U ≤ Strong.K := by
    apply Strong.fit
    have b := valueSize a M q D
    change depth (ex U) ≤ 600 at b
    rw [depth_ex] at b; omega
  refine r.exE (p:=U) ?_ (Strong.room ((valueSize ..).trans (by decide)))
    (Strong.room ((resultSize ..).trans (by decide)))
  rw [resultMap]
  have e := samePred (x:=0) (y:=w.succ) (D:=D.succ) (A.map j) (z.right c) (Strong.carry j step)
  exact replaceProduct (A.map j) e (z.left c)

/-- Transport across the comparison of the full term at D. The
remaining expression proof does not need access to w. -/
theorem compareProduct {Q : HF.Formula n} (A : Base Γ) (step : Pf Γ (successor w D) 48)
    (toExpr : Pf Γ (value a M q D) 572 → Pf Γ Q (2^232))
    (fromExpr : Pf Γ Q 48 → Pf Γ (value a M q D) (2^232)) :
    Comparison Γ (result a M w q) Q :=
  ⟨fun r => pad (toExpr (writeValue step r)) (by decide),
    fun h => pad (readValue A step (fromExpr h)) (by decide)⟩

theorem ofExpressions
    (bound : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l : Fin n},
      Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 2 l →
      Pf Γ (number a) 512 → Pf Γ (number l) 512 →
      Comparison Γ (DecoderArithmetic.Path.bound a l) (t.view ρ (low k)))
    (product : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a D M q : Fin n},
      Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 3 D →
      Register t ρ 4 M → Register t ρ 11 q →
      Pf Γ (number a) 512 → Pf Γ (number D) 512 → Pf Γ (number M) 512 → Pf Γ (number q) 48 →
      (Pf Γ (value a M q D) 572 → Pf Γ (t.view ρ (equality k)) (2^232)) ∧
      (Pf Γ (t.view ρ (equality k)) 48 → Pf Γ (value a M q D) (2^232))) :
    Arithmetic := by
  refine ⟨@bound,?_⟩
  intro n m Γ B t ρ k a l w D M q A g regs r num nq
  have p := product A g regs.index regs.dividend regs.factor r num.na num.nd num.nm nq
  exact compareProduct A num.step p.1 p.2

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
section


/-! # Opening the native address comparison

An address is J(0,J(a,J(0,0))). Keep the three witnesses for zero
distinct. Only the variable at the middle pair needs congruence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

structure IndexRows (Γ : List (HF.Formula n)) (a l o i j p t z : Fin n)
    (d : Nat := 0) : Prop where
  na : Pf Γ (number a) d
  nl : Pf Γ (number l) d
  no : Pf Γ (number o) d
  ni : Pf Γ (number i) d
  nj : Pf Γ (number j) d
  np : Pf Γ (number p) d
  nt : Pf Γ (number t) d
  nz : Pf Γ (number z) d
  eo : Pf Γ (numeralF o 0) d
  ei : Pf Γ (numeralF i 0) d
  ej : Pf Γ (numeralF j 0) d
  first : Pf Γ (pairF i j p) d
  middle : Pf Γ (pairF a p t) d
  last : Pf Γ (pairF o t z) d
  lt : Pf Γ (.mem z l) d

open Source.Forcing.Arithmetic.Test.Definable (addr)

theorem closePairs (A : Base Γ) (eo : Pf Γ (numeralF o 0) d)
    (ei : Pf Γ (numeralF i 0) d) (ej : Pf Γ (numeralF j 0) d)
    (first : Pf Γ (pairF i j p) d) (middle : Pf Γ (pairF a p t) d)
    (last : Pf Γ (pairF o t z) d) (lt : Pf Γ (.mem z l) d) :
    Pf Γ (DecoderArithmetic.Path.bound a l) (d+400) := by
  let ρ := two a l
  have va : Trace Γ ρ Strong.K (d+2) (.var 0) a :=
    .var 0 (pad (Order.AtRank.refl (by decide) A.eq a) (by omega))
  have vl : Trace Γ ρ Strong.K (d+2) (.var 1) l :=
    .var 1 (pad (Order.AtRank.refl (by decide) A.eq l) (by omega))
  have u : Trace Γ ρ Strong.K (d+2) (addr 0) z :=
    .pair (.lit 0 (pad eo (by omega)))
      (.pair va (.pair (.lit 0 (pad ei (by omega))) (.lit 0 (pad ej (by omega)))
        (pad first (by omega))) (pad middle (by omega))) (pad last (by omega))
  exact pad (u.less vl (pad lt (by omega)) (Strong.fit ((small a l).trans (by decide))))
    (Nat.add_le_add_left (by decide : 2+288 ≤ 400) d)

private theorem arg (A : Base Γ) (q : Pf Γ (.eq x a) 24)
    (g : Pf Γ (pairF x p t) 48) : Pf Γ (pairF a p t) 2048 := by
  have he : Order.AtRank.Agree Strong.K Γ (three x p t) (three a p t) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad q (by decide), Order.AtRank.symm (by decide) A.eq q⟩
    · have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq p
      exact ⟨pad r (by decide),pad r (by decide)⟩
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq t
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have u := Order.AtRank.congr A.eq (pairF 0 1 2) (by rw [Commutative.pairDepth]; decide)
    _ _ he (by decide)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at u
  exact pad (Strong.ap u g) (by decide)

private theorem zeroGuard (A : Base Γ) (u : Pf Γ (numeralF x 0) d) :
    Pf Γ (number x) (d+184) := by
  rw [numeralF] at u
  let P := empty x
  have E := (A.map (Force.addContext Γ P)).facts.data.basis.env
  have h := Commutative.emptyNumber (i:=x) E (AddSeed.get List.mem_cons_self)
  exact (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u

private theorem guardPair (u : Pf Γ (pairF x y z) d) :
    Pf Γ (number z) (d+2048) := by
  have h := MP.Witness.Reach.Grow.outputGuard (x:=x) (y:=y) (z:=z)
    (Γ:=pairF x y z :: Γ) (AddSeed.get List.mem_cons_self)
  exact (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u

open private SetProof.renameId from Hub.CodeSetBlock

private def Defs (Γ : List (HF.Formula n)) (d : Nat) (Δ : List (HF.Formula n)) : Prop :=
  ∀ P ∈ Δ, Pf Γ P d

private theorem more {T : List (HF.Formula n)} (pr : Pf Γ Q d) (r : Defs Γ d T) :
    Defs Γ d (Q :: T) := by
  intro P h
  rcases List.mem_cons.mp h with rfl | h
  · exact pr
  exact r P h

private theorem assumeRows (r : IndexRows Γ a l o i j p t z d)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      IndexRows Θ a l o i j p t z → Pf Θ Q h) : Pf Γ Q (d+h) := by
  let xs : List (HF.Formula n) :=
    [number a,number l,number o,number i,number j,number p,number t,number z,
     numeralF o 0,numeralF i 0,numeralF j 0,pairF i j p,pairF a p t,pairF o t z,.mem z l]
  let Θ := xs ++ Γ
  have c : Force.extend id Γ Θ := by
    intro p hp
    rw [SetProof.renameId]
    exact List.mem_append_right _ hp
  have args : IndexRows Θ a l o i j p t z := by
    have g : ∀ i : Fin 15, Pf Θ (xs.get i) 0 :=
      fun i => get (List.mem_append_left _ (List.get_mem xs i))
    exact ⟨g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9,g 10,g 11,g 12,g 13,g 14⟩
  have d₀ : Defs Γ d Γ := fun _ h => get h
  have all : Defs Γ d Θ :=
    more r.na (more r.nl (more r.no (more r.ni
      (more r.nj (more r.np (more r.nt (more r.nz (more r.eo (more r.ei
        (more r.ej (more r.first (more r.middle (more r.last (more r.lt (d₀)))))))))))))))
  exact (go c args).supplyAll le_rfl all

private theorem readTwo {P U V : HF.Formula (n+2)}
    (g : Pf Γ (ex (ex (andF P (andF U V)))) d)
    (sp : depth (ex (ex (andF P (andF U V)))) ≤ 2000)
    (sq : depth Q ≤ 2^50)
    (go : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ U 48 → Pf Δ V 48 → depth P ≤ 2000 → depth U ≤ 2000 →
      Pf Δ (rename (Prepared.shiftSlots n 2) Q) h) :
    Pf Γ Q (max d (h+96)+3) := by
  let p := andF P (andF U V)
  have b : Pf (p :: Γ.map (rename (Prepared.shiftSlots n 2))) p 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=p) (v:=Q) g ?_
    (Strong.room (sp.trans (by decide))) ?_
  · rw [depth_ex,depth_ex] at sp
    have s := Strong.fit (p:=andF P (andF U V)) (by omega)
    rw [depth_and] at sp
    have c := Strong.fit (p:=andF U V) (by omega)
    rw [depth_and] at sp
    exact go (fun _ i => .tail _ (List.mem_map_of_mem i)) (b.left s)
      ((b.right s).left c) ((b.right s).right c) (by omega) (by omega)
  · unfold price Strong.K
    omega

private theorem assembled (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512)
    (eo : Pf Γ (numeralF o 0) 24) (ei : Pf Γ (numeralF i 0) 24)
    (ej : Pf Γ (numeralF j 0) 48)
    (p₁ : Pf Γ (pairF i j p) 48) (p₂ : Pf Γ (pairF x p t) 48)
    (p₃ : Pf Γ (pairF o t z) 48)
    (ea : Pf Γ (.eq x a) 24) (el : Pf Γ (.eq y l) 48) (lt : Pf Γ (.mem z y) 48) :
    IndexRows Γ a l o i j p t z 4096 := by
  have u := arg A ea p₂
  have lower := Strong.ap (Order.AtRank.mem (by decide) A.eq
    (Order.AtRank.refl (by decide) A.eq z) el) lt
  exact ⟨pad na (by decide),pad nl (by decide),pad (zeroGuard A eo) (by decide),
    pad (zeroGuard A ei) (by decide),pad (zeroGuard A ej) (by decide),
    pad (guardPair p₁) (by decide),pad (guardPair p₂) (by decide),
    pad (guardPair p₃) (by decide),pad eo (by decide),pad ei (by decide),pad ej (by decide),
    pad p₁ (by decide),pad u (by decide),pad p₃ (by decide),pad lower (by decide)⟩

open MP.Witness.Reach.Grow (litPair boundEq codeEq midEq)

private theorem innerEq (p : Fin n) :
    litPair p = ex (ex (andF (numeralF 1 0)
      (andF (numeralF 0 0) (pairF 1 0 p.succ.succ)))) := rfl

theorem openIndex (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512) (bound : Pf Γ (DecoderArithmetic.Path.bound a l) 536)
    (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t z, IndexRows Δ (f a) (f l) o i j p t z →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+2^227) := by
  have s := small a l
  rw [boundEq] at s bound
  refine pad (readTwo (h:=h+8000) bound s sm ?_) (by omega)
  intro Δ i v el lt sv _
  rw [codeEq] at v sv
  refine pad (readTwo (h:=h+7000) v sv (by rw [depth_rename];exact sm) ?_) (by omega)
  intro Θ j eo m p₃ _ mu
  rw [midEq] at m mu
  refine pad (readTwo (h:=h+6000) m mu (by rw [depth_rename,depth_rename];exact sm) ?_) (by omega)
  intro Ξ k ea u p₂ _ su
  rw [innerEq] at u su
  refine pad (readTwo (h:=4096+h) u su (by simp only [depth_rename];exact sm) ?_) (by omega)
  intro Λ r ei ej p₁ _ _
  have kr := Force.comp k r
  have jr := Force.comp j kr
  have ir := Force.comp i jr
  have o := carry kr eo
  have t := carry r p₂
  have z := carry kr p₃
  rw [Line.rename_num] at o
  rw [Line.rename_pair] at t z
  have rows := assembled (x:=3) (y:=6) (o:=5) (i:=1) (j:=0) (p:=2) (t:=4) (z:=7)
    (A.map ir) (MP.Witness.Reach.num ir na) (MP.Witness.Reach.num ir nl)
    o ei ej p₁ t z (carry r ea) (carry jr el) (carry jr lt)
  refine assumeRows rows ?_
  intro Ω b facts
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  have back := body (Force.comp ir b) 5 1 0 2 4 7 facts
  exact back

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeValue
section


/-! # Assembling a marked product at its native output

Use precisely the pair, successor and product rows obtained from
the bounded graph. Only the two free variables require reflexivity.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test.Definable (addr)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod
  from Hub.ClassCost
variable {M q D s v m' w : Fin n}

theorem closeValue (A : Base Γ) (eo : Pf Γ (numeralF o 0) d)
    (ei : Pf Γ (numeralF i 0) d) (ej : Pf Γ (numeralF j 0) d)
    (first : Pf Γ (pairF i j p) d) (middle : Pf Γ (pairF a p t) d)
    (last : Pf Γ (pairF o t z) d)
    (sz : Pf Γ (successor z s) d) (ms : Pf Γ (prodF M s v) d)
    (sv : Pf Γ (successor v m') d) (qm : Pf Γ (prodF q m' w) d)
    (sw : Pf Γ (successor w D) d) : Pf Γ (value a M q D) (d+600) := by
  let ρ := two a M
  have va : Trace Γ ρ Strong.K (d+2) (.var 0) a :=
    .var 0 (pad (Order.AtRank.refl (by decide) A.eq a) (by omega))
  have vm : Trace Γ ρ Strong.K (d+2) (.var 1) M :=
    .var 1 (pad (Order.AtRank.refl (by decide) A.eq M) (by omega))
  have u : Trace Γ ρ Strong.K (d+2) (addr 0) z :=
    .pair (.lit 0 (pad eo (by omega)))
      (.pair va (.pair (.lit 0 (pad ei (by omega))) (.lit 0 (pad ej (by omega)))
        (pad first (by omega))) (pad middle (by omega))) (pad last (by omega))
  have mod : Build Γ (modulus a M m') Strong.K (d+362) :=
    (Trace.succ (.mul vm (.succ u (pad sz (by omega))) (pad ms (by omega)))
      (pad sv (by omega))).graph
  have r : Build Γ (result a M w q) Strong.K (d+398) := by
    apply Build.one (d:=d+386) m'
    rw [Line.rename_and,modulusMap,Line.rename_prod]
    exact fun h => pad (mod.and (done qm) h) (by omega)
  have v : Build Γ (value a M q D) Strong.K (d+434) := by
    apply Build.one (d:=d+422) w
    rw [Line.rename_and,resultMap]
    exact fun h => pad (r.and (done sw) h) (by omega)
  exact pad (v (Strong.fit ((valueSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadRegister
section



/-! # Transporting the multiplier and quotient registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots rename three)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openRegister)
open private Line.rename_prod Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a M q D : Fin n} {k : Nat}

namespace Read

abbrev Reg (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B) (k : Nat) (a : Fin n) :=
  ∃ r : Variable B N, ρ k = .bvar r ∧ f (s.bound r) = a

theorem Reg.push {n' : Nat} (h : Reg s f ρ k a) (g : Fin n → Fin n') (v : Fin n') :
    Reg s.bind (Fin.cases v (g ∘ f)) (wks ρ) k (g a) := by
  obtain ⟨r,hr,ha⟩ := h
  exact ⟨.there r,by rw [wks,hr]; rfl,congrArg g ha⟩

open private Unpair.prodDepth from Hub.CodeAddSeedMul

theorem changeLeft (A : Base Γ) (reg : Reg s f ρ k a)
    (h : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.var k))) 0)
    (u : Pf Γ (prodF x y z) 0) : Pf Γ (prodF a y z) (2^226) := by
  obtain ⟨r,hr,ha⟩ := reg
  have l := openRegister A k r hr ha h
  have p : Order.AtRank.Agree Strong.K Γ (three x y z) (three a y z) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) A.eq l⟩
    · have e := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq y
      exact ⟨pad e (by decide),pad e (by decide)⟩
    have e := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad e (by decide),pad e (by decide)⟩
  have h := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ p (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (Strong.ap h u) (by decide)

theorem stepMap {m' : Nat} {g : Fin n → Fin m'} {Δ : List (HF.Formula m')}
    (u : Force.extend g Γ Δ) (h : Pf Γ (prodF x y z) 0)
    (w : Pf Γ (successor z D) 0) :
    Pf Δ (prodF (g x) (g y) (g z)) 0 ∧ Pf Δ (successor (g z) (g D)) 0 := by
  have t := carry u h
  rw [Line.rename_prod] at t
  exact ⟨t,carry u w⟩

theorem deny {m' : Nat} {g : Fin n → Fin m'} {Δ : List (HF.Formula m')}
    (u : Force.extend g Γ Δ) (h : Pf Γ ((value a M q D).imp .bot) 0) :
    Pf Δ ((value (g a) (g M) (g q) (g D)).imp .bot) 0 := by
  have t := carry u h
  rw [rename,value,Line.rename_ex,Line.rename_and,resultMap] at t
  exact t

end Read

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadRegister

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPNeeded
section


/-! # Assembling the two children and the numerical implication

The last ten slots opened, newest first, are C,s,q,G,B,j,p,H,r,l.
Use the direct pair traces J(s,C)=G and J(G,q)=r for the second
header. The report detects a failed implication after both headers
have been read. The conclusion retains the original root, at slot 17.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Hub.ClassCost
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open DecoderArithmetic (Build done)
open Recognize (child)
open private Recognize.putFive from Hub.CodeLogicRowEquality
private theorem childAt {Γ : List (HF.Formula 27)} {l b : Fin 27}
    (s : Pf Γ (.mem l 21) (2^230)) (nl : Pf Γ (number l) d) (nb : Pf Γ (number b) 48)
    (t : Pf Γ (pairAt reach 17 l) (2^241)) (h : Pf Γ (pairAt head l b) 300)
    (low : d ≤ 48) :
    Pf Γ (child (lastMap ∘ site) 17 l b) (2^241+96) :=
  Recognize.putFive (pad s (by decide)) (pad nl (low.trans (by decide))) (pad nb (by decide))
    t (pad h (by decide)) ((Recognize.childDepth (lastMap ∘ site) 17 l b).trans (by decide))

private theorem children (S : Smaller) (X : Extend) :
    Pf allRows (child (lastMap ∘ site) 17 9 4) (2^241+96) ∧
    Pf allRows (child (lastMap ∘ site) 17 8 0) (2^241+96) := by
  have i := into one 1
  have j := into twoL 1
  have k := into threeL 4
  have m := into fourR 1
  have u := Force.comp k m
  have v := Force.comp j u
  have w := Force.comp i v
  have E := (arithmetic.1.map (Force.comp (into base 4) w)).data.basis.env.toEqEnv
  obtain ⟨nl,nr,_⟩ := parts base 4
  obtain ⟨_,np,lp⟩ := parts one 1
  obtain ⟨nj,nb,hl⟩ := parts twoL 1
  obtain ⟨_,nq,rq⟩ := parts threeL 4
  obtain ⟨ns,nc,hr⟩ := parts fourR 1
  have left := headAt E (numMap u nj) (numMap v np) (pairMap u hl) (pairMap u (pairMap j lp))
  have right := headAt E ns (numMap m nq) hr (pairMap m rq)
  have a := carry w (path S X 1 (.inl rfl))
  have b := carry w (path S X 0 (.inr rfl))
  rw [Children.renamePairAt] at a b
  exact ⟨childAt (carry w (S 1 (.inl rfl))) (numMap w nl) (numMap u nb) a left (by decide),
    childAt (carry w (S 0 (.inr rfl))) (numMap w nr) nc b right (by decide)⟩

def slots : Fin 21 → Fin 27 :=
  Fin.cases 0 (Fin.cases 4 (Fin.cases 8 (Fin.cases 9 lastMap)))

private theorem parsedAt (S : Smaller) (X : Extend) (R : Report) :
    Pf allRows (goal lastMap) B := by
  let no := (Recognize.rejectAt (22 : Fin 27)).imp .bot
  let q := readImp (24 : Fin 27) 0 4 20
  have deny : Pf (q.imp .bot :: no :: allRows) no 0 :=
    get (.tail _ List.mem_cons_self)
  have report : Pf (q.imp .bot :: no :: allRows) (alarm 22) (2^241) := by
    apply Deriv.weaken R
    intro u i
    rcases List.mem_cons.mp i with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have imp : Pf (no :: allRows) q (2^241+1400) := by
    have b := ap deny (promote report)
    have s : depth q ≤ 300 := readDepth ..
    apply b.impI.classical.enlarge _ (by decide)
    simp only [price,depth,Strong.K]
    omega
  have g := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4) (into fourR 1))))
  have a : Pf base (number 10) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))))
  have na : Pf allRows (number 20) 96 := numMap g a
  obtain ⟨l,r⟩ := children S X
  have w : Pf (no :: allRows) (rename slots parsed) (2^241+1472) := by
    have sm : price (rename slots parsed) ≤ Strong.K := fit (by
      rw [depth_rename]
      exact parsedDepth.trans (by decide))
    simp only [parsed,Recognize.child,readImp,Line.rename_and,Line.rename_number,
      Children.renamePairAt,Line.rename_comp,Decoder.four_map] at sm ⊢
    exact ((done (extra no l)).and ((done (extra no r)).and
      ((done (extra no na)).and (done imp)))) sm
  have u := Prepared.closeBlock (r:=17) (m:=4) (u:=parsed) (f:=slots)
    w (fit (by rw [Prepared.telescopeDepth]; have := parsedDepth; omega))
  have h : Pf (no :: allRows) (rename lastMap (Children.bindSlots 4 parsed)) (2^241+1520) := u
  exact h.impI.enlarge (max_le le_rfl ((Nat.le_add_right _ 64).trans (goalSize lastMap)))
    (by decide)

theorem needed (S : Smaller) (X : Extend) (R : Report) : Needed :=
  assemble (parsedAt S X R)

theorem mpFromArithmetic (S : Smaller) (X : Extend) (R : Report) (T : Tags) :
    Children.D branch (Recognize.twoChildren site 10 9 7) Recognize.budget :=
  numerical (needed S X R) Ring.arithmeticProof T

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPNeeded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPSmaller
section



/-! # Both MP arguments are earlier than the current proof line

Open the numeral predecessor and the witnesses of the two nested
pairs in the parent's shape. The inner left input has the predecessor
as a member by the two equalities with the tag and the numeral.
Hence the payload is strictly below the inner pair and below the
line. Each argument is weakly bounded by that payload.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf pad get extra ap)
open DecoderArithmetic
open Values (bind carry num room fit)
open private Line.rename_pair from Hub.ClassCost
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y : Fin n}

private theorem twoSteps {p : HF.Formula (n+2)} (h : Pf Γ (ex (ex p)) 48)
    (b : depth p ≤ 900)
    (a : Pf (Unpair.twoOpen Γ p) (.mem x.succ.succ y.succ.succ) d) :
    Pf Γ (.mem x y) (max 48 (max 0 d+48)+48) := by
  have g : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have u := g.exE (q:=.mem x.succ y.succ) a
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  exact h.exE (p:=ex p) (q:=.mem x y) u
    (room (by rw [depth_ex,depth_ex]; omega)) (of_decide_eq_true rfl)

private def pred28 : HF.Formula 18 := andF (numeralF 0 27) (successor 0 4)
private def pairIn : HF.Formula 23 := andF (.eq 1 11) (andF (.eq 0 10) (pairF 1 0 2))
private def pairOut : HF.Formula 21 := andF (.eq 1 10) (andF (ex (ex pairIn)) (pairF 1 0 2))
private def pairTop : HF.Formula 19 := andF (.eq 0 13) (ex (ex pairOut))
private abbrev pre := pred28 :: base.map (rename Fin.succ)
private abbrev topRow := pairTop :: pre.map (rename Fin.succ)
private abbrev mid := Unpair.twoOpen topRow pairOut
private abbrev last := Unpair.twoOpen mid pairIn

private theorem inner : Pf last (.mem 10 17) (2^225+600) := by
  have i := bind base pred28
  have j := bind pre pairTop
  have k := Unpair.underTwo topRow pairOut
  have l := Unpair.underTwo mid pairIn
  have z := Force.comp k l
  have u := Force.comp j z
  have t := Force.comp i u
  have F := arithmetic.1.map t
  have E := F.data.basis.env
  have nt : Pf base (number 11) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have tag : Pf base (.eq 5 3) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))
  have tag' : Pf last (.eq 11 9) 0 := carry t tag
  have s : Pf pre pred28 0 := get List.mem_cons_self
  have su : Pf last (successor 5 9) 24 :=
    Values.succMap u (s.right (by change price pred28 ≤ AddSeed.K;decide +kernel))
  have v := AddAdvance.selfMember E (pad su (by decide))
  have a : Pf topRow pairTop 0 := get List.mem_cons_self
  have e : Pf last (.eq 4 17) 24 :=
    carry z (a.left (by change price pairTop ≤ AddSeed.K;decide +kernel))
  have b : Pf mid pairOut 0 := get List.mem_cons_self
  have h : Pf last (pairF 3 2 4) 48 := by
    have c := (b.right (by change price pairOut ≤ AddSeed.K;decide +kernel)).right (by decide +kernel)
    have w := carry l c
    rw [Line.rename_pair] at w
    exact w
  have c : Pf last pairIn 0 := get List.mem_cons_self
  have r : price pairIn ≤ AddSeed.K := by decide +kernel
  have r' : price (andF (HF.Formula.eq (0 : Fin 23) 10) (pairF 1 0 2)) ≤ AddSeed.K := by decide +kernel
  have g := E.trans (c.left r) tag'
  have w := ap (E.mem (E.refl 5) (E.symm g)) v
  let p := HF.Formula.mem (5 : Fin 23) 1
  have a' : Pf last (number 17) 0 := num t nt
  have d := Strict.fromGraphs (x:=1) (i:=5) (F.map (Force.addContext last p)) (extra p a')
    (extra p e) (extra p ((c.right r).left r')) (get List.mem_cons_self)
    (extra p ((c.right r).right r')) (extra p h)
  exact pad (d.inlineProof w) (by decide)

private theorem outer : Pf topRow (.mem 6 13) (2^225+792) := by
  have a : Pf topRow pairTop 0 := get List.mem_cons_self
  have b : Pf mid pairOut 0 := get List.mem_cons_self
  have x : Pf topRow (ex (ex pairOut)) 48 :=
    pad (a.right (by change price pairTop ≤ AddSeed.K; decide +kernel)) (by decide)
  have y : Pf mid (ex (ex pairIn)) 48 :=
    (b.right (by change price pairOut ≤ AddSeed.K; decide +kernel)).left (by decide +kernel)
  have w := twoSteps (x:=(8 : Fin 21)) (y:=15) y (by decide +kernel) inner
  exact twoSteps (x:=6) (y:=13) x (by decide +kernel) w

theorem payload : Pf base (.mem 4 11) (2^226) := by
  have s : Pf base (Recognize.shape 11 6 5 4) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ List.mem_cons_self)))))))))
  have t : Pf pre (ex pairTop) 0 := by
    have g := carry (bind base pred28) s
    rw [Rejection.renameShape] at g
    exact g
  have h : Pf base (numeralF 3 28) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ List.mem_cons_self))))))))))
  rw [numeralF] at h
  have a : Pf (pairTop :: pre.map (rename Fin.succ)) (rename Fin.succ (HF.Formula.mem 5 12)) (2^225+792) := by
    rw [rename]
    exact outer
  have v := t.exE (p:=pairTop) (q:=.mem 5 12) (e:=2^225+792) a
    (by decide +kernel) (of_decide_eq_true rfl)
  exact pad (h.exE (p:=pred28) (q:=.mem 4 11) v
    (by decide +kernel) (of_decide_eq_true rfl)) (by decide)

theorem smaller : Smaller := by
  intro y hy
  have k := into base 4
  have F := arithmetic.1.map k
  have r : Pf one (components 1 0 6) 0 := get List.mem_cons_self
  have b : price (components (1 : Fin 19) 0 6) ≤ AddSeed.K := by decide +kernel
  have t : price (andF (number (0 : Fin 19)) (pairF 1 0 6)) ≤ AddSeed.K := by decide +kernel
  have a := Commutative.pair (x:=1) (y:=0) (z:=6) F (pad ((r.right b).left t) (by decide))
    ((r.right b).right t)
  have nv : Pf base (number 4) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have nt : Pf base (number 11) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have l : Pf one (Unpair.before y 6) (2^223) := by
    rcases hy with rfl|rfl
    · exact a.1
    exact a.2
  have u : Pf one (.mem 6 13) (2^226) := carry k payload
  exact (Strict.weakStrict F (num k nv) (num k nt) l u).enlarge (by decide) (by decide)

theorem fromPath (X : Extend) (R : Report) : Needed := needed smaller X R

theorem fromChecks (X : Extend) (R : Report) (T : Tags) :
    Children.D branch (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  mpFromArithmetic smaller X R T

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPSmaller

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderBase
section



/-! # Reusing the registered lookup separations in a verifier row

Logical rules may have to construct satisfaction histories above the
premise code. Bring the same separation instances used in the site
proof into the row, keeping the arithmetic part as a suffix.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open private Line.rename_number from Hub.ClassCost
open CodeInduction
open DecoderArithmetic (Closed unpair)
open MP.Witness.Reach (Base)
open private Input.liftClosed from Hub.CodeRowInputBook

abbrev lookupLaws := Search.Reflection.Operation.Forward.Joint.Lookup.rows
  (DecoderLookup.tests ++ [DecoderLookup.mpTest])

theorem lookupSplit : lookupLaws = DecoderLookup.laws ++ MP.laws := by
  unfold lookupLaws MP.laws Search.Reflection.Operation.Forward.Joint.Lookup.rows
    DecoderLookup.laws
  rw [List.map_append,List.append_assoc]

theorem includeMP : ∀ p ∈ MP.laws, p ∈ lookupLaws :=
  lookupSplit.symm ▸ (fun _ h => List.mem_append_right DecoderLookup.laws h :
    ∀ p ∈ MP.laws, p ∈ DecoderLookup.laws ++ MP.laws)

theorem includeOld : ∀ p ∈ rowOf MP.laws, p ∈ rowOf lookupLaws := by
  intro p i
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp i
  exact List.mem_map_of_mem (includeMP u h)

theorem lookupClosed : ∀ u ∈ lookupLaws, Order.closed 17 u ∈ tableOf lookupLaws := by
  intro u j
  have s := Input.openedAt (rowOf lookupLaws) _ (List.mem_map_of_mem j)
  rw [Input.liftClosed] at s
  have w := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields _ s
  rw [Input.liftClosed] at w
  exact w

abbrev seeded := Order.closed 17 NumberSetup.seed :: tableOf lookupLaws

theorem lookupTight : Base seeded ∧ Strong.Pf seeded (Order.closed 17 unpair) (2^225) := by
  have cl : ∀ u ∈ NumberSetup.seed :: MP.laws, Order.closed 17 u ∈ seeded := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|j
    · exact List.mem_cons_self
    exact .tail _ (lookupClosed u (includeMP _ j))
  have i : ∀ p ∈ DecoderArithmetic.Commutative.rowTheory 5, p ∈ rowOf MP.laws :=
    fun _ j => .tail _ (.tail _ j)
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented (rowOf MP.laws)) seeded := by
    intro p h
    change p ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 5) at h
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp h
    rw [Input.liftClosed]
    exact cl u a
  have B := (DecoderArithmetic.Commutative.rowFacts i).map e
  have b := DecoderArithmetic.Unpair.firstFromSets B.data.basis.env
  have a := DecoderArithmetic.Unpair.byInduction (d:=2^224) B.data.seed
    (DecoderArithmetic.Values.closedMap e (.tail _ sep))
    (AddSeed.pad b (by decide)) (DecoderArithmetic.Unpair.next B.data (C.map e) B.left)
  exact ⟨⟨B,cl⟩, a.enlarge (by decide) (by decide)⟩

theorem lookupData : Base seeded ∧ Closed seeded unpair :=
  ⟨lookupTight.1, Strong.pad lookupTight.2 (by decide)⟩

/-- The row's numerical unpairing law is reusable under every later
renaming, even when the slot being opened was introduced later. -/
theorem lookupSplitAt {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {a : Fin n}
    (i : Force.extend f seeded Γ) (num : Strong.Pf Γ (number a) 512) :
    Strong.Pf Γ (DecoderArithmetic.Unpair.hit a) (2^226) := by
  have h := Strong.carry i lookupTight.2
  rw [Input.liftClosed] at h
  change Strong.Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (DecoderArithmetic.Unpair.hit 0))))
    (2^225) at h
  have t := h.specialise a (by
    rw [price,GraphKit.depth,GraphKit.depth,DecoderArithmetic.Unpair.hitDepth,AddAdvance.numDepth]
    decide)
  rw [rename,Line.rename_number,DecoderArithmetic.Unpair.renameHit] at t
  exact Strong.pad (Strong.ap t num) (by decide)

theorem lookupBase : Base seeded := lookupData.1

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute
section



/-! # Excluding a failed local test at the current proof line

The scanner reads ten entries at height zero. Supply them from the
opened book and line, without assuming either a tag inequality or a
particular bound for the search. The local failure remains
available when the scanner extends the row to choose that bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

private def observed : List (HF.Formula 17) :=
  [number 12, number 16, pairAt Line.requestRoot 12 16, .eq 7 16,
    number 11, pairAt reach 7 11, number 6, number 5, number 4, Recognize.shape 11 6 5 4]

private theorem scanLine : LineData observed 12 16 7 11 6 5 4 := by
  have row (j : Fin 10) : AddSeed.Pf observed (observed.get j) 0 :=
    AddSeed.get (List.get_mem observed j)
  exact ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩

private theorem observations : ∀ p ∈ observed, Pf seeded p 288 := by
  let Ξ := rowOf lookupLaws
  have g := atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry i (Row.header Ξ).2
  have nt := carry i (Row.numeric Ξ).1
  have rr := carry i (Row.details Ξ).path
  rw [Line.rename_number] at nt
  rw [Children.renamePairAt] at rr
  have w := Recognize.numbers Ξ
  have supply {p : HF.Formula 17} {d : Nat} (a : Pf (tableOf lookupLaws) p d)
      (le : d ≤ 288) : Pf seeded p 288 := extra _ (pad a le)
  simp only [observed,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨supply (input g) (by decide),supply (root g).1 (by decide),
    supply (root g).2 (by decide),supply h (by decide),supply nt (by decide),
    supply rr (by decide),supply w.header (by decide),supply w.tag (by decide),
    supply w.payload (by decide),supply w.node (by decide)⟩

theorem contradictLocal (scan : Shared) {p : MatrixEval.P} {d : Nat}
    (loc : Trail.Local p) (path : Expand p unannotated d) (dh : d ≤ 2^230) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  let row := observed.map (rename f) ++ Γ
  have old : Force.extend id Γ row :=
    fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
  have data : Force.extend f observed row :=
    fun _ hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have fail : BoundedFailure p row (f 12) (f 11) (f 6) (f 5) (f 4) := by
    intro m Δ g e L Z l D M b
    exact bad (Force.comp old e) L Z l D M b ((scanLine.map data).map e)
  have hit := scan loc ((lookupBase.map hf).map old) (scanLine.map data) fail
  have ready : ∀ p ∈ row, Pf Γ p 288 := by
    intro p hp
    rcases List.mem_append.mp hp with u | u
    · obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
      exact carry hf (observations _ v)
    exact get u
  have promote := (path.inReport.chain Rejection.outer).search.reindex (fun _ => f 12)
  have report := promote.use (hit.supplyAll le_rfl ready)
    (by rw [depth_rename]; exact Rejection.searchSmall)
  have deny : Pf seeded ((Recognize.rejectAt 12).imp .bot) 24 :=
    extra _ (Recognize.noReject (rowOf lookupLaws))
  have h := carry hf deny
  rw [Recognize.rejectAt,rename,rename,Line.rename_comp] at h
  exact pad (ap h report) (by omega)

private theorem unaryLocal : Trail.Local badUnary := by unfold Trail.Local; decide +kernel

theorem contradictUnary (scan : Shared) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad badUnary L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  have w : Expand badUnary badRule 4 :=
    (Expand.right badMP badUnary).chain (Expand.right badTag _)
  have t : Expand badUnary badLine 17 := w.chain (Expand.left badRule badLogic)
  have c : Expand badUnary unannotated 30 := t.chain (Expand.left badLine badVacuity)
  exact contradictLocal scan unaryLocal c (by decide) hf bad

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefute
section


/-! # Excluding a failed logical-axiom pattern on the scanned proof line

The malformed line test contains both the pattern comparison and
the check of its annotation. A failure of that conjunction gives
the right disjunct of the rule-or-logic test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0
open Strong (Pf)
open MatrixEval.RejectPath

theorem Trail.logicLocal : Trail.Local badLogic := by unfold Trail.Local; decide +kernel

namespace Probe

theorem contradictLogic (scan : Shared) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  have t : Expand badLogic badLine 2 := Expand.right badRule badLogic
  have c : Expand badLogic unannotated 15 := t.chain (Expand.left badLine badVacuity)
  exact contradictLocal scan Trail.logicLocal c (by decide) hf bad

end Probe
end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportBounds
section


/-! # Descending the decoded pair tree below the chosen limit -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Hub.ClassCost

structure Parts (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop where
  left : Pf Γ (number x) 48
  right : Pf Γ (number y) 48
  eq : Pf Γ (pairF x y z) 48

theorem Parts.map (b : Parts Γ x y z) (e : Force.extend f Γ Δ) :
    Parts Δ (f x) (f y) (f z) := by
  have g := carry e b.eq
  rw [Line.rename_pair] at g
  exact ⟨Values.num e b.left, Values.num e b.right,g⟩

theorem Parts.atFork (Γ : List (HF.Formula n)) (z : Fin n) :
    Parts (MP.Witness.fork Γ z) 1 0 z.succ.succ := by
  have a : Pf (MP.Witness.fork Γ z) (components 1 0 z.succ.succ) 0 := get List.mem_cons_self
  have s : price (components 1 0 z.succ.succ) ≤ AddSeed.K := by
    simp only [price,components,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have r : price (andF (number (0 : Fin (n+2))) (pairF 1 0 z.succ.succ)) ≤ AddSeed.K := by
    simp only [price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  exact ⟨pad (a.left s) (by decide),(a.right s).left r,(a.right s).right r⟩

/-- A single level costs a pair of weak bounds and their composition
with the old strict bound. Neither component needs to be positive. -/
theorem Parts.below (b : Parts Γ x y z) (A : Base Γ)
    (nl : Pf Γ (number L) 0) (nz : Pf Γ (number z) 48) (h : Pf Γ (.mem z L) d) :
    Pf Γ (.mem x L) (d+2^224) ∧ Pf Γ (.mem y L) (d+2^224) := by
  have r := Commutative.pair A.facts (pad b.right (by decide)) b.eq
  have k := pad nz (show 48 ≤ 512 by decide)
  have u := pad nl (show 0 ≤ 512 by decide)
  exact ⟨pad (MP.Strict.weakStrict A.facts k u r.1 h) (by omega),
    pad (MP.Strict.weakStrict A.facts k u r.2 h) (by omega)⟩

theorem smallOf (A : Base Γ) (nl : Pf Γ (number L) 0) (nx : Pf Γ (number x) 48)
    (h : Pf Γ (.mem x L) d) (s : d ≤ 2^229) : Small Γ L x (2^230) := by
  have k := Force.addContext Γ (HF.Formula.mem x L)
  have r := ltFrom (A.facts.map k) (pad (extra _ nx) (by decide))
    (pad (extra _ nl) (by decide)) (get List.mem_cons_self)
  exact ⟨nx.enlarge (by decide) (by decide),
    (r.inlineProof h).enlarge (by decide) (by omega)⟩

theorem tag28 (A : Base Γ) (a : Pf Γ (numeralF x 28) 0) (b : Pf Γ (.eq y x) 0) :
    Pf Γ (numeralF y 28) 20000 := by
  have E := A.facts.data.basis.env
  have s : AddAdvance.Agree Γ (fun _ : Fin 1 => x) (fun _ => y) 5 :=
    fun _ => ⟨E.symm b, pad b (by decide)⟩
  have z := literalSizeAll (0 : Fin 1) 28
  have g := AddAdvance.congrFull E (numeralF 0 28) (z.trans (by decide)) _ _ s (by decide)
  rw [Line.rename_num,Line.rename_num] at g
  exact pad (ap g a) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage
section




/-! # Registers of the logical axiom test

The scanner first loads the shape. Opening the two header fields
installs the context in register 9 and the conclusion in register 10.
The annotation and selector tests share this register assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

def stage := (loaded.push 9).push 10

def slots (f : Fin 17 → Fin n) (L Z l D M c : Fin n) : Fin 12 → Fin n :=
  Fin.cases (f 10) (Fin.cases c (pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)))

theorem read7 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 7 (f 5) :=
  ⟨.there (.there (.there .here)),rfl,rfl⟩

theorem read8 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 8 (f 4) :=
  ⟨.there (.there .here),rfl,rfl⟩

theorem read9 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 9 c :=
  ⟨.there .here,rfl,rfl⟩

theorem read10 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 10 (f 10) :=
  ⟨.here,rfl,rfl⟩

theorem limit (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    stage.Limit (slots f L Z l D M c) L :=
  ((((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push
    (f 4) 8).push c 9).push (f 10) 10

def Case (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L Z l D M c, AddSeed.Pf Δ (number L) 0 → Parts Δ c (g (f 10)) (g (f 6)) →
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) (Pattern.select Pattern.logical 27)) 0 →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) annotationCheck) 0 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) (Pattern.select Pattern.logical 27)) ≤ 2^245 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) annotationCheck) ≤ 2^245 →
    Pf Δ .bot d

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowPropBind
section



/-! # Supplying the witnesses for a decoder test

The assignment σ may reuse slots. The proof discharges the first slot
at each step. The final assignment keeps the last n entries of σ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_rename)
open private Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n l d : Nat} {Γ : List (HF.Formula l)}

namespace Children

theorem introSlots (m : Nat) (σ : Fin (n+m) → Fin l) {p : HF.Formula (n+m)}
    (h : D Γ (rename σ p) d) (small : depth p + 3*m ≤ 2000) :
    D Γ (rename (σ ∘ up m) (bindSlots m p)) (d+12*m) := by
  induction m generalizing d with
  | zero => exact h
  | succ m ih =>
    let τ : Fin (n+m) → Fin l := σ ∘ Fin.succ
    have w : D Γ (rename τ (ex p)) (d+12) := by
      rw [Line.rename_ex]
      apply Deriv.exI (σ 0)
      · have eq : atSlot (σ 0) ∘ Fin.cases 0 (Fin.succ ∘ τ) = σ :=
          funext (Fin.cases rfl (fun _ => rfl))
        rw [Line.rename_comp,eq]
        exact h
      · rw [price,depth_ex,depth_rename,cap]
        omega
    rw [bindSlots, show d+12*(m+1) = d+12+12*m by omega]
    exact ih τ w (by rw [depth_ex]; omega)

end Children

namespace Row
open Children (D bindSlots up)

theorem Propositional.introTest (w : Propositional.Layout) (k : Nat) (hk : k < 20)
    (σ : Fin 22 → Fin l)
    (h : D Γ (rename σ (Propositional.table (Propositional.atCode w k)
      (Propositional.schema k))) d) :
    D Γ (rename (σ ∘ up 12) (Propositional.test w k)) (d+144) := by
  exact Children.introSlots (n:=10) 12 σ h
    (Nat.add_le_add_right (Propositional.localTag w k hk).bound _ |>.trans (by decide))

theorem Quantified.introMatrix (k : Nat) (hk : k < 7) (σ : Fin 18 → Fin l)
    (h : D Γ (rename σ (Quantified.matrix k)) d) :
    D Γ (rename (σ ∘ up 8) (bindSlots 8 (Quantified.matrix k))) (d+96) := by
  exact Children.introSlots (n:=10) 8 σ h
    (Nat.add_le_add_right (Quantified.checkedMatrix k hk).bound _ |>.trans (by decide))

end Row
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowPropBind

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowPropBinary
section


/-! # Signed binary connectives in the set-theoretic deduction

The two child signs suffice to prove the sign computed by the decoder.
Unrecognised opcodes denote falsity, as in Tree.binary.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open GraphKit (depth depth_and)
open Children (D cap)

variable {n : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

def combine (op : Nat) (p q : HF.Formula n) : HF.Formula n :=
  match op with
  | 5 => andF p q
  | 6 => orF p q
  | 7 => p.imp q
  | 8 => andF (p.imp q) (q.imp p)
  | _ => .bot

theorem combineDepth (op : Nat) (hp : depth p ≤ 800) (hq : depth q ≤ 800) :
    depth (combine op p q) ≤ 810 := by
  unfold combine
  split
  · rw [depth_and]; omega
  · change depth ((p.imp .bot).imp q) ≤ 810
    simp only [depth]; omega
  · rw [depth]; omega
  · simp only [depth_and,depth]; omega
  · exact of_decide_eq_true rfl

private theorem head (p : HF.Formula n) (Γ : List (HF.Formula n)) : D (p :: Γ) p 0 :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl

private theorem push {d : Nat} (p : HF.Formula n) (x : D Γ q d) : D (p :: Γ) q d :=
  x.weaken fun _ h => .tail _ h

private theorem andSigned {d : Nat} (a b : Bool) (hp : depth p ≤ 802) (hq : depth q ≤ 802)
    (x : D Γ (signed a p) d) (y : D Γ (signed b q) d) :
    D Γ (signed (a && b) (andF p q)) (d+32) := by
  have pos : price (andF p q) ≤ cap := by rw [price,depth_and,cap]; omega
  have neg : price ((andF p q).imp .bot) ≤ cap := by
    simp only [price,depth,depth_and,cap]; omega
  have h := head (andF p q) Γ
  cases a
  · change D Γ (p.imp .bot) d at x
    exact ((push _ x).mp (h.left pos)).impI.enlarge
      (max_le (max_le le_rfl le_rfl) neg) (by omega)
  cases b
  · change D Γ (q.imp .bot) d at y
    exact ((push _ y).mp (h.right pos)).impI.enlarge
      (max_le (max_le le_rfl le_rfl) neg) (by omega)
  exact (Deriv.andI x y pos).enlarge le_rfl (by omega)

private theorem impSigned {d : Nat} (a b : Bool) (hp : depth p ≤ 802) (hq : depth q ≤ 802)
    (x : D Γ (signed a p) d) (y : D Γ (signed b q) d) :
    D Γ (signed (!a || b) (p.imp q)) (d+16) := by
  cases a
  · change D Γ (p.imp .bot) d at x
    have bad := (push p x).mp (head p Γ)
    have z := bad.weaken (Θ:=q.imp .bot :: p :: Γ) fun _ h => .tail _ h
    apply z.impI.classical.impI.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  cases b
  · change D Γ (q.imp .bot) d at y
    have bad := (push (p.imp q) y).mp ((head (p.imp q) Γ).mp (push (p.imp q) x))
    apply bad.impI.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  apply (push p y).impI.enlarge
  · change max cap (price (p.imp q)) ≤ cap
    simp only [price,depth,cap]; omega
  · omega

private theorem negSigned (a : Bool) (hp : depth p ≤ 800) (x : D Γ (signed a p) 0) :
    D Γ (signed (!a) (p.imp .bot)) 4 := by
  cases a
  · exact x.enlarge le_rfl (by decide)
  apply ((head (p.imp .bot) Γ).mp (push (p.imp .bot) x)).impI.enlarge
  · simp only [price,depth,cap]; omega
  · decide

theorem binarySigned (op : Nat) (a b : Bool) {p q : HF.Formula n}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) :
    D (signed b q :: signed a p :: Γ) (signed (Tree.binary op a b) (combine op p q)) 100 := by
  have x := push (signed b q) (head (signed a p) Γ)
  have y := head (signed b q) (signed a p :: Γ)
  have lo : depth p ≤ 802 := by omega
  have hi : depth q ≤ 802 := by omega
  unfold combine
  split
  · exact (andSigned a b lo hi x y).enlarge le_rfl (by decide)
  · have neg := negSigned a hp x
    have h := impSigned (!a) b (p:=p.imp .bot) (by simp only [depth]; omega) hi neg
      (y.enlarge le_rfl (show 0 ≤ 4 by decide))
    rw [Bool.not_not] at h
    exact h.enlarge le_rfl (by decide)
  · exact (impSigned a b lo hi x y).enlarge le_rfl (by decide)
  · have h := andSigned (!a || b) (!b || a) (p:=p.imp q) (q:=q.imp p)
      (by rw [depth]; omega) (by rw [depth]; omega)
      (impSigned a b lo hi x y) (impSigned b a hi lo y x)
    have truth : ((!a || b) && (!b || a)) = (a == b) := by cases a <;> cases b <;> rfl
    rw [truth] at h
    exact h.enlarge le_rfl (by decide)
  · have fallback : Tree.binary op a b = false := by
      unfold Tree.binary
      split <;> first | contradiction | rfl
    rw [fallback]
    exact (head .bot _).impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowPropBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowPropEquations
section



/-! # The equations at the formula addresses in a propositional row

Each connective contributes one equivalence and every occurrence of
a subformula reads its assigned slot. These equations are independent
of the truth assignment used by the verifier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open MatrixEval.RejectPath
open Children (D cap bindSlots)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {t : Pattern → HF.Formula n}

def law (p q : HF.Formula n) := andF (p.imp q) (q.imp p)

def equations (t : Pattern → HF.Formula n) : Tree → HF.Formula n
  | .x | .y | .z => tick
  | .const v => signed v (t (Tree.const v).code)
  | .neg u => andF (law (t (Tree.neg u).code) ((t u.code).imp .bot)) (equations t u)
  | .bin op u v =>
    andF (law (t (Tree.bin op u v).code) (combine op (t u.code) (t v.code)))
      (andF (equations t u) (equations t v))

theorem lawSize (hp : depth p ≤ 800) (hq : depth q ≤ 810) : depth (law p q) ≤ 814 := by
  simp only [law,depth_and,depth]
  omega

theorem signedSize (a : Bool) (hp : depth p ≤ 800) : depth (signed a p) ≤ 801 := by
  cases a <;> simp only [signed,Bool.false_eq_true,↓reduceIte,depth] <;> omega

theorem eqnSize (low : Small t) (u : Tree) :
    depth (equations t u) ≤ 814 + 6*u.height := by
  induction u with
  | x | y | z => exact of_decide_eq_true rfl
  | const v => exact (signedSize v (low _)).trans (by omega)
  | neg u ih =>
    have h := lawSize (low (Tree.neg u).code)
      (q:=(t u.code).imp .bot) (by have := low u.code; rw [depth,depth]; omega)
    rw [equations,depth_and,Tree.height]
    omega
  | bin op u v ih jh =>
    have h := lawSize (low (Tree.bin op u v).code) (combineDepth op (low u.code) (low v.code))
    rw [equations,depth_and,depth_and,Tree.height]
    omega

theorem eqnRoom (h : depth p ≤ 1000) : price p ≤ cap := by unfold price cap; omega

private theorem readSign (a : Bool) (hp : depth p ≤ 800) (hq : depth q ≤ 810)
    (h : D Γ (law p q) d) (y : D Γ (signed a q) e) :
    D Γ (signed a p) (max d e+28) := by
  have r := eqnRoom ((lawSize hp hq).trans (by decide))
  cases a with
  | true => exact ((h.right r).mp y).enlarge (max_le le_rfl le_rfl) (by omega)
  | false =>
    have b : D Γ (q.imp .bot) e := y
    have no := ((b.weaken (Θ:=p :: Γ) (fun _ i => .tail _ i)).mp
      (((h.left r).weaken (Θ:=p :: Γ) (fun _ i => .tail _ i)).mp
        (Deriv.hyp List.mem_cons_self))).impI
    apply no.enlarge
    · simp only [price,depth,cap]; omega
    · omega



private theorem readNeg (a : Bool) (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (h : D Γ (law p (q.imp .bot)) d) :
    D Γ ((signed a q).imp (signed (!a) p)) (d+40) := by
  have y : D (signed a q :: Γ) (signed a q) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b := negSigned a hq y
  have v := readSign (!a) hp (by rw [depth,depth]; omega)
    (h.weaken (Θ:=signed a q :: Γ) (fun _ i => .tail _ i)) b
  apply v.impI.enlarge
  · have := signedSize a hq
    have := signedSize (!a) hp
    simp only [price,depth,cap]; omega
  · omega

private theorem readBin {r : HF.Formula n} (op : Nat) (a b : Bool)
    (hr : depth r ≤ 800) (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (h : D Γ (law r (combine op p q)) d)
    (s : D (signed b q :: signed a p :: Γ)
      (signed (Tree.binary op a b) (combine op p q)) 100) :
    D Γ ((signed a p).imp ((signed b q).imp (signed (Tree.binary op a b) r))) (d+132) := by
  have x := readSign (Tree.binary op a b) hr (combineDepth op hp hq)
    (h.weaken (Θ:=signed b q :: signed a p :: Γ) (fun _ i => .tail _ (.tail _ i))) s
  have := signedSize a hp
  have := signedSize b hq
  have := signedSize (Tree.binary op a b) hr
  apply x.impI.impI.enlarge
  · simp only [price,depth,cap]; omega
  · omega

theorem checksOfEquations (low : Small t) (a b c : Bool)
    (u : Tree) (height : u.height ≤ 4) (h : D Γ (equations t u) d) :
    D Γ (checksAt t a b c u) (d+180+96*u.height) := by
  induction u generalizing d with
  | x | y | z => exact h.enlarge le_rfl (by omega)
  | const v =>
    have y := h.weaken (Θ:=tick :: Γ) (fun _ i => .tail _ i)
    have := signedSize v (low (Tree.const v).code)
    apply y.impI.enlarge
    · simp only [price,depth,cap,tick,equations]; omega
    · omega
  | neg u ih =>
    have he := eqnRoom ((eqnSize low (.neg u)).trans (by omega))
    have ht := eqnRoom ((traceDepth low a b c (.neg u)).trans (by omega))
    rw [equations] at h he
    rw [Tree.height] at height ⊢
    rw [checksAt] at ht ⊢
    have z := readNeg (u.value a b c) (low (Tree.neg u).code) (low u.code) (h.left he)
    exact (z.andI (ih (by omega) (h.right he)) ht).enlarge le_rfl (by omega)
  | bin op u v ih jh =>
    have he := eqnSize low (.bin op u v)
    have ht := traceDepth low a b c (.bin op u v)
    rw [equations] at h he
    rw [checksAt] at ht ⊢
    rw [Tree.height] at he ht height ⊢
    have h₁ := eqnRoom (he.trans (by omega))
    have h₂ := eqnRoom (ht.trans (by omega))
    rw [depth_and] at he ht
    have w := h.right h₁
    have lp := low u.code
    have lq := low v.code
    have z := readBin op (u.value a b c) (v.value a b c)
      (low (Tree.bin op u v).code) lp lq (h.left h₁) (binarySigned op _ _ lp lq)
    have l := ih (by omega) (w.left (eqnRoom (by omega)))
    have r := jh (by omega) (w.right (eqnRoom (by omega)))
    exact (z.andI (l.andI r (eqnRoom (by omega))) h₂).enlarge le_rfl (by omega)

private theorem blockI {u : Bool → HF.Formula n}
    (size : depth (block u) ≤ 851) (h : ∀ i, D Γ (u i) d) : D Γ (block u) (d+24) :=
  ((h true).andI (h false) (eqnRoom (size.trans (by decide)))).enlarge le_rfl (by omega)

private theorem below {u : Bool → HF.Formula n} (size : depth (block u) ≤ 851) (a : Bool) :
    depth (u a) ≤ 851 := by
  rw [block,depth_and] at size
  cases a <;> omega

theorem tableOfEquations (low : Small t) (u : Tree) (height : u.height ≤ 4)
    (h : D Γ (equations t u) d) : D Γ (table t u) (d+636) := by
  have s := tableDepth low u height
  refine blockI (d:=d+612) s ?_
  intro a
  refine blockI (d:=d+588) (below s a) ?_
  intro b
  refine blockI (d:=d+564) (below (below s a) b) ?_
  intro c
  exact (checksOfEquations low a b c u height h).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowPropEquations

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowPropConvert
section





/-! # Reusing the witnesses for all eight verifier tests

Derive the signed tests with the addresses in scope. Reintroduce the
same witnesses in the same order before moving to the packet slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open MatrixEval.RejectPath
open Children (D cap bindSlots)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {t : Pattern → HF.Formula n}

private theorem liftOnce {x y : HF.Formula (n+1)}
    (hx : depth (ex x) ≤ 1000) (hy : depth (ex y) ≤ 1000)
    (a : ∀ {Δ : List (HF.Formula (n+1))}, D (x :: Δ) y d) :
    D (ex x :: Γ) (ex y) (d+60) := by
  have h : D (ex x :: Γ) (ex x) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have r := (a (Δ:=(ex x :: Γ).map (rename Fin.succ))).exFresh (eqnRoom hy)
  exact (h.exE (q:=ex y) r (by unfold price cap; omega)
    (by unfold price cap; omega)).enlarge le_rfl (by omega)

private theorem liftSlots (j : Nat) {x y : HF.Formula (n+j)}
    (hx : depth x + 3*j ≤ 1000) (hy : depth y + 3*j ≤ 1000)
    (a : ∀ {Δ : List (HF.Formula (n+j))}, D (x :: Δ) y d) :
    D (bindSlots j x :: Γ) (bindSlots j y) (d+60*j) := by
  induction j generalizing d with
  | zero => exact a
  | succ j ih =>
    rw [bindSlots,bindSlots,show d+60*(j+1) = d+60+60*j by omega]
    exact ih (by rw [depth_ex]; omega) (by rw [depth_ex]; omega)
      (liftOnce (by rw [depth_ex]; omega) (by rw [depth_ex]; omega) a)

def circuit (w : Layout) (i : Nat) :=
  bindSlots 12 (equations (atCode w i) (schema i))

theorem introCircuit (w : Layout) (i : Nat) (hi : i < 20) (σ : Fin 22 → Fin n)
    (h : D Γ (rename σ (equations (atCode w i) (schema i))) d) :
    D Γ (rename (σ ∘ Children.up 12) (circuit w i)) (d+144) := by
  have low : Small (atCode w i) := fun _ => Children.answerDepth ..
  have ht : (schema i).height ≤ 4 := (checked ⟨i,hi⟩).1
  have bound := eqnSize low (schema i)
  exact Children.introSlots (n:=10) 12 σ h (by omega)

theorem fromCircuit (w : Layout) {i : Nat} (hi : i < 20) :
    D [circuit w i] (test w i) 1356 := by
  have low : Small (atCode w i) := fun _ => Children.answerDepth ..
  have ht : (schema i).height ≤ 4 := (checked ⟨i,hi⟩).1
  refine liftSlots (n:=10) (d:=636) 12 ?_ ?_ ?_
  · have := eqnSize low (schema i)
    omega
  · have := tableDepth low (schema i) ht
    omega
  · intro Δ
    exact tableOfEquations (d:=0) low _ ht
      ((Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl)

theorem toTest {i : Nat} (hi : i < 20) {w : Layout}
    {Δ : List (HF.Formula 17)} (a : D Δ (Recognize.move (circuit w i)) (Recognize.budget-1356)) :
    D Δ (Recognize.move (test w i)) Recognize.budget := by
  refine ((fromCircuit w hi).supply (f:=Children.up 7) (e:=Recognize.budget-1356)
    (Δ:=Δ) le_rfl ?_).enlarge le_rfl (by decide)
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact a

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowPropConvert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicTree
section



/-! # A pattern read at the actual addresses of a proof row

The four metavariables keep their register addresses. An internal
pair has numerical children and a pair equation available in the
current sequent. The addresses need not be distinct.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Hub.ClassCost
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (pairF)

inductive Read (Γ : List (HF.Formula n)) (X Y Z W : Fin n) : Pattern → Fin n → Prop
  | x : Read Γ X Y Z W .x X
  | y : Read Γ X Y Z W .y Y
  | z : Read Γ X Y Z W .z Z
  | w : Read Γ X Y Z W .w W
  | lit {a : Fin n} {i : Nat} (tag : Pf Γ (numeralF a i) 0) : Read Γ X Y Z W (.lit i) a
  | pair {a b c : Fin n} {l r : Pattern}
      (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
      (eq : Pf Γ (pairF a b c) 0) (left : Read Γ X Y Z W l a) (right : Read Γ X Y Z W r b) :
      Read Γ X Y Z W (.node l r) c

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicTree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare
section



/-! # Reading a bounded comparison with a register on the left

Open the two operand graphs in evaluation order. The result of the
left graph agrees with the register, and the final equality identifies
it with the output of the right graph. Hence that graph is available
in the same context as the equation to the original register.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt Form)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m c d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z G : Fin n} {a b : E}

private theorem endpoints (A : Base Γ)
    (t : Strong.Pf Γ (test s.bind.bind (Fin.cases z (Fin.cases x f))
      (.equal prev MatrixEval.Limited.top)) 0) : Strong.Pf Γ (.eq x z) 100 := by
  rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,
    SetArithmetic.formula,varGraph,varGraph] at t
  exact Trail.Native.equalAt (x:=x) (y:=z) A.eq t

theorem readTest {s : Trail.Stage B m} (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : s.reg j = .bvar i) (v : f (s.slots.bound i) = G)
    (t : Strong.Pf Γ (s.view f (.eq (.var j) a)) 0)
    (small : depth (s.view f (.eq (.var j) a)) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x z,
      Strong.Pf Δ (.eq z (g G)) 0 →
      Strong.Pf Δ (test s.slots.bind.bind (Fin.cases z (Fin.cases x (g ∘ f)))
        (graph (wks (wks s.reg)) MatrixEval.Limited.top a)) 0 →
      depth (test s.slots.bind.bind (Fin.cases z (Fin.cases x (g ∘ f)))
        (graph (wks (wks s.reg)) MatrixEval.Limited.top a)) ≤ c →
      Strong.Pf Δ .bot d) : Strong.Pf Γ .bot (d+2^230) := by
  change Strong.Pf Γ (test s.slots f (MatrixEval.Limited.compareAt s.reg (.var j) a false)) 0 at t
  change depth (test s.slots f (MatrixEval.Limited.compareAt s.reg (.var j) a false)) ≤ c at small
  rw [MatrixEval.Limited.compareAt] at t small
  refine Strong.pad (openBound (d:=d+2^226+240) t small hc ?_) (by omega)
  intro n₁ Δ g e x _ left tail _ sm
  have ax := openRegister (s:=s.slots) (f:=g ∘ f) (ρ:=s.reg) (x:=x)
    (A.map e) j i h (congrArg g v) left
  refine openBound (d:=d+2^226) tail sm hc ?_
  intro n₂ Θ k l z _ right eq size _
  have r := Force.comp e l
  have E := (A.map r).eq
  have xz := endpoints (s:=s.slots) (x:=k x) (z:=z) (f:=k ∘ g ∘ f) (A.map r)
    (by
      rw [show k ∘ Fin.cases x (g ∘ f) = Fin.cases (k x) (k ∘ g ∘ f) from
        funext (Fin.cases rfl fun _ => rfl)] at eq
      exact eq)
  have u : Strong.Pf Θ (.eq (k x) (k (g G))) (2^225) := Strong.carry l ax
  have res := Order.AtRank.trans (by decide) E (Order.AtRank.symm (by decide) E xz) u
  let P := HF.Formula.eq z (k (g G))
  have ll := Force.addContext Θ P
  rw [show k ∘ Fin.cases x (g ∘ f) = Fin.cases (k x) (k ∘ g ∘ f) from
    funext (Fin.cases rfl fun _ => rfl)] at right size
  have r' := Force.comp r ll
  have result := body (g:=k ∘ g) r' (k x) z (Strong.get List.mem_cons_self)
    (Strong.extra P right) size
  exact Strong.pad (result.inlineProof res) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare
