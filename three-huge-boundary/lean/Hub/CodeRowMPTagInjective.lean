import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPReachSyntax
import Hub.CodeDecoderDifferenceInduction
import Hub.CodeCheckSuccessor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective
section



/-! # Exposing the arithmetic graph as a square interval

Split at the pair graph disjunction and open the square. On the
lower branch total addition provides the unrecorded midpoint. On
the upper branch the given negative test and trichotomy furnish the
weak bound on the second argument. Each continuation gets the exact
same RowAt interface, so eliminating two graph assumptions gives
both coordinate equalities.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap prodMap before plusNumber splitAt)
open Values (num carry succMap)
open GraphKit (depth depth_and depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}
open Values (bind room fit)
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen

def CaseAt (Γ : List (HF.Formula n)) (x y z u v : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ k p q, RowAt Δ k p q (f z) (f x) (f y) →
    Pf Δ (.eq (f u) (f v)) d

theorem lowCase (A : Numeric Γ) (h : Pf Γ (Unpair.lower x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (.eq u v) (d+3000) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have l : Pf Γ (.mem x y) 24 := h.left r
  have sz : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := p :: Γ.map (rename Fin.succ)
  have a : Pf Δ p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := A.map k
  have w := fit (sz.trans (by decide))
  have m : Pf Δ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf Δ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have t : Pf Δ (MulAdvance.product y.succ y.succ 0) 24 := m
  have ny : Pf Δ (number y.succ) 512 := pad (t.left
    (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by
      rw [price,MulAdvance.productDepth]; decide)) (by decide)
  have g := B.facts.data.sum (Commutative.mulNumber m) ny
  have b : Pf Δ (.eq u.succ v.succ) (max 2076 d+48) := by
    refine Values.pick (p:=.eq u.succ v.succ) Values.addSize g (of_decide_eq_true rfl) ?_
    intro a Ω f j q _ e
    have e' : Pf Ω (plus (f 0) (f y.succ) q) 48 := pad e (by decide)
    have lt := carry (Force.comp k j) l
    exact use (Force.comp k j) (f y.succ) (f 0) q
      ⟨prodMap j m,e',.low _ lt (plusMap j s)⟩
  exact pad ((h.right r).exE (p:=p) (q:=.eq u v) b
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by omega)

private theorem reverseOrder (A : Numeric Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.imp (.mem x y) .bot) 24) :
    Pf Γ (before y x) 4000 := by
  let t := HF.Formula.eq x y
  let q := HF.Formula.mem y x
  have s : Pf Γ (orF t q) 3769 := ap (Sum.trichotomy A nx ny) h
  have a : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have b : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l : Pf (t :: Γ) (before y x) 7 := Unpair.right ((A.facts.data.basis.env.push t).symm a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (q :: Γ) (before y x) 13 := Unpair.left b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt s l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem highCase (A : Numeric Γ) (h : Pf Γ (Unpair.upper x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (.eq u v) (d+5000) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have sz : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := Unpair.twoOpen Γ p
  have a : Pf Δ p 0 := get List.mem_cons_self
  have rp := fit (sz.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have m : Pf Δ (prodF x.succ.succ x.succ.succ 1) 24 := a.left rp
  have i : Pf Δ (plus 1 x.succ.succ 0) 48 := (a.right rp).left rq
  have j : Pf Δ (plus 0 y.succ.succ z.succ.succ) 48 := (a.right rp).right rq
  have l : Pf Γ (.imp (.mem x y) .bot) 24 := h.left r
  have e := reverseOrder (A.map k) (Difference.guards i).2 (Difference.guards j).2 (carry k l)
  let P := before y.succ.succ x.succ.succ
  have c := Force.addContext Δ P
  have w := use (Force.comp k c) x.succ.succ 1 0
    ⟨extra P m,extra P i,.high _ (get List.mem_cons_self) (extra P j)⟩
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have t := b.exE (q:=.eq u.succ v.succ) (w.inlineProof e)
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.eq u v) t
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by omega)

theorem expose (A : Numeric Γ) (h : Pf Γ (pairF x y z) 0)
    (use : CaseAt Γ x y z u v d) : Pf Γ (.eq u v) (d+5100) := by
  let l := Unpair.lower x y z
  let w := Unpair.upper x y z
  have t : Pf Γ (orF l w) 0 := h
  have a := Force.addContext Γ l
  have b := Force.addContext Γ w
  have g := lowCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map a)
    (get List.mem_cons_self) (fun k => use (Force.comp a k))
  have j := highCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map b)
    (get List.mem_cons_self) (fun k => use (Force.comp b k))
  exact pad (splitAt t g j (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by omega)

open private Line.rename_pair from Hub.ClassCost

theorem project (A : Numeric Γ) (g : pairF x y z ∈ Γ) (h : pairF i j z ∈ Γ)
    (u v : Fin n) (side : (u = x ∧ v = i) ∨ (u = y ∧ v = j)) :
    Pf Γ (.eq u v) (2^224) := by
  refine pad (expose (x:=x) (y:=y) (z:=z) (d:=2^223+2^221+765100) A (get g) ?_) (by decide)
  intro m Δ f a k p q l
  have t := a _ h
  rw [Line.rename_pair] at t
  refine expose (x:=f i) (y:=f j) (z:=f z) (u:=f u) (v:=f v) (d:=2^223+2^221+760000)
    (A.map a) (get t) ?_
  intro m' Δ' f' a' k' p' q' r
  have w := coords ((A.map a).map a') (l.map a') r
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact w.1
  exact w.2

theorem injective : Cancellation := by
  intro n Γ U x y u v z A l r
  have a := project (x:=x) (y:=y) (i:=u) (j:=v) (z:=z) ⟨A.facts, A.laws⟩ l r
  exact ⟨(a x u (.inl ⟨rfl,rfl⟩)).enlarge (by decide) le_rfl,
    (a y v (.inr ⟨rfl,rfl⟩)).enlarge (by decide) le_rfl⟩

theorem verified : Tags := tags injective

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase
section




/-! The compiled address is a nest of pair graphs. Open two slots at
a time, so every use of the witness passes through the actual pair
graph, including its numerical output guard. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem litEq (z : Fin n) :
    Grow.litPair z = ex (ex (andF (numeralF 1 0)
      (andF (numeralF 0 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem addressEq (a i : Fin n) :
    address a i = ex (ex (andF (numeralF 1 0)
      (andF (Grow.mid a.succ.succ 0) (pairF 1 0 i.succ.succ)))) :=
  Grow.codeEq a i

theorem litMap (f : Fin n → Fin m) (z : Fin n) :
    rename f (Grow.litPair z) = Grow.litPair (f z) := by
  rw [Grow.litPair, Children.renameTerm, SetArithmetic.two_map, Grow.litPair]

theorem midMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (Grow.mid x z) = Grow.mid (f x) (f z) := by
  rw [Grow.mid, Children.renameTerm, SetArithmetic.two_map, Grow.mid]

theorem litSize (z : Fin n) : depth (Grow.litPair z) ≤ 2000 := by
  rw [litEq]
  simp only [depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem midSize (a z : Fin n) : depth (Grow.mid a z) ≤ 2000 := by
  rw [Grow.midEq]
  simp only [litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem addrSize (a z : Fin n) : depth (address a z) ≤ 2000 := by
  rw [addressEq]
  simp only [Grow.midEq, litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem openTwo {P Q R : HF.Formula (n+2)} {T : HF.Formula n}
    (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 2000) (st : depth T ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 →
      Pf Δ (rename (Prepared.shiftSlots n 2) T) e) :
    Pf Γ T (max d (e+96)+3) := by
  let h₀ := andF P (andF Q R)
  have g : Pf (h₀ :: Γ.map (rename (Prepared.shiftSlots n 2))) h₀ 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=h₀) (v:=T) h ?_
    (room (sm.trans (by decide))) (room (st.trans (by decide)))
  rw [depth_ex,depth_ex] at sm
  have b := fit (p:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := fit (p:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c)

theorem addressNumber (a₁ : Pf Γ (address a i) 0) : Pf Γ (number i) 2200 := by
  have s := addrSize a i
  rw [addressEq] at a₁ s
  refine pad (openTwo (T:=number i) (e:=2048) a₁ s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ _ _ _ g
  rw [Line.rename_number]
  exact Grow.outputGuard (x:=1) (y:=0) (z:=i.succ.succ) g

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
section



/-! Recover membership from the guard in the universal step. The
bound witness and the output of addition are distinct graph slots.
Transport the strict inequality across their equality only at the end. -/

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

open MP.Witness.Reach.Pure (openTwo)

theorem read {P Q : HF.Formula (n+1)} {T : HF.Formula n} (h : Pf Γ (ex (andF P Q)) d)
    (sm : depth (ex (andF P Q)) ≤ 2000) (st : depth T ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ P 24 → Pf Δ Q 24 → Pf Δ (rename Fin.succ T) e) :
    Pf Γ T (max d e+48) := by
  let p := andF P Q
  have g : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have f := fit (p:=p) (by unfold p; rw [depth_ex] at sm; omega)
  have a := use (Values.bind Γ p) (g.left f) (g.right f)
  exact pad (h.exE (q:=T) a (room (sm.trans (by decide))) (room (st.trans (by decide)))) (by omega)

theorem numMove (E : AddSeed.Env Γ) (a : Pf Γ (number i) 24)
    (e : Pf Γ (.eq j i) 24) : Pf Γ (number j) 512 := by
  have s : AddAdvance.Agree Γ (fun _ : Fin 1 => i) (fun _ => j) 29 :=
    fun _ => ⟨E.symm e, pad e (by decide)⟩
  have c := AddAdvance.congrFull E (number 0) (of_decide_eq_true rfl) _ _ s (by decide)
  rw [Line.rename_number,Line.rename_number,AddAdvance.numDepth] at c
  exact pad (ap c a) (by decide)

theorem ltTo (A : Commutative.Facts Γ) (h : Pf Γ (ltAt x y) 0) :
    Pf Γ (.mem x y) (2^220) := by
  have s := ltSize x y
  unfold ltAt cmp at h s
  refine pad (read (T:=.mem x y) (e:=67000) h (s.trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i ni p
  rw [depth_ex,depth_and] at s
  have s' : depth (ex (andF (addS x.succ.succ 1 0) (.eq 0 y.succ.succ))) ≤ 2000 := by omega
  refine pad (read (T:=.mem x.succ y.succ) (e:=66500) p s'
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j a ez
  rw [depth_ex,depth_and] at s'
  unfold addS at a s'
  refine pad (openTwo (T:=.mem x.succ.succ y.succ.succ) (e:=66000)
    a (by omega) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k ex' t b
  refine pad (read (T:=.mem x.succ.succ.succ.succ y.succ.succ.succ.succ)
    (e:=65900) t (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ l ej v
  have u := Force.comp k l
  have w := Force.comp j u
  have C := A.map (Force.comp i w)
  have E := C.data.basis.env
  have e₁ : Pf Λ (.eq 2 x.succ.succ.succ.succ.succ) 24 := carry l ex'
  have e₂ : Pf Λ (.eq 3 y.succ.succ.succ.succ.succ) 24 := carry u ez
  have nj := numMove (i:=4) (j:=0) E (Values.num w ni) ej
  have t' := Difference.reverse (i:=0) (x:=2) (t:=1) (y:=3) C.data C.compare C.difference
    nj (pad v (by decide)) (Unpair.plusMap l b)
  exact pad (ap (E.mem e₁ e₂) t') (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax
section


/-! # Exact expansion of the bounded tag comparison -/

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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (Slots)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open MatrixEval.Limited (numeral)
variable {B : SortContext sig}
local notation "S" => ArithmeticPath.canonical

theorem numGraph (s : Slots B [] n) (x : Fin n) (i : Nat) :
    SetArithmetic.graph S s x (numeral i) = numeralF x i := by
  induction i generalizing n with
  | zero => rw [numeral, SetArithmetic.graph, numeralF]; rfl
  | succ i ih =>
    rw [numeral,MatrixEval.Limited.succ, SetArithmetic.graph,ih,numeralF]
    rfl

theorem varGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph S s x (.bvar i) = .eq x (s.bound i) := by
  rw [SetArithmetic.graph]

theorem sucGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph S s x (MatrixEval.Limited.succ (.bvar i)) = suc (s.bound i) x := by
  rw [MatrixEval.Limited.succ,SetArithmetic.graph,varGraph]
  rfl

theorem leftGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph S s x (MatrixEval.Limited.plus (.bvar i) (MatrixEval.Limited.succ (.bvar j))) =
    addS (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,varGraph,sucGraph]
  rfl

theorem ltExpr (s : Slots B [] n) (i : Variable B N) (t : Arg B) :
    SetArithmetic.formula S s (RawEndpoint.lt (.bvar i) t) =
    cmp (s.bound i) (SetArithmetic.graph S s.bind.up 0 (shift t)) := by
  change SetArithmetic.formula S s (.existsE N (.equal (MatrixEval.Limited.plus
    (.bvar (.there i)) (MatrixEval.Limited.succ (.bvar .here))) (shift t))) = _
  rw [SetArithmetic.formula,SetArithmetic.formula,leftGraph]
  rfl

theorem less (s : Slots B [] n) (i j : Variable B N) :
    SetArithmetic.formula S s (RawEndpoint.lt (.bvar i) (.bvar j)) = ltAt (s.bound i) (s.bound j) := by
  rw [ltExpr]
  change cmp _ (SetArithmetic.graph S _ _ (.bvar (.there j))) = _
  rw [varGraph]
  rfl

def ltSucc (x y : Fin n) := cmp x (suc y.succ.succ 0)
def lt32 (x : Fin n) := cmp x (numeralF 0 32)
def is31 (x : Fin n) := ex (andF (numeralF 0 31) (.eq 0 x.succ))
def same (x y : Fin n) := ex (andF (.eq 0 x.succ) (.eq 0 y.succ))
def checkK (x k : Fin n) := ex (andF (number 0) (andF (ltSucc 0 k.succ)
  (andF (same k.succ 0) (ltAt x.succ 0))))
def tag (k : Fin n) := ex (andF (number 0) (andF (lt32 0)
  (andF (is31 0) (checkK 0 k.succ))))

theorem tagAt (s : Slots B [] n) (i : Variable B N) (l : Arg B) (ρ : Nat → Arg B)
    (h : ρ 7 = .bvar i) : compiled s l ρ badTag = tag (s.bound i) := by
  simp only [compiled,badTag,MatrixEval.Limited.compile,MatrixEval.Limited.compareAt,
    MatrixEval.Limited.exLt,MatrixEval.Limited.bound,MatrixEval.Limited.graph,
    MatrixEval.Limited.wks,MatrixEval.Limited.prev,MatrixEval.Limited.top,h,if_true,SetArithmetic.formula,ltExpr]
  change ex (andF (number 0) (andF
    (cmp 0 (SetArithmetic.graph S s.bind.bind.up 0 (numeral 32)))
    (andF (ex (andF (SetArithmetic.graph S s.bind.up 0 (numeral 31))
      (SetArithmetic.graph S s.bind.up 0 (.bvar .here))))
    (ex (andF (number 0) (andF
      (cmp 0 (SetArithmetic.graph S s.bind.bind.bind.up 0
        (MatrixEval.Limited.succ (.bvar (.there (.there (.there i)))))))
      (andF (ex (andF (SetArithmetic.graph S s.bind.bind.up 0 (.bvar (.there (.there i))))
          (SetArithmetic.graph S s.bind.bind.up 0 (.bvar .here))))
        (cmp 1 (SetArithmetic.graph S s.bind.bind.bind.up 0 (.bvar (.there .here))))))))))) = _
  rw [numGraph,numGraph,varGraph,sucGraph,varGraph,varGraph,varGraph]
  rfl

theorem ltSuccMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (ltSucc x y) = ltSucc (f x) (f y) := by
  rw [ltSucc,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap,sucMap]
  rfl

theorem lt32Map (f : Fin n → Fin m) (x : Fin n) :
    rename f (lt32 x) = lt32 (f x) := by
  rw [lt32,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap,Line.rename_num]
  rfl

theorem tagMap (f : Fin n → Fin m) (k : Fin n) :
    rename f (tag k) = tag (f k) := by
  simp only [tag,checkK,is31,same,Line.rename_ex,Line.rename_and,Line.rename_num,
    Line.rename_number,lt32Map,ltSuccMap,ltAtMap]
  rfl

theorem badTagEq (L Z X l D M i h k v : Fin n) :
    bad badTag L Z X l D M i h k v = tag k := by
  rw [bad,payload,tagAt _ (.there .here) _ _ (by rfl),tagMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairOp
section



/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

def sq (x z : Fin n) := ex (ex (andF (.eq 1 x.succ.succ)
  (andF (.eq 0 x.succ.succ) (prodF 1 0 z.succ.succ))))

def incSq (x y z : Fin n) := ex (ex (andF (sq x.succ.succ 1)
  (andF (.eq 0 y.succ.succ) (plus 1 0 z.succ.succ))))

def incTwice (x y z : Fin n) := ex (ex (andF (incSq x.succ.succ x.succ.succ 1)
  (andF (.eq 0 y.succ.succ) (plus 1 0 z.succ.succ))))

def lhs (x y z : Fin n) := ex (andF (incSq y.succ x.succ 0) (.eq 0 z.succ))
def rhsPair (x y z : Fin n) := ex (andF (incTwice x.succ y.succ 0) (.eq 0 z.succ))

def pairOp (x y z : Fin n) := andF ((ltAt x y).imp (lhs x y z))
  (((ltAt x y).imp .bot).imp (rhsPair x y z))

theorem sqMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (sq x z) = sq (f x) (f z) := by
  rw [sq,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,Line.rename_prod]; rfl

theorem incSqMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (incSq x y z) = incSq (f x) (f y) (f z) := by
  rw [incSq,Line.rename_ex,Line.rename_ex,Line.rename_and,sqMap,Line.rename_and,Line.rename_plus]; rfl

theorem twiceMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (incTwice x y z) = incTwice (f x) (f y) (f z) := by
  rw [incTwice,Line.rename_ex,Line.rename_ex,Line.rename_and,incSqMap,Line.rename_and,Line.rename_plus]; rfl

theorem lhsMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (lhs x y z) = lhs (f x) (f y) (f z) := by
  rw [lhs,Line.rename_ex,Line.rename_and,incSqMap]; rfl

theorem rhsPairMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (rhsPair x y z) = rhsPair (f x) (f y) (f z) := by
  rw [rhsPair,Line.rename_ex,Line.rename_and,twiceMap]; rfl

theorem pairOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pairOp x y z) = pairOp (f x) (f y) (f z) := by
  simp only [pairOp,Line.rename_and,rename,ltAtMap,lhsMap,rhsPairMap]

theorem pairOpSize (x y z : Fin n) : depth (pairOp x y z) ≤ 200 := by
  simp only [pairOp,lhs,rhsPair,incTwice,incSq,sq,ltAt,cmp,addS,suc,
    depth_and,depth_ex,Unpair.prodDepth,Unpair.plusDepth,AddAdvance.numDepth,AddAdvance.succDepth,depth]
  decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairOp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairMake
section


/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

theorem sqMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24) :
    Build Γ (sq x t) AddSeed.K 96 := by
  apply Build.two (d:=72) x x
  rw [Line.rename_and,Line.rename_and,Line.rename_prod]
  exact (done (E.refl x)).and ((done (E.refl x)).and (done h))

theorem incMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t y z) 48) : Build Γ (incSq x y z) AddSeed.K 144 := by
  apply Build.two (d:=120) t y
  rw [Line.rename_and,sqMap,Line.rename_and,Line.rename_plus]
  exact (sqMake E h).and ((done (E.refl y)).and (done l))

theorem twiceMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t x u) 48) (k : Pf Γ (plus u y z) 48) :
    Build Γ (incTwice x y z) AddSeed.K 192 := by
  apply Build.two (d:=168) u y
  rw [Line.rename_and,incSqMap,Line.rename_and,Line.rename_plus]
  exact (incMake E h l).and ((done (E.refl y)).and (done k))

theorem lhsMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF y y t) 24)
    (l : Pf Γ (plus t x z) 48) : Build Γ (lhs x y z) AddSeed.K 180 := by
  apply Build.one (d:=168) z
  rw [Line.rename_and,incSqMap]
  exact (incMake E h l).and (done (E.refl z))

theorem rhsMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t x u) 48) (k : Pf Γ (plus u y z) 48) :
    Build Γ (rhsPair x y z) AddSeed.K 228 := by
  apply Build.one (d:=216) z
  rw [Line.rename_and,twiceMap]
  exact (twiceMake E h l k).and (done (E.refl z))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairMake

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairFrom
section


/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

theorem lhsSize (x y z : Fin n) : depth (lhs x y z) ≤ 200 := by
  have h := pairOpSize x y z
  rw [pairOp,depth_and,depth] at h
  omega

theorem rhsSize (x y z : Fin n) : depth (rhsPair x y z) ≤ 200 := by
  have h := pairOpSize x y z
  rw [pairOp,depth_and,depth,depth] at h
  omega

private theorem lo (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (Unpair.lower x y z) 0) : Pf Γ (pairOp x y z) (2^221) := by
  have r := fit (p:=Unpair.lower x y z) (by rw [Unpair.lowerDepth];decide)
  have p := ltFrom A nx ny (pad (h.left r) (by decide))
  have l := lhsSize x y z
  have u := rhsSize x y z
  have v := ltSize x y
  have q : Pf Γ (lhs x y z) 300 := by
    refine pad (read (T:=lhs x y z) (e:=180) (h.right r)
      (by rw [depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide)
      (l.trans (by decide)) ?_) (by decide)
    intro Δ f s t
    rw [lhsMap]
    exact lhsMake (A.map f).data.basis.env s (pad t (by decide))
      (fit ((lhsSize ..).trans (by decide)))
  let N := (ltAt x y).imp .bot
  have a : Pf Γ ((ltAt x y).imp (lhs x y z)) 302 :=
    (extra (ltAt x y) q).impI.enlarge (max_le le_rfl (fit (by rw [depth];omega))) le_rfl
  have b : Pf Γ (N.imp (rhsPair x y z)) (2^220+20) := by
    have bad := ap (get (p:=N) (d:=0) List.mem_cons_self) (extra N p)
    apply (extra ((rhsPair x y z).imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
    simp only [N,price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  exact pad (a.andI b (fit ((pairOpSize x y z).trans (by decide)))) (by decide)

private theorem hi (A : Commutative.Facts Γ)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (pairOp x y z) (2^221) := by
  have r := fit (p:=Unpair.upper x y z) (by rw [Unpair.upperDepth];decide)
  have l := lhsSize x y z
  have u := rhsSize x y z
  have v := ltSize x y
  have q : Pf Γ (rhsPair x y z) 400 := by
    refine pad (openTwo (T:=rhsPair x y z) (e:=228) (h.right r)
      (by rw [depth_ex,depth_ex,depth_and,depth_and,Unpair.prodDepth,Unpair.plusDepth,Unpair.plusDepth];decide)
      (u.trans (by decide)) ?_) (by decide)
    intro Δ f s t w
    rw [rhsPairMap]
    exact rhsMake (A.map f).data.basis.env s t w
      (fit ((rhsSize ..).trans (by decide)))
  let N := (ltAt x y).imp .bot
  have a : Pf Γ ((ltAt x y).imp (lhs x y z)) (2^220+20) := by
    have t := ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ (ltAt x y))) (get List.mem_cons_self)
    have bad := ap (extra (ltAt x y) (h.left r)) t
    apply (extra ((lhs x y z).imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
    simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  have b : Pf Γ (N.imp (rhsPair x y z)) 402 :=
    (extra N q).impI.enlarge (max_le le_rfl (fit (by simp only [N,depth];omega))) le_rfl
  exact pad (a.andI b (fit ((pairOpSize x y z).trans (by decide)))) (by decide)

theorem pairOpFrom (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (pairF x y z) 0) : Pf Γ (pairOp x y z) (2^222) := by
  let p := Unpair.lower x y z
  let q := Unpair.upper x y z
  have a := lo (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ p))
    (extra p nx) (extra p ny) (get List.mem_cons_self)
  have b := hi (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ q)) (get List.mem_cons_self)
  have g : Pf Γ (orF p q) 0 := h
  exact pad (Unpair.splitAt g a b (by unfold p; rw [Unpair.lowerDepth];decide)
    (by unfold q; rw [Unpair.upperDepth];decide) (pairOpSize x y z)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairFrom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedSquare
section


/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

private theorem moveFirst (E : AddSeed.Env Γ) (a : Pf Γ (.eq i x) 24)
    (b : Pf Γ (.eq j y) 48) (z : Fin n) :
    AddAdvance.Agree Γ (three i j z) (three x y z) 60 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  · exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩

theorem sqTo (A : Commutative.Facts Γ) (p : Pf Γ (sq x z) 24) :
    Pf Γ (prodF x x z) 3000 := by
  unfold sq at p
  refine pad (openTwo (T:=prodF x x z) (e:=2800) p
    (by simp only [depth_ex,depth_and,depth,Unpair.prodDepth];decide)
    (by rw [Unpair.prodDepth];decide) ?_) (by decide)
  intro Δ f l r s
  rw [Line.rename_prod]
  have e := (A.map f).data.basis.env
  have a := moveFirst e l r z.succ.succ
  have k := AddAdvance.congrFull e (prodF 0 1 2) (by rw [Unpair.prodDepth];decide) _ _ a (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at k
  exact pad (ap k s) (by decide)

theorem sumTo (E : AddSeed.Env Γ) (a : Pf Γ (.eq i y) 48)
    (b : Pf Γ (.eq j z) 24) (p : Pf Γ (plus x i j) 48) : Pf Γ (plus x y z) 3000 := by
  have h : AddAdvance.Agree Γ (three x i j) (three x y z) 60 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
    · exact ⟨pad (E.refl x) (by decide),pad (E.refl x) (by decide)⟩
    · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
    exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  have k := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth];decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at k
  exact pad (ap k p) (by decide)

def simple (x y z : Fin n) := ex (andF (prodF x.succ x.succ 0) (plus 0 y.succ z.succ))

theorem simpleMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (simple x y z) = simple (f x) (f y) (f z) := by
  rw [simple,Line.rename_ex,Line.rename_and,Line.rename_prod,Line.rename_plus]; rfl

theorem simpleSize (x y z : Fin n) : depth (simple x y z) ≤ 200 := by
  rw [simple,depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide

theorem incTo (A : Commutative.Facts Γ) (p : Pf Γ (incSq x y j) 24)
    (e : Pf Γ (.eq j z) 24) : Pf Γ (simple x y z) 3300 := by
  unfold incSq at p
  refine pad (openTwo (T:=simple x y z) (e:=3036) p (by
    simp only [sq,depth_ex,depth_and,depth,Unpair.prodDepth,Unpair.plusDepth];decide)
    ((simpleSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f s a b
  rw [simpleMap]
  have F := A.map f
  have sq' := sqTo F s
  have h := sumTo (z:=z.succ.succ) F.data.basis.env a (carry f e) b
  have v : Build Δ (simple x.succ.succ y.succ.succ z.succ.succ) AddSeed.K 3036 := by
    apply Build.one (d:=3024) 1
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact (done sq').and (done h)
  exact v (fit ((simpleSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedSquare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedUnfold
section


/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

def deep (x y z : Fin n) := ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
  (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))

theorem deepMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (deep x y z) = deep (f x) (f y) (f z) := by
  rw [deep,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_prod,
    Line.rename_and,Line.rename_plus,Line.rename_plus]; rfl

theorem deepSize (x y z : Fin n) : depth (deep x y z) ≤ 200 := by
  simp only [deep,depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide

theorem deepMake (m : Pf Γ (simple x x i) 3300) (a : Pf Γ (plus i y z) 3000) :
    Pf Γ (deep x y z) 3600 := by
  have s := simpleSize x x i
  unfold simple at m s
  refine pad (read (T:=deep x y z) (e:=3100) m (s.trans (by decide))
    ((deepSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f p q
  rw [deepMap]
  have v : Build Δ (deep x.succ y.succ z.succ) AddSeed.K 3072 := by
    apply Build.two (d:=3048) 0 i.succ
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact (done p).and ((done q).and (done (Unpair.plusMap f a)))
  exact pad (v (fit ((deepSize ..).trans (by decide)))) (by decide)

theorem twiceTo (A : Commutative.Facts Γ) (p : Pf Γ (incTwice x y j) 24)
    (e : Pf Γ (.eq j z) 24) : Pf Γ (deep x y z) 3800 := by
  unfold incTwice at p
  refine pad (openTwo (T:=deep x y z) (e:=3600) p (by
    simp only [incSq,sq,depth_ex,depth_and,depth,Unpair.prodDepth,Unpair.plusDepth];decide)
    ((deepSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f h a b
  rw [deepMap]
  have F := A.map f
  have E := F.data.basis.env
  have k := sumTo (z:=z.succ.succ) E a (carry f e) b
  exact deepMake (incTo F h (pad (E.refl 1) (by decide))) k

theorem lhsTo (A : Commutative.Facts Γ) (l : Pf Γ (lhs x y z) d) :
    Pf Γ (simple y x z) (max d 3300 + 48) := by
  have s := lhsSize x y z
  unfold lhs at l s
  refine read (T:=simple y x z) (e:=3300) l (s.trans (by decide))
    ((simpleSize ..).trans (by decide)) ?_
  intro Δ f h k
  rw [simpleMap]
  exact incTo (A.map f) h k

theorem rhsTo (A : Commutative.Facts Γ) (l : Pf Γ (rhsPair x y z) d) :
    Pf Γ (deep x y z) (max d 3800 + 48) := by
  have s := rhsSize x y z
  unfold rhsPair at l s
  refine read (T:=deep x y z) (e:=3800) l (s.trans (by decide))
    ((deepSize ..).trans (by decide)) ?_
  intro Δ f h k
  rw [deepMap]
  exact twiceTo (A.map f) h k

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedUnfold

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairSyntax
section


/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval.Limited (operation)
open SetArithmetic (Slots)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {B : SortContext sig}
local notation "Sym" => ArithmeticPath.canonical
local notation "add" => MatrixEval.Limited.plus
local notation "mul" => MatrixEval.Limited.times

private theorem sqGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph Sym s x (mul (.bvar i) (.bvar i)) = sq (s.bound i) x := by
  rw [MatrixEval.Limited.times,SetArithmetic.graph,varGraph,varGraph]
  rfl

private theorem incGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph Sym s x (add (mul (.bvar i) (.bvar i)) (.bvar j)) =
      incSq (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,sqGraph,varGraph]
  rfl

private theorem twiceGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph Sym s x (add (add (mul (.bvar i) (.bvar i)) (.bvar i)) (.bvar j)) =
      incTwice (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,incGraph,varGraph]
  rfl

theorem operationPair (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula Sym s
      (operation (.bvar i) (.bvar j) (.bvar k) .pair) =
    pairOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,SetArithmetic.formula,SetArithmetic.formula,less,
    SetArithmetic.formula,SetArithmetic.formula,SetArithmetic.formula,less,
    incGraph,twiceGraph,varGraph]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairTo
section



/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

private theorem fromSmall (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (l : Pf Γ (.mem x y) 0) (op : Pf Γ (pairOp x y z) 0) :
    Pf Γ (pairF x y z) (2^221) := by
  have r := fit ((pairOpSize x y z).trans (by decide))
  have lower := lhsTo A (ap (op.left r) (ltFrom A nx ny (pad l (by decide))))
  have w : Pf Γ (Unpair.lower x y z) (max 0 (max (max 24 (2^220)+1) 3300+48)+24) :=
    l.andI lower (fit (by change depth (Unpair.lower x y z) ≤ 4000; rw [Unpair.lowerDepth];decide))
  exact pad (Unpair.left (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    w (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)) (by decide)

private theorem fromLarge (A : Commutative.Facts Γ)
    (l : Pf Γ (.imp (.mem x y) .bot) 0) (op : Pf Γ (pairOp x y z) 0) :
    Pf Γ (pairF x y z) (2^221) := by
  have r := fit ((pairOpSize x y z).trans (by decide))
  have t := ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ (ltAt x y))) (get List.mem_cons_self)
  have a : Pf Γ ((ltAt x y).imp .bot) (2^220+3) :=
    (ap (extra (ltAt x y) l) t).impI.enlarge
      (max_le le_rfl (fit (by have := ltSize x y; rw [depth,depth];omega))) (by decide)
  have b := rhsTo A (ap (op.right r) a)
  have w := l.andI b (fit (by change depth (Unpair.upper x y z) ≤ 4000; rw [Unpair.upperDepth];decide))
  exact pad (Unpair.right (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    w (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)) (by decide)

/-- The two guarded equations recover the disjunctive arithmetic graph. -/
theorem pairOpTo (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (pairOp x y z) 0) : Pf Γ (pairF x y z) (2^222) := by
  let p := HF.Formula.mem x y
  let q := p.imp .bot
  have u := fromSmall (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ p))
    (extra p nx) (extra p ny) (get List.mem_cons_self) (extra p h)
  have v := fromLarge (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ q))
    (get List.mem_cons_self) (extra q h)
  have cases : Pf Γ (orF p q) 2 := (get (Γ:=q :: Γ) (d:=0) (p:=q)
    List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (Unpair.splitAt cases u v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [MP.Tag.size];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairTo

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard
section



/-! # Both comparison witnesses meet the compiler's own strict bounds

For the literal left operand the bound is the integer 32. For the
right operand the bound is the successor of the tag variable.
Both use the same positive-difference witnesses. -/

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

def rhs (b : Bool) (x y : Fin n) := if b then numeralF y 32 else suc x y

def guardAt (b : Bool) (x : Fin n) := cmp x (rhs b x.succ.succ 0)

theorem rhsMap (b : Bool) (f : Fin n → Fin m) (x y : Fin n) :
    rename f (rhs b x y) = rhs b (f x) (f y) := by
  cases b
  · exact sucMap ..
  · exact Line.rename_num ..

theorem guardMap (b : Bool) (f : Fin n → Fin m) (x : Fin n) :
    rename f (guardAt b x) = guardAt b (f x) := by
  rw [guardAt,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_ex,Line.rename_and,addSMap,rhsMap]
  rfl

theorem literalSize (x : Fin n) : depth (numeralF x 31) ≤ 800 := by
  rw [← Line.rename_num (fun _ : Fin 1 => x) 0 31,depth_rename]
  decide +kernel

theorem guardSize (b : Bool) (x : Fin n) : depth (guardAt b x) ≤ 1000 := by
  rw [guardAt,cmp,depth_ex,depth_and,depth_ex,depth_and,AddAdvance.numDepth]
  have r : depth (rhs b x.succ.succ 0) ≤ 900 := by
    cases b
    · exact of_decide_eq_true rfl
    change depth (numeralF (0 : Fin (n+2)) 32) ≤ _
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := literalSize (0 : Fin (n+3))
    omega
  have s : depth (addS x.succ.succ 1 0) ≤ 200 := by
    simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
    exact of_decide_eq_true rfl
  omega

theorem finishGuard {b : Bool} (A : Commutative.Facts Γ) (ni : Pf Γ (number i) 24)
    (s : Pf Γ (successor i t) 24) (a : Pf Γ (plus x t y) 24)
    (g : Pf Γ (rhs b x y) 60) : Pf Γ (guardAt b x) 204 := by
  have v : Build Γ (guardAt b x) AddSeed.K 204 := by
    apply Build.one (d:=192) i
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap,rhsMap]
    refine Build.and (e:=168) (done ni) ?_
    apply Build.one (d:=156) y
    rw [Line.rename_and,addSMap,rhsMap]
    exact (done (addMake A.data.basis.env s a)).and (done g)
  exact v (fit ((guardSize ..).trans (by decide)))

theorem byGap {b : Bool} (A : Commutative.Facts Γ)
    (a : Pf Γ (Difference.gap x y) 65536) (g : Pf Γ (rhs b x y) 60) :
    Pf Γ (guardAt b x) 66000 := by
  have l := Difference.gapSize x y
  have u := guardSize b x
  unfold Difference.gap Difference.tail at a l
  refine pad (read (T:=guardAt b x) (e:=300) a (l.trans (by decide))
    (u.trans (by decide)) ?_) (by decide)
  intro Δ i ni h
  rw [guardMap]
  rw [depth_ex,depth_and] at l
  refine pad (read (T:=guardAt b x.succ) (e:=204) h (by omega)
    ((guardSize ..).trans (by decide)) ?_) (by decide)
  intro Θ j s p
  rw [guardMap]
  have k := Force.comp i j
  have v := carry k g
  rw [rhsMap] at v
  exact finishGuard (i:=1) (t:=0) (y:=y.succ.succ) (A.map k) (Values.num j ni) s p v

theorem guardProof (b : Bool) (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (v : b = true → Pf Γ (numeralF x 31) 0) : Pf Γ (guardAt b x) 67000 := by
  refine pad (Values.pickSucc (p:=guardAt b x) (e:=66512) A.data nx
    ((guardSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j y ny s
  rw [guardMap]
  have E := (A.map j).data.basis.env
  have h := AddAdvance.selfMember E (pad s (by decide))
  have g : Pf Δ (rhs b (f x) y) 60 := by
    cases b
    · exact sucMake E s
    have a := carry j (v rfl)
    rw [Line.rename_num] at a
    change Pf Δ (numeralF y 32) 60
    rw [numeralF]
    have r : Build Δ (numeralF y 32) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (done a).and (done s)
    rw [numeralF] at r
    apply r
    apply fit
    rw [depth_ex,depth_and,AddAdvance.succDepth]
    have := literalSize (0 : Fin (m+1))
    omega
  let P := HF.Formula.mem (f x) y
  have C := A.map (Force.comp j (Force.addContext Δ P))
  have l := Difference.forward C.data C.difference (extra P (Values.num j nx))
    (pad (extra P ny) (by decide)) (get List.mem_cons_self)
  exact (byGap C l (extra P g)).inlineProof h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCap
section


/-! # Bounding the pairing operation in the limited search

For x < X and y < Y, let k be the index of the pairing row. Then
k is one of x and y, and the pair code is below (k+1)². In particular
it is bounded by X² + Y². This leaves the second summand in the
polynomial defining Limited.cap completely unrestricted. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get ap extra)
open Values (carry num succMap)
open Unpair (plusMap prodMap before plusNumber)
open MP.Witness.Reach (Base)
open MP.Tag.Shell (RowAt)
namespace Cap
open MP.Witness.Reach.Grow
variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z k p q i j u v a b : Fin n}

private theorem cross (A : Base Γ) (R : RowAt Γ k p q z x y)
    (m : Pf Γ (prodF i i j) 0) (lt : Pf Γ (.mem k i) 24)
    (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) :
    Pf Γ (before z j) (2^223) := by
  have F : MP.Tag.Numeric Γ := ⟨A.facts,laws A⟩
  have g := R.upper F su t
  have h := R.next F su t
  have ni := MP.Ring.input m
  have le := Unpair.successorBelow A.facts.data (comparisons A) su ni lt
  let P := prodF a a b
  let Q := before a i
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have e := squares (a:=a) (b:=i) (p:=b) (q:=j) B (extra _ (extra _ (pad na (by decide))))
    (extra _ (extra _ ni)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ (pad m (by decide))))
  have w := (e.inlineProof (extra P le)).inlineProof h
  have v := MP.Strict.strictWeak A.facts (pad nb (by decide)) (Commutative.mulNumber (pad m (by decide))) g w
  exact pad (Unpair.left v (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem bound (A : Base Γ) (R : RowAt Γ k p q z x y)
    (m : Pf Γ (prodF i i j) 0) (lt : Pf Γ (.mem k i) 24) :
    Pf Γ (before z j) (2^223+100) := by
  refine pad (Values.pickSucc (p:=before z j) (e:=2^223+50) A.facts.data R.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro n' Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber R.middle) (by decide)
  refine pad (Values.pick (p:=before (f z) (f j)) (e:=2^223) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  have m₁ := prodMap J m
  have l₁ : Pf Δ' (.mem (g (f k)) (g (f i))) 24 := carry J lt
  exact cross (a:=g a) (b:=b) (A.map J) (R.map J) m₁ l₁ su' na' t' nb

private theorem endpoint (R : RowAt Γ k p q z x y) : k = x ∨ k = y := by
  cases R.part with
  | low => exact .inr rfl
  | high => exact .inl rfl

theorem boundPair {X Y xx yy : Fin n} (A : Base Γ) (a : Pf Γ (pairF x y z) 0)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (u : Pf Γ (prodF X X xx) 0) (v : Pf Γ (prodF Y Y yy) 0)
    (s : Pf Γ (plus xx yy p) 0) : Pf Γ (before z p) (2^225) := by
  refine pad (expose (x:=x) (y:=y) (z:=z) (d:=2^224) A a ?_) (by decide)
  intro m Δ f h i j l R
  have B := A.map h
  have F := B.facts
  have s' : Pf Δ (plus (f xx) (f yy) (f p)) 48 := pad (plusMap h s) (by decide)
  have np : Pf Δ (number (f p)) 512 := pad (plusNumber s') (by decide)
  rcases endpoint R with rfl | rfl
  · have w := bound B R (prodMap h u) (pad (carry h lx) (by decide))
    exact pad (chain B (Difference.guards s').1 np w (first B s')) (by decide)
  · have w := bound B R (prodMap h v) (pad (carry h ly) (by decide))
    have g := Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference s'
    exact pad (chain B (Difference.guards s').2 np w g) (by decide)

end Cap

variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z X Y xx yy p q r c : Fin n}

theorem capPair (A : Base Γ) (a : Pf Γ (pairF x y z) 0)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (u : Pf Γ (prodF X X xx) 0) (v : Pf Γ (prodF Y Y yy) 0)
    (s : Pf Γ (plus xx yy p) 0) (t : Pf Γ (plus p q r) 0) (h : Pf Γ (successor r c) 0) :
    Pf Γ (.mem z c) (2^227) := by
  have zp := Cap.boundPair A a lx ly u v s
  have zr := MP.Witness.Reach.Grow.chain A (pad (plusNumber s) (by decide))
    (pad (plusNumber t) (by decide)) zp (MP.Witness.Reach.Grow.first A (pad t (by decide)))
  exact pad (ap (AddAdvance.successorTest (pad h (by decide)) z).2 zr) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGuard
section



/-! # A strict guard with a computed right endpoint

Retain the graph of the right endpoint with its output slot open.
The comparison introduces a fresh positive difference. Neither that
difference nor its successor occurs in the expression for the bound.
Specializing the right graph at the value already computed therefore
requires only weakening, even for a composite bound. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y i t : Fin n} {Q : HF.Formula (n+1)}

def upSlot (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cases (0 : Fin (m+1)) (Fin.succ ∘ f)

def ltGraph (x : Fin n) (Q : HF.Formula (n+1)) :=
  cmp x (rename (upSlot Fin.succ) Q)

theorem ltGraphMap (f : Fin n → Fin m) (x : Fin n) (Q : HF.Formula (n+1)) :
    rename f (ltGraph x Q) = ltGraph (f x) (rename (upSlot f) Q) := by
  simp only [ltGraph,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    addSMap,Line.rename_comp]
  have e : upSlot (upSlot f) ∘ upSlot Fin.succ = upSlot Fin.succ ∘ upSlot f :=
    funext (Fin.cases rfl fun _ => rfl)
  change cmp (f x) (rename (upSlot (upSlot f) ∘ upSlot Fin.succ) Q) = _
  rw [e]
  rfl

theorem ltGraphDepth (x : Fin n) (Q : HF.Formula (n+1)) :
    depth (ltGraph x Q) ≤ max 200 (depth Q) + 12 := by
  have r : depth (addS x.succ.succ 1 0) ≤ 200 := by
    simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
    exact of_decide_eq_true rfl
  rw [ltGraph,cmp,depth_ex,depth_and,depth_ex,depth_and,AddAdvance.numDepth,depth_rename]
  omega

theorem ltGraphSize (x : Fin n) (sm : depth Q ≤ 1800) : depth (ltGraph x Q) ≤ 2000 :=
  (ltGraphDepth x Q).trans (by omega)

theorem namedMap {f : Fin n → Fin m} (j : Force.extend f Γ Δ)
    (w : Pf Γ (rename (atSlot y) Q) d) :
    Pf Δ (rename (atSlot (f y)) (rename (upSlot f) Q)) d := by
  have h := carry j w
  have e : atSlot (f y) ∘ upSlot f = f ∘ atSlot y := funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,e]
  rwa [Line.rename_comp] at h

/- Open the comparison at the largest depth used by a scan. Shorter
expressions use the same derivation with weakened depth bounds. -/
namespace Cap.Scan
open CodeInduction.ForcedFinish
variable {e : Nat}

private theorem space {P : HF.Formula n} (h : depth P ≤ 12340) : price P + 64 ≤ AddSeed.K := by
  unfold price AddSeed.K GroundMatrix.Terms.Addition.cap
  omega

theorem priced {P : HF.Formula n} (h : depth P ≤ 12340) : price P ≤ AddSeed.K :=
  (Nat.le_add_right _ 64).trans (space h)

theorem takeOne {P Q : HF.Formula (n+1)} {T : HF.Formula n} (h : Pf Γ (ex (andF P Q)) d)
    (sm : depth (ex (andF P Q)) ≤ 12340) (st : depth T ≤ 12340)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ P 24 → Pf Δ Q 24 → Pf Δ (rename Fin.succ T) e) :
    Pf Γ T (max d e+48) := by
  let p := andF P Q
  have g : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have f := priced (P:=p) (by unfold p; rw [depth_ex] at sm; omega)
  have a := use (Values.bind Γ p) (g.left f) (g.right f)
  exact pad (h.exE (q:=T) a (space sm) (space st)) (by omega)

theorem takeTwo {P Q R : HF.Formula (n+2)} {T : HF.Formula n}
    (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 12340) (st : depth T ≤ 12340)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 →
      Pf Δ (rename (Prepared.shiftSlots n 2) T) e) :
    Pf Γ T (max d (e+96)+3) := by
  let h₀ := andF P (andF Q R)
  have g : Pf (h₀ :: Γ.map (rename (Prepared.shiftSlots n 2))) h₀ 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=h₀) (v:=T) h ?_
    (space sm) (space st)
  rw [depth_ex,depth_ex] at sm
  have b := priced (P:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := priced (P:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c)

theorem ltGraphSize (x : Fin n) (sm : depth Q ≤ 12328) : depth (ltGraph x Q) ≤ 12340 :=
  (ltGraphDepth x Q).trans (by omega)

private theorem finishGraph (A : Commutative.Facts Γ)
    (ni : Pf Γ (number i) 24) (s : Pf Γ (successor i t) 24)
    (a : Pf Γ (plus x t y) 24) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 12328) :
    Pf Γ (ltGraph x Q) (max 132 d + 72) := by
  have h : Build Γ (ltGraph x Q) AddSeed.K (max 132 d + 72) := by
    refine Build.one (d:=max 132 d+60) i ?_
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap]
    intro cost
    apply Deriv.enlarge _ le_rfl (show max 24 (max 132 d+36)+24 ≤ max 132 d+60 by omega)
    refine Build.and (e:=max 132 d+36) (done ni) ?_ cost
    apply Build.one (d:=max 132 d+24) y
    have g : (atSlot y ∘ upSlot (atSlot i)) ∘ upSlot Fin.succ = atSlot y :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [Line.rename_and,addSMap,Line.rename_comp,Line.rename_comp]
    change Build Γ (andF (addS x i y)
      (rename ((atSlot y ∘ upSlot (atSlot i)) ∘ upSlot Fin.succ) Q)) _ _
    rw [g]
    exact (done (addMake A.data.basis.env s a)).and (done w)
  exact h (priced (ltGraphSize x sm))

theorem cmpFromGraph (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 48) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 12328) :
    Pf Γ (ltGraph x Q) (d+67000) := by
  have a := Difference.forward A.data A.difference nx ny lt
  have l := Difference.gapSize x y
  have u := ltGraphSize x sm
  unfold Difference.gap Difference.tail at a l
  refine pad (takeOne (T:=ltGraph x Q) (e:=d+400) a (l.trans (by decide)) u ?_) (by omega)
  intro Δ i ni h
  rw [ltGraphMap]
  have sm' : depth (rename (upSlot Fin.succ) Q) ≤ 12328 := by rw [depth_rename]; exact sm
  rw [depth_ex,depth_and] at l
  refine pad (takeOne (T:=ltGraph x.succ (rename (upSlot Fin.succ) Q)) (e:=max 132 d+72)
    h (by omega) (ltGraphSize _ sm') ?_) (by omega)
  intro Θ j s p
  rw [ltGraphMap]
  exact finishGraph (i:=1) (t:=0) (y:=y.succ.succ) (A.map (Force.comp i j))
    (Values.num j ni) s p (namedMap j (namedMap i w)) (by rw [depth_rename]; exact sm')

end Cap.Scan

theorem cmpFromGraph (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 48) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 1800) :
    Pf Γ (ltGraph x Q) (d+67000) :=
  Cap.Scan.cmpFromGraph A nx ny lt w (sm.trans (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedExpr
section



/-! # Constructing the graph of the compiler's polynomial bound

The input expressions may contain arbitrarily many earlier operations.
The proof uses their graphs at the two supplied witnesses. Every binary
application introduces exactly those witnesses into the graph, including
repeated operands such as the two occurrences in a square. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename Slots)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a b : Arg B}
  {x y z X Y xx yy xy p q u r c : Fin n}

theorem liftGraph {f : Fin n → Fin m} (i : Force.extend f Γ Δ) (g : Pf Γ (valueAt s x a) d) :
    Pf Δ (valueAt (Search.Reflection.reindex s f) (f x) a) d := by
  have t := carry i g
  rwa [Search.Reflection.move] at t

theorem appAdd (l : Build Γ (valueAt s x a) AddSeed.K d)
    (r : Build Γ (valueAt s y b) AddSeed.K e) (h : Pf Γ (plus x y z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.plus a b)) AddSeed.K (max d (max e 24+24)+48) := by
  rw [valueAt,MatrixEval.Limited.plus,SetArithmetic.graph]
  change Build Γ (ex (ex (andF (valueAt s.up.up 1 a)
    (andF (valueAt s.up.up 0 b) (plus 1 0 z.succ.succ))))) _ _
  apply Build.two (d:=max d (max e 24+24)+24) x y
  rw [Line.rename_and,Line.rename_and,Search.Reflection.move,Search.Reflection.move]
  exact l.and (r.and (done h))

theorem appMul (l : Build Γ (valueAt s x a) AddSeed.K d)
    (r : Build Γ (valueAt s y b) AddSeed.K e) (h : Pf Γ (prodF x y z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.times a b)) AddSeed.K (max d (max e 24+24)+48) := by
  rw [valueAt,MatrixEval.Limited.times,SetArithmetic.graph]
  change Build Γ (ex (ex (andF (valueAt s.up.up 1 a)
    (andF (valueAt s.up.up 0 b) (prodF 1 0 z.succ.succ))))) _ _
  apply Build.two (d:=max d (max e 24+24)+24) x y
  rw [Line.rename_and,Line.rename_and,Search.Reflection.move,Search.Reflection.move]
  exact l.and (r.and (done h))

theorem appSucc (l : Build Γ (valueAt s x a) AddSeed.K d) (h : Pf Γ (successor x z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.succ a)) AddSeed.K (max d 24 + 36) := by
  rw [valueAt,MatrixEval.Limited.succ,SetArithmetic.graph]
  change Build Γ (ex (andF (valueAt s.up 0 a) (successor 0 z.succ))) _ _
  apply Build.one (d:=max d 24+24) x
  rw [Line.rename_and,Search.Reflection.move]
  exact l.and (done h)

theorem polynomial (g : Pf Γ (valueAt s X a) d) (h : Pf Γ (valueAt s Y b) d)
    (x₂ : Pf Γ (prodF X X xx) 24) (y₂ : Pf Γ (prodF Y Y yy) 24)
    (xy' : Pf Γ (prodF X Y xy) 24) (p' : Pf Γ (plus xx yy p) 24)
    (u' : Pf Γ (plus X Y u) 24) (q' : Pf Γ (plus xy u q) 24)
    (r' : Pf Γ (plus p q r) 24) (c' : Pf Γ (successor r c) 24) :
    Build Γ (valueAt s c (MatrixEval.Limited.cap a b)) AddSeed.K (d+400) := by
  have left := appAdd (appMul (done g) (done g) x₂) (appMul (done h) (done h) y₂) p'
  have right := appAdd (appMul (done g) (done h) xy') (appAdd (done g) (done h) u') q'
  intro cost
  exact pad (appSucc (appAdd left right r') c' cost) (by omega)

theorem fill (s : Slots B [] n) (c : Fin n) (a : Arg B) :
    rename (atSlot c) (valueAt s.up 0 a) = valueAt s c a := by
  rw [Search.Reflection.move]
  rfl

namespace Scan

theorem prepareGuard {z c : Fin n} (A : Commutative.Facts Γ) (w : Build Γ (valueAt s c a) AddSeed.K d)
    (nx : Pf Γ (number z) 512) (ny : Pf Γ (number c) 512) (lt : Pf Γ (.mem z c) e)
    (sm : depth (valueAt s.up 0 a) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 a)) (e+(d+67000)) := by
  have g : Pf Γ (rename (atSlot c) (valueAt s.up 0 a)) d := by
    rw [fill]
    apply w
    apply priced
    rw [← fill s c,depth_rename]
    exact sm.trans (by decide)
  let P := HF.Formula.mem z c
  have r := cmpFromGraph (A.map (Force.addContext Γ P)) (extra P nx) (extra P ny)
      (get List.mem_cons_self) (extra P g) sm
  exact r.inlineProof lt

end Scan

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedExpr

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRows
section


/-! Produce all eight intermediate values of the strict polynomial
bound by numerical totality. Each output slot remains available, so
the same values can construct its term graph and prove its inequality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad)
open Values (Data pick pickSucc mulSize addSize num relMap)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Line.rename_comp from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {X Y p q : Fin n} {T : HF.Formula n}

private theorem squares (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy p : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 → Pf Δ (prodF (f Y) (f Y) yy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (number p) 24 → Pf Δ (rename f T) d) :
    Pf Γ T (d+9000) := by
  refine pad (pick (e:=d+6000) mulSize (A.mulAt nx nx) sm ?_) (by omega)
  intro m Δ f i xx nxx a
  have ny' := num i ny
  refine pad (pick (e:=d+3000) mulSize ((A.map i).mulAt ny' ny')
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j yy nyy b
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine pad (pick (e:=d) addSize ((A.map h).sum (pad (num j nxx) (by decide)) (pad nyy (by decide)))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m'' Ξ r k p np c
  rw [Line.rename_comp]
  have a' := relMap (Force.comp j k) a
  have b' := relMap k b
  exact use (Force.comp h k) (xx:=r (g xx)) (yy:=r yy) (p:=p) a' b' c np

private theorem mixed (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xy u q : Fin m}, Pf Δ (prodF (f X) (f Y) xy) 24 → Pf Δ (plus (f X) (f Y) u) 24 →
      Pf Δ (plus xy u q) 24 → Pf Δ (number q) 24 → Pf Δ (rename f T) d) :
    Pf Γ T (d+9000) := by
  refine pad (pick (e:=d+6000) mulSize (A.mulAt nx ny) sm ?_) (by omega)
  intro m Δ f i xy nxy a
  refine pad (pick (e:=d+3000) addSize ((A.map i).sum (num i nx) (num i ny))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j u nu b
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine pad (pick (e:=d) addSize ((A.map h).sum (pad (num j nxy) (by decide)) (pad nu (by decide)))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m'' Ξ r k q nq c
  rw [Line.rename_comp]
  have a' := relMap (Force.comp j k) a
  have b' := relMap k b
  exact use (Force.comp h k) (xy:=r (g xy)) (u:=r u) (q:=q) a' b' c nq

private theorem total (A : Data Γ) (np : Pf Γ (number p) 24) (nq : Pf Γ (number q) 24)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {r c : Fin m}, Pf Δ (plus (f p) (f q) r) 24 → Pf Δ (successor r c) 24 →
      Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+6000) := by
  refine pad (pick (e:=d+3000) addSize (A.sum (pad np (by decide)) (pad nq (by decide))) sm ?_) (by omega)
  intro m Δ f i r nr a
  refine pad (pickSucc (e:=d) (A.map i) (pad nr (by decide))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j c nc b
  rw [Line.rename_comp]
  have a' := relMap j a
  exact use (Force.comp i j) (r:=g r) (c:=c) a' b (pad nc (by decide))

theorem rows (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy xy p u q r c : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 →
      Pf Δ (prodF (f Y) (f Y) yy) 24 → Pf Δ (prodF (f X) (f Y) xy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (plus (f X) (f Y) u) 24 → Pf Δ (plus xy u q) 24 →
      Pf Δ (plus p q r) 24 → Pf Δ (successor r c) 24 → Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+24000) := by
  refine squares (d:=d+15000) A nx ny sm ?_
  intro m Δ f i xx yy p a b p' np
  refine mixed (d:=d+6000) (A.map i) (num i nx) (num i ny) (by rw [depth_rename]; exact sm) ?_
  intro m' Θ g j xy u q v u' q' nq
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine total (d:=d) (A.map h) (num j np) nq (by rw [depth_rename]; exact sm) ?_
  intro m'' Ξ l k r c r' c' nc
  rw [Line.rename_comp]
  have jk := Force.comp j k
  have a' := Unpair.prodMap jk a
  have b' := Unpair.prodMap jk b
  have v' := Unpair.prodMap k v
  have w := Unpair.plusMap jk p'
  have t := Unpair.plusMap k u'
  have z := Unpair.plusMap k q'
  exact use (Force.comp h k) (xx:=l (g xx)) (yy:=l (g yy)) (xy:=l xy) (p:=l (g p))
    (u:=l u) (q:=l q) (r:=r) (c:=c) a' b' v' w t z r' c' nc

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedBound
section



/-! # Renaming the bounds in a strict comparison

The graph of a shifted expression ignores the new variable. Thus the
witness chosen for the positive difference in the comparison leaves all
of the expression's old arguments unchanged. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename Slots)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {n m : Nat} {B : SortContext sig}
open Item1IntrinsicQuantified (N)
open MatrixEval (shift)

theorem mapped (f : Fin n → Fin m) (s : Slots B [] n) (a : Arg B) :
    rename (upSlot f) (valueAt s.up 0 a) =
      valueAt (Search.Reflection.reindex s f).up 0 a := by
  rw [Search.Reflection.move]
  rfl

theorem mappedSize (f : Fin n → Fin m) (s : Slots B [] n) (a : Arg B) :
    depth (valueAt (Search.Reflection.reindex s f).up 0 a) = depth (valueAt s.up 0 a) := by
  rw [← mapped,depth_rename]

theorem shifted {n} (s : Slots B [] n) (w : Slots (N::B) [] n)
    (h : ∀ i, w.bound (.there i) = s.bound i) (z : Fin n) :
    (t : Arg B) → valueAt w z (shift t) = valueAt s z t
  | .bvar i => by
    change valueAt w z (.bvar (.there i)) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph,h]
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.zero .nil) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.succ (.cons (shift a) .nil)) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (andF (valueAt w.up 0 (shift a)) _) = ex (andF (valueAt s.up 0 a) _)
    rw [shifted s.up w.up (fun i => congrArg Fin.succ (h i))]
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.add (.cons (shift a) (.cons (shift b) .nil))) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (ex (andF (valueAt w.up.up 1 (shift a)) (andF (valueAt w.up.up 0 (shift b)) _))) =
      ex (ex (andF (valueAt s.up.up 1 a) (andF (valueAt s.up.up 0 b) _)))
    have u : ∀ i, w.up.up.bound (.there i) = s.up.up.bound i :=
      fun i => congrArg Fin.succ (congrArg Fin.succ (h i))
    rw [shifted s.up.up w.up.up u,shifted s.up.up w.up.up u]
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.mul (.cons (shift a) (.cons (shift b) .nil))) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (ex (andF (valueAt w.up.up 1 (shift a)) (andF (valueAt w.up.up 0 (shift b)) _))) =
      ex (ex (andF (valueAt s.up.up 1 a) (andF (valueAt s.up.up 0 b) _)))
    have u : ∀ i, w.up.up.bound (.there i) = s.up.up.bound i :=
      fun i => congrArg Fin.succ (congrArg Fin.succ (h i))
    rw [shifted s.up.up w.up.up u,shifted s.up.up w.up.up u]
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem formulaLt (s : Slots B [] n) (i : Variable B N) (a : Arg B) :
    SetArithmetic.formula ArithmeticPath.canonical s (RawEndpoint.lt (.bvar i) a) =
      ltGraph (s.bound i) (valueAt s.up 0 a) := by
  rw [ltExpr,ltGraph,Search.Reflection.move]
  apply congrArg (cmp (s.bound i))
  exact shifted _ _ (fun _ => rfl) _ a

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedNest
section


/-! # Reusing bounds of subexpressions

Opening a strict guard reveals the computed right endpoint, the
positive difference and their sum equation. All three operations on
expressions use this same elimination rule at the scanner's full depth. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_rename depth_ex depth_and)
open SetArithmetic (rename Slots)
open MP.Witness.Reach (Base)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a : Arg B}
  {x : Fin n}

variable {T : HF.Formula n}

theorem readLt (A : Base Γ) (lt : Pf Γ (ltGraph x (valueAt s.up 0 a)) d)
    (sm : depth (valueAt s.up 0 a) ≤ 12328) (st : depth T ≤ 12340)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {X : Fin m}, Pf Δ (number X) 512 → Pf Δ (.mem (f x) X) 0 →
      Pf Δ (valueAt (Search.Reflection.reindex s f) X a) 24 → Pf Δ (rename f T) e) :
    Pf Γ T (max d e + 67000) := by
  have sz := ltGraphSize x sm
  unfold ltGraph cmp at lt sz
  refine pad (takeOne (T:=T) (e:=e+66800) lt sz st ?_) (by omega)
  intro Δ i ni p
  rw [depth_ex,depth_and] at sz
  have st₁ : depth (rename Fin.succ T) ≤ 12340 := by rw [depth_rename]; exact st
  refine pad (takeOne (T:=rename Fin.succ T) (e:=e+66600) p (by omega) st₁ ?_) (by omega)
  intro Θ j t w
  have value : Pf Θ (valueAt (Search.Reflection.reindex s (Fin.succ ∘ Fin.succ)) 0 a) 24 := by
    rw [Search.Reflection.move] at w
    exact w
  rw [Line.rename_comp]
  have st₂ : depth (rename (Fin.succ ∘ Fin.succ) T) ≤ 12340 := by rw [depth_rename]; exact st
  have ss : depth (addS x.succ.succ 1 0) ≤ 12340 := by
    rw [depth_ex,depth_and] at sz
    omega
  unfold addS at t ss
  refine pad (takeTwo (T:=rename (Fin.succ ∘ Fin.succ) T) (e:=e+66300) t ss st₂ ?_) (by omega)
  intro Ξ k ex' r b
  rw [Line.rename_comp]
  let f := Prepared.shiftSlots (n+2) 2 ∘ (Fin.succ ∘ Fin.succ)
  refine pad (takeOne (T:=rename f T) (e:=e+66000) r (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact st) ?_) (by omega)
  intro Λ l ej v
  rw [Line.rename_comp]
  have u := Force.comp k l
  have j' := Force.comp j u
  have path := Force.comp i j'
  have C := (A.map path).facts
  have E := C.data.basis.env
  have e₁ : Pf Λ (.eq 2 x.succ.succ.succ.succ.succ) 24 := carry l ex'
  have nj := numMove (i:=4) (j:=0) E (Values.num j' ni) ej
  have plus' : Pf Λ (plus 2 1 3) 48 := Unpair.plusMap l b
  have t' := Difference.reverse (i:=0) (x:=2) (t:=1) (y:=3) C.data C.compare C.difference
    nj (pad v (by decide)) plus'
  have le := AddSeed.ap (E.mem e₁ (E.refl 3)) t'
  let R := HF.Formula.mem x.succ.succ.succ.succ.succ 3
  have out := use (Force.comp path (Force.addContext Λ R)) (X:=3)
    (extra R (pad (Unpair.plusNumber plus') (by decide))) (get List.mem_cons_self)
    (extra R (liftGraph u value))
  exact pad (out.inlineProof le) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedNest
