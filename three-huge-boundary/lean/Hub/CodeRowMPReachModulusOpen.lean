import Hub.CodeRowTrailProof
import Hub.CodeRowMPTagInjective
import Hub.CodeDecoderDifferenceInduction
import Hub.CodeRowMPReachSyntax
import Hub.CodeDecoderMonotoneRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulusOpen
section



/-! Open the compiled arithmetic graph of a modulus into numerical rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem useMod (addr : Pf Γ (address a i) 24) (first : Pf Γ (successor i s) 24)
    (prod : Pf Γ (prodF M s z) 3400) (last : Pf Γ (successor z D) 24)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (address a i) 0 → Mod Δ M i s z D → Pf Δ p d) :
    Pf Γ p (d+6000) := by
  let N := number i
  let X := address a i
  let F := successor i s
  let P := prodF M s z
  let L := successor z D
  let add := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X :: Γ) N)
    (Force.comp (Force.addContext (N :: X :: Γ) F)
      (Force.comp (Force.addContext (F :: N :: X :: Γ) P)
        (Force.addContext (P :: F :: N :: X :: Γ) L))))
  have t := body add (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨pad (get (d:=0) (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (by decide),
      get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩
  have y := ((t.inlineProof (extra P (extra F (extra N (extra X last))))).inlineProof
    (extra F (extra N (extra X prod)))).inlineProof (extra N (extra X first))
  have ni := addressNumber (Γ:=X :: Γ) (a:=a) (i:=i) (get List.mem_cons_self)
  exact pad ((y.inlineProof ni).inlineProof addr) (by omega)

private def successorAddress (a s : Fin n) :=
  ex (andF (address a.succ 0) (successor 0 s.succ))

private def rowAt (a M z : Fin n) :=
  ex (ex (andF (.eq 1 M.succ.succ)
    (andF (successorAddress a.succ.succ 0) (prodF 1 0 z.succ.succ))))

private theorem modShape (a M D : Fin n) :
    modulus a M D = ex (andF (rowAt a.succ M.succ 0) (successor 0 D.succ)) := rfl

private theorem aSize (a i : Fin n) : depth (address a i) = 175 := by
  rw [addressEq]
  simp only [Grow.midEq, litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  rfl

local macro "modPrice" : tactic =>
  `(tactic| (simp only [price, rowAt, successorAddress, depth_ex, depth_and, depth,
    aSize, Unpair.prodDepth, AddAdvance.succDepth]; decide))

theorem openModulus {Q : HF.Formula n} (A : Base Γ) (mark : Pf Γ (modulus a M D) 0)
    (size : depth Q ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i s z, Pf Δ (address (f a) i) 0 →
      Mod Δ (f M) i s z (f D) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+10000) := by
  rw [modShape] at mark
  refine pad (useSlot (p:=Q) (e:=d+8000) mark (by modPrice)
    (size.trans (by decide)) ?_) (by omega)
  intro Δ k hz
  have last := hz.right (by modPrice)
  have row := hz.left (by modPrice)
  refine pad (openTwo (T:=rename Fin.succ Q) (e:=d+7000) row (by modPrice)
    (by rw [depth_rename]; omega) ?_) (by omega)
  intro Θ j eq first pr
  rw [Line.rename_comp]
  have f := Force.comp k j
  have E := (A.map f).facts.data.basis.env
  have prod := rewriteMul (A.map f) (pad eq (by decide))
    (pad (E.refl 0) (by decide)) (pad (E.refl 2) (by decide)) pr
  refine pad (useSlot (e:=d+6000) first (by modPrice) (by rw [depth_rename]; omega) ?_) (by omega)
  intro Ω h r
  rw [Line.rename_comp]
  have g := Force.comp f h
  have final := Values.succMap (Force.comp j h) last
  have p := Unpair.prodMap h prod
  refine useMod (r.left (by modPrice)) (r.right (by modPrice)) p final ?_
  intro Φ o ha hm
  have b := body (Force.comp g o) 0 1 3 ha hm
  exact b

theorem smallDivides (a M v : Fin n) :
    depth (DecoderArithmetic.Path.divides a M v) ≤ 1000 := by
  simp only [DecoderArithmetic.Path.divides, DecoderArithmetic.Path.factor, shape, row, body,
    modShape, rowAt, successorAddress, depth_ex, depth_and, depth, aSize, Unpair.prodDepth,
    AddAdvance.numDepth, AddAdvance.succDepth]
  decide

/-- Rebuild the full divisibility test using the retained modulus and the new quotient. -/
theorem closeDiv (A : Base Γ) (h : Pf Γ (modulus a M D) 0)
    (r : Pf Γ (Div D v) (2^232+2^231+20000)) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^233) := by
  refine pad (divOpen (e:=2^227+160) r (smallDivides a M v) ?_) (by decide)
  intro m Δ f k x nx prod
  have t := carry k h
  rw [modulusMap] at t
  rw [divMap]
  exact finish (A.map k) t (pad nx (by decide)) (pad prod (by decide))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulusOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagDivisor
section



/-! # The report's bounded quotient at a marked point

The report writes D = q * modulus + 1. The reach proof records
modulus * q = v. When D is the successor of v, opening the modulus
reveals its positive last factor and so the old quotient fits below
the chosen search limit. Both directions retain the entire modulus
graph, with its original address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open AddSeed (Pf pad extra get)
open Values (fit room)
open MP.Witness.Reach.Pure (openModulus)

/-- The quotient is already fixed when the modulus is supplied. -/
def result (a M v q : Fin n) :=
  ex (andF (modulus a.succ M.succ 0) (prodF q.succ 0 v.succ))

def row (a M v L : Fin n) :=
  ex (andF (number 0) (andF (Probe.ltAt 0 L.succ) (result a.succ M.succ v.succ 0)))

theorem resultMap (f : Fin n → Fin m) (a M v q : Fin n) :
    rename f (result a M v q) = result (f a) (f M) (f v) (f q) := by
  rw [result,Line.rename_ex,Line.rename_and,modulusMap,Line.rename_prod]
  rfl

theorem rowMap (f : Fin n → Fin m) (a M v L : Fin n) :
    rename f (row a M v L) = row (f a) (f M) (f v) (f L) := by
  rw [row,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,
    Probe.ltAtMap,resultMap]
  rfl

theorem modulusSize (a M u : Fin n) : depth (modulus a M u) ≤ 500 := by
  have h := depth_rename (three a M u) (modulus 0 1 2)
  rw [modulusMap] at h
  exact h.le.trans (by decide +kernel)

theorem resultSize (a M v q : Fin n) : depth (result a M v q) ≤ 550 := by
  have s := modulusSize a.succ M.succ 0
  rw [result,depth_ex,depth_and,Unpair.prodDepth]
  omega

theorem rowSize (a M v L : Fin n) : depth (row a M v L) ≤ 600 := by
  have r := resultSize a.succ M.succ v.succ 0
  have l := Probe.ltSize 0 L.succ
  rw [row,depth_ex,depth_and,AddAdvance.numDepth,depth_and]
  omega

theorem give (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF q u v) (2^220)) : Pf Γ (result a M v q) (2^220+36) := by
  refine Deriv.exI u ?_ (fit ((resultSize ..).trans (by decide)))
  rw [Line.rename_and,modulusMap,Line.rename_prod]
  exact h.andI pr (fit (by
    rw [depth_and,Unpair.prodDepth]
    have t := modulusSize a M u
    change max (depth (modulus a M u)) _ + _ ≤ _
    omega))

private theorem within (A : Base Γ) (nq : Pf Γ (number q) 512)
    (nl : Pf Γ (number L) 512) (s : Pf Γ (.mem q L) (2^221)) :
    Pf Γ (Probe.ltAt q L) (2^222) := by
  let H := HF.Formula.mem q L
  have x := Probe.ltFrom (A.map (Force.addContext Γ H)).facts
    (extra H nq) (extra H nl) (get List.mem_cons_self)
  exact pad (x.inlineProof s) (by decide)

private theorem put (nq : Pf Γ (number q) 512) (s : Pf Γ (Probe.ltAt q L) (2^222))
    (eq : Pf Γ (result a M v q) (2^220+36)) :
    Pf Γ (row a M v L) (2^222+60) := by
  have k : Build Γ (row a M v L) AddSeed.K (2^222+60) := by
    apply Build.one (d:=2^222+48) q
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Probe.ltAtMap,resultMap]
    exact (done nq).and ((done s).and (done eq))
  exact k (fit ((rowSize ..).trans (by decide)))

/-- Extract the bounded witness from the actual modulus and product
certificates, with no choice of a new quotient. -/
theorem bounded (A : Base Γ) (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF u q v) 0) (nq : Pf Γ (number q) 512)
    (nd : Pf Γ (number D) 512) (nl : Pf Γ (number L) 512)
    (sv : Pf Γ (successor v D) 48) (dl : Pf Γ (.mem D L) 48) :
    Pf Γ (row a M v L) (2^223) := by
  refine pad (openModulus (Q:=row a M v L) (d:=2^222+60) A h
    ((rowSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j i s z _ mod
  rw [rowMap]
  have pp := Unpair.prodMap j pr
  have nm := MP.Ring.input pp
  have nz := Commutative.mulNumber (pad mod.product (by decide))
  have t := Values.carry j h
  rw [modulusMap] at t
  have b := A.map j
  have n := Values.num j nq
  have l := Values.num j nl
  obtain ⟨p,r⟩ := quotient b.facts nz nm n (Values.num j nd) l
    (pad mod.last (by decide)) (Values.succMap j sv) (Values.carry j dl) (pad pp (by decide))
  exact put n (within b n l r) (give t p)

/-- Dropping the additional quotient bound is sufficient in the other direction. -/
theorem restore (A : Base Γ) (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF q u v) 48) (nq : Pf Γ (number q) 24) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^227+160) :=
  MP.Witness.Reach.Pure.finish A h nq (pad (A.facts.mulAt pr) (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagDivisor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagRow
section


/-! # Reusing and recovering a reach witness in the strong decoder

The range of the bounded existential is the search limit, not the
table length. Opening it again needs no assumptions on the limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open Strong (Pf pad extra get carry room fit bind)
open MP.Witness.Reach (openMul)
open MP.Witness.Reach.Pure (divSize divMap)

structure Limit (Γ : List (HF.Formula n)) (v D L : Fin n) : Prop where
  bound : Pf Γ (number L) 512
  dividend : Pf Γ (number D) 512
  step : Pf Γ (successor v D) 48
  inside : Pf Γ (.mem D L) 48

theorem Limit.map (b : Limit Γ v D L) (i : Force.extend f Γ Δ) :
    Limit Δ (f v) (f D) (f L) := by
  have h := carry i b.step
  exact ⟨MP.Witness.Reach.num i b.bound, MP.Witness.Reach.num i b.dividend,
    h,carry i b.inside⟩

private theorem narrow (A : Base Γ) (b : Limit Γ v D L)
    (h : Pf Γ (modulus a M u) 24) (pr : Pf Γ (prodF u q v) 2000)
    (nq : Pf Γ (number q) 512) : Pf Γ (row a M v L) (2^224) := by
  let N := number L
  let Y := number D
  let S := successor v D
  let U := HF.Formula.mem D L
  let H := modulus a M u
  let P := prodF u q v
  let C := number q
  let j := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) Y)
    (Force.comp (Force.addContext (Y :: N :: Γ) S) (Force.addContext (S :: Y :: N :: Γ) U)))
  let G := U :: S :: Y :: N :: Γ
  let k := Force.comp (Force.addContext G H) (Force.comp (Force.addContext (H :: G) P)
    (Force.addContext (P :: H :: G) C))
  have proof := bounded (a:=a) (M:=M) (u:=u) (v:=v) (q:=q) (L:=L) (D:=D)
    (A.map (Force.comp j k))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have out := proof.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have wk : ∀ p ∈ Γ, p ∈ G := fun _ b => .tail _ (.tail _ (.tail _ (.tail _ b)))
  have raw := ((out.inlineProof (extra P (extra H (nq.weaken wk)))).inlineProof
    (extra H (pr.weaken wk))).inlineProof (h.weaken wk)
  have ret := ((raw.inlineProof (extra S (extra Y (extra N b.inside)))).inlineProof
    (extra Y (extra N b.step))).inlineProof (extra N b.dividend)
  exact pad (ret.inlineProof b.bound) (by decide)

theorem produce (A : Base Γ) (b : Limit Γ v D L)
    (h : Pf Γ (DecoderArithmetic.Path.divides a M v) d) :
    Pf Γ (row a M v L) (max d (2^224+147)+48) := by
  let c := DecoderArithmetic.Path.factor a.succ M.succ v.succ
  let g := c :: Γ.map (rename Fin.succ)
  have i := bind Γ c
  have t : Pf g c 0 := get List.mem_cons_self
  have hc := divSize a M v
  have s : price c ≤ Strong.K := by
    change depth (ex c) ≤ 1200 at hc
    rw [depth_ex] at hc
    exact fit (by omega)
  refine h.exE (p:=c) ?_ (Strong.room (hc.trans (by decide)))
    (Strong.room ((rowSize a M v L).trans (by decide)))
  rw [rowMap]
  let u := row a.succ M.succ v.succ L.succ
  refine openMul (p:=u) (x:=0) (a:=a.succ) (M:=M.succ) (v:=v.succ) (e:=2^224)
    (A.map i) (t.right s) ((rowSize ..).trans (by decide)) ?_
  intro m Δ f j m' eq p
  unfold u
  rw [rowMap]
  exact narrow ((A.map i).map j) ((b.map i).map j) eq p
    (pad (MP.Witness.Reach.num j (t.left s)) (by decide))

private theorem recover (A : Base Γ) (h : Pf Γ (modulus a M u) 24)
    (p : Pf Γ (prodF q u v) 24) (nq : Pf Γ (number q) 24) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^228) := by
  let H := modulus a M u
  let P := prodF q u v
  let N := number q
  let j := Force.comp (Force.addContext Γ H) (Force.comp (Force.addContext (H :: Γ) P)
    (Force.addContext (P :: H :: Γ) N))
  have ret := restore (a:=a) (M:=M) (u:=u) (q:=q) (v:=v) (A.map j)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have expanded := ret.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((expanded.inlineProof (extra P (extra H nq))).inlineProof (extra H p)).inlineProof h)
    (by decide)

theorem consume (A : Base Γ) (h : Pf Γ (row a M v L) d) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (max d (2^228+48)+48) := by
  let B := andF (Probe.ltAt 0 L.succ) (result a.succ M.succ v.succ 0)
  let C := andF (number 0) B
  let j := bind Γ C
  let G := C :: Γ.map (rename Fin.succ)
  have t : Pf G C 0 := get List.mem_cons_self
  have sz := rowSize a M v L
  have c : depth C ≤ 600 := by
    change depth (ex C) ≤ 600 at sz
    rw [depth_ex] at sz; omega
  have s := fit (c.trans (by decide))
  have s' : price B ≤ Strong.K := by
    rw [show C = andF (number 0) B from rfl,depth_and] at c
    exact fit (by omega)
  have y := (t.right s).right s'
  let U := andF (modulus a.succ.succ M.succ.succ 0) (prodF 1 0 v.succ.succ)
  have r := resultSize a.succ M.succ v.succ 0
  have l : price U ≤ Strong.K := by
    change depth (ex U) ≤ 550 at r
    rw [depth_ex] at r; exact fit (by omega)
  let g := bind G U
  have x : Pf (U :: G.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  refine h.exE (p:=C) ?_ (Strong.room (sz.trans (by decide))) (Strong.room ((divSize ..).trans (by decide)))
  rw [divMap]
  refine y.exE (p:=U) (e:=2^228) (q:=DecoderArithmetic.Path.divides a.succ M.succ v.succ) ?_ (Strong.room (r.trans (by decide))) (Strong.room ((divSize ..).trans (by decide)))
  rw [divMap]
  exact recover ((A.map j).map g) (x.left l) (x.right l) (MP.Witness.Reach.num g (t.left s))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagStage
section



/-! # Reading and writing a flag at a bounded decoder stage

Only two open arithmetic comparisons depend on the current register
assignment. The bound and the quotient binder are handled once for
the root, the scan point and every child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open Q5Bounds.Theory YesMetaZFC.Logic FirstOrder
open MatrixEval (P E)
open MatrixEval.RejectPath (flag)
open Trail (Stage Small)
open Item1SchemaChallenge (sig)
open Strong (Pf get pad bind)
open MP.Witness.Reach (sizes)
variable {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

def index (k : Nat) : E :=
  MatrixEval.Coding.pair (.lit 0) (MatrixEval.Coding.pair (.var k)
    (MatrixEval.Coding.pair (.lit 0) (.lit 0)))

def low (k : Nat) : P := .lt (index k) (.var 2)

open MatrixEval.Table (plus times one) in
def equality (k : Nat) : P :=
  .eq (.var 3) (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one)

def body (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) :=
  (t.push 11).view (Fin.cases 0 (Fin.succ ∘ ρ)) (equality k)

def below (L : Fin n) (P : HF.Formula (n+1)) :=
  ex (andF (number 0) (andF (Probe.ltAt 0 L.succ) P))

theorem shape (lim : t.Limit ρ L) (k : Nat) :
    t.view ρ (flag k) = andF (t.view ρ (low k)) (below L (body t ρ k)) := by
  have h : t.Limit (Fin.succ ∘ ρ) L.succ := by
    obtain ⟨i,a,rfl⟩ := lim
    exact ⟨i,a,rfl⟩
  let g := SetArithmetic.formula ArithmeticPath.canonical t.slots.bind
    (RawEndpoint.lt MatrixEval.Limited.top (MatrixEval.shift t.lim))
  let p := compiled (t.push 11).slots (t.push 11).lim (t.push 11).reg (equality k)
  change andF (t.view ρ (low k)) (rename ρ (ex (andF (number 0) (andF g p)))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
  have e : rename (Fin.cases 0 (Fin.succ ∘ ρ)) g = Probe.ltAt 0 L.succ := h.belowEq 0
  rw [e]
  rfl

theorem flagSize (a : Trail.Prepared t) (ρ : Fin m → Fin n) (k : Nat) :
    depth (t.view ρ (flag k)) ≤ 2^50 := by
  have y : Line.ScreenDepth.cost (flag k) = Line.ScreenDepth.cost (flag 5) := by rfl
  apply (a.bound ρ (flag k)).trans
  rw [y]
  decide +kernel

private theorem room {p : HF.Formula n} (h : depth p ≤ 2^50) : price p + 64 ≤ Strong.K := by
  unfold price Strong.K; omega

private theorem fit {p : HF.Formula n} (h : depth p ≤ 2^50) : price p ≤ Strong.K :=
  (Nat.le_add_right _ 64).trans (room h)

/-- Both conversions use exactly the same witness in the new binder. -/
theorem transport {P Q : HF.Formula (n+1)} (h : Pf Γ (below L P) d)
    (s : depth (below L P) ≤ 2^50) (u : depth (below L Q) ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Small Θ L.succ 0 48 → Pf Θ P 48 → Pf Θ Q e) :
    Pf Γ (below L Q) (max d (max 48 e+60)+48) := by
  let X := Probe.ltAt 0 L.succ
  let F := andF (number 0) (andF X P)
  have g : Pf (F :: Γ.map (rename Fin.succ)) F 0 := get List.mem_cons_self
  have cs : depth F ≤ 2^50 := by change depth (ex F) ≤ _ at s; rw [depth_ex] at s; omega
  have us := u
  unfold below at us
  rw [depth_ex] at us
  change depth (andF (number 0) (andF X Q)) + _ ≤ _ at us
  have t := g.right (fit cs)
  have a : price (andF X P) ≤ Strong.K := by
    unfold F at cs
    rw [depth_and] at cs
    exact fit (by omega)
  have r := t.left a
  have y := pad (g.left (fit cs)) (show 0+24 ≤ 48 by decide)
  have z := go (bind Γ F) ⟨y,r⟩ (t.right a)
  have c := r.andI z (fit (by rw [depth_and] at us; omega))
  have out := y.andI c (fit (by omega))
  exact h.exE (q:=below L Q) (pad (out.exFresh (fit u)) (by omega)) (room s) (room u)

private theorem bounds (g : Trail.Prepared t) (lim : t.Limit ρ L) (k : Nat) :
    depth (below L (body t ρ k)) ≤ 2^50 := by
  have h := flagSize g ρ k
  rw [shape lim,depth_and] at h
  omega

/-- Write the marked point in the report, including the actual register 11
assignment. Each comparison is an open deduction on its own input slots. -/
theorem forward (A : Base Γ) (b : Limit Γ v D L)
    (g : Trail.Prepared t) (lim : t.Limit ρ L)
    (mark : Pf Γ (DecoderArithmetic.Path.point a l M v) 512)
    (test : Pf Γ (DecoderArithmetic.Path.bound a l) 536 → Pf Γ (t.view ρ (low k)) d)
    (eqn : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Small Δ L.succ 0 48 → Pf Δ (result a.succ M.succ v.succ 0) 48 →
      Pf Δ (body t ρ k) d) :
    Pf Γ (t.view ρ (flag k)) (max d (2^224) + 400) := by
  have s := flagSize g ρ k
  rw [shape lim] at s ⊢
  have c := Strong.fit ((sizes a l M v).1.trans (by decide))
  have z := test (mark.left c)
  have h := produce A b (mark.right c)
  have w := transport (P:=result a.succ M.succ v.succ 0) (Q:=body t ρ k) (L:=L) h
    ((rowSize ..).trans (by decide)) (bounds g lim k) eqn
  exact pad (z.andI w (fit s)) (by omega)

/-- Read a flag in the opposite direction. The arithmetic proof may ignore
the extra bound on its quotient, since the path language has no such guard. -/
theorem backward (A : Base Γ)
    (g : Trail.Prepared t) (lim : t.Limit ρ L)
    (h : Pf Γ (t.view ρ (flag k)) 0)
    (test : Pf Γ (t.view ρ (low k)) 24 → Pf Γ (DecoderArithmetic.Path.bound a l) d)
    (eqn : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Small Δ L.succ 0 48 → Pf Δ (body t ρ k) 48 →
      Pf Δ (result a.succ M.succ v.succ 0) d) :
    Pf Γ (DecoderArithmetic.Path.point a l M v) (max d (2^228) + 400) := by
  have s := flagSize g ρ k
  rw [shape lim] at s h
  have z := test (h.left (fit s))
  have w := transport (P:=body t ρ k) (Q:=result a.succ M.succ v.succ 0)
    (L:=L) (h.right (fit s)) (bounds g lim k) ((rowSize ..).trans (by decide)) eqn
  have out := consume (a:=a) (M:=M) (v:=v) (L:=L) A w
  exact pad (z.andI out (Strong.fit ((sizes a l M v).1.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagParse
section




/-! # Reading a marked address from a bounded graph

The index has the shape J(0,J(a,J(0,0))). Open each pair in the order
of evaluation. Specialise the register at the middle pair, retaining
the three individual zero witnesses for the native address proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openPairShort openRegister openLiteral shiftPair)
open private Line.rename_pair Line.rename_num from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a : Fin n} {k : Nat}

private def zeroPair : E := .bin .pair (.lit 0) (.lit 0)
private def midPair (k : Nat) : E := .bin .pair (.var k) zeroPair

private theorem parseZeroPair (A : Base Γ)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top zeroPair)) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top zeroPair)) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i j, Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j (g z)) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^226+2^226) := by
  refine pad (openPairShort (a:=.lit 0) (b:=.lit 0) (d:=d+2^226) A h small ?_) (by omega)
  intro n' Δ g e i j base l r _
  have ni := openLiteral (A.map e) 0 (by decide) l
  have nj := openLiteral (A.map e) 0 (by decide) r
  let I := numeralF i 0
  let J := numeralF j 0
  let u := Force.comp (Force.addContext Δ I) (Force.addContext (I :: Δ) J)
  have c := body (Force.comp e u) i j (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra J (extra I base))
  exact pad ((c.inlineProof (extra I nj)).inlineProof ni) (by omega)

private theorem parseMidPair (A : Base Γ)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (midPair k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (midPair k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i j p, Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^226+2^226+2^226+2^226) := by
  obtain ⟨r,hr,va⟩ := reg
  refine openPairShort (a:=.var k) (b:=zeroPair) (d:=d+2^226+2^226+2^226) A h small ?_
  intro n' Δ g e u p pair left right bound
  have rr : wks ρ k = .bvar (.there r) := by rw [wks,hr]; rfl
  have slot : (Fin.cases (g z) (g ∘ f) : Fin (m+1) → Fin n') (s.bind.bound (.there r)) = g a :=
    congrArg g va
  have read := openRegister (A.map e) k (.there r) rr slot left
  have middle := shiftPair (A.map e) pair read
    (Order.AtRank.refl (k:=Strong.K) (by decide) (A.map e).eq p)
  let Q := pairF (g a) p (g z)
  let c := Force.addContext Δ Q
  have w : Pf (Q :: Δ) .bot (d+2^226+2^226) := by
    refine parseZeroPair ((A.map e).map c) (extra Q right) bound ?_
    intro n'' Θ b d' i j ni nj first
    have second := carry d' (get (p:=Q) (d:=0) List.mem_cons_self)
    rw [Line.rename_pair] at second
    exact body (Force.comp (Force.comp e c) d') i j (b p) ni nj first second
  exact pad (w.inlineProof middle) (by omega)

theorem parseIndexShort (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i j p t, Pf Δ (numeralF o 0) 0 → Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p t) 0 → Pf Δ (pairF o t (g z)) 0 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  obtain ⟨r,hr,va⟩ := reg
  refine pad (openPairShort (a:=.lit 0) (b:=midPair k)
    (d:=d+2^226+2^226+2^226+2^226+2^225) A h small ?_) (by omega)
  intro n' Δ g e o t outer left right bound
  have no := openLiteral (A.map e) 0 (by decide) left
  let Q := numeralF o 0
  let c := Force.addContext Δ Q
  have rr : wks (wks ρ) k = .bvar (.there (.there r)) := by rw [wks,wks,hr]; rfl
  have slot : (Fin.cases o (Fin.cases (g z) (g ∘ f)) : Fin (m+2) → Fin n')
      (s.bind.bind.bound (.there (.there r))) = g a := congrArg g va
  have w : Pf (Q :: Δ) .bot (d+2^226+2^226+2^226+2^226) := by
    refine parseMidPair ((A.map e).map c) ⟨_,rr,slot⟩ (extra Q right) bound ?_
    intro n'' Θ b d' i j p ni nj first middle
    have zero := carry d' (get (p:=Q) (d:=0) List.mem_cons_self)
    have last := carry d' (extra Q outer)
    rw [Line.rename_num] at zero
    rw [Line.rename_pair] at last
    exact body (Force.comp (Force.comp e c) d') (b o) i j p (b t) zero ni nj first middle last
  exact pad (w.inlineProof no) (by omega)

theorem parseIndex (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i j p t, Pf Δ (numeralF o 0) 0 → Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p t) 0 → Pf Δ (pairF o t (g z)) 0 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^232) := by
  exact pad (parseIndexShort A s f ρ reg h small body) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagParse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRun
section


/-! # Global search from the marked root and the row callback -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Hub.ClassCost
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

theorem tableMap (f : Fin n → Fin m) (L Z X l D M : Fin n) :
    f ∘ table L Z X l D M = table (f L) (f Z) (f X) (f l) (f D) (f M) := by
  funext b
  refine Fin.cases rfl (fun b => ?_) b
  refine Fin.cases rfl (fun b => ?_) b
  refine Fin.cases rfl (fun b => ?_) b
  exact congrFun (SetArithmetic.three_map f L Z X) b

/-- Only the marked-row deduction needs to be open under weakening. The
other witnesses live in the initial context. -/
def Follow (Γ : List (HF.Formula n)) (p : P) (L Z X l D M : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Fits Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

theorem every (t : Follow Γ p L Z X l D M d) :
    Fits Γ (path.view (table L Z X l D M) (.all 5 (.imp (flag 5) (MatrixEval.RejectPath.step p)))) (d+10) := by
  apply Stage.check (onPath L Z X l D M)
  rw [tableMap]
  apply Stage.arrow
  let a := Probe.ltAt 0 L.succ
  let b := mark L.succ Z.succ X.succ l.succ D.succ M.succ 0
  have g := Force.comp (Strong.bind Γ (number 0)) (Force.comp
    (Force.addContext _ a) (Force.addContext _ b))
  exact t g 0 ⟨get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self)⟩
    (get List.mem_cons_self)

theorem run (nz : Pf Γ (number Z) d) (nl : Pf Γ (number L) d)
    (sl : Small Γ L l d) (sd : Small Γ L D d) (sm : Small Γ L M d)
    (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d)
    (t : Follow Γ p L Z X l D M e)
    (bound : depth (Line.searchF (report p)) ≤ 2^245) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (max d e + 420) := by
  let w := P.both (.all 5 (.imp (flag 5) (MatrixEval.RejectPath.step p))) initialTest
  have a := Stage.both (every t) (matchRoot sr sb pair hit)
  have g := start L Z X
  have h := Stage.pick (j:=4) (p:=w) ((g.push l 2).push D 3) sm a
  have k := Stage.pick (j:=3) (p:=.ex 4 w) (g.push l 2) sd h
  have v := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 w)) g sl k
  have y := search nz nl v
  exact pad (y (by rw [depth_rename]; exact bound)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRun

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow
section




/-! # Following the path at every bounded index

An arbitrary index either agrees with the terminal node or has a
marked child. Transport the entire terminal test in the first case.
The second case uses the successor law of the given path. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Hub.ClassCost
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

theorem turnMap (g : Fin n → Fin m) (p : P) (L Z X l D M i : Fin n) :
    rename g (turn p L Z X l D M i) =
      turn p (g L) (g Z) (g X) (g l) (g D) (g M) (g i) := by
  have e : g ∘ Fin.cases i (table L Z X l D M) =
      Fin.cases (g i) (table (g L) (g Z) (g X) (g l) (g D) (g M)) := by
    rw [← tableMap]
    exact funext (Fin.cases rfl fun _ => rfl)
  rw [turn,Stage.view,Line.rename_comp,e]
  rfl

theorem turnDepth (a : Local p) (L Z X l D M i : Fin n) :
    depth (turn p L Z X l D M i) ≤ 2^50 :=
  a.step (u:=point) ((((Prepared.start.push 2).push 3).push 4).push 5) _

private theorem changeAt (E : Order.EqEnv Γ) {U : HF.Formula (m+1)}
    (u : depth U ≤ 2^50) (eq : Pf Γ (.eq i t) 0)
    (h : Pf Γ (rename (Fin.cases t f) U) d) :
    Pf Γ (rename (Fin.cases i f) U) (d+2^55) := by
  have r : Order.AtRank.Agree Strong.K Γ (Fin.cases t f) (Fin.cases i f) 5 := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · have a := Order.AtRank.refl (k:=Strong.K) (by decide) E (f j)
      exact ⟨pad a (by decide),pad a (by decide)⟩
  have k := Order.AtRank.congr E U (by unfold Strong.K; omega) _ _ r (by decide)
  exact pad (ap k h) (by omega)

private theorem split {q : HF.Formula n}
    (u : Pf (HF.Formula.eq i t :: Γ) q d)
    (v : Pf ((HF.Formula.eq i t).imp .bot :: Γ) q e)
    (b : depth q ≤ 2^50) : Pf Γ q (max d e+32) := by
  let p := HF.Formula.eq i t
  let s := q.imp .bot
  have k : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have l := ((extra p k).mp (u.weaken (Θ:=p :: s :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp l)
  apply bad.impI.classical.enlarge
  · simp only [s,p,price,depth,Strong.K]
    omega
  · omega

def Other (Γ : List (HF.Formula n)) (p : P) (L Z X l D M t : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Pf Δ ((HF.Formula.eq i (g t)).imp .bot) 0 →
    Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

theorem follow (E : Order.EqEnv Γ) (a : Local p)
    (endpoint : Fits Γ (turn p L Z X l D M t) d) (tail : Other Γ p L Z X l D M t e) :
    Follow Γ p L Z X l D M (max d e + 2^56) := by
  intro m Δ g j i h q _
  let s := HF.Formula.eq i (g t)
  let u := s.imp .bot
  have k := Force.addContext Δ u
  have neq := tail (Force.comp j k) i (h.map k) (extra u q) (get List.mem_cons_self)
  have eq := Strong.carry j (endpoint ((turnDepth a ..).trans (by decide)))
  rw [turnMap] at eq
  have b := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have c := b
  unfold turn Stage.view at eq c
  rw [depth_rename] at c
  have v := changeAt ((E.map j).push s) c (get (p:=s) List.mem_cons_self) (extra s eq)
  exact pad (split v neq b) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailTest
section


/-! # The search test from a path and the lifted arithmetic facts

D is the code in register 3, and w is the residue stored by the raw
path. Keeping them distinct allows the change of encoding D = S(w). -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Hub.ClassCost
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

def Recover (Γ : List (HF.Formula n)) (L Z X l D M w : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Pf Δ (DecoderArithmetic.Path.point i (g l) (g M) (g w)) d

def Descent (Γ : List (HF.Formula n)) (p : P) (L Z X l D M w : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i y, Small Δ (g L) i 0 →
    Pf Δ (number y) 0 → Pf Δ (MP.Witness.link i y) 0 →
    Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) 0 →
    Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

/-- Read a bounded flag, use the path at that very row, and hand the
link and the new mark to the child test in a common scope. -/
theorem other (E : Order.EqEnv Γ) (a : Local p)
    (path : Pf Γ (MP.Witness.Reach.step t l M w) 96)
    (read : Recover Γ L Z X l D M w d) (next : Descent Γ p L Z X l D M w e) :
    Other Γ p L Z X l D M t (d+e+1000) := by
  intro m Δ g j i h flag neq
  have a₁ := read j i h flag
  have a₂ := Strong.carry j path
  rw [MP.Witness.Reach.stepMap] at a₂
  let u := DecoderArithmetic.Path.point i (g l) (g M) (g w)
  let Q := turn p (g L) (g Z) (g X) (g l) (g D) (g M) i
  have b := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have ans : Pf (u :: Δ) Q (e+1000) := by
    refine nativeNext ((E.map j).push u) (extra u a₂) (pad (extra u h.num) (by decide))
      (get List.mem_cons_self) (extra u neq) ?_ ?_
    · unfold Q price K
      omega
    intro k Θ f r y n l w
    rw [turnMap]
    have x := next (Force.comp (Force.comp j (Force.addContext Δ u)) r) (f i) y
    exact x (h.map (Force.comp (Force.addContext Δ u) r)) n l w
  exact pad (ans.inlineProof a₁) (by omega)

/-- Instantiate the search with the same bound for the root, the path
parameters and all fields of the terminal line. Numerical and logical
facts all belong to the open context. -/
theorem test (E : Order.EqEnv Γ) (a : Local p)
    (nz : Pf Γ (number Z) d) (nl : Pf Γ (number L) d)
    (sl : Small Γ L l d) (sd : Small Γ L D d) (sm : Small Γ L M d)
    (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d)
    (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (tree : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (bad : Pf Γ (Probe.bad p L Z X l D M i h k v) d)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (read : Recover Γ L Z X l D M w d) (next : Descent Γ p L Z X l D M w d) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2*d+2^57) := by
  have z : Follow Γ p L Z X l D M (max (d+217) (d+d+1000)+2^56) := follow E a (terminal sh sk sv tree bad) (other E a path read next)
  exact pad (run nz nl sl sd sm sr sb pair hit z a.price) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailTest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportTag
section




/-! # Emitting badTag at the actual overflowing row

The two comparison witnesses are the slot for 31 and the actual
tag slot. The proof uses no properties of the other registers. -/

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

theorem emitted (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (nk : Pf Γ (number k) 512) (t : Pf Γ (numeralF x 31) 0)
    (h : Pf Γ (.mem x k) 48) : Pf Γ (tag k) (2^221) := by
  have E := A.data.basis.env
  have l : Pf Γ (lt32 x) 67000 := guardProof true A nx (fun _ => t)
  have r : Pf Γ (ltSucc k k) 67000 := guardProof false A nk (by simp)
  have lt := ltFrom A nx nk h
  have a : Build Γ (is31 x) AddSeed.K 38 := by
    apply Build.one (d:=26) x
    rw [Line.rename_and,Line.rename_num]
    exact (done t).and (done (E.refl x))
  have b : Build Γ (same k k) AddSeed.K 38 := by
    apply Build.one (d:=26) k
    exact (done (E.refl k)).and (done (E.refl k))
  have u : Build Γ (checkK x k) AddSeed.K (2^220+84) := by
    apply Build.one (d:=2^220+72) k
    rw [Line.rename_and,Line.rename_number,Line.rename_and,ltSuccMap,
      Line.rename_and,ltAtMap]
    exact (done nk).and ((done r).and (b.and (done lt)))
  have v : Build Γ (tag k) AddSeed.K (2^220+168) := by
    apply Build.one (d:=2^220+156) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,lt32Map,Line.rename_and]
    have a' (f : Fin (n+1) → Fin n) : rename f (is31 0) = is31 (f 0) := by
      rw [is31,Line.rename_ex,Line.rename_and,Line.rename_num]
      rfl
    have u' (f : Fin (n+1) → Fin n) :
        rename f (checkK 0 k.succ) = checkK (f 0) (f k.succ) := by
      rw [checkK,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,ltSuccMap,
        Line.rename_and,ltAtMap]
      rfl
    rw [a',u']
    exact (done nx).and ((done l).and (a.and u))
  have sm : depth (tag k) ≤ 4000 := by
    have q : depth (lt32 (0 : Fin (n+1))) ≤ 1000 := guardSize true _
    have s : depth (ltSucc (0 : Fin (n+2)) k.succ.succ) ≤ 1000 := by
      simp only [ltSucc,cmp,addS,depth_ex,depth_and,Unpair.plusDepth]
      exact of_decide_eq_true rfl
    have p := literalSize (0 : Fin (n+2))
    have t' := ltSize (1 : Fin (n+2)) 0
    simp only [tag,checkK,is31,same,depth_ex,depth_and,AddAdvance.numDepth,depth]
    change depth (ltAt (Fin.succ (0 : Fin (n+1))) 0) ≤ 200 at t'
    omega
  exact pad (v (fit sm)) (by decide)

theorem emitTag (A : Commutative.Facts Γ) (nk : Pf Γ (number k) 0)
    (t : Pf Γ (numeralF x 31) 0) (h : Pf Γ (.mem x k) 0) :
    Pf Γ (tag k) (2^222) := by
  let Q := number x
  have a := emitted (x:=x) (A.map (Force.addContext Γ Q))
    (get List.mem_cons_self) (pad (extra Q nk) (by decide)) (extra Q t)
    (pad (extra Q h) (by decide))
  exact pad (a.inlineProof (tagNumber A t)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportActual
section


/-! # The local rejection test under the registered row assumptions

Only arithmetic sentences and the seed are needed. There is no
region hypothesis in this eight-slot context. The test can be
emitted after arbitrary extensions of the marked trail. -/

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

open MP.Witness.Reach (Base)
open private Input.liftClosed from Hub.CodeRowInputBook

theorem actualBase : Base (premises MP.laws) := by
  have c (u) (hu : u ∈ NumberSetup.seed :: MP.laws) :
      Order.closed 8 u ∈ premises MP.laws := by
    apply List.mem_append_right
    change _ ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 8)
    exact List.mem_map_of_mem hu
  refine ⟨?_, c⟩
  have v := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro p hp
  change p ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at hp
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
  rw [Input.liftClosed]
  rcases List.mem_cons.mp j with rfl | j
  · exact c _ List.mem_cons_self
  exact c _ (.tail _ (.tail _ (.tail _ j)))

theorem actualTag : Pf (premises MP.laws) (tag 5) (2^222) := by
  have c (p) (hp : p ∈ facts) : p ∈ premises MP.laws := List.mem_append_left _ hp
  exact emitTag (x:=7) actualBase.facts
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))))))))
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ List.mem_cons_self))))))))))))
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))))

theorem localHit {g : Fin 8 → Fin n} (e : Force.extend g (premises MP.laws) Γ)
    (L Z l D M : Fin n) :
    Strong.Pf Γ (bad badTag L Z (g 0) l D M (g 3) (g 4) (g 5) (g 6)) (2^222) := by
  have a := carry e actualTag
  rw [tagMap] at a
  rw [badTagEq]
  exact a.enlarge (by decide) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportActual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportReduction
section


/-! # Reduction of the registered tag report to a marked-path search

The scanner needs the input and its root, a path to the specified
node, the three fields of that node and a local failure certificate.
The local certificate is uniform in the limit and in the path table.
In particular the scanner chooses those numbers after opening the
root and the path.
-/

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

open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open MP.Witness.Reach (Base)

structure LineData (Γ : List (HF.Formula n)) (X r r' i h k v : Fin n) : Prop where
  input : Pf Γ (number X) 0
  root : Pf Γ (number r) 0
  inputPair : Pf Γ (pairAt Line.requestRoot X r) 0
  matchRoot : Pf Γ (.eq r' r) 0
  node : Pf Γ (number i) 0
  path : Pf Γ (pairAt reach r' i) 0
  head : Pf Γ (number h) 0
  label : Pf Γ (number k) 0
  payload : Pf Γ (number v) 0
  fields : Pf Γ (Recognize.shape i h k v) 0

theorem actualLine : LineData (premises MP.laws) 0 1 2 3 4 5 6 := by
  have c (p) (hp : p ∈ facts) : Pf (premises MP.laws) p 0 := get (List.mem_append_left _ hp)
  constructor
  · exact c _ (List.mem_cons_self)
  · exact c _ (List.Mem.tail _ (List.mem_cons_self))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))

def Failure (p : P) (Γ : List (HF.Formula n)) (X i h k v : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
      Strong.Pf Δ (bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) d

def Scan (p : P) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n},
    Base Γ → LineData Γ X r r' i h k v →
    Failure p Γ X i h k v (2^222) →
    depth (Line.searchF (report p)) ≤ 2^245 →
    Strong.Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^245)

theorem fromScan (a : Scan badTag) : TagReport MP.laws := by
  refine a actualBase actualLine (fun j => localHit j) ?_
  exact (localTag.inReport.chain outer).search.mono.trans searchSmall

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportReduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressPair
section



/-! The numerical pair graph is functional. The same two arguments
choose the same half of a square interval. In that half, identify
the initial square and then the one or two successive sums. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad get extra)
open Source.Forcing.Arithmetic.Test (pairF)
open Unpair (before)
open Unpair.LeftProof (sameMul sameAdd moveSum)
open Tag.Shell (RowAt expose)
open private Line.rename_pair from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z w k l p q r s : Fin n}

private theorem mixed (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 24) (le : Pf Γ (before y x) 48) : Pf Γ (.eq z w) 250000 := by
  have t := Strict.strictWeak A.facts ny nx lt le
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have bad : Pf Γ .bot 70000 :=
    ((((no.allE x).allE x).mp t).mp t).enlarge (of_decide_eq_true rfl) (by decide)
  exact (extra ((HF.Formula.eq z w).imp .bot) bad).impI.classical.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem sameRow (A : Base Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w x y) :
    Pf Γ (.eq z w) 250000 := by
  have D := A.facts.data
  have C := A.facts.compare
  have E := D.basis.env
  have ls := L.square
  have rs := R.square
  have lm := L.middle
  have rm := R.middle
  cases L.part with
  | low x h t =>
    cases R.part with
    | low _ _ t' =>
      have e := sameMul D C (pad ls (by decide)) (pad rs (by decide))
      exact pad (sameAdd D C (moveSum E e t) t') (by decide)
    | high _ le _ => exact mixed A (Difference.guards rm).2 (Difference.guards lm).2 h le
  | high y le t =>
    cases R.part with
    | low _ h _ => exact mixed A (Difference.guards lm).2 (Difference.guards rm).2 h le
    | high _ _ t' =>
      have e := sameMul D C (pad ls (by decide)) (pad rs (by decide))
      have m := sameAdd D C (moveSum E e lm) rm
      let P := HF.Formula.eq q s
      have B := (A.map (Force.addContext Γ P)).facts
      have a : Pf (P :: Γ) P 17322 := get List.mem_cons_self
      have j := sameAdd B.data B.compare (moveSum B.data.basis.env a (extra P t)) (extra P t')
      exact pad (j.inlineProof m) (by decide)

theorem pairSame (A : Base Γ) (g : Pf Γ (pairF x y z) 0) (h : Pf Γ (pairF x y w) 0) :
    Pf Γ (.eq z w) 300000 := by
  have B : Tag.Numeric Γ := ⟨A.facts,Grow.laws A⟩
  refine pad (expose (x:=x) (y:=y) (z:=z) (u:=z) (v:=w) (d:=255100) B g ?_) (by decide)
  intro m Δ f a k p q l
  have t := Values.carry a h
  rw [Line.rename_pair] at t
  refine expose (x:=f x) (y:=f y) (z:=f w) (u:=f z) (v:=f w) (d:=250000) (B.map a) t ?_
  intro m' Δ' f' a' k' p' q' r
  exact sameRow ((A.map a).map a') (l.map a') r

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong
section



/-! Compare independent executions of the pair graph. Congruence
transports the output for coordinate recovery and the inputs for
functionality. -/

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

theorem pairChange (A : Base Γ) (e₁ : Pf Γ (.eq x i) d) (e₂ : Pf Γ (.eq y j) d)
    (e₃ : Pf Γ (.eq z w) d) (g : Pf Γ (pairF x y z) 48) :
    Pf Γ (pairF i j w) (d+5000) := by
  have E := A.facts.data.basis.env
  have h : AddAdvance.Agree Γ (three x y z) (three i j w) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad e₁ (by omega), E.symm e₁⟩
    · exact ⟨pad e₂ (by omega), E.symm e₂⟩
    exact ⟨pad e₃ (by omega), E.symm e₃⟩
  have a := AddAdvance.congrFull E (pairF 0 1 2) (by rw [Commutative.pairDepth]; decide) _ _ h (by omega)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at a
  exact pad (ap a g) (by omega)

theorem pairProject (A : Base Γ) (e₃ : Pf Γ (.eq z w) d)
    (g : Pf Γ (pairF x y z) 48) (h : Pf Γ (pairF i j w) 48)
    (u v : Fin n) (side : (u = x ∧ v = i) ∨ (u = y ∧ v = j)) :
    Pf Γ (.eq u v) (d+2^224+10000) := by
  have E := A.facts.data.basis.env
  have m := pairChange (d:=d+2) A (pad (E.refl x) (by omega))
    (pad (E.refl y) (by omega)) (pad e₃ (by omega)) g
  let P := pairF x y w
  let Q := pairF i j w
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q))
  have t := Tag.Shell.project (x:=x) (y:=y) (z:=w) (i:=i) (j:=j)
    ⟨B.facts,Grow.laws B⟩ (.tail _ List.mem_cons_self) List.mem_cons_self u v side
  exact pad ((t.inlineProof (extra P h)).inlineProof m) (by omega)

theorem pairFunctional (A : Base Γ) (e₁ : Pf Γ (.eq x i) d) (e₂ : Pf Γ (.eq y j) d)
    (g : Pf Γ (pairF x y z) 48) (h : Pf Γ (pairF i j w) 48) :
    Pf Γ (.eq z w) (d+400000) := by
  have E := A.facts.data.basis.env
  have m := pairChange (d:=d+2) A (pad e₁ (by omega))
    (pad e₂ (by omega)) (pad (E.refl z) (by omega)) g
  let P := pairF i j z
  let Q := pairF i j w
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q))
  have t := pairSame (x:=i) (y:=j) (z:=z) (w:=w) B
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((t.inlineProof (extra P h)).inlineProof m) (by omega)

theorem zeroUnique (A : Base Γ) (g : Pf Γ (numeralF x 0) 48)
    (h : Pf Γ (numeralF y 0) 48) : Pf Γ (.eq x y) 200 := by
  rw [numeralF] at g h
  have E := (A.facts.data.basis.env.push (empty x)).push (empty y)
  have t := E.emptyEq (x:=x) (y:=y) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((t.inlineProof (extra (empty x) h)).inlineProof g) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReport
section


/-! # The failed implication in a modus ponens report

A valid final comparison would make the right header G both J(s,C)
and J(i,J(7,J(B,A))). Pair projection therefore supplies the exact
implication parser on C, regardless of the two context indices s,i.
The failure survives any extension of the numerical context, including
the binders that introduce witnesses for the compiled comparison. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf ap get extra pad)
open DecoderArithmetic (Build done)
open Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_num
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {D c b a g s p q r i t z : Fin n}

theorem decode (D : Fin n) (body : Pf Γ (pairF b a p) d)
    (tag : Pf Γ (numeralF t 7) d) (node : Pf Γ (pairF t p c) d) :
    Pf Γ (readImp D c b a) (d+72) := by
  have cost := Strong.fit ((readDepth D c b a).trans (by decide))
  rw [Tag.readEq] at cost ⊢
  have h : Build Γ (tagged 7 c p) Strong.K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    have r := (done tag).and (done node)
    rw [Nat.max_self] at r
    exact r
  have k : Build Γ (Tag.binary 7 c b a) Strong.K (d+72) := by
    apply Build.one (d:=d+60) p
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
      Line.rename_num,Line.rename_pair]
    have r := (done (pad body (show d ≤ d+36 by omega))).and h
    rw [Nat.max_self] at r
    exact r
  exact k cost

private theorem identify (A : Base Γ) (hdr : AddSeed.Pf Γ (pairF s c g) 48)
    (eq : AddSeed.Pf Γ (.eq z g) 0) (test : AddSeed.Pf Γ (pairF i q z) 48)
    (node : AddSeed.Pf Γ (pairF t p q) 48) :
    Pf Γ (pairF t p c) (2^225) := by
  have eq' := Reach.Pure.pairProject A eq test hdr q c (.inr ⟨rfl,rfl⟩)
  have E := A.facts.data.basis.env
  have j := Reach.Pure.pairChange A (AddSeed.pad (E.refl t) (by decide))
    (AddSeed.pad (E.refl p) (by decide)) eq' node
  exact j.enlarge (by decide) (by decide)

/-- The arithmetic step may be used at the full rank of the report.
Cut the four inputs into the numerical context before applying projection. -/
theorem projectHeader (A : Base Γ) (hdr : Pf Γ (pairF s c g) d)
    (eq : Pf Γ (.eq z g) d) (test : Pf Γ (pairF i q z) d) (node : Pf Γ (pairF t p q) d) :
    Pf Γ (pairF t p c) (d+(d+(d+(d+2^225)))) := by
  let H := pairF s c g
  let E := HF.Formula.eq z g
  let T := pairF i q z
  let N := pairF t p q
  have f := Force.comp (Force.addContext Γ H) (Force.comp (Force.addContext (H :: Γ) E)
    (Force.comp (Force.addContext (E :: H :: Γ) T) (Force.addContext (T :: E :: H :: Γ) N)))
  have u := identify (s:=s) (c:=c) (g:=g) (z:=z) (i:=i) (q:=q) (t:=t) (p:=p) (A.map f)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact (((u.inlineProof (extra T (extra E (extra H node)))).inlineProof
    (extra E (extra H test))).inlineProof (extra H eq)).inlineProof hdr

structure Failure (Γ : List (HF.Formula n)) (g b a : Fin n) : Prop where
  deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i t p q z : Fin m,
    Pf Δ (.eq z (f g)) (2^226) → Pf Δ (pairF i q z) (2^226) →
    Pf Δ (numeralF t 7) (2^226) → Pf Δ (pairF t p q) (2^226) →
    Pf Δ (pairF (f b) (f a) p) (2^226) → Pf Δ .bot (2^229)

theorem Failure.map (F : Failure Γ g b a) (e : Force.extend f Γ Δ) :
    Failure Δ (f g) (f b) (f a) := ⟨fun j => F.deny (Force.comp e j)⟩

theorem fails (A : Base Γ) (hdr : Pf Γ (pairF s c g) 48)
    (no : Pf Γ ((readImp D c b a).imp .bot) 0) : Failure Γ g b a := by
  constructor
  intro m Δ f u i t p q z eq test tag node body
  have j := projectHeader (A.map u) (pad (pairMap u hdr) (by decide)) eq test node
  have v := decode (f D) (pad body (by decide)) (pad tag (by decide)) j
  have h := Strong.carry u no
  rw [Tag.readEq,rename,Tag.binary,Line.rename_ex,Line.rename_and,Line.rename_pair,
    tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair] at h
  rw [Tag.readEq] at v
  exact pad (ap h v) (by decide)

abbrev denied := (readImp (24 : Fin 27) 0 4 20).imp .bot :: allRows

theorem atLine : Failure denied 3 4 20 := by
  have a : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have i := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4) (into fourR 1))))
  have j := Force.addContext allRows ((readImp 24 0 4 20).imp .bot)
  exact fails (s:=1) (c:=0) (D:=24) (a.map (Force.comp i j))
    (extra _ (parts fourR 1).2.2) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReportHeader
section



/-! # Reconciling the two reads of a proof line

The row shape reads the header H. The header decoder independently
reads a pair J(i,A). Compare their parent nodes to recover J(i,A)=H.
This is the index and formula needed by the first positive comparison
of the badMP test. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf get pad)
open DecoderArithmetic (Build done)
open DecoderArithmetic.Values (carry num)
open Reach (Base)
open Reach.Pure (openTwo pairProject pairChange)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {h a t i u v z j b w : Fin n}

def index (h a : Fin n) := ex (andF (number 0) (pairF 0 a.succ h.succ))

theorem indexMap (f : Fin n → Fin m) (h a : Fin n) :
    rename f (index h a) = index (f h) (f a) := by
  rw [index,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem short (h a : Fin n) : depth (index h a) ≤ 2000 := by
  rw [index,depth_ex,depth_and,Tag.size,DecoderLookup.numberDepth]
  decide

private theorem recover (B : Base Γ) (n₁ : Pf Γ (number i) 24)
    (shape : Pf Γ (pairF h w t) 6000) (eq : Pf Γ (.eq z t) 24)
    (header : Pf Γ (pairF j b z) 48)
    (left : Pf Γ (.eq u i) 24) (right : Pf Γ (.eq v a) 48) (core : Pf Γ (pairF u v j) 48) :
    Pf Γ (index h a) (2^225) := by
  let p := pairF h w t
  have k := Force.addContext Γ p
  have e := pairProject (i:=h) (j:=w) (w:=t) (B.map k)
    (AddSeed.extra p eq) (AddSeed.extra p header) (get List.mem_cons_self) j h (.inl ⟨rfl,rfl⟩)
  have g := pairChange B (pad left (by decide)) (pad right (by decide)) (e.inlineProof shape) core
  refine pad (Deriv.exI (d:=max 24 (6000 + (24 + 2 ^ 224 + 10000) + 5000)+24) (p:=andF (number 0) (pairF 0 a.succ h.succ)) i ?_
    (DecoderArithmetic.Values.fit ((short h a).trans (by decide)))) (by decide)
  rw [Line.rename_and,Line.rename_number,Line.rename_pair]
  exact n₁.andI g (by rw [price,depth_and,DecoderLookup.numberDepth,Tag.size];decide)

private theorem fromHeader {Γ : List (HF.Formula 20)} (A : Base Γ)
    (shape : Pf Γ (pairF 9 0 14) 6000) (hd : Pf Γ (pairAt head 14 13) 0) :
    Pf Γ (index 9 13) (2^226) := by
  let p : HF.Formula 27 := andF (.eq 1 6) (andF (.eq 0 20) (pairF 1 0 3))
  let q : HF.Formula 25 := andF (ex (ex p)) (andF (.eq 0 3) (pairF 1 0 2))
  let l : HF.Formula 23 := andF (.eq 0 17) (ex (ex q))
  let r : HF.Formula 22 := andF (number 0) (ex l)
  change Pf Γ (ex (andF (number 0) (ex r))) 0 at hd
  refine pad (Rejection.Probe.read (T:=index 9 13) (e:=2^225+600) hd (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f ni d
  rw [indexMap]
  refine pad (Rejection.Probe.read (T:=index 10 14) (e:=2^225+500) d (by decide +kernel) (short ..) ?_) (by decide)
  intro Θ g _ h
  rw [indexMap]
  refine pad (Rejection.Probe.read (T:=index 11 15) (e:=2^225+400) h (by decide +kernel) (short ..) ?_) (by decide)
  intro Ψ k e h
  rw [indexMap]
  refine pad (openTwo (T:=index 12 16) (e:=2^225+200) h (by decide +kernel) (short ..) ?_) (by decide)
  intro Φ a inn _ y
  rw [indexMap]
  refine pad (openTwo (T:=index 14 18) (e:=2^225) inn (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω b eqi eqa t
  have m := Force.comp a b
  have v := Force.comp g (Force.comp k m)
  have u := Force.comp f v
  have S := carry u shape
  have R := carry b y
  rw [Line.rename_pair] at S R
  rw [indexMap]
  exact recover (i:=6) (w:=7) (t:=21) (z:=4) (j:=3) (b:=2) (u:=1) (v:=0)
    (A.map u) (num v ni) S (carry m e) R eqi eqa t

theorem header : Pf base (index 6 10) (2^227) := by
  have A : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have l : Pf base (Recognize.shape 11 6 5 4) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
  have h : Pf base (pairAt head 11 10) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))))
  let p : HF.Formula 22 := andF (.eq 1 10) (andF (.eq 0 9) (pairF 1 0 2))
  let q : HF.Formula 20 := andF (.eq 1 9) (andF (ex (ex p)) (pairF 1 0 2))
  change Pf base (ex (andF (.eq 0 12) (ex (ex q)))) 0 at l
  refine pad (Rejection.Probe.read (T:=index 6 10) (e:=2^226+200) l (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f eq w
  rw [indexMap]
  refine pad (openTwo (T:=index 7 11) (e:=2^226) w (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω i le _ t
  have k := Force.comp f i
  have H := carry k h
  rw [Children.renamePairAt] at H
  have B := A.map k
  have S := pairChange (x:=1) (y:=0) (z:=2) (i:=9) (j:=0) (w:=14) B le
    (pad (B.facts.data.basis.env.refl 0) (by decide)) (carry i eq) t
  rw [indexMap]
  exact fromHeader B (pad S (by decide)) H

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReportHeader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared
section




/-! # One marked-path search for both rejection tests

The scanner selects a limit after the path parameters have been
opened. When the path reaches the failing line, the local test can
use that limit for its own bounded witnesses. Only five slots need
to be in range at this interface, independently of the body of the
test. Further bounds for pair components follow from the pair graphs.
-/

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

open MP.Witness.Reach (Base)

structure Bounded (Γ : List (HF.Formula n)) (L X i h k v : Fin n) : Prop where
  nl : Pf Γ (number L) 0
  input : Pf Γ (.mem X L) 0
  node : Pf Γ (.mem i L) 0
  head : Pf Γ (.mem h L) 0
  label : Pf Γ (.mem k L) 0
  payload : Pf Γ (.mem v L) 0

theorem Bounded.map (a : Bounded Γ L X i h k v) (e : Force.extend f Γ Δ) :
    Bounded Δ (f L) (f X) (f i) (f h) (f k) (f v) :=
  ⟨Values.num e a.nl, carry e a.input, carry e a.node, carry e a.head,
    carry e a.label, carry e a.payload⟩

theorem LineData.map (a : LineData Γ X r s i h k v) (e : Force.extend f Γ Δ) :
    LineData Δ (f X) (f r) (f s) (f i) (f h) (f k) (f v) := by
  have rt := carry e a.inputPair
  have path := carry e a.path
  have sh := carry e a.fields
  rw [Children.renamePairAt] at rt path
  rw [renameShape] at sh
  exact ⟨Values.num e a.input,Values.num e a.root,rt,carry e a.matchRoot,
    Values.num e a.node,path,Values.num e a.head,Values.num e a.label,
    Values.num e a.payload,sh⟩

def BoundedFailure (p : P) (Γ : List (HF.Formula n)) (X i h k v : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M, Bounded Δ L (g X) (g i) (g h) (g k) (g v) →
      Strong.Pf Δ (bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) (2^239)

def Shared :=
  ∀ {p : P}, Trail.Local p → ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n},
    Base Γ → LineData Γ X r r' i h k v → BoundedFailure p Γ X i h k v →
    Strong.Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241)

theorem Shared.scan (a : Shared) {p : P} (hp : Trail.Local p) : Scan p := by
  intro n Γ X r r' i h k v B line fail _
  refine Strong.pad (a hp B line ?_) (by decide)
  intro m Δ g e L Z l D M _
  exact Strong.pad (fail e L Z l D M) (by decide)

theorem Shared.tags (a : Shared) : TagReport MP.laws :=
  fromScan (a.scan Trail.tagLocal)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSetup
section



/-! # One search invocation for the two local rejection tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Hub.ClassCost
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
variable {r' b : Fin n}

/-- All witnesses in a common context, after opening the two numerical
graphs and choosing the search limit. -/
structure Setup (Γ : List (HF.Formula n)) (L Z X l D M w r r' b i h k v : Fin n) : Prop where
  line : Probe.LineData Γ X r r' i h k v
  bound : Probe.Bounded Γ L X i h k v
  nz : AddSeed.Pf Γ (number Z) 0
  nl : AddSeed.Pf Γ (number l) 0
  nD : AddSeed.Pf Γ (number D) 0
  nw : AddSeed.Pf Γ (number w) 0
  nM : AddSeed.Pf Γ (number M) 0
  nb : AddSeed.Pf Γ (number b) 0
  step : AddSeed.Pf Γ (successor w D) 0
  small : AddSeed.Pf Γ (.mem D L) 0
  len : AddSeed.Pf Γ (.mem l L) 0
  multiple : AddSeed.Pf Γ (.mem M L) 0
  root : AddSeed.Pf Γ (.mem r L) 0
  belowB : AddSeed.Pf Γ (.mem b L) 0
  request : AddSeed.Pf Γ (pairF b r X) 0
  marked : Pf Γ (DecoderArithmetic.Path.point r l M w) 96
  path : Pf Γ (MP.Witness.Reach.step i l M w) 96

/-- The two lifted pairing tests, the lifted root flag, and the two
path transitions are the only bounded arithmetic premises of the search. -/
structure Inputs (Γ : List (HF.Formula n)) (p : P) (L Z X l D M w r b i h k v : Fin n) :
    Prop where
  pair : Pf Γ (origin pairTest L Z X l D M r b) (2^239)
  hit : Pf Γ (origin (flag 5) L Z X l D M r b) (2^239)
  tree : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^239)
  read : Recover Γ L Z X l D M w (2^239)
  next : Descent Γ p L Z X l D M w (2^237)

private theorem smallAt (A : Base Γ) (h : AddSeed.Pf Γ (number x) 0)
    (nL : AddSeed.Pf Γ (number L) 0) (b : AddSeed.Pf Γ (.mem x L) 0) :
    Small Γ L x (2^239) := by
  have k := Small.mkFrom A.facts (AddSeed.pad h (by decide))
    (AddSeed.pad nL (by decide)) (AddSeed.pad b (by decide))
  exact ⟨pad k.num (by decide),pad k.lt (by decide)⟩

theorem Setup.apply (s : Setup Γ L Z X l D M w r r' b i h k v)
    (A : Base Γ) (a : Local p) (localTest : Pf Γ (Probe.bad p L Z X l D M i h k v) (2^239))
    (u : Inputs Γ p L Z X l D M w r b i h k v) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^240+2^57) := by
  have t := s.bound.nl
  exact test A.eq a (s.nz.enlarge (by decide) (by decide))
    (t.enlarge (by decide) (by decide)) (smallAt A s.nl t s.len)
    (smallAt A s.nD t s.small) (smallAt A s.nM t s.multiple)
    (smallAt A s.line.root t s.root) (smallAt A s.nb t s.belowB) u.pair u.hit
    (smallAt A s.line.head t s.bound.head) (smallAt A s.line.label t s.bound.label)
    (smallAt A s.line.payload t s.bound.payload) u.tree localTest s.path u.read
    (fun j i y si ny h v => pad (u.next j i y si ny h v) (by decide))

def Obtain := ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n} {p : P},
  Base Γ → Probe.LineData Γ X r r' i h k v → Local p →
  (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M w b,
    Setup Δ L Z (g X) l D M w (g r) (g r') b (g i) (g h) (g k) (g v) →
    Pf Δ (rename (fun _ => g X) (Line.searchF (report p))) (2^240+2^57)) →
  Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241)

def Lifted := ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M w r r' b i h k v : Fin n}
    {p : P}, Base Γ → Local p → Setup Γ L Z X l D M w r r' b i h k v →
    Inputs Γ p L Z X l D M w r b i h k v

theorem shared (pick : Obtain) (lift : Lifted) : Probe.Shared := by
  intro p a n Γ X r r' i h k v A line fail
  refine pick A line a ?_
  intro m Δ g j L Z l D M w b s
  exact s.apply (A.map j) a (fail j L Z l D M s.bound) (lift (A.map j) a s)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSetup
