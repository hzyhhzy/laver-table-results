import Hub.CodeHistoryAgreementPaid
import Hub.CodeRowTrailProof
import Hub.CodeRowMPTagInjective
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeDecoderMonotoneRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEnter
section




/-! # From a marked native link to the search instruction

Each direct proof reads the flag in register 8. Substitution must
read register 10, and modus ponens can read 9 or 10. In every case
the selected field is equated to the child in the original path.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MatrixEval.RejectPath
open Strong (Pf pad)
open MP.Witness.Reach (Base)
variable {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M w : Fin n} {p : P}

theorem encodeDescent (a : Local p) (A : Base Γ) (t : Encoding Γ L Z X l D M w) :
    Descent Γ p L Z X l D M w (2^237) := by
  refine descent A a ?_ ?_
  · intro m Δ f j i y h k v row tags eq
    have B := A.map j
    have tree := t.tree j i h k v row.node row.nh row.nk row.nv row.shape
    have hit := t.direct j i h k v row.nv (retarget B.eq eq row.mark)
    refine pad (tree.enter a (Loaded.direct ?_ hit) (by decide)) (by decide)
    rcases tags with r | r
    · exact .inl (pad (Loaded.tagBefore B (by decide) r) (by decide))
    · exact .inr (pad (Loaded.tagBefore B (by decide) r) (by decide))
  · intro m Δ f j i y h k v row x z nx nz pair rule
    have B := A.map j
    have tree := t.tree j i h k v row.node row.nh row.nk row.nv row.shape
    have fork := t.fork j i h k v x z tree.value nx nz pair
    refine pad (tree.enter a (Loaded.nested fork.left fork.right fork.pair ?_)
      (by decide)) (by decide)
    rcases rule with ⟨tag,eq⟩ | ⟨tag,eq⟩
    · refine .inl ⟨?_,?_⟩
      · exact pad (Loaded.tagAfter (L:=f L) (Z:=f Z) (X:=f X) (l:=f l) (D:=f D)
          (M:=f M) (i:=i) (h:=h) (v:=v) (x:=x) (y:=z) B (by decide) tag) (by decide)
      rcases eq with left | right
      · exact .inl (t.left j i h k v x z nx (retarget B.eq left row.mark))
      · exact .inr (t.right j i h k v x z nz (retarget B.eq right row.mark))
    · refine .inr ⟨?_,t.right j i h k v x z nz (retarget B.eq eq row.mark)⟩
      exact pad (Loaded.tagAfter (L:=f L) (Z:=f Z) (X:=f X) (l:=f l) (D:=f D)
        (M:=f M) (i:=i) (h:=h) (v:=v) (x:=x) (y:=z) B (by decide) tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEnter

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailComparisons
section



/-! # The two positive pairing tests for the path search

The request root and the split payload use the same comparison.
The proof-tree header uses one additional inner pair. Each register
lookup is at the stage where the operands are actually read.
-/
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

open MP.Witness.Reach (Base marked pointMap)
open private changeAt from Hub.CodeRowMPReachModulusOpen
open Loaded (after pairRule)

variable {w y : Fin n}

open Source.Forcing.Arithmetic.Test (pairF)
open Q5Bounds.Frontend.SetProof.Row.Rejection.Flag (Register)
open Loaded (loaded)
variable {z t b r' : Fin n}

def single (c a b : Nat) : P :=
  .eq (.var c) (MatrixEval.Coding.pair (.var a) (.var b))

structure Comparisons : Prop where
  one {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig} {s : Stage B m}
      {f : Fin m → Fin n} {x y z : Fin n} {c a b : Nat} :
    Base Γ → Prepared s → Register s f c z → Register s f a x → Register s f b y →
    Pf Γ (number x) 0 → Pf Γ (number y) 0 → Pf Γ (number z) 0 →
    Pf Γ (pairF x y z) 0 → Pf Γ (s.view f (single c a b)) (2^232)
  two {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v t : Fin n} :
    Base Γ → Pf Γ (number i) 0 → Pf Γ (number h) 0 → Pf Γ (number k) 0 →
    Pf Γ (number v) 0 → Pf Γ (number t) 0 →
    Pf Γ (pairF k v t) 0 → Pf Γ (pairF h t i) 0 →
    Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^232)

private theorem ready : Prepared point :=
  (((Prepared.start.push 2).push 3).push 4).push 5

private theorem extraInput (L Z X l D M r b : Fin n) :
    Register root (Fin.cases b (Fin.cases r (table L Z X l D M))) 1 X := by
  have a : Register initial (three L Z X) 1 X := ⟨.there (.there .here),rfl,rfl⟩
  exact ((((a.push (u:=2) l (by decide)).push (u:=3) D (by decide)).push
    (u:=4) M (by decide)).push (u:=5) r (by decide)).push (u:=6) b (by decide)

theorem Comparisons.first (c : Comparisons) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h k v) :
    Pf Γ (origin pairTest L Z X l D M r b) (2^239) := by
  have u := c.one (a:=6) (b:=5) (x:=b) (y:=r) A (ready.push 6) (extraInput L Z X l D M r b)
    ⟨.here,rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    (s.nb.enlarge (by decide) le_rfl) (s.line.root.enlarge (by decide) le_rfl)
    (s.line.input.enlarge (by decide) le_rfl) (s.request.enlarge (by decide) le_rfl)
  exact pad u (by decide)

theorem Comparisons.payload (c : Comparisons) (A : Base Γ)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nv : Pf Γ (number v) (2^230))
    (pair : Pf Γ (pairF x y v) (2^226)) :
    Pf Γ (after pairRule L Z X l D M i h k v x y) (2^234) := by
  let P := number v
  let Q := pairF x y v
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  let f : Fin 12 → Fin n := Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))
  have g : Register Loaded.split f 8 v :=
    ⟨.there (.there .here),rfl,rfl⟩
  have a : Prepared loaded := ((ready.push 6).push 7).push 8
  have u := c.one (a:=9) (b:=10) (x:=x) (y:=y) (A.map j) ((a.push 9).push 10) g
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    (extra Q (extra P nx)) (extra Q (extra P ny)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((u.inlineProof (extra P pair)).inlineProof nv) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailComparisons

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOrder
section


/-! # The sum and product terms of the common polynomial bound

For either operation, use totality on the mixed arguments x,Y and
compare the two inputs in turn. Both resulting upper bounds are
summands of the same polynomial. Its last successor makes the
inequalities strict, even if one of the factors is zero.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad get ap extra)
open Values (carry num rel relMap)
open Unpair (before plusNumber)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (laws chain first)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)} {F : HF.Formula 3}
  {x y z X Y u v p q r c : Fin n}

def ArithmeticOp (F : HF.Formula 3) : Prop := F = symbols.add ∨ F = symbols.mul

namespace ArithmeticOp

private theorem size (law : ArithmeticOp F) : depth F ≤ 200 := by
  rcases law with rfl|rfl
  · exact Values.addSize
  exact Values.mulSize

private theorem total (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (Values.value F x y) 2868 := by
  rcases law with rfl|rfl
  · exact pad (A.facts.data.sum nx ny) (by decide)
  exact A.facts.data.mulAt nx ny

private theorem commute (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (rel F x y z) 24) : Pf Γ (rel F y x z) (2^220) := by
  have B := A.facts
  rcases law with rfl|rfl
  · exact Commutative.add B.data B.compare B.left B.addInd B.ind nx ny (pad h (by decide))
  exact Commutative.mul B.data B.compare B.left B.addInd B.ind nx ny (pad h (by decide))

private theorem one (law : ArithmeticOp F) (A : Base Γ)
    (lt : Pf Γ (.mem y Y) 0) (l : Pf Γ (rel F x y u) 24) (r : Pf Γ (rel F x Y v) 24) :
    Pf Γ (before u v) (2^19) := by
  have sm : Pf Γ (before y Y) 48 := pad (Unpair.left (q:=.eq y Y) lt
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  have J : DecoderArithmetic.Monotone.Ind Γ := laws A _ (.tail _ List.mem_cons_self)
  rcases law with rfl|rfl
  · exact DecoderArithmetic.Monotone.add A.facts J sm (pad l (by decide)) (pad r (by decide))
  exact DecoderArithmetic.Monotone.mul A.facts J sm (pad l (by decide)) (pad r (by decide))

private theorem two (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (nX : Pf Γ (number X) 512)
    (nY : Pf Γ (number Y) 512) (nv : Pf Γ (number v) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (l : Pf Γ (rel F x y z) 0) (r : Pf Γ (rel F X Y v) 24) :
    Pf Γ (before z v) (2^223) := by
  refine pad (Values.pick (p:=before z v) (e:=2^222+2^221+2^21) law.size (law.total A nx nY)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t nt j
  have B := A.map i
  have L := law.one B (carry i ly) (pad (relMap i l) (by decide)) j
  let P := rel F (f Y) (f x) t
  let Q := rel F (f Y) (f X) (f v)
  have first := law.commute B (num i nx) (num i nY) j
  have last := law.commute B (num i nX) (num i nY) (relMap i r)
  have ext := Force.comp (Force.addContext Δ P) (Force.addContext (P :: Δ) Q)
  have R := law.one (x:=f Y) (u:=t) (v:=f v) (B.map ext)
    (extra Q (extra P (carry i lx))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (chain B (pad nt (by decide)) (num i nv) L
    ((R.inlineProof (extra P last)).inlineProof first)) (by decide)

private theorem second (A : Base Γ) (g : Pf Γ (plus x y z) 24) :
    Pf Γ (before y z) (2^219+22150) := by
  have B := A.facts
  exact Commutative.secondSum B.data B.compare B.left B.addInd B.ind B.difference (pad g (by decide))

theorem below (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (nX : Pf Γ (number X) 512)
    (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (h : Pf Γ (rel F x y z) 0)
    (mul : Pf Γ (prodF X Y v) 24) (add : Pf Γ (plus X Y u) 24)
    (s : Pf Γ (plus v u q) 24) (t : Pf Γ (plus p q r) 24) (step : Pf Γ (successor r c) 24) :
    Pf Γ (.mem z c) (2^226) := by
  have nq : Pf Γ (number q) 512 := pad (plusNumber s) (by decide)
  have sm : Pf Γ (before z q) (2^224) := by
    rcases law with e|e <;> subst F
    · have nu : Pf Γ (number u) 512 := pad (plusNumber add) (by decide)
      have a := two (F:=symbols.add) (.inl rfl) A nx nX nY nu lx ly h add
      exact pad (chain A nu nq a (second A s)) (by decide)
    · have nv := Commutative.mulNumber mul
      have a := two (F:=symbols.mul) (.inr rfl) A nx nX nY nv lx ly h mul
      exact pad (chain A nv nq a (first A (pad s (by decide)))) (by decide)
  have u := chain A nq (pad (plusNumber t) (by decide)) sm (second A t)
  exact pad (ap (AddAdvance.successorTest (pad step (by decide)) z).2 u) (by decide)

end ArithmeticOp
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOp
section



/-! # A common polynomial guard for all three operations

The same eight witnesses bound a sum, a product, and a pair. For a
large conclusion use the polynomial witness rule with target falsum.
This keeps the original elimination independent of the graph depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get extra)
open Values (carry num)
open GraphKit (depth depth_rename depth_ex depth_and)
open SetArithmetic (rename Slots)
open MP.Witness.Reach (Base)
open Cap (mapped mappedSize liftGraph polynomial)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_pair Line.rename_comp Line.rename_prod Line.rename_plus
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a b : Arg B}
  {x y z X Y xx yy xy p q u r c : Fin n}

open MatrixEval (Op)
open MatrixEval.Limited (cap)
namespace Calc
def equation : Op → Fin n → Fin n → Fin n → HF.Formula n
  | .add => plus
  | .mul => prodF
  | .pair => pairF

end Calc

namespace Cap.Scan
open Calc (equation)
variable {T : HF.Formula n} {o : Op}

private theorem longRows (A : Values.Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 12340)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy xy p u q r c : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 →
      Pf Δ (prodF (f Y) (f Y) yy) 24 → Pf Δ (prodF (f X) (f Y) xy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (plus (f X) (f Y) u) 24 → Pf Δ (plus xy u q) 24 →
      Pf Δ (plus p q r) 24 → Pf Δ (successor r c) 24 → Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+24011) := by
  let N := T.imp .bot
  have i := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (d+1+24000) := by
    refine rows (d:=d+1) (A.map i) (extra N nx) (extra N ny) (of_decide_eq_true rfl) ?_
    intro m Δ f j xx yy xy p u q r c x₂ y₂ xy' p' u' q' r' c' nc
    have hit := use (Force.comp i j) x₂ y₂ xy' p' u' q' r' c' nc
    have deny := carry j no
    rw [show N = T.imp .bot from rfl,rename,rename] at deny
    exact AddSeed.ap deny hit
  apply bad.impI.classical.enlarge
  · simp only [price,N,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  · omega

private theorem inCap (A : Base Γ) (nx : Pf Γ (number x) 512)
    (h : Pf Γ (equation o x y z) 0)
    (nX : Pf Γ (number X) 512) (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (x₂ : Pf Γ (prodF X X xx) 24) (y₂ : Pf Γ (prodF Y Y yy) 24)
    (xy' : Pf Γ (prodF X Y xy) 24) (p' : Pf Γ (plus xx yy p) 24)
    (u' : Pf Γ (plus X Y u) 24) (q' : Pf Γ (plus xy u q) 24)
    (r' : Pf Γ (plus p q r) 24) (c' : Pf Γ (successor r c) 24) :
    Pf Γ (.mem z c) (2^227+24) := by
  cases o with
  | add => exact pad (ArithmeticOp.below (F:=symbols.add) (.inl rfl)
      A nx nX nY lx ly h xy' u' q' r' c') (by decide)
  | mul => exact pad (ArithmeticOp.below (F:=symbols.mul) (.inr rfl)
      A nx nX nY lx ly h xy' u' q' r' c') (by decide)
  | pair =>
    let list := [prodF X X xx, prodF Y Y yy, plus xx yy p, plus p q r, successor r c]
    have e : Force.extend id Γ (list ++ Γ) :=
      fun u hu => List.mem_append_right _ (Force.sameContext Γ u hu)
    have row (j : Fin 5) : Pf (list ++ Γ) (list.get j) 0 :=
      get (List.mem_append_left Γ (List.get_mem list j))
    have pair : Pf (list ++ Γ) (pairF x y z) 0 := h.weaken fun _ t => List.mem_append_right _ t
    have use := capPair (X:=X) (Y:=Y) (xx:=xx) (yy:=yy)
      (p:=p) (q:=q) (r:=r) (c:=c) (A.map e) pair
      (carry e lx) (carry e ly) (row 0) (row 1) (row 2) (row 3) (row 4)
    refine pad (use.supplyAll (e:=24) le_rfl ?_) (by omega)
    simp only [list,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨x₂,y₂,p',r',c',fun _ h => get h⟩

private theorem transfer {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (p : Pf Γ (equation o x y z) d) : Pf Δ (equation o (f x) (f y) (f z)) d := by
  have h := carry i p
  cases o <;> simp only [equation,Line.rename_pair,Line.rename_plus,Line.rename_prod] at h ⊢ <;>
    exact h

private theorem combined (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 0)
    (nX : Pf Γ (number X) 512) (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (g : Pf Γ (valueAt s X a) d) (h : Pf Γ (valueAt s Y b) d)
    (sm : depth (valueAt s.up 0 (cap a b)) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 (cap a b))) (d+2^228+24011) := by
  refine longRows (d:=d+2^228) A.facts.data nX nY (ltGraphSize z sm) ?_
  intro m Δ f j xx yy xy p u q r c x₂ y₂ xy' p' u' q' r' c' nc
  rw [ltGraphMap,mapped]
  have lt := inCap (A.map j) (num j nx) (transfer j eq) (num j nX) (num j nY)
    (carry j lx) (carry j ly) x₂ y₂ xy' p' u' q' r' c'
  have w := polynomial (liftGraph j g) (liftGraph j h) x₂ y₂ xy' p' u' q' r' c'
  exact pad (prepareGuard (A.facts.map j) w (num j nz) nc lt (by rw [mappedSize]; exact sm)) (by omega)

theorem nodeGuard (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 0)
    (l : Pf Γ (ltGraph x (valueAt s.up 0 a)) d) (r : Pf Γ (ltGraph y (valueAt s.up 0 b)) e)
    (sa : depth (valueAt s.up 0 a) ≤ 12328) (sb : depth (valueAt s.up 0 b) ≤ 12328)
    (sm : depth (valueAt s.up 0 (cap a b)) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 (cap a b))) (max (max d e) (2^228)+160000) := by
  let T := ltGraph z (valueAt s.up 0 (cap a b))
  have st : depth T ≤ 12340 := ltGraphSize z sm
  refine pad (readLt (e:=max e (2^228+24035)+67000) A l sa st ?_) (by omega)
  intro m Δ f i X nX lx a'
  have h := carry i r
  rw [ltGraphMap,mapped] at h
  refine pad (readLt (T:=rename f T) (e:=24+2^228+24011) (A.map i) h
    (by rw [mappedSize]; exact sb) (by rw [depth_rename]; exact st) ?_) (by omega)
  intro m' Θ g j Y nY ly b'
  have k := Force.comp i j
  have lx' : Pf Θ (.mem (g (f x)) (g X)) 0 := carry j lx
  unfold T
  rw [Line.rename_comp,ltGraphMap,mapped]
  exact combined (A.map k) (num k nx) (num k nz) (transfer k eq) (num j nX) nY
    lx' ly (liftGraph j a') b' (by rw [mappedSize]; exact sm)

end Cap.Scan
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedArithOp
section


/-! # Reading and writing the bounded addition and product tests

Both tests introduce an output slot and two input slots. Recover the
three equations before transporting the underlying arithmetic relation.
This treats repeated inputs and aliased outputs in exactly the same way.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf ap pad)
open Values (carry fit)
open SetArithmetic (rename three Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MP.Witness.Reach.Pure (openTwo)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval.Limited (operation)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus Line.rename_comp
  from Hub.ClassCost
open private Unpair.prodDepth Unpair.plusDepth from Hub.CodeAddSeedMul
variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {P : HF.Formula 3} {x y z : Fin n}

private def ternary (P : HF.Formula 3) (x y z : Fin n) :=
  ex (andF (ex (ex (andF (.eq 1 x.succ.succ.succ)
    (andF (.eq 0 y.succ.succ.succ) (rename (three 1 0 2) P))))) (.eq 0 z.succ))

private theorem ternaryMap (f : Fin n → Fin m) (P : HF.Formula 3) (x y z : Fin n) :
    rename f (ternary P x y z) = ternary P (f x) (f y) (f z) := by
  rw [ternary,Line.rename_ex,Line.rename_and,Line.rename_ex,Line.rename_ex,Line.rename_and,
    Line.rename_and,Line.rename_comp,SetArithmetic.three_map]
  rfl

private theorem ternarySize (P : HF.Formula 3) (hp : depth P ≤ 130) (x y z : Fin n) :
    depth (ternary P x y z) ≤ 200 := by
  simp only [ternary,depth_ex,depth_and,depth,depth_rename]
  omega

private theorem ternaryFrom (A : Commutative.Facts Γ) (hp : depth P ≤ 130)
    (h : Pf Γ (rename (three x y z) P) 0) : Pf Γ (ternary P x y z) (2^222) := by
  have E := A.data.basis.env
  have b : Build Γ (ternary P x y z) AddSeed.K 132 := by
    apply Build.one (d:=120) z
    rw [Line.rename_and,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      Line.rename_comp,SetArithmetic.three_map]
    apply Build.and (d:=96) (e:=2) _ (done (E.refl z))
    apply Build.two (d:=72) x y
    rw [Line.rename_and,Line.rename_and,Line.rename_comp P,SetArithmetic.three_map]
    exact (done (E.refl x)).and ((done (E.refl y)).and (done (pad h (by decide : 0 ≤ 24))))
  exact pad (b (fit ((ternarySize P hp ..).trans (by decide)))) (by decide)

private theorem ternaryTo (A : Commutative.Facts Γ) (hp : depth P ≤ 130)
    (h : Pf Γ (ternary P x y z) 0) : Pf Γ (rename (three x y z) P) (2^222) := by
  have s := ternarySize P hp x y z
  unfold ternary at h s
  refine pad (read (T:=rename (three x y z) P) (e:=3500) h (s.trans (by decide))
    (by rw [depth_rename];omega) ?_) (by decide)
  intro Δ f u v
  rw [depth_ex,depth_and] at s
  refine pad (openTwo (T:=rename Fin.succ (rename (three x y z) P)) (e:=3000) u
    (by omega) (by rw [depth_rename,depth_rename];omega) ?_) (by decide)
  intro Θ g l r t
  have E := (A.map (Force.comp f g)).data.basis.env
  have a : Pf Θ (.eq 2 z.succ.succ.succ) 24 := carry g v
  have b : AddAdvance.Agree Θ (three 1 0 2) (three x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ) 60 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
    · exact ⟨pad r (by decide),pad (E.symm r) (by decide)⟩
    exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  have c := AddAdvance.congrFull E P (by omega) _ _ b (by decide)
  rw [Line.rename_comp,Line.rename_comp,SetArithmetic.three_map]
  exact pad (ap c t) (by omega)

def addOp (x y z : Fin n) := ternary (plus 0 1 2) x y z

theorem addOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (addOp x y z) = addOp (f x) (f y) (f z) :=
  ternaryMap f _ x y z

theorem addOpSize (x y z : Fin n) : depth (addOp x y z) ≤ 200 :=
  ternarySize (plus 0 1 2) (by rw [Unpair.plusDepth];decide) x y z

theorem operationAdd (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula ArithmeticPath.canonical s
      (operation (.bvar i) (.bvar j) (.bvar k) .add) =
    addOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,MatrixEval.Limited.plus,varGraph,
    SetArithmetic.graph,varGraph,varGraph,addOp,ternary,Line.rename_plus]
  rfl

theorem addOpFrom (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (plus x y z) 0) : Pf Γ (addOp x y z) (2^222) := by
  apply ternaryFrom A (by rw [Unpair.plusDepth];decide)
  rw [Line.rename_plus]
  exact h

theorem addOpTo (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (addOp x y z) 0) : Pf Γ (plus x y z) (2^222) := by
  have w := ternaryTo A (P:=plus 0 1 2) (by rw [Unpair.plusDepth];decide) h
  rw [Line.rename_plus] at w
  exact w

def mulOp (x y z : Fin n) := ternary (prodF 0 1 2) x y z

theorem mulOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (mulOp x y z) = mulOp (f x) (f y) (f z) :=
  ternaryMap f _ x y z

theorem mulOpSize (x y z : Fin n) : depth (mulOp x y z) ≤ 200 :=
  ternarySize (prodF 0 1 2) (by rw [Unpair.prodDepth];decide) x y z

theorem operationMul (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula ArithmeticPath.canonical s
      (operation (.bvar i) (.bvar j) (.bvar k) .mul) =
    mulOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,MatrixEval.Limited.times,varGraph,
    SetArithmetic.graph,varGraph,varGraph,mulOp,ternary,Line.rename_prod]
  rfl

theorem mulOpFrom (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (prodF x y z) 0) : Pf Γ (mulOp x y z) (2^222) := by
  apply ternaryFrom A (by rw [Unpair.prodDepth];decide)
  rw [Line.rename_prod]
  exact h

theorem mulOpTo (A : Commutative.Facts Γ)
    (_nx : Pf Γ (number x) 512) (_ny : Pf Γ (number y) 512)
    (h : Pf Γ (mulOp x y z) 0) : Pf Γ (prodF x y z) (2^222) := by
  have w := ternaryTo A (P:=prodF 0 1 2) (by rw [Unpair.prodDepth];decide) h
  rw [Line.rename_prod] at w
  exact w

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedArithOp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphPair
section




/-! # Binary expressions inside a bounded comparison

The parent graph introduces x, then y, below their own bounds.
Both saved judgments may be used again to certify the output bound
because extending the slot map preserves every earlier expression.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

open MatrixEval.Limited (operation)

/- Both bounded evaluators use the same binary operation. Evaluate at the
scanner's depth allowance and narrow the output using the given bound. -/
structure ScanValue (Γ : List (HF.Formula n)) (s : Slots B [] m)
    (f : Fin m → Fin n) (ρ : Nat → Arg B) (a : E) (x : Fin n) (d : Nat) : Prop where
  num : AddSeed.Pf Γ (number x) 512
  size : depth (Calc.ceiling s f (bound ρ a)) ≤ 12328
  guard : AddSeed.Pf Γ (ltGraph x (Calc.ceiling s f (bound ρ a))) d
  body : Fits Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top a)) d

theorem ScanValue.small (v : Value Γ s f ρ a x d) (h : d ≤ e) : ScanValue Γ s f ρ a x e :=
  ⟨v.num,v.size.trans (by decide),AddSeed.pad v.guard h,v.body.pad h⟩

theorem ScanValue.into {p : MatrixEval.Limited.Form (N::B)} (v : ScanValue Γ s f ρ a x d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt (bound ρ a) ((graph (wks ρ) top a).conj p)))
      (max 512 (max d (max d e + 24)+24)+36) :=
  Calc.introBound v.num v.guard (v.body.and h)

private theorem ScanValue.hyp (v : ScanValue Γ s f ρ a x d) (p : HF.Formula n) :
    ScanValue (p :: Γ) s f ρ a x d :=
  ⟨extra p v.num,v.size,extra p v.guard,fun h => Strong.extra p (v.body h)⟩

private theorem ScanValue.forget {k : Nat} {p : HF.Formula n} (v : ScanValue (p :: Γ) s f ρ a x d)
    (nx : Pf Γ (number x) 512) (t : Pf Γ p e) (cost : e+d ≤ k) :
    ScanValue Γ s f ρ a x k :=
  ⟨nx,v.size,pad (v.guard.inlineProof t) cost,
    fun h => Strong.pad ((v.body h).inlineProof (t.enlarge (by decide) le_rfl)) cost⟩

private theorem scanBody (o : Op) (A : Base Γ) (p : Pf Γ (equation o x y z) 0)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin o a b)))
      (max (max d e) (2^222)+168) := by
  have op : Fits Γ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases z f)))
      (operation prev top (shift (shift top)) o)) (2^222) := by
    unfold test
    change Fits Γ (rename _ (SetArithmetic.formula S s.bind.bind.bind
      (operation (.bvar (.there .here)) (.bvar .here)
        (.bvar (.there (.there .here))) o))) _
    cases o with
    | add =>
      rw [operationAdd,addOpMap]
      exact Trail.done ((addOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
    | mul =>
      rw [operationMul,mulOpMap]
      exact Trail.done ((mulOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
    | pair =>
      rw [operationPair,pairOpMap]
      exact Trail.done ((pairOpFrom A.facts l.num r.num p).enlarge (by decide) le_rfl)
  rw [MatrixEval.Limited.graph]
  exact (l.into (r.into op)).pad (by omega)

theorem ScanValue.binary (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (equation o x y z) 0)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 12328) :
    ScanValue Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160000) := by
  refine ⟨nz,sm,?_,(scanBody o A p l r).pad (by omega)⟩
  have lg := l.guard
  have rg := r.guard
  have sl := l.size
  have sr := r.size
  rw [slide,ignore] at lg sl
  rw [slide,ignore,slide,ignore] at rg sr
  exact Cap.Scan.nodeGuard (s:=Search.Reflection.reindex s f) (a:=bound ρ a) (b:=bound ρ b)
    A l.num nz p lg rg sl sr sm

/-- Discharge a stored equation by cutting it into the binary rule. -/
theorem ScanValue.fromRow (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512)
    (eq : Pf Γ (equation o x y z) 48)
    (l : ScanValue Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : ScanValue Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 12328) :
    ScanValue Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160048) := by
  let p := equation o x y z
  have h := ScanValue.binary o (A.map (Force.addContext Γ p)) (extra p nz)
    (get List.mem_cons_self) (l.hyp p) (r.hyp p) sm
  exact h.forget nz eq (by omega)

theorem binaryBody (o : Op) (A : Base Γ) (p : Pf Γ (equation o x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin o a b)))
      (max (max d e) (2^222)+168) := by
  exact scanBody o A p (ScanValue.small l le_rfl) (ScanValue.small r le_rfl)

theorem Value.binary (o : Op) (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (equation o x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin o a b) z (max (max d e) (2^228)+160000) := by
  have v := ScanValue.binary o A nz p (ScanValue.small l le_rfl) (ScanValue.small r le_rfl)
    (sm.trans (by decide))
  exact ⟨nz,sm,v.guard,v.body⟩

theorem pairBody (A : Base Γ) (pair : Pf Γ (pairF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e) :
    Fits Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b)))
      (max (max d e) (2^222)+168) :=
  binaryBody .pair A pair l r

theorem Value.pair (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (pairF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .pair a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .pair A nz p l r sm

theorem Value.add (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (plus x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .add a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .add A nz p l r sm

theorem Value.mul (A : Base Γ) (nz : Pf Γ (number z) 512) (p : Pf Γ (prodF x y z) 0)
    (l : Value Γ s.bind (Fin.cases z f) (wks ρ) a x d)
    (r : Value Γ s.bind.bind (Fin.cases x (Fin.cases z f)) (wks (wks ρ)) b y e)
    (sm : depth (ceiling s f (cap (bound ρ a) (bound ρ b))) ≤ 1800) :
    Value Γ s f ρ (.bin .mul a b) z (max (max d e) (2^228)+160000) :=
  Value.binary .mul A nz p l r sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCompare
section



/-! # Register reads and comparison of two graph outputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

private theorem testBvar (i j : Variable B N) :
    test s f (.equal (.bvar i) (.bvar j)) = same (f (s.bound i)) (f (s.bound j)) := by
  rw [test,SetArithmetic.formula,varGraph,varGraph]
  rfl

private theorem sameRead (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (same x y) 84 := by
  have u : Strong.Pf Γ (.eq x x) 2 := (E.refl x).enlarge (by decide) le_rfl
  have v : Strong.Pf Γ (.eq x y) 48 := eq.enlarge (by decide) le_rfl
  exact Trail.Fits.some x (d:=72) ((Trail.done u).and (Trail.done v))

theorem Value.register (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (e : f (s.bound i) = x) (nx : Pf Γ (number x) 512) :
    Value Γ s f ρ (.var j) x 67000 := by
  subst x
  have t : ceiling s f (bound ρ (.var j)) = suc (f (s.bound i)).succ 0 := by
    rw [ceiling,bound,h,valueAt,sucGraph]
    rfl
  refine ⟨nx,?_,?_,?_⟩
  · rw [t]; exact of_decide_eq_true rfl
  · rw [t,ltGraph,sucMap]
    exact guardProof false A.facts nx (by intro u; cases u)
  · rw [test,MatrixEval.Limited.graph,wks,h]
    change Fits Γ (test s.bind (Fin.cases (f (s.bound i)) f)
      (.equal (.bvar (.there i)) (.bvar .here))) _
    rw [testBvar]
    have E := A.facts.data.basis.env
    exact (sameRead E (pad (E.refl (f (s.bound i))) (by decide))).pad (by decide)

theorem Value.equal (l : Value Γ s f ρ a x d)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b false))
      (max 512 (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,testBvar]
    exact sameRead E eq
  exact (l.into (r.into t)).pad (by omega)

theorem Value.eqVar (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (e : f (s.bound i) = x) (nx : Pf Γ (number x) 512)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b x d) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ (.var j) b false))
      (max 67000 d+168) := by
  have E := A.facts.data.basis.env
  exact ((Value.register A j i h e nx).equal r E (pad (E.refl x) (by decide))).pad (by omega)

theorem Value.less (l : Value Γ s f ρ a x d)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (A : Base Γ) (lt : Pf Γ (.mem x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b true))
      (max (2^220) (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (RawEndpoint.lt prev top)) (2^220) := by
    rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,ltAtMap]
    exact Trail.done ((ltFrom A.facts l.num r.num lt).enlarge (by decide) le_rfl)
  exact (l.into (r.into t)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTree
section



/-! # Replaying a tree of already parsed arithmetic equations

A leaf reads a register or a small literal. A node uses the arithmetic equation on
its two child values. The trace can be shifted under any later
operand binder, since all its register reads are bound variables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift P Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost

variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat}

/-- The graph of an individual operation or any literal up to 31 has
depth below 600. This leaves room for all 24 layers in the encoded
Collection sentence, including the address and the modulus test. -/
private theorem succTreeBudget : depth ArithmeticPath.canonical.succ ≤ 600 := by decide +kernel
private theorem mulTreeBudget : depth ArithmeticPath.canonical.mul ≤ 600 := by decide +kernel
private theorem addTreeBudget : depth ArithmeticPath.canonical.add ≤ 600 := by decide +kernel

private theorem pairTreeBudget {n} (p q : HF.Formula (n+2)) (u : HF.Formula 3)
    (ρ : Fin 3 → Fin (n+2)) (l : depth p ≤ 600+d) (r : depth q ≤ 600+e)
    (c : depth u ≤ 600) :
    depth (ex (ex (andF p (andF q (SetArithmetic.rename ρ u))))) ≤ 600+(max d e+12) := by
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  omega

private def FitsGraph (a : Arg B) (j : Nat) : Prop :=
  ∀ ⦃m : Nat⦄ (s : Slots B [] m) (x : Fin m),
    depth (SetArithmetic.graph ArithmeticPath.canonical s x a) ≤ 600 + j

private theorem FitsGraph.prod {a b : Arg B} (l : FitsGraph a d) (r : FitsGraph b e) :
    FitsGraph (MatrixEval.Limited.times a b) (max d e + 12) := by
  intro m s x
  rw [MatrixEval.Limited.times,SetArithmetic.graph]
  exact pairTreeBudget _ _ _ _ (l s.up.up 1) (r s.up.up 0) mulTreeBudget

private theorem FitsGraph.sum {a b : Arg B} (l : FitsGraph a d) (r : FitsGraph b e) :
    FitsGraph (MatrixEval.Limited.plus a b) (max d e + 12) := by
  intro m s x
  rw [MatrixEval.Limited.plus,SetArithmetic.graph]
  exact pairTreeBudget _ _ _ _ (l s.up.up 1) (r s.up.up 0) addTreeBudget

private theorem FitsGraph.next {a : Arg B} (l : FitsGraph a d) :
    FitsGraph (MatrixEval.Limited.succ a) (d + 12) := by
  intro m s x
  rw [MatrixEval.Limited.succ,SetArithmetic.graph]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and,depth_rename]
  have a := l s.up 0
  have b : depth ArithmeticPath.canonical.succ ≤ 600 := succTreeBudget
  omega

inductive Tree (Γ : List (HF.Formula n)) (s : Slots B [] m)
    (f : Fin m → Fin n) (ρ : Nat → Arg B) : E → Fin n → Nat → Prop where
  | reg {x : Fin n} {j k : Nat}
      (h : ∃ i, ρ j = .bvar i ∧ f (s.bound i) = x)
      (nx : Pf Γ (number x) 512) : Tree Γ s f ρ (.var j) x k
  | lit {x : Fin n} {j k : Nat}
      (nx : Pf Γ (number x) 512) (hj : j ≤ 31)
      (v : Pf Γ (numeralF x j) 24) : Tree Γ s f ρ (.lit j) x k
  | binary {x y z : Fin n} {a b : E} {k : Nat} {o : Op}
      (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 48)
      (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
      Tree Γ s f ρ (.bin o a b) z (k+1)

theorem Tree.node (nz : Pf Γ (number z) 512) (eq : Pf Γ (pairF x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .pair a b) z (k+1) := .binary nz eq l r

theorem Tree.add (nz : Pf Γ (number z) 512) (eq : Pf Γ (plus x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .add a b) z (k+1) := .binary nz eq l r

theorem Tree.mul (nz : Pf Γ (number z) 512) (eq : Pf Γ (prodF x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .mul a b) z (k+1) := .binary nz eq l r

private theorem Tree.small (h : Tree Γ s f ρ a x k) :
    FitsGraph (bound ρ a) (48*k+12) := by
  induction h with
  | reg h _ =>
    obtain ⟨i,e,_⟩ := h
    rw [bound,e]
    intro m s x
    rw [MatrixEval.Limited.succ,SetArithmetic.graph]
    change depth (ex (andF _ _)) ≤ _
    rw [depth_ex,depth_and,depth_rename,SetArithmetic.graph,depth]
    have := succTreeBudget
    omega
  | @lit x j k nx h _ =>
    intro m s x
    rw [bound,← MatrixEval.Limited.numeral.eq_2,numGraph]
    exact (literalSizeAll ..).trans (by omega)
  | binary _ _ _ _ l r =>
    rw [bound]
    have u := ((l.prod l).sum (r.prod r)).sum ((l.prod r).sum (l.sum r))
    intro m s x
    exact (u.next s x).trans (by omega)

private theorem Tree.sizeAt (h : Tree Γ s f ρ a x k) (hk : k ≤ 24) :
    depth (ceiling s f (bound ρ a)) ≤ 1800 :=
  (h.small (Search.Reflection.reindex s f).up 0).trans (by omega)

theorem Tree.push (h : Tree Γ s f ρ a x k) (v : Fin n) :
    Tree Γ s.bind (Fin.cases v f) (wks ρ) a x k := by
  induction h with
  | reg h nx =>
    obtain ⟨i,e,rfl⟩ := h
    exact .reg ⟨.there i,by rw [wks,e];rfl,rfl⟩ nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r => exact .binary nz eq l r

theorem Value.padTo (v : Value Γ s f ρ a x d) (h : d ≤ e) : Value Γ s f ρ a x e :=
  ⟨v.num,v.size,pad v.guard h,v.body.pad h⟩

theorem Value.push (v : Value Γ s f ρ a x d) (p : HF.Formula n) :
    Value (p :: Γ) s f ρ a x d :=
  ⟨extra p v.num,v.size,extra p v.guard,fun w => Strong.extra p (v.body w)⟩

theorem Value.cut {p : HF.Formula n} (v : Value (p :: Γ) s f ρ a x d)
    (nx : Pf Γ (number x) 512) (t : Pf Γ p e) : Value Γ s f ρ a x (e+d) :=
  ⟨nx,v.size,v.guard.inlineProof t,
    fun w => (v.body w).inlineProof (t.enlarge (by decide) le_rfl)⟩

def cost (k : Nat) := 2^229 + 160100*k

theorem Tree.valueWide (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 24) :
    Value Γ s f ρ a x (cost k) := by
  induction k generalizing B m x a with
  | zero =>
    cases h with
    | lit nx hj v => exact (Value.literal A hj nx v).padTo (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact (Value.register A _ i e g nx).padTo (by unfold cost;omega)
  | succ k ih =>
    cases h with
    | lit nx hj v => exact (Value.literal A hj nx v).padTo (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact (Value.register A _ i e g nx).padTo (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      have small := (Tree.binary nx eq l r).sizeAt hk
      have L := l.push x
      have R := (r.push x).push y
      have left := ih L (by omega)
      have right := ih R (by omega)
      let p := equation o y z x
      have r := Value.binary o (A.map (Force.addContext Γ p)) (extra p nx)
        (get List.mem_cons_self) (left.push p) (right.push p) small
      exact (r.cut nx eq).padTo (by unfold cost;omega)

theorem Tree.valueLong (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 16) :
    Value Γ s f ρ a x (cost k) := h.valueWide A (by omega)

theorem Tree.value (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 10) :
    Value Γ s f ρ a x (cost k) := h.valueLong A (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck
section


/-! # Consuming two parsed expressions in the compiled test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift P)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Hub.CodeCheckSuccessor
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat}

variable {t : Trail.Stage B m}

theorem Tree.checkEq (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.eq x y) 48)
    (hj : j ≤ 10) (hk : k ≤ 10) :
    Fits Γ (t.view f (.eq a b)) (2^230) := by
  have c := (l.value A hj).equal ((r.push x).value A hk) A.facts.data.basis.env u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkLess (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 10) (hk : k ≤ 10) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.value A hj).less ((r.push x).value A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkVar (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 10) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) :=
  Tree.checkEq (j:=0) A (.reg h nx) r (pad (A.facts.data.basis.env.refl x) (by decide))
    (by decide) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRegisters
section



/-! # Positive register tests for a pair and a nested pair

Use the same tree of pair comparisons as the local rejection test.
The source row supplies each internal address through a product graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open MatrixEval (Arg P E)
open MatrixEval.Limited (wks)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open SetArithmetic (Slots)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
open Probe.Calc (Tree)
open Q5Bounds.Frontend.SetProof.Row.Rejection.Flag (Register)
open AddSeed (Pf get pad)
variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B}
    {x y z t h : Fin n} {a b c j : Nat}

def double (c j a b : Nat) : P :=
  .eq (.var c) (.bin .pair (.var j) (.bin .pair (.var a) (.var b)))

variable {u : Stage B m}

theorem readOne (A : Base Γ) (ready : Prepared u)
    (result : Register u f c z) (l : Register u f a x) (r : Register u f b y)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (pairF x y z) 0) :
    Strong.Pf Γ (u.view f (single c a b)) (2^232) := by
  have v : Tree Γ u.slots f u.reg (.bin .pair (.var a) (.var b)) z 1 :=
    .node (pad nz (by decide)) (pad p (by decide))
      (.reg l (pad nx (by decide))) (.reg r (pad ny (by decide)))
  have eq := Tree.checkVar (t:=u) (j:=c) A result (pad nz (by decide)) v (by decide)
  have small := (ready.bound f (single c a b)).trans
    (show 1000 + 400 * Line.ScreenDepth.cost (single c a b) ≤ 2^245 from of_decide_eq_true rfl)
  exact Strong.pad (eq small) (by decide)

theorem readTwo (A : Base Γ) (ready : Prepared u)
    (result : Register u f c z) (l : Register u f j h)
    (r : Register u f a x) (w : Register u f b y)
    (nh : Pf Γ (number h) 0) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (nt : Pf Γ (number t) 0) (nz : Pf Γ (number z) 0)
    (inner : Pf Γ (pairF x y t) 0) (outer : Pf Γ (pairF h t z) 0) :
    Strong.Pf Γ (u.view f (double c j a b)) (2^232) := by
  have v : Tree Γ u.slots f u.reg
      (.bin .pair (.var j) (.bin .pair (.var a) (.var b))) z 2 :=
    .node (pad nz (by decide)) (pad outer (by decide)) (.reg l (pad nh (by decide)))
      (.node (pad nt (by decide)) (pad inner (by decide))
        (.reg r (pad nx (by decide))) (.reg w (pad ny (by decide))))
  have eq := Tree.checkVar (t:=u) (j:=c) A result (pad nz (by decide)) v (by decide)
  have small := (ready.bound f (double c j a b)).trans
    (show 1000 + 400 * Line.ScreenDepth.cost (double c j a b) ≤ 2^245 from of_decide_eq_true rfl)
  exact Strong.pad (eq small) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRegisters

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmallCore
section




/-! # The search bound descends through a pair

A pair dominates each operand weakly. Combine this with strict
membership of the pair in the search limit and translate back to
the two actual guards of the bounded search. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {L i x y z h k v r : Fin n}

open AddSeed (Pf get pad extra)

private theorem emitLt (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nl : Pf Γ (number L) 512) (lt : Pf Γ (.mem x L) d) :
    Pf Γ (Probe.ltAt x L) (d+2^220) := by
  let P := HF.Formula.mem x L
  have u := Probe.ltFrom (A.facts.map (Force.addContext Γ P))
    (extra P nx) (extra P nl) (get List.mem_cons_self)
  exact u.inlineProof lt

private theorem parts (A : Base Γ) (nL : Pf Γ (number L) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (nz : Pf Γ (number z) 512) (s : Pf Γ (Probe.ltAt z L) 0) (p : Pf Γ (pairF x y z) 48) :
    Pf Γ (Probe.ltAt x L) (2^224) ∧ Pf Γ (Probe.ltAt y L) (2^224) := by
  have h := Commutative.pair A.facts ny p
  have z' := Probe.ltTo A.facts s
  have u := MP.Strict.weakStrict A.facts nz nL h.1 z'
  have v := MP.Strict.weakStrict A.facts nz nL h.2 z'
  exact ⟨pad (emitLt A nx nL u) (by decide),pad (emitLt A ny nL v) (by decide)⟩

theorem pairSmall (A : Base Γ) (nL : Pf Γ (number L) 0) (sz : Small Γ L z d)
    (nx : Strong.Pf Γ (number x) 0) (p : Strong.Pf Γ (pairF x y z) e) :
    Small Γ L x (max d e+2^225) ∧ Small Γ L y (max d e+2^225) := by
  let rows := [number x,number z,Probe.ltAt z L,pairF x y z]
  let Δ := rows ++ Γ
  have i : Force.extend id Γ Δ :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have supply : ∀ q ∈ Δ, Strong.Pf Γ q (max d e) := by
    simp only [Δ,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨Strong.pad nx (by omega),Strong.pad sz.num (by omega),Strong.pad sz.lt (by omega),
      Strong.pad p (by omega),fun _ h => Strong.get h⟩
  have g : Pf Δ (pairF x y z) 48 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have ny := MP.Strict.rightGuard g
  let Q := number y
  have nxt := A.map (Force.comp i (Force.addContext Δ Q))
  have h := parts (L:=L) (x:=x) (y:=y) (z:=z) nxt
    (pad (Values.num (Force.comp i (Force.addContext Δ Q)) nL) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (extra Q g)
  have k : AddSeed.K ≤ Strong.K := by decide
  exact ⟨⟨Strong.pad nx (by omega), Strong.pad ((h.1.inlineProof ny).supplyAll k supply) (by omega)⟩,
    ⟨Strong.pad (ny.supplyAll k supply) (by omega),
      Strong.pad ((h.2.inlineProof ny).supplyAll k supply) (by omega)⟩⟩

theorem Small.raise {a : Fin n} (s : Small Γ L a d) (le : d ≤ e) : Small Γ L a e :=
  ⟨Strong.pad s.num le,Strong.pad s.lt le⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmallCore

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailPairs
section




/-! # Reading native pair and tree tests in a marked row

Opening the computed pair exposes equality witnesses for each argument.
Substitute those equalities into its pair graph. At the intermediate
node of a tree the graph itself supplies the missing number guard.
Only this small existential package crosses from arithmetic reasoning
to the continuation, whose target can have the full row price.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {h k v i x y z t a r : Fin n}

namespace Pairs
open AddSeed (Pf pad get extra)
open DecoderArithmetic (Build)
open DecoderArithmetic.Values (carry fit)
open DecoderArithmetic.Path (guard)

def inside (x y z : Fin n) :=
  ex (ex (andF (.eq 1 x.succ.succ) (andF (.eq 0 y.succ.succ) (pairF 1 0 z.succ.succ))))

def outside (h k v r : Fin n) :=
  ex (ex (andF (.eq 1 h.succ.succ)
    (andF (inside k.succ.succ v.succ.succ 0) (pairF 1 0 r.succ.succ))))

def tree (i h k v : Fin n) :=
  guard (andF (pairF k.succ v.succ 0) (pairF h.succ 0 i.succ))

theorem treeMap (f : Fin n → Fin m) (i h k v : Fin n) :
    rename f (tree i h k v) = tree (f i) (f h) (f k) (f v) := by
  rw [tree,DecoderArithmetic.Path.guard,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_pair,Line.rename_pair]
  rfl

theorem size (i h k v : Fin n) : depth (tree i h k v) ≤ 800 := by
  rw [tree,DecoderArithmetic.Path.guard,depth_ex,depth_and,depth_and,
    DecoderLookup.numberDepth,DecoderArithmetic.Commutative.pairDepth,DecoderArithmetic.Commutative.pairDepth]
  decide

private theorem term (A : Base Γ) (g : Pf Γ (inside x y r) 48)
    (e : Pf Γ (.eq r z) 24) : Pf Γ (pairF x y z) 6000 := by
  have sm : depth (inside x y r) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold inside at g sm
  refine pad (openTwo (T:=pairF x y z) (e:=5048) g sm
    (by rw [DecoderArithmetic.Commutative.pairDepth];decide) ?_) (by decide)
  intro Δ j a b p
  rw [Line.rename_pair]
  have eq : Pf Δ (.eq r.succ.succ z.succ.succ) 24 := carry j e
  exact pairChange (A.map j) (pad a (by decide)) b (pad eq (by decide)) p

theorem readPair (A : Base Γ) (g : Pf Γ (Native.pair v x y) 0) :
    Pf Γ (pairF x y v) 6048 := by
  change Pf Γ (ex (andF (.eq 0 v.succ) (inside x.succ y.succ 0))) 0 at g
  have sm : depth (ex (andF (.eq 0 v.succ) (inside x.succ y.succ 0))) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  refine Probe.read (T:=pairF x y v) (e:=6000) g sm
    (by rw [DecoderArithmetic.Commutative.pairDepth];decide) ?_
  intro Δ j a b
  rw [Line.rename_pair]
  exact term (A.map j) (pad b (by decide)) a

private theorem inner (A : Base Γ) (g : Pf Γ (inside k v t) 48)
    (f : Pf Γ (pairF h t i) 5024) : Pf Γ (tree i h k v) 12000 := by
  have E := A.facts.data.basis.env
  have h₁ := term A g (pad (E.refl t) (by decide))
  let P := pairF k v t
  have n := MP.Witness.Reach.Grow.outputGuard (x:=k) (y:=v) (z:=t)
    (Γ:=P :: Γ) (get List.mem_cons_self)
  have u : Build (P :: Γ) (tree i h k v) AddSeed.K 5084 := by
    apply Build.one (d:=5072) t
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_pair,Line.rename_pair]
    exact (DecoderArithmetic.done n).and ((DecoderArithmetic.done
      (show Pf (P :: Γ) P 0 from get List.mem_cons_self)).and (DecoderArithmetic.done (extra P f)))
  exact pad ((u (fit ((size ..).trans (by decide)))).inlineProof h₁) (by decide)

private theorem outer (A : Base Γ) (g : Pf Γ (outside h k v r) 24)
    (e : Pf Γ (.eq r i) 24) : Pf Γ (tree i h k v) 12500 := by
  have sm : depth (outside h k v r) ≤ 2000 := by
    simp only [outside,inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold outside at g sm
  refine pad (openTwo (T:=tree i h k v) (e:=12000) g sm
    ((size ..).trans (by decide)) ?_) (by decide)
  intro Δ j a b p
  rw [treeMap]
  have eq : Pf Δ (.eq r.succ.succ i.succ.succ) 24 := carry j e
  have B := A.map j
  have f := pairChange B a (pad (B.facts.data.basis.env.refl 0) (by decide)) eq p
  exact inner B b f

theorem readTree (A : Base Γ) (g : Pf Γ (Recognize.shape i h k v) 0) :
    Pf Γ (tree i h k v) 12548 := by
  have sm : depth (ex (andF (.eq 0 i.succ) (outside h.succ k.succ v.succ 0))) ≤ 2000 :=
    (Recognize.shapeDepth i h k v).trans (by decide)
  refine Probe.read (T:=tree i h k v) (e:=12500) g sm ((size ..).trans (by decide)) ?_
  intro Δ j a b
  rw [treeMap]
  exact outer (A.map j) b a

end Pairs

open Strong (Pf pad get)

theorem nativePair (A : Base Γ) (p : Pf Γ (Native.pair v x y) 0) :
    Pf Γ (pairF x y v) (2^226) := by
  let R := Native.pair v x y
  have g := Pairs.readPair (v:=v) (x:=x) (y:=y) (A.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have z := g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (z.inlineProof p) (by decide)

theorem nativeTree (A : Base Γ) (p : Pf Γ (Recognize.shape i h k v) 0)
    (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (number t) 0 → Pf Δ (pairF (f k) (f v) t) 0 →
        Pf Δ (pairF (f h) t (f i)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^226) := by
  let R := Recognize.shape i h k v
  have g := Pairs.readTree (i:=i) (h:=h) (k:=k) (v:=v) (A.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have w := (g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p
  let T := Pairs.tree i h k v
  let j := Force.addContext Γ T
  have b := Pairs.size i h k v
  have a : Pf (T :: Γ) Q (d+48+96) := by
    refine Native.take (d:=d+48) (get List.mem_cons_self) b size ?_
    intro Δ e nt h
    refine Native.fields h (Native.inside b) ?_
    intro Ξ c f s
    have u := Strong.carry c nt
    rw [Line.rename_number] at u
    exact body (Force.comp j (Force.comp e c)) 0 u f s
  exact pad (a.inlineProof w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmall
section



/-! # Bounds for the witnesses of the line and its operand pair

The proof opens the compiled shape in the context supplied by the
native decoder. Its intermediate pair is the operand of the outer
pair, so two applications of the same bound suffice. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {L i x y z h k v r : Fin n}

open Strong (Pf pad)
open MP.Witness.Reach (num)

theorem smallFork (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (sv : Small Γ L v (2^230)) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (h : Pf Γ (Native.pair v x y) 0) : Small Γ L x (2^233) ∧ Small Γ L y (2^233) := by
  have b := pairSmall A nL sv nx (nativePair A h)
  exact ⟨b.1.raise (by decide),⟨pad ny (by decide),pad b.2.lt (by decide)⟩⟩

private theorem treeSlot (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (si : Small Γ L i 0) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) (slot : z = h ∨ z = k ∨ z = v) :
    Pf Γ (Probe.ltAt z L) (2^230) := by
  refine pad (nativeTree (Q:=Probe.ltAt z L) (d:=2^227) A s
    (Strong.room ((Probe.ltSize ..).trans (by decide))) ?_) (by decide)
  intro m Δ f j t _ inner outer
  rw [Probe.ltAtMap]
  have B := A.map j
  have l := Values.num j nL
  have top := pairSmall B l (si.map j) (num j nh) outer
  have branch := pairSmall B l top.2 (num j nk) inner
  rcases slot with rfl | rfl | rfl
  · exact pad top.1.lt (by decide)
  · exact pad branch.1.lt (by decide)
  exact pad branch.2.lt (by decide)

theorem smallTree (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (si : Small Γ L i 0) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (nv : Pf Γ (number v) 0) (s : Pf Γ (Recognize.shape i h k v) 0) :
    Small Γ L h (2^230) ∧ Small Γ L k (2^230) ∧ Small Γ L v (2^230) :=
  ⟨⟨pad nh (by decide),treeSlot A nL si nh nk s (.inl rfl)⟩,
   ⟨pad nk (by decide),treeSlot A nL si nh nk s (.inr (.inl rfl))⟩,
   ⟨pad nv (by decide),treeSlot A nL si nh nk s (.inr (.inr rfl))⟩⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmall

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLift
section



/-! # The comparison and flag interfaces suffice for the path search

Decode the two nested pair graphs of a proof line in the context in
which its positive equality is requested. The root test and every
later test use this same derivation. For the pair of premises the
actual payload supplied by the outer test is the common output slot.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MP.Witness.Reach (Base num)
open Strong (Pf pad)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M w r r' b i h k v x y : Fin n} {p : P}

private theorem treePrice (L Z X l D M i h k v : Fin n) :
    price (Probe.bad treeTest L Z X l D M i h k v) + 64 ≤ Strong.K := by
  have a : Prepared Loaded.loaded :=
    ((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8
  apply Strong.room
  change depth (Loaded.loaded.view (Probe.pack v k h i M D l L Z X) treeTest) ≤ 4000
  exact (a.bound ..).trans (by decide +kernel)

theorem Comparisons.treeCheck (c : Comparisons) (A : Base Γ)
    (ni : Pf Γ (number i) 0) (nh : Pf Γ (number h) 0)
    (nk : Pf Γ (number k) 0) (nv : Pf Γ (number v) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) :
    Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^235) := by
  refine pad (nativeTree (d:=2^232) A s (treePrice ..) ?_) (by decide)
  intro m Δ f j t nt inner outer
  rw [Probe.badMap]
  exact c.two (A.map j) (num j ni) (num j nh) (num j nk) (num j nv) nt inner outer

theorem Comparisons.readTree (c : Comparisons) (A : Base Γ)
    (nL : AddSeed.Pf Γ (number L) 0) (si : Small Γ L i 0)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nv : Pf Γ (number v) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) : TreeRead Γ L Z X l D M i h k v := by
  obtain ⟨head,label,value⟩ := smallTree A nL si nh nk nv s
  exact ⟨head.raise (by decide),label.raise (by decide),value,
    c.treeCheck A si.num nh nk nv s⟩

theorem Comparisons.readFork (c : Comparisons) (A : Base Γ)
    (nL : AddSeed.Pf Γ (number L) 0) (sv : Small Γ L v (2^230))
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (hxy : Pf Γ (Native.pair v x y) 0) : ForkRead Γ L Z X l D M i h k v x y := by
  obtain ⟨left,right⟩ := smallFork A nL sv nx ny hxy
  exact ⟨left.raise (by decide),right.raise (by decide),
    c.payload A nx ny sv.num (nativePair A hxy)⟩

theorem comparisonsEncoding (ar : Flag.Arithmetic) (c : Comparisons)
    (A : Base Γ) (s : Setup Γ L Z X l D M w r r' b i h k v) :
    Encoding Γ L Z X l D M w := by
  refine ⟨?_,?_,fun j => Flag.direct ar A s j,fun j => Flag.left ar A s j,
    fun j => Flag.right ar A s j⟩
  · intro m Δ f j i h k v si nh nk nv g
    exact c.readTree (A.map j) (DecoderArithmetic.Values.num j s.bound.nl) si nh nk nv g
  · intro m Δ f j i h k v x y sv nx ny g
    exact c.readFork (A.map j) (DecoderArithmetic.Values.num j s.bound.nl) sv nx ny g

theorem comparisonsLifted (ar : Flag.Arithmetic) (c : Comparisons) : Lifted := by
  intro n Γ L Z X l D M w r r' b i h k v p A hp s
  have check := c.treeCheck (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M)
    (i:=i) (h:=h) (k:=k) (v:=v) A
    (s.line.node.enlarge (by decide) le_rfl)
    (s.line.head.enlarge (by decide) le_rfl)
    (s.line.label.enlarge (by decide) le_rfl)
    (s.line.payload.enlarge (by decide) le_rfl)
    (s.line.fields.enlarge (by decide) le_rfl)
  exact ⟨c.first A s,Flag.hit ar A s,pad check (by decide),Flag.recoverAt ar A s,
    encodeDescent hp A (comparisonsEncoding ar c A s)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax
section



/-! # Choose an upper bound on a finite list of search parameters -/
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

open DecoderArithmetic.Unpair (before)
open MP.Witness.Reach (Base)
variable {x y : Fin n} {Q a b : HF.Formula n}

private theorem casesOr (t : Pf Γ (orF a b) d)
    (l : Pf (a :: Γ) Q e) (r : Pf (b :: Γ) Q e)
    (ha : depth a ≤ 10) (hb : depth b ≤ 10) (hq : depth Q ≤ 2^245) :
    Pf Γ Q (max d e+24) := by
  let s := Q.imp .bot
  have h : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have u : Pf (a :: s :: Γ) Q e := l.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have out := (extra s t).mp (ap (extra a h) u).impI
  have bad := h.mp ((r.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [s,price,depth,Strong.K]
    omega
  omega

private theorem weak (a : Pf Γ (.mem x y) 0) : Pf Γ (before x y) 13 := by
  have b := Fits.left (.eq x y) (done a)
  exact b (of_decide_eq_true rfl)

private theorem compare (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) :
    Pf Γ (orF (before x y) (before y x)) 5000 := by
  have t := MP.Witness.Reach.Grow.trichotomy A (AddSeed.pad nx (by decide)) (AddSeed.pad ny (by decide))
  let target := orF (before x y) (before y x)
  have s : depth target ≤ 10 := of_decide_eq_true rfl
  have l : Pf (.mem x y :: Γ) target 26 :=
    Fits.left _ (done (weak (get List.mem_cons_self))) (s.trans (by decide))
  have q : Pf (.eq x y :: Γ) (before x y) 2 :=
    Fits.right _ (done (get (d:=0) List.mem_cons_self)) (of_decide_eq_true rfl)
  have e : Pf (.eq x y :: Γ) target 15 :=
    Fits.left _ (done q) (s.trans (by decide))
  have r : Pf (.mem y x :: Γ) target 15 :=
    Fits.right _ (done (weak (get List.mem_cons_self))) (s.trans (by decide))
  have v := casesOr (get (Γ:=orF (.eq x y) (.mem y x) :: Γ) (d:=0) List.mem_cons_self)
    (extra (orF (.eq x y) (.mem y x)) e |>.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl | j
      · exact .tail _ List.mem_cons_self
      rcases List.mem_cons.mp j with rfl | j
      · exact List.mem_cons_self
      exact .tail _ (.tail _ j)))
    (r.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl | j
      · exact List.mem_cons_self
      exact .tail _ (.tail _ j)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (s.trans (by decide))
  exact pad (casesOr (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (pad l (show 26 ≤ max 0 15 + 24 by decide)) v
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (s.trans (by decide))) (by decide)

theorem maximum (A : Base Γ) (xs : List (Fin n)) (ny : AddSeed.Pf Γ (number y) 0)
    (nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (size : depth Q ≤ 2^245)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ z,
      AddSeed.Pf Δ (number z) 0 →
      (∀ x ∈ xs, AddSeed.Pf Δ (before x z) (2^223 * xs.length + 4)) → Pf Δ Q d) :
    Pf Γ Q (d+6000*xs.length) := by
  induction xs generalizing d with
  | nil =>
    have a := Force.addContext Γ (number y)
    have z := (use a y (AddSeed.extra _ ny) (by simp)).inlineProof
      (ny.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    exact pad z (by simp)
  | cons x xs ih =>
    refine pad (ih (fun r i => nums r (.tail _ i)) (d:=d+6000) ?_) (by simp only [List.length_cons,Nat.mul_succ]; omega)
    intro Δ j z nz b
    have nx := nums x List.mem_cons_self
    have v : AddSeed.Pf Δ (number x) 0 := DecoderArithmetic.Values.num j nx
    let l := before x z
    let r := before z x
    have L := Force.addContext Δ l
    have R := Force.addContext Δ r
    have left := use (Force.comp j L) z (AddSeed.extra l nz) (by
      intro a i
      rcases List.mem_cons.mp i with rfl | i
      · exact AddSeed.get List.mem_cons_self
      exact AddSeed.pad (AddSeed.extra l (b a i)) (by simp only [List.length_cons,Nat.mul_succ]; omega))
    have right := use (Force.comp j R) x (AddSeed.extra r v) (by
      intro a i
      rcases List.mem_cons.mp i with rfl | i
      · have refl := ((A.map j).facts.data.basis.env.push r).refl a
        exact (AddSeed.extra ((HF.Formula.mem a a).imp .bot) refl).impI.enlarge
          (of_decide_eq_true rfl) (by omega)
      have c := MP.Witness.Reach.Grow.chain ((A.map j).map R)
        (AddSeed.pad (AddSeed.extra r nz) (by decide)) (AddSeed.pad (AddSeed.extra r v) (by decide))
        (AddSeed.extra r (b a i)) (AddSeed.get (d:=0) List.mem_cons_self)
      exact AddSeed.pad c (by simp only [List.length_cons,Nat.mul_succ]; omega))
    exact pad (casesOr (compare (A.map j) v nz) left right
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) size) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
section


/-! # A common strict bound for all the registers used by the report -/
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

open MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair (before)
open private renameId from Hub.CodeSetBlock
variable {x y L : Fin n} {Q : HF.Formula n}

/-- Produce a fresh number slot and retain its successor equation,
both usable as height-zero hypotheses at the cheaper arithmetic rank. -/
theorem nextNumber (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (size : depth Q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, AddSeed.Pf Δ (number z) 0 →
      AddSeed.Pf Δ (successor (g x) z) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+1000) := by
  let N := number (0 : Fin (n+1))
  let S := successor x.succ 0
  let R := andF N S
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) S))
  have h : Pf Θ R 0 := get List.mem_cons_self
  have u := use j 0 (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have c : price R ≤ Strong.K := of_decide_eq_true rfl
  have z := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  have i := DecoderArithmetic.Values.successorAt A.facts.data (AddSeed.pad nx (by decide))
  have t : Pf Γ (ex R) 732 := i.enlarge (by decide) le_rfl
  have k : price Q + 64 ≤ Strong.K := by unfold price Strong.K; omega
  exact pad (t.exE (q:=Q) (p:=R) z (of_decide_eq_true rfl) k) (by omega)

/-- Cut in the finitely many strict inequalities before the caller
requests them. A repeated slot needs no distinctness hypothesis. -/
private theorem install (xs : List (Fin n))
    (a : ∀ x ∈ xs, AddSeed.Pf Γ (.mem x L) e)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
       (∀ x ∈ xs, AddSeed.Pf Δ (.mem x L) 0) → Pf Δ Q d) :
    Pf Γ Q (d+e*xs.length) := by
  induction xs generalizing Γ with
  | nil =>
    have i : Force.extend id Γ Γ := by
      intro p k
      rw [renameId]
      exact k
    exact use i (by simp)
  | cons x xs ih =>
    let H := HF.Formula.mem x L
    have k := Force.addContext Γ H
    have b := ih (Γ:=H :: Γ) (fun r i => AddSeed.extra H (a r (.tail _ i))) (by
      intro Δ g h
      refine use (Force.comp k g) ?_
      intro t i
      rcases List.mem_cons.mp i with rfl | i
      · exact AddSeed.get (g _ List.mem_cons_self)
      exact h t i)
    have v := (a x List.mem_cons_self).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (b.inlineProof v) (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem above (A : Base Γ) (xs : List (Fin n)) (ny : AddSeed.Pf Γ (number y) 0)
    (nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (len : xs.length ≤ 16) (size : depth Q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L, AddSeed.Pf Δ (number L) 0 →
      (∀ x ∈ xs, AddSeed.Pf Δ (.mem (g x) L) 0) → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+2^234) := by
  refine pad (maximum (d:=d+2^232+1000) A xs ny nums size ?_) (by omega)
  intro Δ j z nz b
  refine nextNumber (A.map j) nz size ?_
  intro m Θ g k L nL s
  have h : ∀ t ∈ xs.map g, AddSeed.Pf Θ (.mem t L) (2^228) := by
    intro t i
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp i
    have a := DecoderArithmetic.Values.carry k (b x v)
    have q : AddSeed.Pf Θ (before (g x) (g z)) (2^223*xs.length+4) := a
    exact AddSeed.pad (AddSeed.ap (AddAdvance.successorTest (AddSeed.pad s (by decide)) (g x)).2 q)
      (by omega)
  refine pad (install (d:=d) _ h ?_) (by rw [List.length_map]; omega)
  intro Ξ o w
  have i := Force.comp (Force.comp j k) o
  have t := use i L (DecoderArithmetic.Values.num o nL)
    (fun x a => w (g x) (List.mem_map_of_mem a))
  exact t

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
