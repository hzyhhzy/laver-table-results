import Q5Bounds.Q5.Lower.Frontend.CodeTermArithmetic
import Hub.CodeSetOrderPairs
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
import Hub.CodeOwnerNames
import Hub.CodeForceCongruence
import Hub.CodeChainActive
import Hub.CodeNumeralMoveQuot
import Hub.CodeRankDown
import Hub.CodeLinkUnary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase
section



/-! # Ground assumptions for a one-entry arithmetic graph

The two slots of the seed hold x and an arbitrary empty z. Every inductive
set has an empty member u. Extensionality gives u = z and membership
congruence then gives z in the inductive set. Pairing will supply the
graph with the sole entry (z,x). These proofs keep the smaller rank bound
of the arithmetic calibration throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

abbrev K := cap
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

theorem get (h : p ∈ Γ) : Pf Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (a : Pf Γ p d) (h : d ≤ e) : Pf Γ p e := a.enlarge le_rfl h

theorem ap (f : Pf Γ (.imp p q) d) (a : Pf Γ p e) : Pf Γ q (max d e + 1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem extra (a : HF.Formula n) (b : Pf Γ p d) : Pf (a :: Γ) p d :=
  b.weaken fun _ h => .tail _ h

theorem raise (a : HF.Formula (n+1)) (b : Pf Γ p d) :
    Pf (a :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  extra _ (b.subst Fin.succ)

structure Env (Γ : List (HF.Formula n)) : Prop extends Order.EqEnv Γ where
  ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ
  pair : Order.pairLaw n ∈ Γ

theorem Env.push (a : Env Γ) (p : HF.Formula n) : Env (p :: Γ) :=
  ⟨a.toEqEnv.push p,.tail _ a.ext,.tail _ a.pair⟩

theorem Env.fresh (a : Env Γ) : Env (Γ.map (rename Fin.succ)) :=
  ⟨a.toEqEnv.fresh,List.mem_map_of_mem a.ext,List.mem_map_of_mem a.pair⟩

theorem Env.next (a : Env Γ) (p : HF.Formula (n+1)) :
    Env (p :: Γ.map (rename Fin.succ)) := a.fresh.push p

theorem Env.refl (a : Env Γ) (x : Fin n) : Pf Γ (.eq x x) 2 :=
  Order.AtRank.refl (by decide) a.toEqEnv x

theorem Env.symm (a : Env Γ) (t : Pf Γ (.eq x y) d) :
    Pf Γ (.eq y x) (d+5) :=
  Order.AtRank.symm (by decide) a.toEqEnv t

theorem Env.trans (a : Env Γ) (t : Pf Γ (.eq x y) d) (r : Pf Γ (.eq y z) e) :
    Pf Γ (.eq x z) (max d e+8) :=
  Order.AtRank.trans (by decide) a.toEqEnv t r

theorem Env.mem (a : Env Γ) (t : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (.imp (.mem x y) (.mem u v)) (max d e+10) :=
  Order.AtRank.mem (by decide) a.toEqEnv t r

/-- Empty antecedents provide any consequent under a membership test. -/
theorem vacuous {t : HF.Formula (n+1)} (h : Pf Γ (empty x) d)
    (room : depth t ≤ 512) : Pf Γ (.all (.imp (.mem 0 x.succ) t)) (d+19) := by
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have neg : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) .bot) (d+2) :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf Δ .bot (d+3) := ap (extra _ neg) (get (d:=0) List.mem_cons_self)
  apply (extra (t.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [price,depth,K,cap]
    omega
  · omega

theorem Env.emptyEq (a : Env Γ) (b : Pf Γ (empty x) 24) (c : Pf Γ (empty y) 24) :
    Pf Γ (.eq x y) 80 := by
  have h : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp a.ext
  have t := ((h.allE x).allE y)
  have l := vacuous (t:=.mem 0 y.succ) b (of_decide_eq_true rfl)
  have r := vacuous (t:=.mem 0 x.succ) c (of_decide_eq_true rfl)
  have lr := l.fresh.andI r.fresh (of_decide_eq_true rfl)
  exact (t.mp lr.allI).enlarge (of_decide_eq_true rfl) (by decide)

theorem Env.zero (a : Env Γ) (h : Pf Γ (empty x) 0) : Pf Γ (number x) 160 := by
  let I : HF.Formula (n+1) := LaverWA0.VonNeumannArithmetic.inductiveSet 0
  let Δ := I :: Γ.map (rename Fin.succ)
  let pair : HF.Formula (n+2) := andF (empty 0) (.mem 0 1)
  let Θ := pair :: Δ.map (rename Fin.succ)
  have w : Pf Δ I 0 := get List.mem_cons_self
  have choose : Pf Δ (ex pair) 24 := w.left (of_decide_eq_true rfl)
  have t : Pf Θ pair 0 := get List.mem_cons_self
  have e : Env Θ := (a.next I).next pair
  have z : Pf Θ (empty x.succ.succ) 24 := pad (raise pair (raise I h)) (by decide)
  have eq := e.emptyEq (t.left (of_decide_eq_true rfl)) z
  have hit := ap (e.mem eq (e.refl 1)) (t.right (of_decide_eq_true rfl))
  have out := choose.exE (q:=.mem x.succ 0) hit (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact out.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

/-! # The right coordinate of equal pair codes

The low-rank disjunction proofs specialize the arguments of CodeOrderDoubleton.
For pairs (x,y) and (x,z) with equal codes, {x,y} belongs to the second
code. Thus y = x or y = z. Swapping gives z = x or z = y, so y = z.
The codes themselves may be distinct slots in the proof context.
-/

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pf Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,K,cap]
    omega
  · omega

private theorem orRight (t : Pf Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,K,cap]
    omega
  · omega

theorem orCases (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,cap]
    omega
  · omega

theorem Env.rightMem (a : Env Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem y z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pf Γ (doubleton x y z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pf Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pf Γ (doubleton x x z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (get (d:=0) List.mem_cons_self)
    (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Env.move (a : Env Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z x) 80) :
    Pf Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pf Γ (doubleton x x s) 48
  both : Pf Γ (doubleton x y b) 48
  outer : Pf Γ (doubleton s b w) 48

variable {s b t c : Fin n}

private theorem Parts.alternatives (a : Parts Γ x y w s b) (j : Parts Γ x z u t c)
    (h : Env Γ) (same : Pf Γ (.eq w u) 128) : Pf Γ (orF (.eq y x) (.eq y z)) 180 := by
  have hit := ap (h.mem (h.refl b) same) (h.rightMem a.outer)
  have bw := doubletonOut j.outer hit
  have yb := h.rightMem a.both
  have y₁ : Pf (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have y₂ : Pf (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y z) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.right (a : Parts Γ x y w s b) (j : Parts Γ x z u t c)
    (h : Env Γ) (same : Pf Γ (.eq w u) 120) : Pf Γ (.eq y z) 240 := by
  have yz := a.alternatives j h (pad same (by decide))
  have zy := j.alternatives a h (pad (h.symm same) (by decide))
  let Δ := HF.Formula.eq y x :: Γ
  have x₁ : Pf (.eq z x :: Δ) (.eq y z) 13 :=
    (h.push _ |>.push _).trans (get (d:=0) (.tail _ List.mem_cons_self))
      ((h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq z y :: Δ) (.eq y z) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ zy) x₁ x₂ (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yz r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare
section


/-! # Single-entry arithmetic graphs

Specialize the witness elimination in CodeOrderDecode to a pair of codes
for the same first coordinate. Membership in a singleton forces them equal,
so their second coordinates agree. The sole entry is then constructed by
the four uses of Pairing for {x}, {x,y}, {{x},{x,y}}, and its singleton.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : Env Γ) (x y w : Fin n) : Env (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : Pf Γ (ordered x y w) 24)
    (b : Pf (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ K) (room : 24 ≤ d) : Pf Γ p (d+96) := by
  have t : Pf Γ (ex (ex (witnesses x y w))) 24 := a
  have k : Pf (ex (witnesses x y w) :: Γ.map (rename Fin.succ))
      (ex (witnesses x y w)) 0 := get List.mem_cons_self
  have r' : price (rename Fin.succ p) + 64 ≤ K := by rw [price,depth_rename]; exact r
  exact pad (t.exE (q:=p) (k.exE (q:=rename Fin.succ p) b (of_decide_eq_true rfl) r')
    (of_decide_eq_true rfl) r) (by omega)

private theorem partsOf {i j : Fin n} (a : support x y w i j ∈ Γ) :
    Parts Γ x y w i j := by
  have t : Pf Γ (andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))) 0 :=
    get a
  have b := t.right (of_decide_eq_true rfl)
  exact ⟨pad (t.left (of_decide_eq_true rfl)) (by decide),
    b.left (of_decide_eq_true rfl), b.right (of_decide_eq_true rfl)⟩

private theorem compare (h : Env Γ) (a : Pf Γ (ordered x y w) 24)
    (b : Pf Γ (ordered x z u) 24) (same : Pf Γ (.eq w u) 120) :
    Pf Γ (.eq y z) 432 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ x.succ.succ z.succ.succ u.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) x.succ.succ z.succ.succ u.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      x.succ.succ z.succ.succ u.succ.succ)
  have right : Parts Θ x.succ.succ.succ.succ z.succ.succ.succ.succ
      u.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have eq₁ : Pf Δ (.eq w.succ.succ u.succ.succ) 120 := raise _ (raise _ same)
  have eq₂ : Pf Θ (.eq w.succ.succ.succ.succ u.succ.succ.succ.succ) 120 :=
    raise _ (raise _ eq₁)
  have i : Pf Δ (ordered x.succ.succ z.succ.succ u.succ.succ) 24 :=
    raise _ (raise _ b)
  refine openOrdered (p:=.eq y z) (d:=336) a ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (p:=.eq y.succ.succ z.succ.succ) (d:=240) i (left.right right k eq₂) (of_decide_eq_true rfl) (by decide)

private theorem compareMembers {g i j : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48)
    (left : Pf Γ (andF (ordered x y i) (.mem i g)) 0)
    (right : Pf Γ (andF (ordered x z j) (.mem j g)) 0) : Pf Γ (.eq y z) 432 := by
  have l := singletonOut sing (left.right (of_decide_eq_true rfl))
  have r := singletonOut sing (right.right (of_decide_eq_true rfl))
  have eq : Pf Γ (.eq i j) 120 := pad (h.trans l (h.symm r)) (by decide)
  exact compare (x:=x) (y:=y) (z:=z) (w:=i) (u:=j)
    h (left.left (of_decide_eq_true rfl)) (right.left (of_decide_eq_true rfl)) eq

private theorem equalEntries {g : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48)
    (a : Pf Γ (entry g x y) 0) (b : Pf Γ (entry g x z) 0) :
    Pf Γ (.eq y z) 528 := by
  let p := andF (ordered x.succ y.succ 0) (.mem 0 g.succ)
  let Δ := p :: Γ.map (rename Fin.succ)
  let q := andF (ordered x.succ.succ z.succ.succ 0) (.mem 0 g.succ.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have e : Env Θ := (h.next p).next q
  have i : Pf Θ (doubleton w.succ.succ w.succ.succ g.succ.succ) 48 :=
    raise q (raise p sing)
  have left : Pf Θ (andF (ordered x.succ.succ y.succ.succ 1) (.mem 1 g.succ.succ)) 0 :=
    raise q (get (Γ:=Δ) (p:=p) (d:=0) List.mem_cons_self)
  have right : Pf Θ q 0 := get List.mem_cons_self
  have out := compareMembers (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ) (i:=1) (j:=0)
    e i left right
  have b' : Pf Δ (ex q) 0 := raise p b
  have body : Pf Δ (.eq y.succ z.succ) 480 :=
    Deriv.exE (p:=q) (q:=.eq y.succ z.succ) b' out (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact Deriv.exE (p:=p) (q:=.eq y z) a body (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem finish {m : Nat} {Δ : List (HF.Formula m)}
    {p q : HF.Formula (m+3)}
    (b : Pf (q :: p :: ((Δ.map (rename Fin.succ)).map (rename Fin.succ)).map
        (rename Fin.succ)) (.eq 1 0) 528)
    (hp : depth p ≤ 100) (hq : depth q ≤ 100) :
    Pf Δ (.all (.all (.all (.imp p (.imp q (.eq 1 0)))))) 544 := by
  apply b.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price, depth, K, cap]
  omega

theorem Env.singleFunctional {g : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48) : Pf Γ (functional g) 544 := by
  let p := entry g.succ.succ.succ 2 1
  let q := entry g.succ.succ.succ 2 0
  have e := ((h.fresh.fresh.fresh).push p).push q
  have i : Pf _ (doubleton w.succ.succ.succ w.succ.succ.succ g.succ.succ.succ) 48 :=
    extra q (extra p (((sing.subst Fin.succ).subst Fin.succ).subst Fin.succ))
  have a := equalEntries (x:=2) (y:=1) (z:=0) (g:=g.succ.succ.succ) (w:=w.succ.succ.succ)
    e i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact finish (Δ:=Γ) (p:=p) (q:=q) a (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair
section


/-! # Building the graph by four applications of pairing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

/- Construct the three pair witnesses as in CodeSetOrderPairs. -/
theorem make (h : Order.pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 4 := by
  have g : Deriv Γ (.all (.all (ex (doubleton 2 1 0)))) 0 0 := .hyp h
  exact ((g.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl

private theorem step {p : HF.Formula (n+1)} (h : Order.pairLaw n ∈ Γ) :
    Order.pairLaw (n+1) ∈ p :: Γ.map (rename Fin.succ) :=
  .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) h)

private theorem introduce (x y u v w : Fin n) (a : doubleton x x u ∈ Γ)
    (b : doubleton x y v ∈ Γ) (c : doubleton u v w ∈ Γ) :
    Pf Γ (ordered x y w) 72 := by
  have x₀ : Pf Γ (doubleton x x u) 0 := get a
  have x₁ : Pf Γ (doubleton x y v) 0 := get b
  have x₂ : Pf Γ (doubleton u v w) 0 := get c
  have t := x₀.andI (x₁.andI x₂ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  unfold ordered
  refine Deriv.exI u ?_ (of_decide_eq_true rfl)
  change Pf Γ (ex (andF (doubleton x.succ x.succ u.succ)
    (andF (doubleton x.succ y.succ 0) (doubleton u.succ 0 w.succ)))) 60
  exact Deriv.exI v t (of_decide_eq_true rfl)

theorem makePairs (h : Order.pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (Order.pairs x y) 228 := by
  let a := doubleton x.succ x.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let b := doubleton x.succ.succ y.succ.succ 0
  let Ξ := b :: Δ.map (rename Fin.succ)
  let c : HF.Formula (n+3) := doubleton 2 1 0
  let Θ := c :: Ξ.map (rename Fin.succ)
  have h' : Order.pairLaw (n+1) ∈ Δ := step h
  have h'' : Order.pairLaw (n+2) ∈ Ξ := step h'
  have t : Pf Θ (ordered x.succ.succ.succ y.succ.succ.succ 0) 72 :=
    introduce _ _ 2 1 0 (.tail _ (.tail _ List.mem_cons_self)) (.tail _ List.mem_cons_self)
      List.mem_cons_self
  have k : Pf Ξ (Order.pairs x.succ.succ y.succ.succ) 132 :=
    (make h'' 1 0).exE (q:=Order.pairs x.succ.succ y.succ.succ) (t.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have j : Pf Δ (Order.pairs x.succ y.succ) 180 :=
    (make h' x.succ y.succ).exE (q:=Order.pairs x.succ y.succ) k
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (make h x x).exE (q:=Order.pairs x y) j (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeedGraph
section


/-! # A functional graph containing the specified entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

def single (x y : Fin n) : HF.Formula n :=
  ex (andF (entry 0 x.succ y.succ) (functional 0))

theorem entryDepth (a b c : Fin n) : depth (entry a b c) = 24 := rfl

theorem functionalDepth (g : Fin n) : depth (functional g) = 29 := by
  simp only [functional,depth,entryDepth]
  rfl

theorem fullDepth (a b c : Fin n) : depth (andF (entry a b c) (functional a)) = 32 := by
  rw [depth_and, entryDepth, functionalDepth]
  rfl

private theorem singleRoom (x y : Fin n) : price (single x y) + 64 ≤ K := by
  rw [price,single,depth_ex,fullDepth]
  decide

private theorem Env.put {g : Fin n} (h : Env Γ)
    (u : Pf Γ (ordered x y w) 0) (i : Pf Γ (doubleton w w g) 48) :
    Pf Γ (andF (entry g x y) (functional g)) 568 := by
  have hit := h.rightMem i
  have data : Pf Γ (entry g x y) 116 := by
    unfold entry
    exact Deriv.exI w (u.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact data.andI (h.singleFunctional i) (by rw [price, fullDepth]; decide)

private theorem Env.pack (h : Env Γ) (u : Pf Γ (ordered x y w) 0) :
    Pf Γ (single x y) 628 := by
  let q := doubleton w.succ w.succ 0
  let Θ := q :: Γ.map (rename Fin.succ)
  have i : Pf Θ q 48 := get List.mem_cons_self
  have j : Pf Θ (ordered x.succ y.succ w.succ) 0 := raise q u
  have full := (h.next q).put j i
  have room : price (single x y) ≤ K := (Nat.le_add_right _ _).trans (singleRoom x y)
  exact (make h.pair w w).exE (q:=single x y)
    (Deriv.exFresh (p:=andF (entry 0 x.succ y.succ) (functional 0)) full room)
    (of_decide_eq_true rfl) (singleRoom x y)

theorem Env.oneEntry (h : Env Γ) (x y : Fin n) : Pf Γ (single x y) 688 := by
  let p := ordered x.succ y.succ 0
  have body := (h.next p).pack (x:=x.succ) (y:=y.succ) (w:=0) (get List.mem_cons_self)
  exact pad ((makePairs h.pair x y).exE (q:=single x y) body
    (of_decide_eq_true rfl) (singleRoom x y)) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeedGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeAddSeed
section


/-! # Initial graphs for addition

For an arbitrary natural x and empty z, the initial value b is x for
addition. Open the one-entry graph with input z
and output b. Use g, z, b as the three witnesses for iteration. The two
entry requirements coincide. The universal step is vacuous by emptiness
of z. The only set laws used for the construction are equality,
extensionality and pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.steps LaverWA0.VonNeumannArithmetic.iterate
  from Q5Bounds.Theory.VonNeumannArithmetic

def theory := [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem,
  GroundMatrix.Equality.extF, PureZFCore.sentence .pairing]

theorem env : Env theory := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact List.mem_cons_self
  · exact .tail _ List.mem_cons_self
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem supply : Supply start Fin.elim0 theory cap 14150 := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  have a := GroundMatrix.Equality.startLaws.enlarge (show 16000 ≤ cap by decide) (Nat.le_refl 14150)
  simp only [theory, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.refl
  · exact a.symm
  · exact a.trans
  · exact a.mem
  · exact a.ext
  · exact pairingAtSetup.enlarge (by decide) (by decide)

private abbrev inside := empty 0 :: number 1 ::
  (theory.map (rename Fin.succ)).map (rename Fin.succ)

private theorem ground : Env inside := (env.fresh.fresh.push (number 1)).push (empty 0)

private theorem close {p : HF.Formula 2} (t : Pf inside p 808) (r : depth p ≤ 512) :
    Pf theory (.all (.all (.imp (number 1) (.imp (empty 0) p)))) 820 := by
  apply t.impI.impI.allI.allI.enlarge _ le_rfl
  have m : depth (number (1 : Fin 2)) ≤ 20 := by decide +kernel
  have z : depth (empty (0 : Fin 2)) ≤ 2 := by decide +kernel
  simp only [price, depth, K, cap]
  omega

namespace add

private abbrev data : HF.Formula 3 := andF (entry 0 1 2) (functional 0)
private abbrev Δ := data :: inside.map (rename Fin.succ)

private theorem iteration :
    Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 2 1 2) 200 := by
  have t : Pf Δ data 0 := get List.mem_cons_self
  have e := t.left (by decide +kernel)
  have f := t.right (by decide +kernel)
  have z : Pf Δ (empty 1) 0 := get (.tail _ List.mem_cons_self)
  have step : Pf Δ (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 0 2 1) 19 :=
    vacuous z (by decide +kernel)
  have a := f.andI step (by decide +kernel)
  have c := e.andI (e.andI a (by decide +kernel)) (by decide +kernel)
  have b := (ground.next data).refl 2
  have block := z.andI (b.andI c (by decide +kernel)) (by decide +kernel)
  have inner : Pf Δ (ex (andF (empty 2) (andF (.eq 3 0)
      (andF (entry 1 2 0) (andF (entry 1 2 3)
        (andF (functional 1) (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 1 3 2))))))) 156 :=
    Deriv.exI 2 block (by decide +kernel)
  have outer : Pf Δ (ex (ex (andF (empty 1) (andF (.eq 4 0)
      (andF (entry 2 1 0) (andF (entry 2 3 4)
        (andF (functional 2) (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 2 4 3)))))))) 168 :=
    Deriv.exI 1 inner (by decide +kernel)
  refine pad (d:=180) ?_ (by decide)
  unfold LaverWA0.VonNeumannArithmetic.iterate
  exact Deriv.exI 0 outer (by decide +kernel)

private theorem lifted :
    Deriv (andF (entry 0 (Fin.succ 0) (Fin.succ 1)) (functional 0) :: inside.map (rename Fin.succ))
      (rename Fin.succ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 1 0 1)) K 200 := by
  change Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 2 1 2) 200
  exact iteration

private theorem body : Pf inside (plus 1 0 1) 808 := by
  have a := (ground.oneEntry 0 1).exE
    (q:=LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 1 0 1)
    lifted (by decide +kernel) (by decide +kernel)
  have x : Pf inside (number 1) 0 := get (.tail _ List.mem_cons_self)
  have z := ground.zero (x:=0) (get List.mem_cons_self)
  have r := x.andI a (by decide +kernel)
  exact x.andI (z.andI r (by decide +kernel)) (by decide +kernel)

theorem initial : Pf theory seedF 820 :=
  close body (by decide +kernel)

end add

/-- The closed addition seed in the original setup context. -/
theorem seed : Fact start seedF cap :=
  (add.initial.transport le_rfl supply).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeAddSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBase
section



/-! # The empty numeral is available before the decoder starts

Open the existing empty set once. The zero argument in AddSeed puts
this set in an arbitrary inductive set by identifying it with the
empty member of that set. Pair its number proof with the original
emptiness proof and reuse the same slot to close the existential.
This costs 160 for numericality, 24 for conjunction, 12 for introduction
and 48 for elimination. Supply the closed set facts at setup, then use
the resulting sentence as an ordinary background fact in the parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open Source.Forcing.Realize.Critical.Local.Vacant (emptySet emptyAtSetup)
open CodeInduction.ForcedFinish (start)
open GroundMatrix.Terms.Addition (Fact)

theorem originProof (a : AddSeed.Env Γ) (h : AddSeed.Pf Γ (ex (empty 0)) 0) :
    AddSeed.Pf Γ (ex (andF (number 0) (empty 0))) 244 := by
  let Ξ := empty (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  have b : AddSeed.Pf Ξ (empty 0) 0 := AddSeed.get List.mem_cons_self
  have t := (a.next _).zero b
  have both := t.andI b (of_decide_eq_true rfl)
  exact h.exE (both.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem originAtSetup : Fact start origin (14150+244) := by
  have s : Supply start Fin.elim0 (emptySet :: AddSeed.theory) AddSeed.K 14150 := by
    refine ⟨fun i => i.elim0,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact emptyAtSetup.enlarge (by decide) (by decide)
    exact AddSeed.supply.facts u hu
  have h : AddSeed.Pf (emptySet :: AddSeed.theory) origin 244 :=
    originProof (AddSeed.env.push _) (AddSeed.get List.mem_cons_self)
  exact h.transport le_rfl s

variable {Λ : List (HF.Formula 1)}

theorem originBackground (b : Background Λ) :
    Background (closedAtInput origin :: Λ) :=
  b.consClosed originAtSetup (by decide) (by decide)

theorem parseWithOrigin (e : closedAtInput origin ∈ Λ)
    (h : Closed (Prepared.inputs Λ) unpair)
    (l : Closed (Prepared.inputs Λ) reflexive) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse h l ((Deriv.hyp (.tail _ (.tail _ e))).enlarge (Nat.zero_le _) (Nat.zero_le _))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRankIssue
section


/-! # A declaration above an arbitrary raw parameter -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open private outerTheorem from Hub.CodeCoordBase

abbrev S : Ctx := .raw :: inputScope
abbrev B : Ctx := .raw :: S
abbrev D : Ctx := .cls :: S
abbrev T : Ctx := .raw :: D
abbrev base := liftHyps .raw context
abbrev X : Cls D := .fvar .here
abbrev a : Raw D := .fvar (.there .here)
abbrev mark (F : Ctx) : Pred (.raw :: F) := below top (old top)
abbrev elemX : Pred T := Q5Bounds.Frontend.belongs top
  ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev ownerLaw : Pred T := (child D).iff ((mark D).conj elemX)
abbrev issued : Form T :=
  (below (old a) top).conj (ownerLaw.forallFreeTop Kind.raw)

theorem issue : Deduction (liftHyps .cls base) (issued.existsFreeTop Kind.raw) 5961 136 := by
  have d := (outerTheorem.lift .raw).lift .cls
  apply (((d.allEBound a).allEBound X).allEBound X).enlarge <;> decide +kernel

abbrev law : Form D := classLaw (guarded S)
abbrev classified := law :: liftHyps .cls base
abbrev published := issued :: liftHyps .raw classified
abbrev check := liftHyps .raw published
abbrev receipt (F : Ctx) : Pred (.raw :: F) :=
  (child F).iff ((mark F).conj (guard top))

open private Local.Owner.renameGuard from Hub.CodeOwnerNames

private theorem classShift :
    law.weakenFree Kind.raw = (elemX.iff (guard top)).forallFreeTop Kind.raw := by
  rw [law,classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  change ((guard (top : Raw (.raw :: S))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = guard top
  rw [Local.Owner.renameGuard,Local.Owner.renameGuard]

theorem classAtChild : Deduction check (elemX.iff (guard top)) 100 4 := by
  have d : Deduction classified law 0 0 := .hyp .here
  have s := (d.lift .raw).weaken issued
  rw [classShift] at s
  apply (Owner.opened s).enlarge <;> decide +kernel

theorem declaration : Deduction published issued 0 0 := .hyp .here

theorem ownerAtChild : Deduction check ownerLaw 100 3 := by
  apply (Owner.opened declaration.right).enlarge <;> decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRankIssue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeBase
section



/-! # Ground inputs for fixed-history composition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def iffF (p q : HF.Formula n) := andF (p.imp q) (q.imp p)

def meet (x y z : Fin n) :=
  HF.Formula.all (iffF (.mem 0 z.succ) (andF (.mem 0 x.succ) (.mem 0 y.succ)))

def intersection : HF.Formula 0 := .all (.all (ex (meet 2 1 0)))

def level (s U : Fin n) := rename (two U s) GraphKit.levelFormula

def sub (p U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 p.succ) (.mem 0 U.succ))

def bounded (p t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 p.succ) (inLevelF 0 t.succ))

def lowerBound (p s : Fin n) :=
  ex (andF (.mem 0 s.succ) (bounded p.succ 0))

def levelLaw (s U : Fin n) :=
  andF (sub s U) (.all (iffF (.mem 0 U.succ) (lowerBound 0 s.succ)))

def levelAt (s : Fin n) :=
  (ordinalFormula s).imp (.all ((level s.succ 0).imp (levelLaw s.succ 0)))

def Q : HF.Formula 1 := levelAt 0

def chain (g s x y z : Fin n) :=
  (stepF g s x y).imp ((stepF g s y y).imp ((stepF g s y z).imp (stepF g s x z)))

def allChains (g s : Fin n) : HF.Formula n :=
  .all (.all (.all (chain g.succ.succ.succ s.succ.succ.succ 2 1 0)))

def atStage (s g : Fin n) :=
  (regularF s).imp ((history g s).imp (allChains g s))

def C : HF.Formula 2 := atStage 0 1

theorem intersectionDepth : depth intersection = 13 := by decide

theorem boundedDepth (x t : Fin n) : depth (bounded x t) ≤ 62 := by
  have h := dep_in 0 t.succ
  simp only [bounded,depth]
  omega

theorem lowerDepth (x t : Fin n) : depth (lowerBound x t) ≤ 68 := by
  have h := boundedDepth x.succ 0
  simp only [lowerBound,depth_ex,depth_and,depth]
  omega

theorem levelDepth (s U : Fin n) : depth (level s U) ≤ 47 := by
  rw [level,depth_rename]
  decide

theorem levelLawDepth (s U : Fin n) : depth (levelLaw s U) ≤ 76 := by
  have h := lowerDepth 0 s.succ
  simp only [levelLaw,sub,iffF,depth_and,depth]
  omega

theorem levelAtDepth (s : Fin n) : depth (levelAt s) ≤ 80 := by
  have h := levelLawDepth s.succ 0
  have k := levelDepth s.succ 0
  have j : depth (ordinalFormula s) ≤ 40 := of_decide_eq_true rfl
  simp only [levelAt,depth]
  omega

theorem Qdepth : depth Q ≤ 80 := levelAtDepth 0

theorem regDepth (s : Fin n) : depth (regularF s) ≤ 200 := by
  rw [regularF,depth_rename]
  exact regularDepth

open private Change.historyDepth from Hub.CodeForceCongruence

theorem histDepth (g s : Fin n) : depth (history g s) ≤ 350 := Change.historyDepth ..

theorem chainDepth (g s x y z : Fin n) : depth (chain g s x y z) ≤ 343 := by
  have a := dep_step g s x y
  have b := dep_step g s y y
  have c := dep_step g s y z
  have f := dep_step g s x z
  simp only [chain,depth]
  omega

theorem stageDepth (s g : Fin n) : depth (atStage s g) ≤ 352 := by
  have h := histDepth g s
  have r := regDepth s
  have k := chainDepth g.succ.succ.succ s.succ.succ.succ 2 1 0
  simp only [atStage,allChains,depth]
  omega

theorem Cdepth : depth C ≤ 352 := stageDepth 0 1

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  equality : Equality Ω
  meet : closedAtInput intersection ∈ Ω
  levels : closedAtInput (close (inductionF Q)) ∈ Ω
  steps : closedAtInput (close (inductionF C)) ∈ Ω

def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput (close (inductionF C)) :: closedAtInput (close (inductionF Q)) :: Ω

theorem augmentBackground (b : Background Ω) : Background (augment Ω) :=
  (b.consClosed (Foundation.ordinary Q (by decide) (Qdepth.trans (by decide)))
    le_rfl le_rfl).consClosed (Foundation.ordinary C (by decide) (Cdepth.trans (by decide)))
      le_rfl le_rfl

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMeetRaw
section




/-! # Binary intersection of two hereditary names

The declared class uses literal membership in the first set
and quotient membership in the second. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawMeet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open GraphKit (Test standard)
open CodeInduction.Quot.Input (add)
open Local (Pred)
open Local.RankStep (B)
open private Local.outerTheorem from Hub.CodeCoordBase
open private GraphKit.transitivity GraphKit.containment from Q5Bounds.Q5.Lower.GraphFacts
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

abbrev I (F : Ctx) := Variable F Kind.raw
abbrev up (x : I F) : I (.raw :: F) := .there x
abbrev mark (t a : I F) := below (nm t) (nm a)
abbrev keep (t a b : I F) := (lit t a).conj (mem t b)
abbrev point (t a b c : I F) : Form F := (lit t c).iff (keep t a b)
abbrev law (a b c : I F) : Form F :=
  Formula.forallFreeTop Kind.raw (point .here (up a) (up b) (up c))

abbrev base := add (add context)
abbrev D : Ctx := .cls :: B
abbrev T : Ctx := .raw :: D
abbrev X : Cls D := .fvar .here
abbrev a : I D := .there (.there .here)
abbrev b : I D := .there .here
abbrev entry : Pred T := Q5Bounds.Frontend.belongs top
  ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev issued : Form T := (mark (up a) .here).conj
  (((lit .here (up .here)).iff ((mark .here (up .here)).conj entry)).forallFreeTop Kind.raw)
abbrev test : Pred B := keep .here (up (up .here)) (up .here)
abbrev classified := classLaw test :: liftHyps .cls base
abbrev opened := issued :: liftHyps .raw classified
abbrev check := liftHyps .raw opened
abbrev claim := law (up (up .here) : I (.raw :: B)) (up .here) .here

private theorem issue : Deduction classified (issued.existsFreeTop Kind.raw) 5961 140 := by
  have d := (((((Local.outerTheorem.lift .raw).weaken (guard top)).lift .raw).weaken
    (guard top)).lift .cls)
  apply ((((d.allEBound (nm a)).allEBound X).allEBound X).weaken (classLaw test)).enlarge
    <;> decide +kernel

private theorem marked : Deduction check ((lit .here (up (up a))).imp
    ((mark (up (up a)) (up .here)).imp (mark .here (up .here)))) 5961 124 := by
  have h : Test.deduction GraphKit.containment ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.head _))
  have h' : Test.deduction GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have place {u} (e : Deduction context u 5961 108) :=
    (((((((((e.lift .raw).weaken (guard top)).lift .raw).weaken (guard top)).lift .cls).weaken
      (classLaw test)).lift .raw).weaken issued).lift .raw)
  have l := place (Source.Forcing.Realize.Critical.test h)
  have r := place (Source.Forcing.Realize.Critical.test h')
  have x := (l.allEBound (nm (up (up a)))).allEBound top
  have y := ((r.allEBound (nm (up .here))).allEBound (nm (up (up a)))).allEBound top
  apply (((y.weaken _).mp ((x.weaken _).mp (.hyp .here))).intro).enlarge <;> decide +kernel

private theorem renameMem {G H : Ctx} (ρ : VariableRenaming G H) (u v : I G) :
    (mem u v).renameFree ρ = mem (ρ u) (ρ v) := by
  rw [show Formula.renameFree (σ := language) ρ (mem u v) =
      inst (mem u v) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming _ _).symm,mem,subst_quotientMember]
  rfl

private theorem shift : (classLaw test).weakenFree Kind.raw =
    (entry.iff (keep .here (up (up a)) (up (up b)))).forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((mem .here (up .here : I (.raw :: B))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
  rw [renameMem,renameMem]
  rfl

private theorem atClass : Deduction check (entry.iff (keep .here (up (up a)) (up (up b))))
    5961 120 := by
  have d : Deduction classified (classLaw test) 0 0 := .hyp .here
  have q := (d.lift .raw).weaken issued
  rw [shift] at q
  apply (Local.Owner.opened q).enlarge <;> decide +kernel

open private Local.Owner.compare from Hub.CodeCoordBase

private theorem atPoint : Deduction check (point .here (up (up a)) (up (up b)) (up .here))
    5961 150 := by
  have h : Deduction opened issued 0 0 := .hyp .here
  obtain ⟨p,pr,ph⟩ := Local.Owner.opened h.right
  obtain ⟨q,qr,qh⟩ := atClass
  obtain ⟨r,rr,rh⟩ := h.left.lift .raw
  obtain ⟨s,sr,sh⟩ := marked
  refine ⟨Local.Owner.compare p q r s,?_,?_⟩
  · simp only [Local.Owner.compare,rank_iffI,rank_andI,rank_forward,rank_backward,rank_left,
      rank_right,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | exact qr | exact sr | exact pr.trans (by decide +kernel) |
      exact rr.trans (by decide +kernel) | decide +kernel
  · simp only [Local.Owner.compare,height_iffI,height_andI,height_forward,height_backward,
      height_left,height_right,height]
    repeat' first | apply max_le | apply Nat.succ_le_succ
    all_goals first | exact ph.trans (by decide) | exact qh.trans (by decide) | exact rh.trans (by decide) | exact sh.trans (by decide) | decide

private theorem byTest {q : Form B}
    (d : Deduction classified (q.weakenFree Kind.cls) 5961 160)
    (kq : formulaRank q ≤ 2520) : Deduction base q 5961 164 := by
  obtain ⟨u,ur,uh⟩ := d
  refine ⟨Proof.classCase test u,?_,?_⟩
  · apply (rank_classCase u).trans
    have kt : formulaRank test ≤ 100 := by decide +kernel
    have l : B.length ≤ 20 := by decide +kernel
    omega
  · rw [height_classCase]
    have l : B.length ≤ 20 := by decide +kernel
    have m : 2 * (Kind.raw :: Kind.raw :: Uniform.inputScope).length + base.length ≤ 100 := by decide +kernel
    omega

abbrev issuedLaw : Form T := law (up a) (up b) .here

theorem select : Deduction base (claim.existsFreeTop Kind.raw) 5961 164 := by
  apply byTest
  · have e : Formula.weakenFree (σ:=language) Kind.cls (claim.existsFreeTop Kind.raw : Form B) =
        Formula.existsFreeTop (σ:=language) Kind.raw issuedLaw := by
      change (Formula.existsFreeTop (σ:=language) Kind.raw claim).renameFree
        (VariableRenaming.weaken Kind.cls) = _
      rw [Q5Bounds.Frontend.Sets.rename_exists,claim,law,rename_forall]
      apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
      apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
      refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
      change (mem .here (up (up .here) : I (.raw :: .raw :: B))).renameFree
        (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))) = _
      rw [renameMem]
      rfl
    rw [e]
    obtain ⟨p,pr,ph⟩ := issue
    obtain ⟨q,qr,qh⟩ := atPoint.allI
    refine ⟨p.exE q.exIHere,?_,?_⟩
    · erw [rank_exE,rank_exIHere]
      have rk : q.rank ≤ 5961 := qr.trans (by decide +kernel)
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | exact pr | exact rk | decide +kernel
    · erw [height_exE,height_exIHere]
      omega
  all_goals decide +kernel

end Q5Bounds.Frontend.SetProof.RawMeet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMeetRaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionOwner
section



/-! # Declaring the literal grandchildren of a guarded raw name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawUnion
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical.Local.RankStep (S B D T)
abbrev Idx (F : Ctx) := Variable F Kind.raw
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

abbrev up (x : Idx F) : Idx (.raw :: F) := .there x
abbrev lower (t a : Idx F) := ScopeCalculus.below (nm t) (nm a)
abbrev path (t a : Idx F) : Form F :=
  ((lit .here (up a)).conj (lit (up t) .here)).existsFreeTop Kind.raw
abbrev point (a b t : Idx F) :=
  (lit t b).iff ((lower t b).conj (path t a))
abbrev law (a b : Idx F) : Form F :=
  (lower a b).conj ((point (up a) (up b) .here).forallFreeTop Kind.raw)

abbrev owner : Form B := law (.there .here) .here
abbrev test : Form (.raw :: S) := path .here (.there .here)
abbrev classTest : Form D := classLaw test
abbrev classified := classTest :: liftHyps .cls Local.RankStep.base
abbrev opened := Local.RankStep.issued :: liftHyps .raw classified
abbrev check := liftHyps .raw opened
abbrev src : Idx T := .there (.there .here)
abbrev issuedAt : Form T := law src .here

private theorem declared : Deduction opened Local.RankStep.issued 0 0 := .hyp .here

private theorem classAt :
    Deduction check (Local.RankStep.elemX.iff (path .here (up src))) 100 4 := by
  have d : Deduction classified classTest 0 0 := .hyp .here
  have u := (d.lift .raw).weaken Local.RankStep.issued
  change Deduction opened ((Local.RankStep.elemX.iff
    (path .here (up src))).forallFreeTop Kind.raw) _ _ at u
  apply (Local.Owner.opened u).enlarge <;> decide +kernel

private abbrev localPoint : Form (.raw :: T) :=
  (Local.RankStep.child D).iff ((Local.RankStep.mark D).conj (path .here (up src)))

private theorem state : Deduction check localPoint 100 14 := by
  have out : Deduction check Local.RankStep.ownerLaw 100 3 := by
    apply (Local.Owner.opened declared.right).enlarge <;> decide +kernel
  obtain ⟨h,hr,hh⟩ := out
  obtain ⟨l,lr,lh⟩ := classAt
  let d : Proof check localPoint := by
    refine .iffI (.intro ?_) (.intro ?_)
    · have p := (h.forward.weaken (Local.RankStep.child D)).mp (.hyp .here)
      exact p.left.andI ((l.forward.weaken _).mp p.right)
    · refine (h.backward.weaken _).mp (.andI ?_ ?_)
      · exact Proof.left (.hyp .here)
      · exact (l.backward.weaken _).mp (Proof.right (.hyp .here))
  refine ⟨d,?_,?_⟩
  · simp only [d,rank_iffI,rank_andI,rank_left,rank_right,rank_forward,
      rank_backward,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | decide +kernel
  · simp only [d,height_iffI,height_andI,height_left,height_right,
      height_forward,height_backward,height]
    omega

private theorem result : Deduction opened issuedAt 100 16 := by
  apply (declared.left.andI state.allI).enlarge <;> decide +kernel

theorem obtainOwner : Deduction Local.RankStep.base (owner.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=test)
  · change Deduction classified (issuedAt.existsFreeTop Kind.raw) _ _
    obtain ⟨d,dr,dh⟩ := Local.RankStep.issue.weaken classTest
    obtain ⟨u,ur,uh⟩ := result
    refine ⟨d.exE u.exIHere,?_,?_⟩
    · erw [rank_exE,rank_exIHere]
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | decide +kernel | exact ur.trans (by decide : 100 ≤ 5961)
    · erw [height_exE,height_exIHere]
      omega
  all_goals decide +kernel

theorem lawAt (h : Ref Γ (law a b)) (t : Idx F) : Deduction Γ (point a b t) 100 2 := by
  have p : Deduction Γ (law a b) 0 0 := .hyp h
  apply (p.right.allE (nm t)).enlarge <;> exact of_decide_eq_true rfl

theorem takePath (h : Ref Γ (law a b)) (m : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (path t a) 100 5 := by
  obtain ⟨l,lr,lh⟩ := lawAt h t
  obtain ⟨u,ur,uh⟩ := m
  refine ⟨(l.forward.mp u).right,?_,?_⟩
  · rw [rank_right,Proof.rank,rank_forward]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | exact of_decide_eq_true rfl
  · rw [height_right,height,height_forward]
    omega

theorem childGuard (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 d)
    (m : Deduction Γ (lit w a) 100 1) :
    Deduction Γ (guard (nm w)) 100 (max d 63 + 3) := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 (max d 63+1) := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm w)).mp m).enlarge (of_decide_eq_true rfl)
  omega

abbrev withSource := guard top :: Local.RankStep.base
abbrev scope := owner :: liftHyps .raw withSource

theorem ownerGuard : Deduction scope (guard top) 100 82 := by
  let u : Idx B := .there .here
  let Δ := lit .here (up (.here : Idx B)) :: liftHyps .raw scope
  let P := (lit .here (up (up u))).conj (lit (up .here) .here)
  let Ξ := P :: liftHyps .raw Δ
  have a : Deduction Δ (path .here (up u)) 100 5 :=
    takePath (a:=up u) (b:=up .here) (t:=.here) (.there .here) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have t : Deduction Ξ P 0 0 := .hyp .here
  have g : Deduction Ξ (guard (nm (up (up u)))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have w := childGuard (w:=.here) (by decide) (by decide) g
    (t.left.enlarge (of_decide_eq_true rfl) le_rfl)
  have z := childGuard (w:=up .here) (by decide) (by decide) w
    (t.right.enlarge (of_decide_eq_true rfl) le_rfl)
  have c : Deduction scope (Local.RankStep.guardedChildren S) 100 80 := by
    apply (a.exE (q:=guard top) z).intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren S :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

end Q5Bounds.Frontend.SetProof.RawUnion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionOwner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnionForward
section




/-! # Lifting literal grandchildren to guarded quotient membership -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawUnion
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical.Local.RankStep (S B D T)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open ForcedFinish.Link (both quantified)
open private Quot.moveMem Quot.moveEp from Hub.CodeRankDown

theorem pairIntro {P Q : Form F} (h : formulaRank P ≤ 512) (k : formulaRank Q ≤ 512)
    (a : Deduction Γ P 32768 d) (b : Deduction Γ Q 32768 d) :
    Deduction Γ (both P Q) 32768 (d+4) := by
  have r : Deduction (P.imp (Q.imp .falsum) :: Γ) (P.imp (Q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem freshWitness {P : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (h : formulaRank P ≤ 512) (g : Deduction Ξ (guard top) 32768 d)
    (a : Deduction Ξ P 32768 d) :
    Deduction Ξ ((quantified P).weakenFree Kind.raw) 32768 (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (P.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have c : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have t : Deduction (no :: Ξ) test 32768 1 := by
    let r : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) r,?_,?_⟩
    · have z : r.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,c]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (g.weaken _)).mp (a.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,c]; omega
  · omega

def joined (z a : Idx F) : Form F :=
  ForcedFinish.Link.Accept.pick (mem .here (up a)) (mem (up z) .here)

theorem moveJoined (z a : Idx F) :
    (joined z a).weakenFree Kind.raw = joined (up z) (up a) :=
  ForcedFinish.Link.Accept.Natural.shift Kind.raw
    (VonNeumannArithmetic.ex (VonNeumannArithmetic.andF (.mem 0 2) (.mem 1 0)))
    (SetArithmetic.two (nm z) (nm a))

theorem joinedRank (z a : Idx F) : formulaRank (joined z a) ≤ 80 := by
  have c : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have l := memRank .here (up a)
  have r := memRank (up z) .here
  simp only [joined,ForcedFinish.Link.Accept.pick,quantified,both,formulaRank_all,formulaRank,c]
  omega

theorem takePick {u : Form F} (r : formulaRank u ≤ 256)
    (m : Deduction Γ (mem z b) 32768 d)
    (k : Deduction (Quot.pick z b :: liftHyps .raw Γ) (u.weakenFree Kind.raw) 32768 d) :
    Deduction Γ u 32768 (d+4) := by
  rw [memOpen] at m
  apply (m.exE (q:=u) (b:=Quot.pick z b) k).enlarge
  · have t := pickRank z b; omega
  · omega

theorem litOfPick (i : Ref Γ ((lit t b).conj (ep z t))) :
    Deduction Γ (lit t b) 100 1 := by
  have d := Deduction.hyp i
  apply d.left.enlarge _ le_rfl
  have r := epRank z t
  have l : formulaRank (lit t b) = 0 := rfl
  simp only [formulaRank,l]; omega

theorem eqOfPick (i : Ref Γ ((lit t b).conj (ep z t))) :
    Deduction Γ (ep z t) 100 1 := by
  have d := Deduction.hyp i
  apply d.right.enlarge _ le_rfl
  have r := epRank z t
  have l : formulaRank (lit t b) = 0 := rfl
  simp only [formulaRank,l]; omega

theorem pathJoined (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (p : Merge.pairs Γ 140) (g : Ref Γ (guard (nm a)))
    (h : Deduction Γ (path t a) 100 5) (e : Deduction Γ (ep z t) 100 1) :
    Deduction Γ (joined z a) 32768 14015 := by
  let b := (lit .here (up a)).conj (lit (up t) .here)
  let Δ := b :: liftHyps .raw Γ
  have d : Deduction Δ b 0 0 := .hyp .here
  have v := Diagonal.reflexive (Γ:=Δ) .here
    (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    (((Merge.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  have e' : Deduction Δ (ep (up z) (up t)) 100 3 := by
    rw [← Quot.moveEp]
    exact (e.lift .raw).weaken _
  have l := Quot.put (z:=.here) (a:=up a) (d:=14000)
    (d.left.enlarge (of_decide_eq_true rfl) (by decide)) v
  have r := Quot.put (z:=up t) (a:=.here) (d:=14000)
    (d.right.enlarge (of_decide_eq_true rfl) (by decide)) (e'.enlarge (by decide) (by decide))
  have bothAt := pairIntro ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
    (l.enlarge (by decide) le_rfl) (r.enlarge (by decide) le_rfl)
  have ga : Deduction Δ (guard (nm (up a))) 100 2 := by
    have u := ((Deduction.hyp g).lift .raw).weaken b
    exact u.enlarge (by decide) le_rfl
  have live := childGuard (w:=.here) (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega) ga
    (d.left.enlarge (of_decide_eq_true rfl) le_rfl)
  have body : Deduction Δ ((joined z a).weakenFree Kind.raw) 32768 14011 := by
    refine freshWitness ?_ (live.enlarge (by decide) (by decide)) bothAt
    have c := memRank .here (up a)
    have u := memRank (up z) .here
    simp only [both,formulaRank]; omega
  apply (h.exE (q:=joined z a) body).enlarge
  · have r := joinedRank z a
    have s : formulaRank b ≤ 5 := of_decide_eq_true rfl
    change max 100 (max 32768 (max (formulaRank b) (formulaRank (joined z a)+1)+4)) ≤ 32768
    omega
  · decide

abbrev CtxZ : Ctx := Kind.raw :: B
abbrev Z : Idx CtxZ := .here
abbrev A : Idx CtxZ := .there (.there .here)
abbrev H : Idx CtxZ := .there .here
abbrev candidate := guard top :: liftHyps .raw scope

theorem atCandidate : Merge.pairs candidate 114 :=
  Quot.Input.pairsAdd ((Merge.liftPairs .raw (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken owner)

theorem outgoing : Deduction candidate ((mem Z H).imp (joined Z A)) 32768 14020 := by
  let Δ := mem Z H :: candidate
  let Ξ := Quot.pick Z H :: liftHyps .raw Δ
  have p : Merge.pairs Ξ 117 :=
    (Merge.liftPairs .raw (atCandidate.weaken (mem Z H))).weaken _
  have i : Ref Ξ ((lit .here (up H)).conj (ep (up Z) .here)) := .here
  have j : Ref Ξ (law (up A) (up H)) := .there (.there (.there .here))
  have l := takePath j (litOfPick i)
  have g : Ref Ξ (guard (nm (up A))) := .there (.there (.there (.there .here)))
  have s := pathJoined (by decide) (by decide) (p.enlarge le_rfl (by decide)) g l (eqOfPick i)
  rw [← moveJoined] at s
  have b := takePick (b:=H) (z:=Z) (u:=joined Z A) (d:=14015)
    ((joinedRank ..).trans (by decide)) ((Deduction.hyp .here).enlarge (by decide)
      (by decide)) s
  apply b.intro.enlarge _ le_rfl
  have a := joinedRank Z A
  have c := memRank Z H
  simp only [formulaRank]; omega

end Q5Bounds.Frontend.SetProof.RawUnion
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnionForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeUnion
section



/-! # Transport a quotient member along a literal path and apply both order tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawUnion
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical.Local.RankStep (S B D T)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open ForcedFinish.Link (both quantified)
open private Quot.moveMem Quot.moveEp from Hub.CodeRankDown
open private Q5Bounds.Q5.Lower.GraphKit.transitivity Q5Bounds.Q5.Lower.GraphKit.containment
  from Q5Bounds.Q5.Lower.GraphFacts

def containment (F : Ctx) : Form F :=
  (((lit .here (.there .here)).imp (lower .here (.there .here))).forallFreeTop Kind.raw
    |>.forallFreeTop Kind.raw)

def transitive (F : Ctx) : Form F :=
  (((lower .here (.there .here)).imp ((lower (.there .here) (.there (.there .here))).imp
    (lower .here (.there (.there .here))))).forallFreeTop Kind.raw
    |>.forallFreeTop Kind.raw |>.forallFreeTop Kind.raw)

structure OrderTests (Γ : Assumptions F) (d : Nat) : Prop where
  down : Deduction Γ (containment F) 5961 d
  trans : Deduction Γ (transitive F) 5961 d

theorem tests : OrderTests context 108 := by
  have c : GraphKit.Test.deduction Q5Bounds.Q5.Lower.GraphKit.containment ∈
      GraphKit.standard requests := List.mem_append_left _ (.tail _ (.head _))
  have t : GraphKit.Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈
      GraphKit.standard requests := List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  exact ⟨Source.Forcing.Realize.Critical.test c,Source.Forcing.Realize.Critical.test t⟩

theorem OrderTests.lift (o : OrderTests Γ d) : OrderTests (liftHyps .raw Γ) (d+1) :=
  ⟨o.down.lift .raw,o.trans.lift .raw⟩

theorem OrderTests.weaken (o : OrderTests Γ d) (q : Form F) : OrderTests (q :: Γ) (d+1) :=
  ⟨o.down.weaken q,o.trans.weaken q⟩

theorem OrderTests.step (o : OrderTests Γ 123)
    (h : Deduction Γ (lit t a) 100 1) (i : Deduction Γ (lower a b) 6000 d) :
    Deduction Γ (lower t b) 6000 (max d 127+1) := by
  have y : Deduction Γ ((lit t a).imp (lower t a)) 5961 125 := by
    apply ((o.down.allEBound (nm a)).allEBound (nm t)).enlarge <;> exact of_decide_eq_true rfl
  have v : Deduction Γ ((lower t a).imp ((lower a b).imp (lower t b))) 5961 126 := by
    apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm t)).enlarge
      <;> exact of_decide_eq_true rfl
  exact ((v.mp (y.mp h)).mp i).enlarge (by decide) le_rfl

theorem store (o : OrderTests Γ 123) (h : Ref Γ (law a b))
    (l : Deduction Γ (lit w a) 100 1) (r : Deduction Γ (lit t w) 100 1) :
    Deduction Γ (lit t b) 6000 135 := by
  have x : Deduction Γ (law a b) 0 0 := .hyp h
  have p : Deduction Γ (path t a) 6000 4 := by
    let body := (lit .here (up a)).conj (lit (up t) .here)
    have m' : Deduction Γ (body.instantiateFreeTop (nm w)) 6000 3 :=
      (l.andI r).enlarge (of_decide_eq_true rfl) le_rfl
    obtain ⟨m,mr,mh⟩ := m'
    refine ⟨.exI body (nm w) m,?_,?_⟩
    · rw [rank_exI]; exact max_le mr (of_decide_eq_true rfl)
    · rw [height_exI]; omega
  have ab : Deduction Γ (lower a b) 6000 1 := x.left.enlarge (of_decide_eq_true rfl) le_rfl
  have u := o.step r (o.step l ab)
  apply ((lawAt h t).backward.mp (u.andI p)).enlarge <;> exact of_decide_eq_true rfl

abbrev negative := joined Z A :: candidate
abbrev witness := mem (up Z) .here :: mem .here (up A) :: guard top :: liftHyps .raw negative
abbrev v : Idx (.raw :: CtxZ) := .here
abbrev firstRep := Quot.pick v (up A) :: liftHyps .raw witness
abbrev secondRep := Quot.pick (up (up Z)) .here :: liftHyps .raw firstRep

theorem orderAtReps : OrderTests secondRep 123 := by
  have start : OrderTests candidate 114 :=
    (((tests.lift.weaken _).lift.weaken _).lift.weaken _)
  have first : OrderTests witness 119 :=
    ((((start.weaken _).lift.weaken _).weaken _).weaken _)
  exact (first.lift.weaken _).lift.weaken _

theorem transfer : Deduction firstRep (mem (up (up Z)) .here) 32768 14102 := by
  have i : Ref firstRep ((lit .here (up (up A))).conj (ep (up v) .here)) := .here
  have step := eqOfPick i
  let Δ := ep (up v) .here :: firstRep
  have p : Merge.pairs witness 119 :=
    (((Merge.liftPairs .raw (atCandidate.weaken _)).weaken _).weaken _).weaken _
  have r : Merge.pairs Δ 122 := ((Merge.liftPairs .raw p).weaken _).weaken _
  have m : Ref Δ (mem (up (up Z)) (up v)) := by
    unfold Δ
    rw [← Quot.moveMem]
    exact .there (.there .here)
  have u := Quot.Move.container (x:=up v) (y:=.here) (r.enlarge le_rfl (by decide))
    (by decide) (by decide) .here m
  apply (step.cut u).enlarge _ (by decide)
  have s := epRank (up v) .here
  have q := memRank (up (up Z)) .here
  simp only [formulaRank]; omega

theorem fromLiteral : Deduction secondRep (mem (up (up (up Z))) (up (up (up H)))) 32768 203 := by
  have h : Ref secondRep (law (up (up (up A))) (up (up (up H)))) :=
    .there (.there (.there (.there (.there (.there (.there .here))))))
  have i : Ref secondRep ((lit .here (up .here)).conj (ep (up (up (up Z))) .here)) :=
    .here
  have l : Deduction secondRep (lit (up .here) (up (up (up A)))) 100 1 := by
    have g : Deduction secondRep
        ((lit (up .here) (up (up (up A)))).conj (ep (up (up v)) (up .here))) 0 0 := by
      rw [← Quot.moveEp]
      exact .hyp (.there .here)
    apply g.left.enlarge _ le_rfl
    have r := epRank (up (up v)) (up .here)
    have z : formulaRank (lit (up .here) (up (up (up A)))) = 0 := rfl
    simp only [formulaRank,z]; omega
  have hit := store orderAtReps h l (litOfPick i)
  exact (Quot.put (d:=200) (hit.enlarge (by decide) (by decide))
    ((eqOfPick i).enlarge (by decide) (by decide))).enlarge (by decide) le_rfl

theorem incoming : Deduction candidate ((joined Z A).imp (mem Z H)) 32768 14233 := by
  have s : Deduction firstRep (mem (up (up Z)) (up (up H))) 32768 14106 := by
    refine takePick ((memRank ..).trans (by decide)) transfer ?_
    rw [Quot.moveMem]
    exact fromLiteral.enlarge le_rfl (by decide)
  have t : Deduction witness (mem (up Z) (up H)) 32768 14110 := by
    refine takePick (b:=up A) (z:=v) (d:=14106) ((memRank ..).trans (by decide))
      ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide)) ?_
    rw [Quot.moveMem]
    exact s
  have m : Deduction negative (mem Z H) 32768 14232 := by
    refine ForcedFinish.Link.Accept.Natural.deliver (d:=14200)
      (a:=mem .here (up A)) (b:=mem (up Z) .here)
      ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
      ((memRank ..).trans (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide)) ?_
    rw [Quot.moveMem]
    exact t.enlarge le_rfl (by decide)
  apply m.intro.enlarge _ le_rfl
  have r := joinedRank Z A
  have s := memRank Z H
  simp only [formulaRank]; omega

open ForcedFinish.Link (both quantified)
abbrev atMember : Form CtxZ := both ((mem Z H).imp (joined Z A)) ((joined Z A).imp (mem Z H))
abbrev description : Form B := ((guard top).imp atMember).forallFreeTop Kind.raw

theorem descRank : formulaRank description ≤ 256 := by
  have a := joinedRank Z A
  have b := memRank Z H
  have g : formulaRank (guard (top : Raw CtxZ)) = 11 := rfl
  simp only [description,atMember,both,formulaRank_all,formulaRank,g]
  omega

theorem describe : Deduction scope description 32768 14239 := by
  have a := joinedRank Z A
  have b := memRank Z H
  have m : Deduction candidate atMember 32768 14237 := by
    apply pairIntro _ _ (outgoing.enlarge le_rfl (by decide)) incoming
    all_goals rw [formulaRank]; omega
  have g : formulaRank (guard (top : Raw CtxZ)) = 11 := rfl
  apply m.intro.allI.enlarge _ le_rfl
  simp only [atMember,both,formulaRank,g]
  omega

theorem existsAt : Deduction withSource (quantified description) 32768 14247 := by
  have g := ownerGuard.enlarge (show 100 ≤ 32768 by decide) (show 82 ≤ 14239 by decide)
  have body := freshWitness (descRank.trans (by decide)) g describe
  have chosen := obtainOwner.weaken (guard top)
  apply (chosen.exE (q:=quantified description) body).enlarge _ (by decide)
  have c := descRank
  have m : formulaRank owner ≤ 100 := by decide +kernel
  have u : formulaRank (guard (top : Raw B)) = 11 := rfl
  simp only [quantified,description,formulaRank_all,formulaRank,u] at c m ⊢
  omega

theorem ground : Deduction context
    (GraphKit.ambient (PureZFCore.sentence .union) Fin.elim0) 32768 14249 := by
  have c := descRank
  have u : formulaRank (guard (top : Raw B)) = 11 := rfl
  have v : formulaRank (guard (top : Raw S)) = 11 := rfl
  apply existsAt.intro.allI.enlarge _ le_rfl
  simp only [quantified,description,formulaRank_all,formulaRank,u,v] at c ⊢
  omega

end Q5Bounds.Frontend.SetProof.RawUnion

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)

theorem unionAtSetup :
    Deduction start (Line.read (PureZFCore.sentence .union) Fin.elim0) 32768 14259 :=
  Source.Forcing.Realize.Critical.Local.Vacant.closedAtSetup (p:=PureZFCore.sentence .union)
    RawUnion.ground

def withUnion (Ω : List (HF.Formula 1)) : List (HF.Formula 1) :=
  closedAtInput (PureZFCore.sentence .union) :: Ω

theorem Background.withUnion {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (SetProof.withUnion Ω) :=
  h.consClosed unionAtSetup (by decide) (by decide)

theorem unionInput (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ withUnion Ω :=
  List.mem_cons_self

end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeUnion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMeetPoint
section



/-! # Binary intersection of two hereditary names

The declared class uses literal membership in the first set
and quotient membership in the second. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawMeet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open CodeInduction.Quot.Input (add pairsAdd pairsAtContext)
open Local.RankStep (B)
open ForcedFinish.Link (both quantified)
open RawUnion (pairIntro freshWitness takePick eqOfPick litOfPick childGuard)
open private Quot.moveMem from Hub.CodeRankDown
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder


abbrev scope := claim :: liftHyps .raw base
abbrev subject := add scope
abbrev Subjects : Ctx := .raw :: .raw :: B
abbrev leftSet : I Subjects := up (up (up .here))
abbrev rightSet : I Subjects := up (up .here)
abbrev cutSet : I Subjects := up .here
abbrev z : I Subjects := .here

theorem toPoint {t x y c : I F} (pr : Deduction Γ (point t x y c) 100 10)
    (l : Deduction Γ (lit t c) 100 1) : Deduction Γ (keep t x y) 100 14 := by
  obtain ⟨p,r,h⟩ := pr
  obtain ⟨u,s,k⟩ := l
  refine ⟨p.forward.mp u,?_,?_⟩
  · have m := memRank t y
    have a : formulaRank (lit t x) = 0 := rfl
    have b : formulaRank (lit t c) = 0 := rfl
    rw [Proof.rank,rank_forward]
    simp only [keep,formulaRank,a,b]
    omega
  · rw [height,height_forward]; omega

theorem live : Deduction scope (guard top) 100 84 := by
  let Δ := (lit z cutSet) :: liftHyps .raw scope
  have w : Deduction scope claim 0 0 := .hyp .here
  have h : Deduction Δ (point z leftSet rightSet cutSet) 100 10 := by
    apply ((Local.Owner.opened w).weaken (lit z cutSet)).enlarge <;> decide +kernel
  have i : Deduction Δ (lit z leftSet) 100 15 := by
    have j := toPoint h ((Deduction.hyp .here).enlarge (by decide) (by decide))
    apply j.left.enlarge <;> decide +kernel
  have g : Deduction (lit z leftSet :: Δ) (guard (nm leftSet)) 100 0 :=
    (Deduction.hyp (.there (.there (.there (.there .here))))).enlarge (by decide) le_rfl
  have go := childGuard (w:=z) (by decide) (by decide) g
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have c : Deduction scope (Local.RankStep.guardedChildren B) 100 80 := by
    apply (i.cut go).intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren B :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

theorem pairScope : Merge.pairs subject 116 :=
  pairsAdd ((Merge.liftPairs .raw (pairsAdd (pairsAdd pairsAtContext))).weaken claim)

theorem atSubject : Deduction subject (law leftSet rightSet cutSet) 0 0 := by
  have w : Deduction subject (claim.weakenFree Kind.raw) 0 0 := .hyp (.there .here)
  rw [claim,law,weaken_forall] at w
  have e : (point .here (up (up (up .here) : I (.raw :: B))) (up (up .here)) (up .here)).renameFree
      (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) =
      point .here (up leftSet) (up rightSet) (up cutSet) := by
    refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
    change (mem .here (up (up .here) : I (.raw :: .raw :: B))).renameFree
        (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
    rw [renameMem]
    rfl
  rw [e] at w
  exact w

theorem moveAt {x y c : I F} (p : Merge.pairs Γ 124)
    (sm : F.length ≤ 30) (short : Γ.length ≤ 30)
    (eq : Deduction Γ (ep x y) 16000 1730)
    (m : Deduction Γ (mem y c) 100 20) :
    Deduction Γ (mem x c) 16000 14012 := by
  have t := Compose.transitive (Γ:=Quot.pick y c :: liftHyps .raw Γ)
    (up x) (up y) .here
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    (((Compose.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  exact viaMember t (eq.enlarge (by decide) (by decide)) (m.enlarge (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.RawMeet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMeetPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeMeet
section


/-! # Binary intersection of two hereditary names

The declared class uses literal membership in the first set
and quotient membership in the second. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawMeet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open CodeInduction.Quot.Input (add pairsAdd pairsAtContext)
open Local.RankStep (B)
open ForcedFinish.Link (both quantified)
open RawUnion (pairIntro freshWitness takePick eqOfPick litOfPick childGuard)
open private Quot.moveMem from Hub.CodeRankDown
open private ForcedFinish.Link.Convert.get from Hub.CodeRootPairOrder

abbrev rhs := both (mem z leftSet) (mem z rightSet)
abbrev lhs := mem z cutSet
abbrev reps (Y : I Subjects) (P : Form Subjects) :=
  Quot.pick z Y :: liftHyps .raw (P :: subject)

theorem nextAt (Y : I Subjects) (P : Form Subjects) :
    Deduction (reps Y P) (point .here (up leftSet) (up rightSet) (up cutSet)) 100 10 := by
  apply ((Local.Owner.opened (atSubject.weaken P)).weaken (Quot.pick z Y)).enlarge
    <;> decide +kernel

theorem nextPairs (Y : I Subjects) (P : Form Subjects) : Merge.pairs (reps Y P) 119 :=
  (Merge.liftPairs .raw (pairScope.weaken P)).weaken _

theorem forward : Deduction subject (lhs.imp rhs) 32768 14021 := by
  let Γ := reps cutSet lhs
  have i : Ref Γ ((lit .here (up cutSet)).conj (ep (up z) .here)) := .here
  have k := toPoint (nextAt cutSet lhs) (litOfPick i)
  have e := eqOfPick i
  have m : Deduction Γ (mem (up z) (up leftSet)) 16000 23 :=
    Quot.put (k.left.enlarge (by decide +kernel) (by decide)) (e.enlarge (by decide) (by decide))
  have r := moveAt (Γ:=Γ) (x:=up z) (y:=.here) (c:=up rightSet)
    ((nextPairs cutSet lhs).enlarge le_rfl (by decide)) (by decide) (by decide)
    (e.enlarge (by decide) (by decide)) (k.right.enlarge (by decide +kernel) (by decide))
  have ans : Deduction Γ (rhs.weakenFree Kind.raw) 32768 14016 := by
    change Deduction Γ (both ((mem z leftSet).weakenFree Kind.raw)
      ((mem z rightSet).weakenFree Kind.raw)) _ _
    rw [Quot.moveMem,Quot.moveMem]
    exact pairIntro ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
      (m.enlarge (by decide) (by decide)) (r.enlarge (by decide) le_rfl)
  have out := takePick (u:=rhs) (Γ:=lhs :: subject) (z:=z) (b:=cutSet)
    (by decide +kernel) ((Deduction.hyp .here).enlarge (by decide) (by decide)) ans
  apply out.intro.enlarge <;> decide +kernel

theorem backward : Deduction subject (rhs.imp lhs) 32768 14036 := by
  let Γ := reps leftSet rhs
  have i : Ref Γ ((lit .here (up leftSet)).conj (ep (up z) .here)) := .here
  have e := eqOfPick i
  have h : Deduction (rhs :: subject) rhs 100 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get (by decide +kernel) h
  have old : Deduction Γ (mem (up z) (up rightSet)) 100 10 := by
    rw [← Quot.moveMem]
    exact (r.lift .raw).weaken _
  have p := (nextPairs leftSet rhs).weaken (ep (up z) .here)
  have rev := Move.swap (x:=up z) (y:=.here) (p.enlarge le_rfl (by decide))
    (by decide) (by decide) .here
  have m := moveAt (p.enlarge le_rfl (by decide)) (by decide) (by decide) rev
    ((old.weaken _).enlarge le_rfl (by decide))
  have into : Deduction Γ (mem .here (up rightSet)) 16000 14014 := by
    apply (e.cut m).enlarge <;> decide +kernel
  have w : Deduction Γ (lit .here (up cutSet)) 16000 14017 := by
    apply ((nextAt leftSet rhs).backward.mp ((litOfPick i).andI into)).enlarge <;> decide +kernel
  have ans := Quot.put w (e.enlarge (by decide) (by decide))
  rw [← Quot.moveMem] at ans
  have out := takePick (u:=lhs) (Γ:=rhs :: subject) (z:=z) (b:=leftSet) (d:=14024)
    (by decide +kernel) (l.enlarge (by decide) (by decide)) (ans.enlarge (by decide) (by decide))
  apply out.intro.enlarge <;> decide +kernel

abbrev description : Form (.raw :: B) :=
  ((guard top).imp (both (lhs.imp rhs) (rhs.imp lhs))).forallFreeTop Kind.raw

theorem describe : Deduction scope description 32768 14042 := by
  have p := pairIntro (by decide +kernel) (by decide +kernel)
    (forward.enlarge le_rfl (by decide : 14021 ≤ 14036)) backward
  apply p.intro.allI.enlarge <;> decide +kernel

theorem existsAt : Deduction base (quantified description) 32768 14050 := by
  have p := freshWitness (by decide +kernel) (live.enlarge (by decide) (by decide)) describe
  apply (select.exE (q:=quantified description) p).enlarge <;> decide +kernel

theorem ground : Deduction context
    (GraphKit.ambient Order.Compose.intersection Fin.elim0) 32768 14054 := by
  apply existsAt.intro.allI.intro.allI.enlarge <;> decide +kernel

theorem intersectionAtSetup : Deduction ForcedFinish.start
    (Line.read Order.Compose.intersection Fin.elim0) 32768 14064 :=
  Local.Vacant.closedAtSetup (p:=Order.Compose.intersection) ground

theorem addIntersection {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput Order.Compose.intersection :: Ω) :=
  h.consClosed intersectionAtSetup (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.RawMeet
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeMeet
