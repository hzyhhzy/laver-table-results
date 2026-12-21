import Hub.CodeRowMPContext
import Hub.CodeDecoderReachOpen
import Hub.CodeDecoderDifferenceInduction
import Hub.CodeDecoderExchange
import Hub.CodeSetupArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachSyntax
section



/-! The literal reach matrix at distinct root and target slots. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen

def bad (n : Nat) : HF.Formula n :=
  ex (ex (andF (empty 1) (andF (empty 0) (.mem 1 0))))

def same (a t : Fin n) := ex (andF (.eq 0 a.succ) (.eq 0 t.succ))

def different (a t : Fin n) := (same a t).imp (bad n)

def hop (a l M v : Fin n) := andF (number 0)
  (andF (link a.succ 0) (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ))

def onward (a l M v : Fin n) := ex (hop a l M v)

def step (t l M v : Fin n) := HF.Formula.all <| .imp (number 0)
  (.imp (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ)
    (.imp (different 0 t.succ) (onward 0 l.succ M.succ v.succ)))

def matrix (r t l M v : Fin n) :=
  andF (DecoderArithmetic.Path.multiple l M) (andF (DecoderArithmetic.Path.point r l M v) (andF (DecoderArithmetic.Path.point t l M v) (step t l M v)))

set_option maxHeartbeats 1000000 in
theorem exactReach (r t : Fin n) : pairAt reach r t =
    DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (matrix r.succ.succ.succ t.succ.succ.succ 2 1 0))) := by
  unfold matrix step different bad
  rw [← numeralF,← numeralF]
  rfl

theorem prodMap (f : Fin n → Fin m) (q r M v : Fin n) :
    rename f (DecoderArithmetic.Path.product q r M v) = DecoderArithmetic.Path.product (f q) (f r) (f M) (f v) := by
  rw [DecoderArithmetic.Path.product,Children.renameFormula,Decoder.four_map,DecoderArithmetic.Path.product]

theorem pointMap (f : Fin n → Fin m) (r l M v : Fin n) :
    rename f (DecoderArithmetic.Path.point r l M v) = DecoderArithmetic.Path.point (f r) (f l) (f M) (f v) := by
  simp only [DecoderArithmetic.Path.point,Line.rename_and,DecoderArithmetic.Path.boundMap,DecoderArithmetic.Path.divides,Line.rename_ex,
    DecoderArithmetic.Path.factor,Line.rename_number,prodMap]
  rfl

theorem linkMap (f : Fin n → Fin m) (a t : Fin n) :
    rename f (link a t) = link (f a) (f t) := by rw [link,Children.renamePairAt,link]

theorem hopMap (f : Fin (n+1) → Fin m) (a l M v : Fin n) :
    rename f (hop a l M v) = andF (number (f 0))
      (andF (link (f a.succ) (f 0)) (DecoderArithmetic.Path.point (f 0) (f l.succ) (f M.succ) (f v.succ))) := by
  rw [hop,Line.rename_and,Line.rename_number,Line.rename_and,linkMap,pointMap]

theorem onwardMap (f : Fin n → Fin m) (a l M v : Fin n) :
    rename f (onward a l M v) = onward (f a) (f l) (f M) (f v) := by
  rw [onward,Line.rename_ex,hopMap]; rfl

theorem diffMap (f : Fin n → Fin m) (a t : Fin n) :
    rename f (different a t) = different (f a) (f t) := by
  simp only [different,same,bad,Line.rename_ex,Line.rename_and,empty,rename]
  rfl

theorem stepMap (f : Fin n → Fin m) (t l M v : Fin n) :
    rename f (step t l M v) = step (f t) (f l) (f M) (f v) := by
  simp only [step,rename,Line.rename_number,pointMap,diffMap,onwardMap]
  rfl

theorem matrixMap (f : Fin n → Fin m) (r t l M v : Fin n) :
    rename f (matrix r t l M v) = matrix (f r) (f t) (f l) (f M) (f v) := by
  simp only [matrix,Line.rename_and,DecoderArithmetic.Path.multipleMap,pointMap,stepMap]

theorem reachSize (r t : Fin n) : depth (pairAt reach r t) ≤ 2000 := by
  have h := depth_rename (two r t) (pairAt reach (0 : Fin 2) 1)
  rw [Children.renamePairAt] at h
  exact h.le.trans (by decide +kernel)

theorem matrixSize (r t l M v : Fin n) : depth (matrix r t l M v) ≤ 2000 := by
  have h := reachSize (0 : Fin 2) 1
  change depth (pairAt reach (0 : Fin 2) 1) ≤ 2000 at h
  rw [exactReach] at h
  simp only [DecoderArithmetic.Path.guard,depth_ex,depth_and] at h
  have h' : depth (matrix (3 : Fin 5) 4 2 1 0) ≤ 2000 := by
    change depth (matrix (0 : Fin 2).succ.succ.succ (1 : Fin 2).succ.succ.succ 2 1 0) ≤ 2000
    omega
  have e := depth_rename (Fin.cases v (Fin.cases M (Fin.cases l (two r t)))) (matrix 3 4 2 1 0)
  rw [matrixMap] at e
  exact e.le.trans h'

theorem sizes (a l M v : Fin n) : depth (DecoderArithmetic.Path.point a l M v) ≤ 2000 ∧
    depth (step a l M v) ≤ 2000 := by
  have h := matrixSize a a l M v
  simp only [matrix,depth_and] at h
  constructor <;> omega

theorem hopSize (a l M v : Fin n) : depth (hop a l M v) ≤ 2100 := by
  have h := (sizes 0 l.succ M.succ v.succ).1
  have s := linkSmall a.succ 0
  have q := DecoderLookup.numberDepth (0 : Fin (n+1))
  rw [hop,depth_and,depth_and]
  omega

theorem onwardSize (a l M v : Fin n) : depth (onward a l M v) ≤ 2200 := by
  have h := hopSize a l M v
  rw [onward,depth_ex]
  omega

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCases
section


/-! The endpoint case split, including the two compiled tests. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

theorem unequal (E : Order.EqEnv Γ) (h : Pf Γ (different a t) 0) :
    Pf Γ ((HF.Formula.eq a t).imp .bot) 256 := by
  let p := HF.Formula.eq a t
  have x : Pf (p :: Γ) (same a t) 38 := by
    have b : Build (p :: Γ) (same a t) Strong.K 38 := by
      apply Build.one (d:=26) a
      exact (done (Order.AtRank.refl (k:=Strong.K) (by decide) (E.push p) a)).and
        (done (get (p:=p) (d:=0) List.mem_cons_self))
    exact b (of_decide_eq_true rfl)
  let u : HF.Formula (n+2) := andF (empty 1) (andF (empty 0) (.mem 1 0))
  let Ξ := u :: (p :: Γ).map (rename (Prepared.shiftSlots n 2))
  have z : Pf Ξ u 0 := get List.mem_cons_self
  have b := z.right (of_decide_eq_true rfl)
  have no : Pf Ξ (.imp (.mem 1 0) .bot) 50 :=
    ((b.left (of_decide_eq_true rfl)).allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf (p :: Γ) (Prepared.telescope n 2 u) 39 := ap (extra p h) x
  have l := Prepared.openBlock (n:=n) (m:=2) (v:=.bot) (u:=u) k
    (ap no (b.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact l.impI.enlarge (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem apart (E : Order.EqEnv Γ) (h : Pf Γ ((HF.Formula.eq a t).imp .bot) 0) :
    Pf Γ (different a t) 256 := by
  let u := andF (HF.Formula.eq 0 a.succ) (.eq 0 t.succ)
  let Ξ := u :: (same a t :: Γ).map (rename Fin.succ)
  have z : Pf Ξ u 0 := get List.mem_cons_self
  have e := (E.push (same a t)).next u
  have c := Order.AtRank.trans (by decide) e
    (Order.AtRank.symm (by decide) e (z.left (of_decide_eq_true rfl))) (z.right (of_decide_eq_true rfl))
  have k : Pf (same a t :: Γ) (same a t) 0 := get List.mem_cons_self
  have l := k.exE (p:=u) (q:=.eq a t) c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b := ap (extra (same a t) h) l
  have y : Pf (same a t :: Γ) (bad n) 200 :=
    (extra ((bad n).imp .bot) b).impI.classical.enlarge (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  exact y.impI.enlarge (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem moveLink (E : Order.EqEnv Γ) (eq : Pf Γ (.eq a t) 0)
    (h : Pf Γ (link t y) 0) : Pf Γ (link a y) 12000 := by
  have b := linkSmall (0 : Fin 2) 1
  have g : Order.AtRank.Agree Strong.K Γ (two t y) (two a y) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · have u := Order.AtRank.refl (k:=Strong.K) (by decide) E y
      exact ⟨pad u (by decide),pad u (by decide)⟩
  have s := Order.AtRank.congr E (link (0 : Fin 2) 1) (by unfold Strong.K; omega) _ _ g (by decide)
  rw [link,Children.renamePairAt,Children.renamePairAt] at s
  rw [link] at b
  exact pad (ap s h) (by omega)

theorem splitEq (u : Pf (HF.Formula.eq a t :: Γ) q d)
    (v : Pf ((HF.Formula.eq a t).imp .bot :: Γ) q d)
    (b : depth q ≤ 2200) : Pf Γ q (d+32) := by
  let p := HF.Formula.eq a t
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

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct
section




/-! The dividend witnessing insertion is the child's modulus times
the old dividend. Produce it by arithmetic totality. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf pad)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open DecoderArithmetic.Values
open private DecoderArithmetic.Values.equation from Hub.CodeDecoderReachOpen

def result (v y M : Fin n) := ex (andF (number 0) (DecoderArithmetic.Path.product v.succ y.succ M.succ 0))

theorem resultMap (f : Fin n → Fin m) (v y M : Fin n) :
    rename f (result v y M) = result (f v) (f y) (f M) := by
  rw [result,Line.rename_ex,Line.rename_and,Line.rename_number,prodMap]
  rfl

theorem resultSize (v y M : Fin n) : depth (result v y M) ≤ 2200 := by
  have u := depth_rename (three v y M) (result (0 : Fin 3) 1 2)
  rw [resultMap] at u
  exact u.le.trans (by decide +kernel)

private theorem short (v y M : Fin n) : depth (result v y M) ≤ 4000 :=
  (resultSize v y M).trans (by decide)

theorem give (A : Data Γ) (ny : Pf Γ (number y) 512) (nM : Pf Γ (number M) 512)
    (nv : Pf Γ (number v) 512) : Pf Γ (result v y M) 4288 := by
  apply A.address ny (short _ _ _)
  intro m Δ f i o c B
  rw [resultMap]
  apply pickSucc (e:=4048) (A.map i) (pad B.2.2.1 (by decide)) (short _ _ _)
  intro l Θ g j a na cs
  rw [resultMap]
  have ij := Force.comp i j
  have h := (A.map ij).mulAt (num ij nM) (pad na (by decide))
  apply pick (e:=4000) mulSize h (short _ _ _)
  intro k Λ u s b nb mul
  rw [resultMap]
  have i₀ := Force.comp ij s
  apply pickSucc (e:=3952) (A.map i₀) (pad nb (by decide)) (short _ _ _)
  intro q Ξ t e z nz ms
  rw [resultMap]
  have i₁ := Force.comp i₀ e
  have p := (A.map i₁).mulAt (pad nz (by decide)) (num i₁ nv)
  apply pick (e:=3904) mulSize p (short _ _ _)
  intro w Φ l' r d nd out
  rw [resultMap]
  have i₂ := Force.comp i₁ r
  have s₂ := Force.comp s (Force.comp e r)
  have cc := succMap s₂ cs
  have cm := relMap (Force.comp e r) mul
  have cz := succMap r ms
  have eq := DecoderArithmetic.Values.equation (A.map i₂).basis.env (B.map (Force.comp j s₂))
    cc cm cz out
  have ret : Build Φ (result (l' (t (u (g (f v))))) (l' (t (u (g (f y)))))
      (l' (t (u (g (f M)))))) AddSeed.K 1016 := by
    apply Build.one (d:=1004) d
    rw [Line.rename_and,Line.rename_number,prodMap]
    exact (done nd).and eq
  exact pad (ret (fit (short _ _ _))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Isolate the arithmetic of a single factor insertion. All the
registered numerical laws remain available below every binder. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen

structure Base (Γ : List (HF.Formula n)) : Prop where
  facts : DecoderArithmetic.Commutative.Facts Γ
  closed : ∀ u ∈ NumberSetup.seed :: laws, Order.closed n u ∈ Γ

theorem Base.map (B : Base Γ) (i : Force.extend f Γ Δ) : Base Δ :=
  ⟨B.facts.map i, fun u hu => DecoderArithmetic.Values.closedMap i (B.closed u hu)⟩

theorem Base.eq (B : Base Γ) : Order.EqEnv Γ := B.facts.data.basis.env.toEqEnv

theorem num (i : Force.extend f Γ Δ) (h : Pf Γ (number a) d) :
    Pf Δ (number (f a)) d := carry i h

theorem marked (i : Force.extend f Γ Δ) (h : Pf Γ (DecoderArithmetic.Path.point a l M v) d) :
    Pf Δ (DecoderArithmetic.Path.point (f a) (f l) (f M) (f v)) d := by
  have g := carry i h
  rw [pointMap] at g
  exact g

structure Scale (Γ : List (HF.Formula n)) (y M v w : Fin n) : Prop where
  base : Base Γ
  ny : Pf Γ (number y) 512
  nM : Pf Γ (number M) 512
  nv : Pf Γ (number v) 512
  nw : Pf Γ (number w) 512
  mul : Pf Γ (DecoderArithmetic.Path.product v y M w) 48

theorem Scale.map (S : Scale Γ y M v w) (i : Force.extend f Γ Δ) :
    Scale Δ (f y) (f M) (f v) (f w) := by
  have k := carry i S.mul
  rw [prodMap] at k
  exact ⟨S.base.map i,num i S.ny,num i S.nM,num i S.nv,num i S.nw,k⟩

def Growth := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y t l : Fin n},
    Base Γ → Pf Γ (number y) 512 → Pf Γ (number t) 512 → Pf Γ (number l) 512 →
    Pf Γ (.mem y t) 48 → Pf Γ (DecoderArithmetic.Path.bound t l) 144 → Pf Γ (DecoderArithmetic.Path.bound y l) (2^234)

def Push := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y M v w a : Fin n},
    Scale Γ y M v w → Pf Γ (number a) 512 → Pf Γ (DecoderArithmetic.Path.divides a M v) 160 →
    Pf Γ (DecoderArithmetic.Path.divides a M w) (2^234)

def Pull := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y M v w a l : Fin n},
    Scale Γ y M v w → Pf Γ (number l) 512 → Pf Γ (DecoderArithmetic.Path.multiple l M) 48 →
    Pf Γ (DecoderArithmetic.Path.bound y l) 144 → Pf Γ (number a) 512 → Pf Γ (DecoderArithmetic.Path.bound a l) 160 →
    Pf Γ ((HF.Formula.eq a y).imp .bot) 256 → Pf Γ (DecoderArithmetic.Path.divides a M w) 160 →
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^234)

structure Update (Γ : List (HF.Formula n)) (y l M v w : Fin n) : Prop where
  scale : Scale Γ y M v w
  nl : Pf Γ (number l) 512
  common : Pf Γ (DecoderArithmetic.Path.multiple l M) 48
  low : Pf Γ (DecoderArithmetic.Path.bound y l) 144

theorem Update.map (U : Update Γ y l M v w) (i : Force.extend f Γ Δ) :
    Update Δ (f y) (f l) (f M) (f v) (f w) := by
  have b := carry i U.low
  have c := carry i U.common
  rw [DecoderArithmetic.Path.boundMap] at b
  rw [DecoderArithmetic.Path.multipleMap] at c
  exact ⟨U.scale.map i,num i U.nl,c,b⟩

theorem pointCost (a l M v : Fin n) : price (DecoderArithmetic.Path.point a l M v) ≤ Strong.K :=
  fit ((sizes a l M v).1.trans (by decide))

theorem Update.insert (U : Update Γ y l M v w) :
    Pf Γ (DecoderArithmetic.Path.point y l M w) 600 := by
  have b : Build Γ (DecoderArithmetic.Path.divides y M w) Strong.K 548 := by
    apply Build.one (d:=536) v
    rw [DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
    exact (done U.scale.nv).and (done U.scale.mul)
  exact pad (((done U.low).and b) (pointCost y l M w)) (by decide)

theorem Update.push (U : Update Γ y l M v w) (P : Push) (na : Pf Γ (number a) 512)
    (old : Pf Γ (DecoderArithmetic.Path.point a l M v) 128) : Pf Γ (DecoderArithmetic.Path.point a l M w) (2^234+24) := by
  have h := pointCost a l M v
  have g := P U.scale na (pad (old.right h) (by decide))
  exact (old.left h).andI g (pointCost a l M w)

theorem Update.pull (U : Update Γ y l M v w) (P : Pull) (na : Pf Γ (number a) 512)
    (new : Pf Γ (DecoderArithmetic.Path.point a l M w) 128) (neq : Pf Γ (different a y) 0) :
    Pf Γ (DecoderArithmetic.Path.point a l M v) (2^234+24) := by
  have h := pointCost a l M w
  have g := P U.scale U.nl U.common U.low na (pad (new.left h) (by decide))
    (unequal U.scale.base.eq neq) (pad (new.right h) (by decide))
  exact (new.left h).andI g (pointCost a l M v)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Discharge the universal last clause by splitting on the old endpoint. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

theorem send (nb : Pf Γ (number b) 512) (h : Pf Γ (link a b) 12000)
    (g : Pf Γ (DecoderArithmetic.Path.point b l M w) (2^234+24)) :
    Pf Γ (onward a l M w) (2^234+84) := by
  have t : Build Γ (onward a l M w) Strong.K (2^234+84) := by
    apply Build.one (d:=2^234+72) b
    rw [hopMap]
    exact (done nb).and ((done h).and (done g))
  exact t (fit ((onwardSize a l M w).trans (by decide)))

theorem upgrade (U : Update Γ y l M v w) (P : Push)
    (h : Pf Γ (onward a l M v) (2^234+32)) :
    Pf Γ (onward a l M w) (2^234+132) := by
  let p := hop a l M v
  have g := bind Γ p
  have z : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := hopSize a l M v
  have k₁ : price p ≤ Strong.K := fit (k.trans (by decide))
  have k₂ : price (andF (link a.succ 0) (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ)) ≤ Strong.K := by
    rw [hop,depth_and] at k
    exact fit (by omega)
  have b := (U.map g).push P (a:=0) (pad (z.left k₁) (by decide))
    (pad ((z.right k₁).right k₂) (by decide))
  have f := send (a:=a.succ) (b:=0) (pad (z.left k₁) (by decide))
    (pad ((z.right k₁).left k₂) (by decide)) b
  refine h.exE (p:=p) (q:=onward a l M w) (e:=2^234+84) ?_
    (room ((onwardSize a l M v).trans (by decide))) (room ((onwardSize a l M w).trans (by decide)))
  rw [onwardMap]
  exact f

theorem advance (U : Update Γ y l M v w) (P : Push) (Q : Pull)
    (edge : Pf Γ (link t y) 0) (old : Pf Γ (step t l M v) 96)
    (na : Pf Γ (number a) 512) (ha : Pf Γ (DecoderArithmetic.Path.point a l M w) 128)
    (neq : Pf Γ (different a y) 0) : Pf Γ (onward a l M w) (2^234+164) := by
  have E := U.scale.base.eq
  refine splitEq (a:=a) (t:=t) (d:=2^234+132) ?_ ?_ (onwardSize _ _ _ _)
  · let p := HF.Formula.eq a t
    have k : Pf (p :: Γ) p 0 := get List.mem_cons_self
    exact pad (send (extra p U.scale.ny) (moveLink (E.push p) k (extra p edge))
      (pad (extra p U.insert) (by decide))) (by decide)
  · let p := (HF.Formula.eq a t).imp .bot
    have h := U.pull Q na ha neq
    have c := old.allE a
    rw [rename,Line.rename_number,rename,pointMap,rename,diffMap,onwardMap] at c
    have s : Pf Γ (.imp (number a) (.imp (DecoderArithmetic.Path.point a l M v) (.imp (different a t)
        (onward a l M v)))) 98 :=
      c.enlarge (max_le le_rfl (fit ((sizes t l M v).2.trans (by decide)))) le_rfl
    have g : Pf (p :: Γ) p 0 := get List.mem_cons_self
    have b := ap (extra p (ap (ap s na) h)) (apart (E.push p) g)
    exact upgrade (U.map (Force.addContext Γ p)) P (pad b (by decide))

theorem advanceAll (U : Update Γ y l M v w) (P : Push) (Q : Pull)
    (edge : Pf Γ (link t y) 0) (old : Pf Γ (step t l M v) 96) :
    Pf Γ (step y l M w) (2^234+174) := by
  let p := number (0 : Fin (n+1))
  let q := DecoderArithmetic.Path.point 0 l.succ M.succ w.succ
  let r := different 0 y.succ
  let H := p :: Γ.map (rename Fin.succ)
  have i := Force.comp (bind Γ p) (Force.comp (Force.addContext H q) (Force.addContext (q :: H) r))
  have e := carry i edge
  have s := carry i old
  rw [linkMap] at e
  rw [stepMap] at s
  have g := advance (a:=0) (U.map i) P Q e s (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have small := (sizes y l M w).2
  apply g.impI.impI.impI.allI.enlarge _ le_rfl
  change depth (HF.Formula.all (p.imp (q.imp (r.imp (onward 0 l.succ M.succ w.succ))))) ≤ 2000 at small
  simp only [price,depth,Strong.K,Function.comp_apply,id_eq] at small ⊢
  omega

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Open the old reach certificate and use the new dividend at the
same limit and common DecoderArithmetic.Path.multiple. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Hub.CodeDecoderReachOpen
open DecoderArithmetic (choose)
open private DecoderArithmetic.Path.guarded from Hub.CodeDecoderReachOpen

theorem dividend (B : Base Γ) (ny : Pf Γ (number y) 512)
    (nM : Pf Γ (number M) 512) (nv : Pf Γ (number v) 512) :
    Pf Γ (result v y M) 5824 := by
  have i := Force.addContext Γ (number y)
  have j := Force.addContext (number y :: Γ) (number M)
  have k := Force.addContext (number M :: number y :: Γ) (number v)
  have b := B.map (Force.comp i (Force.comp j k))
  have t := give (y:=y) (v:=v) (M:=M) b.facts.data
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  exact (((t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra _ (extra _ nv))).inlineProof (extra _ nM)).inlineProof ny

theorem compose (P : Push) (Q : Pull) (U : Update Γ y l M v w)
    (e : Pf Γ (link t y) 0) (nr : Pf Γ (number r) 512)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M v) 128) (old : Pf Γ (step t l M v) 96) :
    Pf Γ (pairAt reach r y) (2^234+354) := by
  have h := U.push P nr root
  have g := advanceAll U P Q e old
  let ρ := two r y
  let τ : Fin 3 → Fin n := Fin.cases l ρ
  let σ : Fin 4 → Fin n := Fin.cases M τ
  have m : Build Γ (matrix r y l M w) Strong.K (2^234+246) :=
    (done U.common).and ((done h).and ((done U.insert).and (done g)))
  unfold matrix step different bad at m
  rw [← numeralF,← numeralF] at m
  have u : Build Γ (pairAt reach r y) Strong.K (2^234+354) := by
    unfold pairAt reach
    refine choose (e:=2^234+318) ρ U.nl (choose (e:=2^234+282) τ U.scale.nM
      (choose (e:=2^234+246) σ U.scale.nw ?_))
    exact m
  exact u (fit ((reachSize r y).trans (by decide)))

structure Start (Γ : List (HF.Formula n)) (r t y : Fin n) : Prop where
  base : Base Γ
  nr : Pf Γ (number r) 512
  nt : Pf Γ (number t) 512
  ny : Pf Γ (number y) 512
  earlier : Pf Γ (.mem y t) 48
  edge : Pf Γ (link t y) 0

theorem Start.map (A : Start Γ r t y) (i : Force.extend f Γ Δ) :
    Start Δ (f r) (f t) (f y) := by
  have e := carry i A.edge
  rw [linkMap] at e
  exact ⟨A.base.map i,num i A.nr,num i A.nt,num i A.ny,carry i A.earlier,e⟩

theorem changeRow (G : Growth) (P : Push) (Q : Pull) (A : Start Γ r t y)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512) (nv : Pf Γ (number v) 512)
    (h : Pf Γ (matrix r t l M v) 24) :
    Pf Γ (pairAt reach r y) (2^236) := by
  have k := matrixSize r t l M v
  have a := fit (k.trans (by decide : 2000 ≤ 4000))
  rw [matrix,depth_and,depth_and,depth_and] at k
  have b : price (andF (DecoderArithmetic.Path.point r l M v) (andF (DecoderArithmetic.Path.point t l M v) (step t l M v))) ≤ Strong.K := by
    apply fit
    rw [depth_and,depth_and]; omega
  have c : price (andF (DecoderArithmetic.Path.point t l M v) (step t l M v)) ≤ Strong.K := by
    apply fit
    rw [depth_and]; omega
  have next := (h.right a).right b
  have low := G A.base A.ny A.nt nl A.earlier
    (pad ((next.left c).left (pointCost t l M v)) (by decide))
  let p := andF (number 0) (DecoderArithmetic.Path.product v.succ y.succ M.succ 0)
  have i := bind Γ p
  have h₀ : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have z := resultSize v y M
  have small : price p ≤ Strong.K := by
    change depth (ex p) ≤ 2200 at z
    rw [depth_ex] at z
    exact fit (by omega)
  have A' := A.map i
  have s : Scale (p :: Γ.map (rename Fin.succ)) y.succ M.succ v.succ 0 :=
    ⟨A'.base,A'.ny,num i nM,num i nv,pad (h₀.left small) (by decide),pad (h₀.right small) (by decide)⟩
  have m := carry i (h.left a)
  have g := carry i (next.right c)
  rw [DecoderArithmetic.Path.multipleMap] at m
  rw [stepMap] at g
  let q := DecoderArithmetic.Path.bound y.succ l.succ
  have j := Force.addContext (p :: Γ.map (rename Fin.succ)) q
  have U : Update (q :: p :: Γ.map (rename Fin.succ)) y.succ l.succ M.succ v.succ 0 :=
    ⟨s.map j,extra q (num i nl),extra q m,get List.mem_cons_self⟩
  have ret := compose P Q U (extra q A'.edge) (extra q A'.nr)
    (pad (extra q (marked i ((h.right a).left b))) (by decide)) (extra q g)
  have d := carry i low
  rw [DecoderArithmetic.Path.boundMap] at d
  have f := dividend A.base A.ny nM nv
  refine pad (f.exE (p:=p) (q:=pairAt reach r y) (e:=2^234+(2^234+354)) ?_
    (room (z.trans (by decide))) (room ((reachSize r y).trans (by decide)))) ?_
  · rw [Children.renamePairAt]
    exact ret.inlineProof d
  · decide

abbrev addNum (Γ : List (HF.Formula n)) (u : HF.Formula (n+1)) :=
  andF (number 0) u :: Γ.map (rename Fin.succ)

theorem openNum {u : HF.Formula (n+1)} (a : Pf Γ (DecoderArithmetic.Path.guard u) d)
    (small : depth (DecoderArithmetic.Path.guard u) ≤ 4000)
    (k : Force.extend Fin.succ Γ (addNum Γ u) → Pf (addNum Γ u) (number 0) 512 →
         Pf (addNum Γ u) u 24 → Pf (addNum Γ u) (pairAt reach r.succ y.succ) e) :
    Pf Γ (pairAt reach r y) (max d e + 48) := by
  let p := andF (number 0) u
  have s : price p ≤ Strong.K := by
    change depth (ex p) ≤ 4000 at small
    rw [depth_ex] at small
    exact fit (by omega)
  have h : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  refine a.exE (p:=p) (q:=pairAt reach r y) ?_ (room small)
    (room ((reachSize r y).trans (by decide)))
  rw [Children.renamePairAt]
  exact k (bind Γ p) (pad (h.left s) (by decide)) (h.right s)

theorem extendAt (G : Growth) (P : Push) (Q : Pull) (A : Start Γ r t y)
    (h : Pf Γ (pairAt reach r t) 0) : Pf Γ (pairAt reach r y) (2^240) := by
  rw [exactReach] at h
  have c := DecoderArithmetic.Path.guarded (matrixSize r.succ.succ.succ t.succ.succ.succ 2 1 0) (by decide)
  have b := DecoderArithmetic.Path.guarded c (by decide)
  have a := DecoderArithmetic.Path.guarded b (by decide)
  refine pad (openNum (r:=r) (y:=y) (e:=2^236+96) h (a.trans (by decide)) ?_) (by decide)
  intro i nl k
  refine openNum (r:=r.succ) (y:=y.succ) (e:=2^236+48) k (b.trans (by decide)) ?_
  intro j nM m
  refine openNum (r:=r.succ.succ) (y:=y.succ.succ) (e:=2^236) m (c.trans (by decide)) ?_
  intro s nv z
  exact changeRow G P Q (A.map (Force.comp i (Force.comp j s)))
    (num (Force.comp j s) nl) (num s nM) nv z

private theorem rootNumber : Pf base (number 7) 512 := by
  have E := arithmetic.1.data.basis.env.toEqEnv
  have e : Pf base (.eq 7 16) 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have nt : Pf base (number 16) 0 := get (.tail _ List.mem_cons_self)
  have g : Order.AtRank.Agree Strong.K base (fun _ : Fin 1 => 16) (fun _ => 7) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have k := Order.AtRank.congr E (number 0) (by decide +kernel) _ _ g (by decide)
  exact pad (ap k nt) (by decide +kernel)

theorem extend (G : Growth) (P : Push) (Q : Pull) : Extend := by
  intro y hy
  have i := into base 4
  have j := Force.comp (Force.addContext one (HF.Formula.mem y 13))
    (Force.addContext (HF.Formula.mem y 13 :: one) (link 13 y))
  have k := Force.comp i j
  have h : Pf base (pairAt reach 7 11) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have nt : Pf base (number 11) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have b : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have ny : Pf one (number y) 512 := by
    rcases hy with rfl | rfl
    · exact pad (parts base 4).1 (by decide)
    · exact pad (parts base 4).2.1 (by decide)
  have w := carry k h
  rw [Children.renamePairAt] at w
  exact extendAt (r:=9) (t:=13) (y:=y) G P Q
    ⟨b.map k,num k rootNumber,num k nt,num j ny,get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩ w
end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach

end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativePair
section


/-! # Recovering numerical bounds from an internal pairing witness

Both branches give inequalities on both coordinates with respect to the
code. The same context supplies the transitivity needed to compose bounds.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Unpair (lower upper lowerDepth upperDepth)
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen

private theorem strictChain (A : Data Γ) (J : Difference.Ind Γ)
    (nt : Pf Γ (number t) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x t) (2^221)) (r : Pf Γ (.mem t z) 0) :
    Pf Γ (before x z) (2^221+24) := by
  let p := HF.Formula.mem x t
  let q := HF.Formula.eq x t
  have k := Force.addContext Γ p
  have a := Difference.trans (x:=x) (A.map k) (closedMap k J) (extra p nt)
    (extra p nz) (get List.mem_cons_self) (extra p (pad r (by decide)))
  have E := A.basis.env.push q
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have b := ap (E.mem (E.symm e) (E.refl z)) (extra q r)
  exact splitAt l (left (q:=.eq x z) a (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (left (q:=.eq x z) b (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem chain (A : Data Γ) (J : Difference.Ind Γ)
    (nt : Pf Γ (number t) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x t) (2^221)) (r : Pf Γ (before t z) (2^221)) :
    Pf Γ (before x z) (2^222) := by
  let p := HF.Formula.mem t z
  let q := HF.Formula.eq t z
  have k := Force.addContext Γ p
  have a := strictChain (A.map k) (closedMap k J) (extra p nt) (extra p nz)
    (extra p l) (get List.mem_cons_self)
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have b := transfer (A.basis.env.push q) (extra q l) e
  exact pad (splitAt r a b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

def bounds (x y z : Fin n) := andF (before x z) (before y z)

private theorem lowerBounds (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (m : Pf Γ (prodF y y t) 24) (p : Pf Γ (plus t x z) 48) :
    Pf Γ (bounds x y z) (2^222+24) := by
  have a := secondSum F.data F.compare F.left F.addInd F.ind F.difference p
  have b := firstSum F.data F.compare F.difference p
  have c := square F.data F.compare F.left F.addInd F.ind F.difference ny (pad m (by decide))
  have r := chain F.data F.difference (mulNumber m) (pad (plusNumber p) (by decide))
    c (pad b (by decide))
  exact a.andI r (of_decide_eq_true rfl)

private theorem upperBounds (F : Facts Γ) (p : Pf Γ (plus t x u) 48)
    (q : Pf Γ (plus u y z) 48) : Pf Γ (bounds x y z) (2^222+24) := by
  have a := secondSum F.data F.compare F.left F.addInd F.ind F.difference p
  have b := secondSum F.data F.compare F.left F.addInd F.ind F.difference q
  have c := firstSum F.data F.compare F.difference q
  have l := chain F.data F.difference (pad (plusNumber p) (by decide))
    (pad (plusNumber q) (by decide)) (pad a (by decide)) (pad c (by decide))
  exact l.andI b (of_decide_eq_true rfl)

private theorem lowerAt (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (lower x y z) 0) : Pf Γ (bounds x y z) (2^222+72) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (lower x y z) ≤ K := by rw [price,lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have b := bind Γ p
  have w := fit (d.trans (by decide))
  have v := lowerBounds (t:=0) (x:=x.succ) (z:=z.succ) (F.map b) (num b ny) (a.left w)
    (pad (a.right w) (by decide))
  exact (h.right r).exE (p:=p) (q:=bounds x y z) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)

private theorem upperAt (F : Facts Γ) (h : Pf Γ (upper x y z) 0) :
    Pf Γ (bounds x y z) (2^222+120) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (upper x y z) ≤ K := by rw [price,upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have v := upperBounds (t:=1) (u:=0) (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ)
    (F.map (Unpair.underTwo Γ p)) ((a.right rp).left rq) ((a.right rp).right rq)
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=bounds x.succ y.succ z.succ) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  exact (h.right r).exE (p:=ex p) (q:=bounds x y z) l
    (room (by rw [depth_ex,depth_ex]; omega)) (of_decide_eq_true rfl)

theorem pairBounds (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (pairF x y z) 48) : Pf Γ (bounds x y z) (2^222+144) := by
  let l := lower x y z
  let u := upper x y z
  have a := lowerAt (x:=x) (z:=z) (F.map (Force.addContext Γ l))
    (extra l ny) (get List.mem_cons_self)
  have b := upperAt (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ u)) (get List.mem_cons_self)
  have h : Pf Γ (orF l u) 48 := p
  exact splitAt h a b (by rw [lowerDepth];decide) (by rw [upperDepth];decide)
    (of_decide_eq_true rfl)

theorem pair (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (pairF x y z) 48) :
    Pf Γ (before x z) (2^223) ∧ Pf Γ (before y z) (2^223) := by
  have a := pairBounds F ny p
  exact ⟨pad (a.left (of_decide_eq_true rfl)) (by decide),
    pad (a.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativePair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeGround
section



/-! # The complete ground input to the two addition inductions

A finite list of closed set formulas suffices. The ground derivations
are supplied at the same rank as the arithmetic rules. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Source (Deduction)
open AddSeed (Pf K)
open private renameId from Hub.CodeSetBlock
variable {Ω Λ : List (HF.Formula 1)} {n : Nat} {Γ : List (HF.Formula n)}

def laws : List (HF.Formula 0) :=
  Values.sep (Interchange.point 1 0) ::
  Values.sep (LeftProof.addPoint 1 0) ::
  Values.sep (LeftProof.point 1 0) ::
  RawSeparate.sepF Iteration.P ::
  Values.sep (before 1 0) :: Values.sep (after 1 0) :: separation ::
  Values.sep (Values.pred symbols.add) :: Values.sep (Values.pred symbols.mul) ::
  NumberSetup.seed :: AddAdvance.premises

abbrev Small (u : HF.Formula 0) :=
  Deduction start (Line.read u Fin.elim0) K (2^224)

theorem separate {P : HF.Formula 2} (s : depth P ≤ 1000) : Small (Values.sep P) := by
  have a : depth (Values.test P (1 : Fin 5) 0) ≤ 1000 := by
    rw [Values.test,depth_rename]
    exact s
  exact (PathSeparate.sepAtSetup (n:=4) (Values.test P (1 : Fin 5) 0) (by decide) a).enlarge
    (by decide) (by decide)

theorem supply : Supply start Fin.elim0 laws K (2^224) := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  simp only [laws,AddAdvance.premises,List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
  · exact separate Interchange.small
  · exact separate LeftProof.addSmall
  · exact separate LeftProof.small
  · exact Iteration.separation.enlarge le_rfl (by decide)
  · exact separate (P:=before 1 0) (by decide +kernel)
  · exact separate (P:=after 1 0) (by decide +kernel)
  · have s : depth predicate ≤ 1000 := (hitDepth 0).le.trans (by decide)
    exact (PathSeparate.sepAtSetup (n:=4) predicate (by decide) s).enlarge (by decide) (by decide)
  · exact separate (P:=Values.pred symbols.add) ((Values.valueSize Values.addSize (1 : Fin 2) 0).trans (by decide))
  · exact separate (P:=Values.pred symbols.mul) ((Values.valueSize Values.mulSize (1 : Fin 2) 0).trans (by decide))
  · exact NumberSetup.seedSmall
  · exact AddAdvance.Cycle.asymmetry.enlarge (by decide) (by decide)
  · exact (Patch.update Patch.separation).enlarge le_rfl (by decide)
  exact (AddSeed.supply.facts _ rest).enlarge le_rfl (by decide)

structure Facts (Γ : List (HF.Formula n)) : Prop where
  data : Values.Data Γ
  order : Comparisons Γ
  comparison : LeftProof.Compare Γ
  product : LeftProof.Ind Γ
  addition : LeftProof.AddInd Γ
  exchange : Interchange.Ind Γ
  unpair : Order.closed n separation ∈ Γ

theorem facts : Facts laws := by
  have inc {p : HF.Formula 0} (h : p ∈ laws) : Order.closed 0 p ∈ laws := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => i.elim0,
      renameId]
    exact h
  have E : AddSeed.Env laws := by
    have a := AddSeed.env
    unfold laws AddAdvance.premises
    exact (((((((((((a.push _).push _).push _).push _).push _).push _).push _).push _).push _).push _).push _).push _
  exact ⟨⟨⟨E,
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))),
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))))⟩,
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))⟩,
    ⟨inc (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))),
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))⟩,
    inc (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))), inc (.tail _ (.tail _ (List.mem_cons_self))),
    inc (.tail _ (List.mem_cons_self)), inc (List.mem_cons_self),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))⟩

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeClosed
section



/-! # Closed ground unpairing and the parser after additive interchange

The exchange induction now has all its arithmetic inputs. On the
ground it gives a raw proof of the universal unpairing law. In an
inner list the proof is reusable whenever that list supplies the same
set laws and Separation instances. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Source (Deduction)
open AddSeed (Pf K)
open private renameId from Hub.CodeSetBlock
variable {Ω Λ : List (HF.Formula 1)} {n : Nat} {Γ : List (HF.Formula n)}

theorem Facts.interchange (F : Facts Γ) : LeftProof.Exchange Γ :=
  Interchange.derive F.data F.comparison F.addition F.exchange

theorem Facts.multiply (F : Facts Γ) : Left Γ :=
  LeftProof.derive F.data F.interchange F.product F.comparison

theorem Facts.step (F : Facts Γ) : Pf Γ (Order.closed n nextF) (2^224) :=
  Unpair.next F.data F.order F.multiply

theorem Facts.split (F : Facts Γ) : Pf Γ (Order.closed n DecoderArithmetic.unpair) (2^224+347) :=
  byInduction F.data.seed F.unpair (AddSeed.pad (firstFromSets F.data.basis.env) (by decide))
    F.step

theorem exchange : LeftProof.Exchange laws := facts.interchange

private theorem raw {p : HF.Formula 0} {d : Nat} (a : Pf laws (Order.closed 0 p) d) :
    Deduction start (Line.read p Fin.elim0) K (2^224+d) := by
  rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => i.elim0,
    renameId] at a
  exact a.transport le_rfl supply

theorem multiplication :
    Deduction start (Line.read mulLeft Fin.elim0) K (2^224+2^218) :=
  raw facts.multiply

theorem successor :
    Deduction start (Line.read nextF Fin.elim0) K (2^224+2^224) :=
  raw facts.step

theorem split :
    Deduction start (Line.read unpair Fin.elim0) K (2^225+347) :=
  raw (p:=unpair) (d:=2^224+347) facts.split

theorem addUnpair (h : Background Ω) :
    Background (closedAtInput unpair :: Ω) :=
  h.consClosed split (by decide) (by decide)

theorem parseFromTwo (F : Facts Λ)
    (common : D (Prepared.inputs Λ) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs Λ) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  Values.parseFromThree F.data F.unpair F.step common cancel

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeClosed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRaw
section



/-! # Closed derivations for the arithmetic laws

All arithmetic inputs are supplied from the initial context.
The two commutativity implications need no separate number premises
since their graph antecedents already assert them. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Source (Deduction)
open CodeInduction.ForcedFinish
open private renameId from Hub.CodeSetBlock

theorem Facts.mulAt (F : Facts Γ) (p : Pf Γ (prodF x y z) 48) :
    Pf Γ (prodF y x z) (2^220) := by
  have m : Pf Γ (MulAdvance.product x y z) 48 := p
  have r : price (MulAdvance.product x y z) ≤ K := by rw [price,MulAdvance.productDepth];decide
  have a := (m.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  exact mul F.data F.compare F.left F.addInd F.ind (pad (m.left r) (by decide))
    (pad a (by decide)) p

theorem Facts.addAt (F : Facts Γ) (p : Pf Γ (plus x y z) 48) :
    Pf Γ (plus y x z) (2^220) := by
  have g := Difference.guards p
  exact add F.data F.compare F.left F.addInd F.ind g.1 g.2 p

theorem pairDepth (x y z : Fin n) : depth (pairF x y z) = 141 := by
  change depth (.imp (.imp (Unpair.lower x y z) .bot) (Unpair.upper x y z)) = 141
  simp only [depth,Unpair.lowerDepth,Unpair.upperDepth]
  rfl

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRing
section



/-! The MP test also pays for numerical induction without a region
witness. Collapse all four agreement parameters to a single value.
Agreement is reflexive and the test itself supplies the number guard
for the induction hypothesis. -/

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
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B : Fin n}

open private DecoderArithmetic.Values.Cut DecoderArithmetic.Values.Cut.mk DecoderArithmetic.Values.Cut.finish
  from Hub.CodePathSeparate

def pred : HF.Formula 2 := rename (Fin.cases 0 (fun _ => 1)) mpTest

theorem predSmall : depth pred ≤ 1000 := by rw [pred,depth_rename,DecoderLookup.mpDepth]; decide

theorem testEq (x i : Fin n) : Values.test pred x i = Strong.test mpTest (fun _ => x) i := by
  rw [Values.test,pred,Line.rename_comp,Strong.test]
  exact congrArg (fun f => rename f mpTest) (funext (Fin.cases rfl fun _ => rfl))

theorem rowEq (x i : Fin n) :
    Values.test pred x i = andF (ringAt i) (andF (number i) (prefixAt (fun _ => x) i)) := by
  rw [testEq,combined]

private theorem separate (a : Base Γ) (X x : Fin n) : Pf Γ (Values.subset pred X x) 10 := by
  have paid : Order.closed n (RawSeparate.sepF mpTest) ∈ Γ :=
    a.closed _ (.tail _ List.mem_cons_self)
  rw [Strong.sepShape] at paid
  let σ : Fin 5 → Fin n := Fin.cases X (fun _ => x)
  have t := Iteration.applyFive (p:=Strong.subset mpTest 0 Fin.succ) (k:=AddSeed.K) paid
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((Strong.subsetSize (DecoderLookup.mpDepth.le.trans (by decide)) _ _).trans (by decide)))) σ
  rw [Strong.subset,Line.rename_ex,Strong.renameLaw] at t
  simp only [Values.subset,Values.law,Values.row,Values.part,testEq,Strong.law,Strong.row,Strong.part] at t ⊢
  exact t

private theorem identityAt (p q : HF.Formula (n+1)) (r : HF.Formula (n+2))
    (hp : depth p ≤ 20) (hq : depth q ≤ 20) (hr : depth r ≤ 30) :
    Pf Γ (.all (.imp p (.imp q (.all (DecoderLookup.iffF r r))))) 48 := by
  let H := (q :: p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have a : Pf (r :: H) r 0 := get List.mem_cons_self
  have h : Pf H (r.imp r) 2 := a.impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have g := h.andI h (fit (by rw [depth_and,depth]; omega))
  apply g.allI.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,depth_and,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

private theorem identity (x i : Fin n) : Pf Γ (prefixAt (fun _ => x) i) 48 := by
  rw [prefixAt,Strong.beforeAt,Strong.agreementAt]
  apply identityAt
  · rw [depth]; decide
  · rw [depth]; decide
  · rw [DecoderLookup.entryDepth]; decide

private theorem emit (x : Fin n) (ni : Pf Γ (number i) 600)
    (k : Pf Γ (ringAt i) (2^223)) :
    Pf Γ (Values.test pred x i) (2^224) := by
  rw [rowEq]
  have g := identity (Γ:=Γ) x i
  have a := ni.andI g (fit (by rw [depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))
  exact pad (k.andI a (fit (by rw [depth_and,ringDepth,depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))) (by decide)

private theorem bridge (A : Base Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (Values.test pred x i) 51) : Pf Γ (Values.test pred x j) (2^224) := by
  rw [rowEq] at h
  have b : price (andF (ringAt i) (andF (number i) (prefixAt (fun _ => x) i))) ≤ AddSeed.K :=
    fit (by rw [depth_and,ringDepth,depth_and,DecoderLookup.numberDepth,prefixDepth]; decide)
  have ni := (h.right b).left (fit (by rw [depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))
  have nj := AddAdvance.isSuccNumber A.facts.data.basis.env (pad ni (by decide)) s
  let r := ringAt i
  have k := Force.addContext Γ r
  have I : Unpair.Interchange.Ind Γ := A.closed (Values.sep (Unpair.Interchange.point 1 0))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have g := Ring.advance (A.facts.map k) (closedMap k I) (extra r s)
    (pad (extra r ni) (by decide)) (get List.mem_cons_self)
  exact emit x nj (pad ((g.close (by decide)).inlineProof (h.left b)) (by decide))

theorem cases (A : Base Γ) (x : Fin n) : Values.Cases Γ pred x (2^224) := by
  refine ⟨predSmall,?_,?_⟩
  · intro m Δ f k i e
    have F := (A.map k).facts
    have h := (Ring.start F e).close (by decide)
    exact emit _ (pad (Commutative.emptyNumber F.data.basis.env e) (by decide)) (pad h (by decide))
  intro m Δ f k i j s h
  exact bridge (A.map k) s h

theorem testAt (A : Base Γ) (x : Fin n) (t : Pf Γ (number y) 512) :
    Pf Γ (Values.test pred x y) (2^224+696) := by
  let p := AddAdvance.induct (0 : Fin (n+1))
  let q := Values.law pred (1 : Fin (n+2)) 0 x.succ.succ
  let Θ := p :: Γ.map (rename Fin.succ)
  let Ξ := q :: Θ.map (rename Fin.succ)
  have i := bind Γ p
  have j := Force.comp i (bind Θ q)
  have l : Pf Θ p 0 := get List.mem_cons_self
  have v := separate (A.map i) 0 x.succ
  have c : DecoderArithmetic.Values.Cut Ξ pred 1 0 x.succ.succ (2^224) :=
    DecoderArithmetic.Values.Cut.mk (get List.mem_cons_self) (AddSeed.raise q l) ((cases A x).map j)
  have g : Pf Ξ (rename Fin.succ (Values.test pred x.succ y.succ)) (2^224+600) := by
    rw [Values.renameTest]
    exact DecoderArithmetic.Values.Cut.finish (y:=y.succ.succ) c (carry j t)
  have sm := predSmall
  have f := Deriv.exE (p:=q) (q:=Values.test pred x.succ y.succ) v g
    (room ((Values.subsetSize sm 0 x.succ).trans (by decide)))
    (room (by rw [Values.test,depth_rename]; omega))
  have w : Pf Θ (rename Fin.succ (Values.test pred x y)) (max 10 (2^224+600)+48) := by
    rw [Values.renameTest]
    exact f
  have r : Pf Γ (ex p) 0 := get (A.closed _ List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=Values.test pred x y) r w
    (of_decide_eq_true rfl) (room (by rw [Values.test,depth_rename]; omega))) (by decide)

theorem ring (A : Base Γ) (t : Pf Γ (number i) 512) : Pf Γ (ringAt i) (2^225) := by
  have h := testAt A i t
  have s : depth (Values.test pred i i) ≤ 1000 := by rw [Values.test,depth_rename]; exact predSmall
  rw [rowEq] at s h
  exact pad (h.left (fit (s.trans (by decide)))) (by decide)

theorem rotate (A : Base Γ) (h : Pf Γ (prodF a x v) 0)
    (g : Pf Γ (prodF b v w) 0) (k : Pf Γ (prodF b x r) 24) :
    Pf Γ (prodF a r w) (2^227) := by
  let p := rename (fun _ => b) mpAssoc
  let q := rename (fun _ => a) mpDist
  let t := prodF x b r
  let s := prodF v b w
  have c : Pf Γ p (2^225+24) :=
    (ring A (Ring.input g)).left (show price (ringAt b) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have d : Pf Γ q (2^225+24) :=
    (ring A (Ring.input h)).right (show price (ringAt a) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have e := A.facts.mulAt (pad k (by decide))
  have f := A.facts.mulAt (pad g (by decide))
  have y : Pf (s :: t :: q :: p :: Γ) (prodF a r w) 38 :=
    Ring.assocApply (x:=a) (y:=x) (u:=v) (i:=b)
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
      (extra s (extra t (extra q (extra p h))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := ((y.inlineProof (extra t (extra q (extra p f)))).inlineProof
    (extra q (extra p e))).inlineProof (extra p d)
  exact pad (z.inlineProof c) (by decide)

open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

def modulus (a M b : Fin n) :=
  (Definable.Term.succ (.mul (.var 1) (.succ (Definable.addr 0)))).compile (two a M) b

theorem modulusMap (f : Fin n → Fin m) (a M b : Fin n) :
    rename f (modulus a M b) = modulus (f a) (f M) (f b) := by
  rw [modulus,Children.renameTerm,SetArithmetic.two_map,modulus]

def body (x a M z : Fin (n+3)) :=
  andF (modulus a M 1) (andF (.eq 0 x) (prodF 1 0 z))

def row (x a M v : Fin (n+1)) := andF
  (ex (ex (body x.succ.succ a.succ.succ M.succ.succ 2))) (.eq 0 v)

theorem shape (x a M v : Fin n) :
    DecoderArithmetic.Path.product x a M v = ex (row x.succ a.succ M.succ v.succ) := rfl

theorem prodSize (x a M v : Fin n) : depth (DecoderArithmetic.Path.product x a M v) ≤ 1000 := by
  have s := depth_rename (Decoder.four x a M v) (DecoderArithmetic.Path.product (0 : Fin 4) 1 2 3)
  rw [prodMap] at s
  exact s.le.trans (by decide +kernel)

theorem divSize (a M v : Fin n) : depth (DecoderArithmetic.Path.divides a M v) ≤ 1200 := by
  have h := prodSize (0 : Fin (n+1)) a.succ M.succ v.succ
  rw [DecoderArithmetic.Path.divides,depth_ex,DecoderArithmetic.Path.factor,depth_and,DecoderLookup.numberDepth]
  omega

theorem divMap (f : Fin n → Fin m) (a M v : Fin n) :
    rename f (DecoderArithmetic.Path.divides a M v) = DecoderArithmetic.Path.divides (f a) (f M) (f v) := by
  simp only [DecoderArithmetic.Path.divides,Line.rename_ex,DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
  rfl

theorem finish (A : Base Γ) (ha : Pf Γ (modulus a M u) 0) (nr : Pf Γ (number r) 24)
    (h : Pf Γ (prodF u r w) (2^227)) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^227+160) := by
  have E := A.facts.data.basis.env
  have y : Build Γ (DecoderArithmetic.Path.product r a M w) AddSeed.K (2^227+108) := by
    rw [shape]
    apply Build.one (d:=2^227+96) w
    rw [row,Line.rename_and,rename]
    refine Build.and (d:=2^227+72) (e:=2) ?_ (done (E.refl w))
    rw [Line.rename_ex,Line.rename_ex]
    apply Build.two (d:=2^227+48) u r
    rw [Line.rename_comp,body,Line.rename_and,Line.rename_and,modulusMap,rename,Line.rename_prod]
    exact (done ha).and ((done (E.refl r)).and (done h))
  have z : Build Γ (DecoderArithmetic.Path.divides a M w) AddSeed.K (2^227+144) := by
    apply Build.one (d:=2^227+132) r
    rw [DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
    exact (done nr).and y
  exact pad (z (fit ((divSize a M w).trans (by decide)))) (by decide)

theorem transfer (A : Base Γ) (ha : Pf Γ (modulus a M u) 0)
    (h : Pf Γ (prodF u x v) 0) (g : Pf Γ (prodF b v w) 0)
    (nx : Pf Γ (number x) 512) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^228) := by
  have z := A.facts.data.mulAt (Ring.input g) nx
  refine pad (Values.pick (p:=DecoderArithmetic.Path.divides a M w) (e:=2^227+160) Values.mulSize z
    ((divSize a M w).trans (by decide)) ?_) (by decide)
  intro m Δ f k r nr t
  rw [divMap]
  have ha' := carry k ha
  rw [modulusMap] at ha'
  have w := rotate (A.map k) (Unpair.prodMap k h) (Unpair.prodMap k g) t
  exact finish (A.map k) ha' nr w

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
/-! Open the two product graphs and the quotient once each. The
modulus graph at the old marked address can be reused unchanged. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Hub.ClassCost
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private Line.rename_prod from Hub.ClassCost
open private DecoderArithmetic.Unpair.prodDepth from Hub.CodeAddSeedMul
open Source.Forcing.Arithmetic (prodF)
open _root_.Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure (modulus modulusMap prodSize divSize divMap)
variable {u c : Fin n}

theorem moveMul (E : Order.EqEnv Γ) (rx : Pf Γ (.eq r x) 48) (zv : Pf Γ (.eq z v) 24)
    (h : Pf Γ (prodF u r z) 48) : Pf Γ (prodF u x v) 2000 := by
  have g : Order.AtRank.Agree Strong.K Γ (three u r z) (three u x v) 53 := by
    have b := Order.AtRank.refl (k:=Strong.K) (by decide) E u
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad b (by decide),pad b (by decide)⟩
    · exact ⟨pad rx (by decide),Order.AtRank.symm (by decide) E rx⟩
    · exact ⟨pad zv (by decide),pad (Order.AtRank.symm (by decide) E zv) (by decide)⟩
  have s := Order.AtRank.congr E (prodF 0 1 2)
    (by rw [DecoderArithmetic.Unpair.prodDepth]; decide) _ _ g (by decide)
  rw [Line.rename_prod,Line.rename_prod,DecoderArithmetic.Unpair.prodDepth] at s
  exact pad (ap s h) (by decide)

private theorem unpack {s : HF.Formula (n+1)} {t : HF.Formula (n+3)}
    (h : Pf Γ (ex (andF (ex (ex t)) s)) d)
    (z : depth (ex (andF (ex (ex t)) s)) ≤ 4000)
    (small : depth p ≤ 2000)
    (child : ∀ {Δ : List (HF.Formula (n+3))},
      Force.extend (Prepared.shiftSlots (n+1) 2 ∘ Fin.succ) Γ Δ →
      Pf Δ (rename (Prepared.shiftSlots (n+1) 2) s) 24 → Pf Δ t 0 →
      price t ≤ Strong.K → Pf Δ (rename (Prepared.shiftSlots (n+1) 2 ∘ Fin.succ) p) e) :
    Pf Γ p (max d (max 24 (e+96)+3)+48) := by
  let r := andF (ex (ex t)) s
  let H := r :: Γ.map (rename Fin.succ)
  let f := Prepared.shiftSlots (n+1) 2
  let L := t :: H.map (rename f)
  have l := z
  rw [depth_ex] at l
  have g : Pf H r 0 := get List.mem_cons_self
  have k : Force.extend f H L := fun _ i => .tail _ (List.mem_map_of_mem i)
  have b : depth (ex (ex t)) ≤ 4000 := by rw [depth_and] at l; omega
  have c : price t ≤ Strong.K := by rw [depth_ex,depth_ex] at b; exact fit (by omega)
  refine h.exE (p:=r) (q:=p) (e:=max 24 (e+96)+3) ?_ (room z) (room (small.trans (by decide)))
  refine Prepared.openBlock (n:=n+1) (m:=2) (u:=t) (v:=rename Fin.succ p)
    (g.left (fit (by omega))) ?_ (room b) (room (by rw [depth_rename]; omega))
  rw [Line.rename_comp]
  exact child (Force.comp (bind Γ r) k) (carry k (g.right (fit (by omega)))) (get List.mem_cons_self) c

theorem openMul (A : Base Γ) (h : Pf Γ (DecoderArithmetic.Path.product x a M v) d)
    (small : depth p ≤ 2000)
    (child : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {u : Fin m}, Pf Δ (modulus (f a) (f M) u) 24 → Pf Δ (prodF u (f x) (f v)) 2000 →
        Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 (e+96)+3)+48) := by
  have z := prodSize x a M v
  rw [Pure.shape,Pure.row] at z h
  refine unpack h (z.trans (by decide)) small ?_
  intro Δ k eq ht sm
  rw [rename] at eq
  have d' : price (andF (HF.Formula.eq 0 x.succ.succ.succ) (prodF 1 0 2)) ≤ Strong.K :=
    fit (by rw [depth_and,depth,DecoderArithmetic.Unpair.prodDepth]; decide)
  have prod := moveMul (A.map k).eq ((ht.right sm).left d') eq ((ht.right sm).right d')
  exact child k (u:=1) (ht.left sm) prod

theorem mapProduct (k : Force.extend f Γ Δ) (g : Pf Γ (DecoderArithmetic.Path.product x a M v) d) :
    Pf Δ (DecoderArithmetic.Path.product (f x) (f a) (f M) (f v)) d := by
  have h := carry k g
  rw [prodMap] at h
  exact h

theorem transfer (A : Base Γ) (ha : Pf Γ (modulus a M u) 24)
    (h : Pf Γ (prodF u x v) 2000) (g : Pf Γ (prodF b v w) 2000)
    (nx : Pf Γ (number x) 512) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^229) := by
  let s := modulus a M u
  let t := prodF u x v
  let c := prodF b v w
  let z := number x
  have k := Force.comp (Force.addContext Γ s) (Force.comp (Force.addContext (s :: Γ) t)
    (Force.comp (Force.addContext (t :: s :: Γ) c) (Force.addContext (c :: t :: s :: Γ) z)))
  have m := Pure.transfer (a:=a) (M:=M) (u:=u) (x:=x) (v:=v) (b:=b) (w:=w) (A.map k)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have f := m.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have ret := ((f.inlineProof (extra c (extra t (extra s nx)))).inlineProof (extra t (extra s g))).inlineProof
    (extra s h)
  exact pad (ret.inlineProof ha) (by decide)

theorem factorTransfer (A : Base Γ) (h : Pf Γ (DecoderArithmetic.Path.product x a M v) 24)
    (g : Pf Γ (DecoderArithmetic.Path.product v y M w) 48) (nx : Pf Γ (number x) 512) :
    Pf Γ (DecoderArithmetic.Path.divides a M w) (2^230) := by
  refine pad (openMul (p:=DecoderArithmetic.Path.divides a M w) (e:=2^229+200) A h
    ((divSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k u ha m₁
  rw [divMap]
  refine pad (openMul (p:=DecoderArithmetic.Path.divides (f a) (f M) (f w)) (e:=2^229) (A.map k)
    (mapProduct k g) ((divSize ..).trans (by decide)) ?_) (by decide)
  intro l Θ j i b _ m₂
  rw [divMap]
  have a' := carry i ha
  rw [modulusMap] at a'
  have h' := carry i m₁
  rw [Line.rename_prod] at h'
  have n' := num i (num k nx)
  exact transfer (A.map (Force.comp k i)) a' h' m₂ n'

theorem push : Push := by
  intro n Γ y M v w a S _ h
  let q := DecoderArithmetic.Path.factor a.succ M.succ v.succ
  have s := divSize a M v
  have b : price q ≤ Strong.K := by
    change depth (ex q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  have z : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have t := S.map (bind Γ q)
  refine pad (h.exE (p:=q) (q:=DecoderArithmetic.Path.divides a M w) (e:=2^230) ?_
    (room (s.trans (by decide))) (room ((divSize ..).trans (by decide)))) (by decide)
  rw [divMap]
  exact factorTransfer (x:=0) t.base (z.right b) t.mul (pad (z.left b) (by decide))

theorem byCancellation (G : Growth) (Q : Pull) : Extend := extend G push Q
end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv
section


/-! # The numerical divisibility relation for the address product

Use the small relation on two numbers for the arithmetic steps.
The original compiled modulus remains available for the final witness.
-/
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

def address (a i : Fin n) := (Definable.addr 0).compile (two a a) i

theorem addressMap (f : Fin n → Fin m) (a i : Fin n) :
    rename f (address a i) = address (f a) (f i) := by
  rw [address,Children.renameTerm,SetArithmetic.two_map,address]

structure Mod (Γ : List (HF.Formula n)) (M i s z D : Fin n) : Prop where
  ni : Pf Γ (number i) 512
  first : Pf Γ (successor i s) 0
  product : Pf Γ (prodF M s z) 0
  last : Pf Γ (successor z D) 0

theorem Mod.map (a : Mod Γ M i s z D) (u : Force.extend f Γ Δ) :
    Mod Δ (f M) (f i) (f s) (f z) (f D) :=
  ⟨Values.num u a.ni, Values.succMap u a.first, Unpair.prodMap u a.product,
    Values.succMap u a.last⟩

def Div (D z : Fin n) := ex (andF (number 0) (prodF D.succ 0 z.succ))

theorem divSizeSmall (D z : Fin n) : depth (Div D z) ≤ 200 := by
  rw [Div,depth_ex,depth_and,AddAdvance.numDepth,Unpair.prodDepth]
  decide

theorem divRename (f : Fin n → Fin m) (D z : Fin n) :
    rename f (Div D z) = Div (f D) (f z) := by
  rw [Div,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_prod]
  rfl

theorem divIntro (nx : Pf Γ (number x) 512) (p : Pf Γ (prodF D x z) d) :
    Pf Γ (Div D z) (max 512 d+36) := by
  have k : Build Γ (Div D z) AddSeed.K (max 512 d+36) := by
    apply Build.one (d:=max 512 d+24) x
    rw [Line.rename_and,Line.rename_number,Line.rename_prod]
    exact (done nx).and (done p)
  exact k (fit ((divSizeSmall D z).trans (by decide)))

theorem divOpen (h : Pf Γ (Div D z) d) (size : depth q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (prodF (f D) x (f z)) 0 → Pf Δ (rename f q) e) :
    Pf Γ q (max d e+128) := by
  let A := number (0 : Fin (n+1))
  let P := prodF D.succ 0 z.succ
  let U := andF A P
  let j := bind Γ U
  let k := Force.comp (Force.addContext (U :: Γ.map (rename Fin.succ)) A) (Force.addContext _ P)
  have a : Pf (U :: Γ.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  have sm : price U ≤ AddSeed.K := by
    simp only [price,U,A,P,depth_and,AddAdvance.numDepth,Unpair.prodDepth]; decide
  have b := body (Force.comp j k) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (b.inlineProof (extra A (a.right sm))).inlineProof (a.left sm)
  exact pad (Deriv.exE (p:=U) (q:=q) h t (room ((divSizeSmall D z).trans (by decide)))
    (room (size.trans (by decide)))) (by omega)

theorem dist {p q : Fin n} (A : Base Γ) (s : Pf Γ (plus x y u) 48)
    (t : Pf Γ (prodF x i p) 48) (r : Pf Γ (prodF y i q) 48)
    (h : Pf Γ (prodF u i w) 48) : Pf Γ (plus p q w) (2^226) := by
  have a : Pf Γ (MulAdvance.product x i p) 48 := t
  have b := a.right (show price (MulAdvance.product x i p) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)
  have ni : Pf Γ (number i) 512 := pad (b.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)
  let P := rename (fun _ => i) mpDist
  have d : Pf Γ P (2^225+24) :=
    (ring A ni).right (show price (ringAt i) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have v := Ring.distApply (i:=i) (pad (get (d:=0) (Γ:=P::Γ) List.mem_cons_self) (by decide))
    (extra P s) (extra P t) (extra P r) (extra P h)
  exact pad (v.inlineProof d) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict
section



/-! # Strict growth in the second coordinate when the first is nonempty

For z = y²+x, y ≤ y² and the last summand has a member.
For z = (x²+x)+y the intermediate sum has x² as a member.
Commute the last two summands and apply the same positive sum rule.
A member of the positive summand is enough to rule out zero, so
there is no need for a numerical guard on that particular member.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Strict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
open DecoderArithmetic
open Commutative (Facts)
open Unpair (plusMap splitAt before)
open Values (bind carry num room fit)
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t u h k v l r : Fin n}

theorem positive (F : Facts Γ) (hx : Pf Γ (.mem i x) d) (g : Pf Γ (plus y x z) 48) :
    Pf Γ (.mem y z) (max d (2^220)+48) := by
  have h := Commutative.decompose F.data F.compare F.left F.addInd F.ind (Difference.guards g).2
  let p := empty x
  let q := Commutative.pred x
  have w : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have no : Pf (p :: Γ) (.imp (.mem i x) .bot) 2 :=
    (w.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf (p :: Γ) (.mem y z) (max 2 d+11) :=
    (extra ((HF.Formula.mem y z).imp .bot) (ap no (extra p hx))).impI.classical.enlarge
      (of_decide_eq_true rfl) le_rfl
  let a := andF (number 0) (successor 0 x.succ)
  have f := Force.comp (Force.addContext Γ q) (bind _ a)
  have t : Pf (a :: (q :: Γ).map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have B := F.map f
  have b := Difference.reverse (i:=0) B.data B.compare B.difference
    (pad (t.left (of_decide_eq_true rfl)) (by decide))
    (pad (t.right (of_decide_eq_true rfl)) (by decide)) (plusMap f g)
  have u : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have yes := u.exE (p:=a) (q:=.mem y z) b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h bad yes (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem weakStrict (F : Facts Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x y) d) (r : Pf Γ (.mem y z) e) :
    Pf Γ (.mem x z) (e+(max d 65536 + 24)) := by
  let p := HF.Formula.mem y z
  let q := HF.Formula.mem x y
  let t := HF.Formula.eq x y
  have k := Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have B := F.map k
  have a := Difference.trans (x:=x) B.data B.difference (extra q (extra p ny))
    (extra q (extra p nz)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have E := (F.data.basis.env.push p).push t
  have b : Pf (t :: p :: Γ) t 0 := get List.mem_cons_self
  have c := ap (E.mem (E.symm b) (E.refl z)) (get (d:=0) (.tail _ List.mem_cons_self))
  exact (splitAt (extra p l) a c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).inlineProof r

theorem strictWeak (F : Facts Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (.mem x y) e) (r : Pf Γ (before y z) d) :
    Pf Γ (.mem x z) (e+(max d 65536 + 24)) := by
  let p := HF.Formula.mem x y
  let q := HF.Formula.mem y z
  let t := HF.Formula.eq y z
  have k := Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have B := F.map k
  have a := Difference.trans (x:=x) B.data B.difference (extra q (extra p ny))
    (extra q (extra p nz)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have E := (F.data.basis.env.push p).push t
  have b : Pf (t :: p :: Γ) t 0 := get List.mem_cons_self
  have c := ap (E.mem (E.refl x) b) (get (d:=0) (.tail _ List.mem_cons_self))
  exact (splitAt (extra p r) a c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).inlineProof l

private theorem lower (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (hx : Pf Γ (.mem i x) 512) (h : Pf Γ (Unpair.lower x y z) 0) :
    Pf Γ (.mem y z) (2^222) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := F.map k
  have w := fit (d.trans (by decide))
  have m : Pf _ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf _ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have l := Commutative.square B.data B.compare B.left B.addInd B.ind B.difference
    (num k ny) (pad m (by decide))
  have t := positive B (i:=i.succ) (carry k hx) s
  have v := weakStrict B (Commutative.mulNumber m) (pad (Unpair.plusNumber s) (by decide)) l t
  exact pad ((h.right r).exE (p:=p) (q:=.mem y z) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by decide)

private theorem upperEnd (F : Facts Γ) (hx : Pf Γ (.mem i x) 512)
    (p : Pf Γ (plus t x u) 48) (q : Pf Γ (plus u y z) 48) :
    Pf Γ (.mem y z) (2^221) := by
  have a := positive F hx p
  let b := plus y u z
  have k := Force.addContext Γ b
  have c := positive (x:=u) (i:=t) (y:=y) (z:=z) (F.map k) (extra b a)
    (get List.mem_cons_self)
  exact pad (c.inlineProof (Ring.commute F q)) (by decide)

private theorem upper (F : Facts Γ) (hx : Pf Γ (.mem i x) 512)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (.mem y z) (2^222) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have v := upperEnd (t:=1) (u:=0) (x:=x.succ.succ) (i:=i.succ.succ)
    (y:=y.succ.succ) (z:=z.succ.succ) (F.map k) (carry k hx)
    ((a.right rp).left rq) ((a.right rp).right rq)
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=.mem y.succ z.succ) v
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.mem y z) l
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

theorem pair (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (hx : Pf Γ (.mem i x) 512) (g : Pf Γ (pairF x y z) 48) : Pf Γ (.mem y z) (2^223) := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have a := lower (x:=x) (z:=z) (F.map (Force.addContext Γ l)) (extra l ny) (extra l hx)
    (get List.mem_cons_self)
  have b := upper (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ u)) (extra u hx)
    (get List.mem_cons_self)
  have h : Pf Γ (orF l u) 48 := g
  exact pad (splitAt h a b (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by decide)

/-- Each branch of the graph provides its second numerical guard. -/
theorem rightGuard (g : Pf Γ (pairF x y z) 48) : Pf Γ (number y) 2048 := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have h : Pf Γ (orF l u) 48 := g
  have low : Pf (l :: Γ) (number y) 1024 := by
    let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
    have a : Pf (p :: (l :: Γ).map (rename Fin.succ)) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have b := a.left (fit (d.trans (by decide)))
    have t : Pf _ (MulAdvance.product y.succ y.succ 0) 24 := b
    have v : Pf _ (number y.succ) 48 := t.left (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by rw [price,MulAdvance.productDepth]; decide)
    have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
    exact pad ((r.right (show price l ≤ AddSeed.K by unfold l; rw [price,Unpair.lowerDepth]; decide)).exE (p:=p) (q:=number y) v
      (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  have high : Pf (u :: Γ) (number y) 1024 := by
    let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
    let p := andF (prodF x.succ.succ x.succ.succ 1) q
    have a : Pf (Unpair.twoOpen (u :: Γ) p) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have dq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
    have w := (a.right (fit (d.trans (by decide)))).right dq
    have v := (Difference.guards (x:=0) (i:=y.succ.succ) (y:=z.succ.succ) w).2
    have b : Pf (ex p :: (u :: Γ).map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
    have c := b.exE (q:=number y.succ) v (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
    have r : Pf (u :: Γ) u 0 := get List.mem_cons_self
    exact pad ((r.right (show price u ≤ AddSeed.K by unfold u; rw [price,Unpair.upperDepth]; decide)).exE (p:=ex p) (q:=number y) c
      (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt h low high (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

/-- The two pair graphs and a member of the tag witness suffice.
Only the strict comparison is transferred back to the original slots. -/
theorem fromGraphs (F : Facts Γ) (nt : Pf Γ (number t) 0)
    (e : Pf Γ (.eq z t) 24) (eq : Pf Γ (.eq y v) 48)
    (tag : Pf Γ (.mem i x) 512)
    (a : Pf Γ (pairF x y b) 48) (c : Pf Γ (pairF h b z) 48) :
    Pf Γ (.mem v t) (2^225) := by
  let ny := number y
  let nb := number b
  let nz := number z
  have nz' : Pf Γ nz 512 := by
    have E := F.data.basis.env
    have g : AddAdvance.Agree Γ (fun _ : Fin 1 => t) (fun _ => z) 32 :=
      fun _ => ⟨pad (E.symm e) (by decide),pad e (by decide)⟩
    have s := AddAdvance.congrFull E (number 0) (by decide +kernel) _ _ g (by decide)
    exact pad (ap s nt) (by decide +kernel)
  have k := Force.comp (Force.addContext Γ ny) (Force.addContext (ny :: Γ) nb)
  have B := F.map k
  have nb' : Pf (nb :: ny :: Γ) (number b) 512 := get List.mem_cons_self
  have l := pair B (get (.tail _ List.mem_cons_self)) (extra nb (extra ny tag)) (extra nb (extra ny a))
  have r := (Commutative.pair B nb' (extra nb (extra ny c))).2
  have m := strictWeak B nb' (extra nb (extra ny nz')) l r
  have t' := (m.inlineProof (extra ny (rightGuard c))).inlineProof (rightGuard a)
  exact pad (ap (F.data.basis.env.mem eq e) t') (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Strict
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict
