import Hub.CodeSiteNumericPureCases
import Hub.CodeSiteNumericEmitRules
import Hub.CodeRowFlagLow
import Hub.CodeSiteRankOmegaRules
import Hub.CodeSiteNumericEmitRequests

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticIntro
section





/-! # Restricting finite arithmetic iteration to a live rank

Register the graph of each numerical operation at its fixed left
operand. Only the elementary equations at zero and successor are
required to verify this graph as a witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open Row.Rejection.Trail.Native (casesAt)
namespace Arithmetic
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {x y z w U R i j a b : Fin n} {A B : HF.Formula (n+1)}

open Row.MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair.LeftProof (sameAdd sameMul)
variable {mul : Bool}

variable {v r t q u : Fin n} {P Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_number Line.rename_and Line.rename_comp
  Line.rename_plus Line.rename_prod from Hub.ClassCost

theorem relPre (g : Fin n → Fin m) {o : Nat} (u : Fin o) (η : Fin m → Fin o)
    (p : HF.Formula n) : rel (rename g p) u η = rel p u (η ∘ g) := by
  induction p generalizing m o with
  | bot | eq | mem => rfl
  | imp p q i j => rw [rename,rel,rel,i,j]
  | all p i =>
    rw [rename,rel,rel,i]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p u.succ) ?_))
    funext a
    exact Fin.cases rfl (fun _ => rfl) a

theorem relMap (g : Fin n → Fin m) (x : Fin n) (p : HF.Formula n) :
    rename g (rel p x id) = rel (rename g p) (g x) id := by
  rw [Tag.renameRel,relPre]
  rfl

theorem relIntro (sp : depth A ≤ 500) (l : Pf Γ (.mem a U) e)
    (h : Pf Γ (rel (rename (atSlot a) A) U id) d) :
    Pf Γ (rel (ex A) U id) (max d e+8) := by
  rw [relExists]
  let Z := rel A U.succ id
  let L := HF.Formula.mem 0 U.succ
  let R := HF.Formula.all (L.imp (Z.imp .bot))
  have z : depth Z ≤ 1000 := (relSize A U.succ).trans (by omega)
  have t := ((get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self).allE a).enlarge
    (max_le le_rfl (fit (by simp only [L,depth];omega))) le_rfl
  have h' : Pf Γ (rename (atSlot a) Z) d := by rw [show Z = rel A U.succ id from rfl,relMap];exact h
  exact (ap (ap t (extra R l)) (extra R h')).impI.enlarge
    (by simp only [price,R,L,depth,depth_rename];unfold K;omega) (by omega)

theorem relAnd (sp : depth P ≤ 500) (sq : depth Q ≤ 500)
    (a : Pf Γ (rel P U id) d) (b : Pf Γ (rel Q U id) e) :
    Pf Γ (rel (andF P Q) U id) (max d e+24) := by
  have s := relSize P U
  have t := relSize Q U
  exact a.andI b (fit (by rw [depth_and];omega))

theorem entryWrite (h : Ground Γ U) (r : Table Γ mul x U R)
    (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) d) : Pf Γ (rel (entry R y z) U id) (d+13000) := by
  have q := opSmall mul x y z
  have v := (applies r y z).symm.use p
    (by rw [price,depth,AddSeed.entryDepth];unfold K;omega)
  let Y := HF.Formula.mem y U
  let Z := HF.Formula.mem z U
  let i := Force.comp (Force.addContext Γ Y) (Force.addContext _ Z)
  have b := entryRead (U:=U) (x:=y) (y:=z) (h.map i) (extra _ (extra _ r.live))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a := relSize (entry R y z) U
  rw [AddSeed.entryDepth] at a
  have u := b.use (extra Z (extra Y v))
    (by rw [price,depth,AddSeed.entryDepth];unfold K;omega)
  have l := Row.Rejection.Term.inRegion h (pad ny (by decide))
  have k := Row.Rejection.Term.inRegion h (pad nz (by decide))
  exact pad ((u.inlineProof (extra Y k)).inlineProof l) (by omega)

def init (mul : Bool) (x v : Fin n) : HF.Formula n := if mul then empty v else .eq x v

def advance (mul : Bool) (x v w : Fin n) :=
  if mul then plus v x w else successor v w

def action (mul : Bool) (R x i v j w : Fin n) :=
  andF (entry R i v) (andF (successor i j)
    (andF (advance mul x v w) (entry R j w)))

def atIndex (mul : Bool) (R x i : Fin n) :=
  ex (ex (ex (action mul R.succ.succ.succ x.succ.succ.succ i.succ.succ.succ 2 1 0)))

def closes (mul : Bool) (R x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 y.succ) (atIndex mul R.succ x.succ 0))

def sequence (mul : Bool) (R x y z u v : Fin n) :=
  andF (empty u) (andF (init mul x v) (andF (entry R u v)
    (andF (entry R y z) (andF (functional R) (closes mul R x y)))))

def iter (mul : Bool) (x y z : Fin n) :=
  ex (ex (ex (sequence mul 2 x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ 1 0)))

theorem opShape (mul : Bool) (x y z : Fin n) :
    op mul x y z =
      andF (number x) (andF (number y) (andF (number z) (iter mul x y z))) := by
  cases mul <;> rfl

theorem initMap (mul : Bool) (g : Fin n → Fin m) (x v : Fin n) :
    rename g (init mul x v) = init mul (g x) (g v) := by
  cases mul <;> rfl

theorem advanceMap (mul : Bool) (g : Fin n → Fin m) (x v w : Fin n) :
    rename g (advance mul x v w) = advance mul (g x) (g v) (g w) := by
  cases mul
  · rfl
  · exact Line.rename_plus ..

theorem succMap (g : Fin n → Fin m) (i j : Fin n) :
    rename g (successor i j) = successor (g i) (g j) := rfl

theorem emptyMap (g : Fin n → Fin m) (i : Fin n) :
    rename g (empty i) = empty (g i) := rfl

theorem actionMap (mul : Bool) (g : Fin n → Fin m) (R x i v j w : Fin n) :
    rename g (action mul R x i v j w) =
      action mul (g R) (g x) (g i) (g v) (g j) (g w) := by
  simp only [action,Line.rename_and,Order.renameEntry,succMap,advanceMap]

theorem indexMap (mul : Bool) (g : Fin n → Fin m) (R x i : Fin n) :
    rename g (atIndex mul R x i) = atIndex mul (g R) (g x) (g i) := by
  simp only [atIndex,Line.rename_ex,actionMap]
  rfl

theorem closesMap (mul : Bool) (g : Fin n → Fin m) (R x y : Fin n) :
    rename g (closes mul R x y) = closes mul (g R) (g x) (g y) := by
  simp only [closes,rename,indexMap]
  rfl

theorem functionMap (g : Fin n → Fin m) (R : Fin n) :
    rename g (functional R) = functional (g R) := by
  simp only [functional,rename,Order.renameEntry]
  rfl

theorem sequenceMap (mul : Bool) (g : Fin n → Fin m) (R x y z u v : Fin n) :
    rename g (sequence mul R x y z u v) =
      sequence mul (g R) (g x) (g y) (g z) (g u) (g v) := by
  simp only [sequence,Line.rename_and,emptyMap,initMap,Order.renameEntry,functionMap,closesMap]

theorem iterMap (mul : Bool) (g : Fin n → Fin m) (x y z : Fin n) :
    rename g (iter mul x y z) = iter mul (g x) (g y) (g z) := by
  simp only [iter,Line.rename_ex,sequenceMap]
  rfl

theorem initSmall (mul : Bool) (x v : Fin n) : depth (init mul x v) ≤ 3 := by
  cases mul <;> exact of_decide_eq_true rfl
theorem advanceSmall (mul : Bool) (x v w : Fin n) : depth (advance mul x v w) ≤ 80 := by
  cases mul
  · rw [show advance false x v w = successor v w from rfl,AddAdvance.succDepth];decide
  · exact (AddAdvance.graphDepth v x w).le.trans (by decide)
theorem actionSmall (mul : Bool) (R x i v j w : Fin n) :
    depth (action mul R x i v j w) ≤ 96 := by
  have h := advanceSmall mul x v w
  simp only [action,depth_and,AddAdvance.succDepth,AddSeed.entryDepth]
  omega

theorem indexSmall (mul : Bool) (R x i : Fin n) : depth (atIndex mul R x i) ≤ 110 := by
  have h := actionSmall mul R.succ.succ.succ x.succ.succ.succ i.succ.succ.succ 2 1 0
  simp only [atIndex,depth_ex]
  omega

theorem closesSmall (mul : Bool) (R x y : Fin n) : depth (closes mul R x y) ≤ 112 := by
  have h := indexSmall mul R.succ x.succ 0
  simp only [closes,depth];omega

theorem functionalSmall (R : Fin n) : depth (functional R) ≤ 32 := by
  simp only [functional,depth,AddSeed.entryDepth];decide

theorem emptySmall (u : Fin n) : depth (empty u) ≤ 3 := of_decide_eq_true rfl

theorem sequenceSmall (mul : Bool) (R x y z u v : Fin n) :
    depth (sequence mul R x y z u v) ≤ 134 := by
  have b := initSmall mul x v
  have c := closesSmall mul R x y
  have h := functionalSmall R
  have e := emptySmall u
  simp only [sequence,depth_and,AddSeed.entryDepth]
  omega

theorem iterSmall (mul : Bool) (x y z : Fin n) : depth (iter mul x y z) ≤ 150 := by
  have h := sequenceSmall mul 2 x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ 1 0
  simp only [iter,depth_ex];omega

open private guarded from Hub.CodeSiteRankOmegaRules
open private DecoderArithmetic.Values.stepMul DecoderArithmetic.Values.stepAdd
  from Hub.CodePathSeparate

theorem writeSuccessor (U : Fin n) (h : Pf Γ (successor i j) 0) :
    Pf Γ (rel (successor i j) U id) 40 :=
  guarded (p:=Superhuge.both (.mem 0 j.succ) (orF (.mem 0 i.succ) (.eq 0 i.succ)))
    U (of_decide_eq_true rfl) (pad h (by decide))

theorem writeEmpty (U : Fin n) (h : Pf Γ (empty i) 0) :
    Pf Γ (rel (empty i) U id) 40 :=
  guarded (p:=(HF.Formula.mem 0 i.succ).imp .bot) U (of_decide_eq_true rfl) (pad h (by decide))

theorem pushOp (A : Base Γ) (p : Pf Γ (op mul x i v) 0) (s : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) : Pf Γ (op mul x j w) 2000 := by
  cases mul
  · exact (DecoderArithmetic.Values.stepAdd (x:=x) (i:=i) (z:=v) (j:=j) (v:=w)
      A.facts.data p.arithmetic s.arithmetic a.arithmetic).enlarge (by decide) (by decide)
  · exact (DecoderArithmetic.Values.stepMul (x:=x) (i:=i) (z:=v) (j:=j) (v:=w)
      A.facts.data p.arithmetic s.arithmetic a.arithmetic).enlarge (by decide) (by decide)

def Converts (Γ : List (HF.Formula n)) (U : Fin n) (mul : Bool) (d : Nat) :=
  ∀ {o : Nat} {Θ : List (HF.Formula o)} {f : Fin n → Fin o}, Force.extend f Γ Θ →
  ∀ {x v w}, Pf Θ (advance mul x v w) 0 → Pf Θ (rel (advance mul x v w) (f U) id) d

theorem Converts.map (h : Converts Γ U mul d) (i : Force.extend g Γ Δ) :
    Converts Δ (g U) mul d := fun j => h (Force.comp i j)

private theorem install (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (convert : Converts Γ (s 2) mul d)
    (ni : Pf Γ (number i) 0) (nv : Pf Γ (number v) 0)
    (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (p : Pf Γ (op mul x i v) 0) (sc : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) :
    Pf Γ (rel (action mul R x i v j w) (s 2) id) (d+16000) := by
  have l := entryWrite B.ground r ni nv p
  have k := writeSuccessor (s 2) sc
  have m := convert (Force.sameContext Γ) (x:=x) (v:=v) (w:=w) a
  have t := entryWrite B.ground r nj nw (pushOp B.basis p sc a)
  have u := advanceSmall mul x v w
  exact pad (relAnd (by rw [AddSeed.entryDepth];decide)
    (by simp only [depth_and,AddAdvance.succDepth,AddSeed.entryDepth];omega) l
    (relAnd (by rw [AddAdvance.succDepth];decide)
      (by rw [depth_and,AddSeed.entryDepth];omega) k
        (relAnd (u.trans (by decide)) (by rw [AddSeed.entryDepth];decide) m t))) (by omega)

private theorem issue (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (convert : Converts Γ (s 2) mul d)
    (ni : Pf Γ (number i) 0) (nv : Pf Γ (number v) 0)
    (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (p : Pf Γ (op mul x i v) 0) (sc : Pf Γ (successor i j) 0)
    (a : Pf Γ (advance mul x v w) 0) :
    Pf Γ (rel (atIndex mul R x i) (s 2) id) (d+16100) := by
  have h := install B r convert ni nv nj nw p sc a
  have l := Row.Rejection.Term.inRegion B.ground (pad nv (by decide))
  have k := Row.Rejection.Term.inRegion B.ground (pad nj (by decide))
  have t := Row.Rejection.Term.inRegion B.ground (pad nw (by decide))
  have size := indexSmall mul R x i
  unfold atIndex at size ⊢
  simp only [depth_ex] at size
  refine pad (relIntro (d:=d+16030) (by simp only [depth_ex];omega) l ?_) (by omega)
  rw [Line.rename_ex,Line.rename_ex,actionMap]
  change Pf Γ (rel (ex (ex (action mul R.succ.succ x.succ.succ i.succ.succ v.succ.succ 1 0))) _ _) _

  have r₁ := actionSmall mul R.succ.succ x.succ.succ i.succ.succ v.succ.succ 1 0
  refine pad (relIntro (d:=d+16015) (by rw [depth_ex];omega) k ?_) (by omega)
  rw [Line.rename_ex,actionMap]
  change Pf Γ (rel (ex (action mul R.succ x.succ i.succ v.succ j.succ 0)) _ _) _
  refine pad (relIntro (d:=d+16000) ((actionSmall ..).trans (by decide)) t ?_) (by omega)
  rw [actionMap]
  exact h

theorem produce (A : Base Γ) (mul : Bool)
    (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0) (sm : depth Q ≤ 1000)
    (next : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (op mul x.succ i.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  have p : Pf Γ (ex (andF (number 0) (op mul x.succ i.succ 0))) 2868 := by
    cases mul
    · exact (A.facts.data.sum (x:=x) (y:=i) nx.arithmetic ni.arithmetic).enlarge (by decide) (by decide)
    · exact (A.facts.data.mulAt (x:=x) (y:=i) nx.arithmetic ni.arithmetic).enlarge (by decide) le_rfl
  have size := opSmall mul x.succ i.succ 0
  exact pad (Row.Unary.Alignment.takeBoth p
    (by rw [depth_ex,depth_and,AddAdvance.numDepth];omega) (sm.trans (by decide)) next) (by omega)

private theorem nextValue (A : Base Γ)
    (nx : Pf Γ (number x) 0) (nv : Pf Γ (number v) 0) (sm : depth Q ≤ 1000)
    (next : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (advance mul x.succ v.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  cases mul
  · exact pad (withSuccAt A nv (sm.trans (by decide)) next) (by omega)
  · exact produce A false nv nx sm next

private theorem nextRow (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d) (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (rel (atIndex mul R x i) (s 2) id) (d+24000) := by
  have sm {m} (R x i U : Fin m) : depth (rel (atIndex mul R x i) U id) ≤ 1000 :=
    (relSize _ _).trans (by have a := indexSmall mul R x i;omega)
  refine pad (produce (d:=d+20500) B.basis mul nx ni (sm ..) ?_) (by omega)
  intro Δ e nv p
  rw [relMap,indexMap]
  refine pad (withSuccAt (d:=d+19500) (B.map e).basis (Row.MP.numMap e ni)
    ((sm ..).trans (by decide)) ?_) (by omega)
  intro Θ j nj step
  rw [relMap,indexMap]
  let f := Force.comp e j

  refine pad (nextValue (mul:=mul) (d:=d+16100) (B.map f).basis
    (Row.MP.numMap f nx) (Row.MP.numMap j nv) (sm ..) ?_) (by omega)
  intro Ω k nw a
  rw [relMap,indexMap]
  let l := Force.comp f k
  have g := carry (Force.comp j k) p
  rw [opMap] at g
  have n₁ := Row.MP.numMap l ni
  have n₂ := Row.MP.numMap (Force.comp j k) nv
  have s₁ : Pf Ω (successor i.succ.succ.succ (Fin.succ 0)) 0 := carry k step
  exact issue (B.map l) (r.map l) (c.map l) n₁ n₂ (Row.MP.numMap k nj) nw g s₁ a

theorem writeRows (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) :
    Pf Γ (rel (closes mul R x y) (s 2) id) (d+35000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Y := HF.Formula.mem 0 y.succ
  let T := L :: Γ.map (rename Fin.succ)
  let i := Force.comp (Strong.bind Γ L) (Force.addContext T Y)
  have q := (B.map i).ground.belowNumber (pad (Row.MP.numMap i ny) (by decide))
  have h : Pf (Y::T) (Y.imp (number 0)) 10002 :=
    (q.allE 0).enlarge (of_decide_eq_true rfl) le_rfl

  have ni := ap h (get (d:=0) List.mem_cons_self)
  let j := Force.comp i (Force.addContext _ (number 0))
  have t := nextRow (i:=0) (B.map j) (r.map j) (c.map j)
    (Row.MP.numMap j nx) (get List.mem_cons_self)
  have z : Pf (Y::T) (rel (atIndex mul R.succ x.succ 0) (s 2).succ id) (d+34100) :=
    pad (t.inlineProof ni) (by omega)
  have a := relSize (atIndex mul R.succ x.succ 0) (s 2).succ
  have b := indexSmall mul R.succ x.succ 0
  rw [closes,relBinder,rel]
  exact z.impI.impI.allI.enlarge (by simp only [K,price,Y,L,depth];omega) (by omega)

def start (mul : Bool) (x q : Fin n) := if mul then q else x

private theorem initialData (B : Tag.Supplied Γ G s Λ)
    (nx : Pf Γ (number x) 0) (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0)
    (mul : Bool) :
    Pf Γ (number (start mul x q)) 0 ∧
      Pf Γ (rel (init mul x (start mul x q)) (s 2) id) 40 ∧
      Pf Γ (op mul x q (start mul x q)) 4100 := by
  cases mul
  · exact ⟨nx,pad (Order.AtRank.refl (k:=K) (by decide) B.basis.eq x) (by decide),
      (DecoderArithmetic.Unpair.sumZero (x:=x) (i:=q) B.ground.env
        nx.arithmetic e.arithmetic).enlarge (by decide) (by decide)⟩
  · exact ⟨nq,writeEmpty (s 2) e,
      (DecoderArithmetic.Commutative.productSeed (x:=x) (i:=q) B.ground.env
        nx.arithmetic e.arithmetic).enlarge (by decide) (by decide)⟩

private theorem whole (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0)
    (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0) :
    Pf Γ (rel (sequence mul R x y z q (start mul x q)) (s 2) id) (d+66000) := by
  obtain ⟨nd,h,l⟩ := initialData B nx nq e mul
  have a := entryWrite B.ground r nq nd l
  have t := entryWrite B.ground r ny nz p
  have u := relativeFunctional B.basis B.ground r
  have w := writeRows B r c nx ny
  have sz := closesSmall mul R x y
  have sf := functionalSmall R
  have s₀ := initSmall mul x (start mul x q)
  have b := relAnd (sf.trans (by decide)) (sz.trans (by decide)) u w
  have b₁ := relAnd (by rw [AddSeed.entryDepth];decide) (by rw [depth_and];omega) t b
  have b₂ := relAnd (by rw [AddSeed.entryDepth];decide)
    (by simp only [depth_and,AddSeed.entryDepth];omega) a b₁
  have b₃ := relAnd (s₀.trans (by decide))
    (by simp only [depth_and,AddSeed.entryDepth];omega) h b₂
  exact pad (relAnd ((emptySmall _).trans (by decide))
    (by simp only [depth_and,AddSeed.entryDepth];omega) (writeEmpty (s 2) e) b₃) (by omega)

private theorem installGraph (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0)
    (nq : Pf Γ (number q) 0) (e : Pf Γ (empty q) 0) :
    Pf Γ (rel (iter mul x y z) (s 2) id) (d+66100) := by
  have h := whole B r c nx ny nz p nq e
  have l := Row.Rejection.Term.inRegion B.ground (pad nq (by decide))
  have t := Row.Rejection.Term.inRegion B.ground
    (pad (initialData B nx nq e mul).1 (by decide))
  have size := iterSmall mul x y z
  unfold iter at size ⊢
  simp only [depth_ex] at size
  refine pad (relIntro (d:=d+66030) (by simp only [depth_ex];omega) r.live ?_) (by omega)
  rw [Line.rename_ex,Line.rename_ex,sequenceMap]
  change Pf Γ (rel (ex (ex (sequence mul R.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0))) _ _) _
  have r₁ := sequenceSmall mul R.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  refine pad (relIntro (d:=d+66015) (by rw [depth_ex];omega) l ?_) (by omega)
  rw [Line.rename_ex,sequenceMap]
  change Pf Γ (rel (ex (sequence mul R.succ x.succ y.succ z.succ q.succ 0)) _ _) _
  refine pad (relIntro (d:=d+66000) ((sequenceSmall ..).trans (by decide)) t ?_) (by omega)
  rw [sequenceMap]
  exact h

private theorem iteration (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (iter mul x y z) (s 2) id) (d+67000) := by
  have a := DecoderArithmetic.Values.zero B.basis.facts.data
  have sz := relSize (iter mul x y z) (s 2)
  have t := iterSmall mul x y z
  refine pad (Row.Unary.Alignment.takeBoth (d:=d+66100)
    (a.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    (of_decide_eq_true rfl) (by omega) ?_) (by omega)
  intro Δ e nq zero
  rw [relMap,iterMap]
  have h := carry e p
  rw [opMap] at h
  exact installGraph (B.map e) (r.map e) (c.map e) (Row.MP.numMap e nx)
    (Row.MP.numMap e ny) (Row.MP.numMap e nz) h nq zero

private theorem guards (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (number x) 24 ∧ Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  have t := opGuards p
  have u := opSmall mul x y z
  rw [opShape] at p u
  exact ⟨p.left (fit (u.trans (by decide))),t⟩

private theorem supplied (B : Tag.Supplied Γ G s Λ) (r : Table Γ mul x (s 2) R)
    (c : Converts Γ (s 2) mul d)
    (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (op mul x y z) (s 2) id) (d+68000) := by
  obtain ⟨a,b,c'⟩ := guards p
  let T := number z :: number y :: number x :: Γ
  let e := Force.comp (Force.addContext Γ (number x))
    (Force.comp (Force.addContext _ (number y)) (Force.addContext _ (number z)))
  have nx : Pf T (number x) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have ny : Pf T (number y) 0 := get (.tail _ List.mem_cons_self)
  have nz : Pf T (number z) 0 := get List.mem_cons_self
  have t : Pf T (rel (iter mul x y z) (s 2) id) (d+67000) :=
    iteration (B.map e) (r.map e) (c.map e) nx ny nz (extra _ (extra _ (extra _ p)))
  have g : Ground T (s 2) := B.ground.map e
  have sm := iterSmall mul x y z
  have tx := numberIn g nx
  have ty := numberIn g ny
  have tz := numberIn g nz
  have l := relAnd (by rw [AddAdvance.numDepth]; decide) (sm.trans (by decide)) tz t
  have l' := relAnd (by rw [AddAdvance.numDepth]; decide)
    (by simp only [depth_and,AddAdvance.numDepth]; omega) ty l

  have l'' := relAnd (by rw [AddAdvance.numDepth]; decide)
    (by simp only [depth_and,AddAdvance.numDepth]; omega) tx l'
  rw [opShape]
  exact pad (((l''.inlineProof (extra _ (extra _ c'))).inlineProof (extra _ b)).inlineProof a)
    (by omega)

theorem write (B : Tag.Supplied Γ G s Λ) (fee : RawSeparate.sepF (clause mul) ∈ Λ)
    (c : Converts Γ (s 2) mul d) (p : Pf Γ (op mul x y z) 0) :
    Pf Γ (rel (op mul x y z) (s 2) id) (d+69000) := by
  have t := relSize (op mul x y z) (s 2)
  have h := opSmall mul x y z
  refine pad (withTable (d:=d+68000) B mul fee x (by omega) ?_) (by omega)
  intro m Δ g e R q
  rw [relMap,opMap]
  have v := carry e p
  rw [opMap] at v
  exact supplied (B.map e) q (c.map e) v

theorem writeOp (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (clause m) ∈ Λ) (mul : Bool)
    (v : Pf Γ (op mul x y z) 0) : Pf Γ (rel (op mul x y z) (s 2) id) 139000 := by
  have a : Converts Γ (s 2) false 40 := by
    intro m Δ g _ x v w h
    exact writeSuccessor _ h
  cases mul
  · exact pad (write B (fees false) a v) (by decide)
  · have b : Converts Γ (s 2) true 69040 := by
      intro m Δ g e x v w h
      exact write (x:=v) (y:=x) (z:=w) (B.map e) (fees false) (a.map e) h
    exact pad (write B (fees true) b v) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseBase
section



/-! # Removing the region guard in an iteration

A relative existential already supplies a live witness. For the
universal over indices, transitivity supplies the guard from the
ordinary membership premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open Q5Bounds.Choice.Relativize (rel)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
    {x y z w U R i j a b : Fin n} {P Q : HF.Formula n} {A : HF.Formula (n+1)}
namespace Reverse

def Read (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula n) (d : Nat) : Prop :=
  depth P ≤ 1000 → Pf Γ ((rel P U id).imp P) d

theorem Read.pad (u : Read Γ U P d) (l : d ≤ e) : Read Γ U P e :=
  fun s => Strong.pad (u s) l

theorem Read.and (p : Read Γ U P d) (q : Read Γ U Q e) :
    Read Γ U (andF P Q) (max d e + 60) := by
  intro s
  let H := andF (rel P U id) (rel Q U id)
  have z : depth H ≤ 2000 := (relSize (andF P Q) U).trans (by omega)
  have u : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have k := fit (z.trans (show 2000 ≤ 4000 by decide))
  have g := fit (s.trans (show 1000 ≤ 4000 by decide))
  have l := ap (extra H (p (by rw [depth_and] at s; omega))) (u.left k)
  have r := ap (extra H (q (by rw [depth_and] at s; omega))) (u.right k)
  exact (l.andI r g).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) (by omega)

theorem Read.existsIn (h : Read (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ A d) :
    Read Γ U (ex A) (d + 30) := by
  intro s
  rw [relExists]
  let L := HF.Formula.mem 0 U.succ
  let B := rel A U.succ id
  let T := HF.Formula.all (L.imp (B.imp .bot))
  let F := HF.Formula.all (A.imp .bot)
  have sa : depth A ≤ 1000 := by rw [depth_ex] at s; omega
  have sb : depth B ≤ 2000 := (relSize A U.succ).trans (by omega)
  have sf : depth F ≤ 1002 := by simp only [F,depth]; omega
  have st : depth T ≤ 2003 := by simp only [T,L,depth]; omega
  let Δ := F :: (T.imp .bot) :: Γ
  let Θ := B :: L :: Δ.map (rename Fin.succ)
  have forbid : Pf Δ F 0 := get List.mem_cons_self
  have no : Pf (Δ.map (rename Fin.succ)) (A.imp .bot) 2 :=
    forbid.fresh.enlarge (max_le le_rfl (fit (sf.trans (by decide)))) le_rfl
  have f : Pf Θ (B.imp A) d := (h sa).weaken (by
    intro p i
    rcases List.mem_cons.mp i with rfl|i
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ (.tail _ i))))
  have bad := ap (extra B (extra L no)) (ap f (get (d:=0) List.mem_cons_self))
  have t : Pf Δ T (d + 20) := bad.impI.impI.allI.enlarge
    (by simp only [price,K,L,depth]; omega) (by omega)
  have v : Pf Δ (T.imp .bot) 0 := get (.tail _ List.mem_cons_self)
  exact (ap v t).impI.impI.enlarge (by simp only [price,K,depth]; omega) (by omega)

theorem Read.members (G : Ground Γ U) (ly : Pf Γ (.mem y U) 0)
    (h : Read (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ A d) :
    Read Γ U (.all (.imp (.mem 0 y.succ) A)) (d + 190) := by
  intro s
  rw [relBinder]
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 y.succ
  let B := rel A U.succ id
  let T := HF.Formula.all (L.imp (M.imp B))
  let Δ := T :: Γ
  let Θ := M :: Δ.map (rename Fin.succ)
  have sa : depth A ≤ 1000 := by simp only [depth] at s; omega
  have sb : depth B ≤ 2000 := (relSize A U.succ).trans (by omega)
  have st : depth T ≤ 2003 := by simp only [T,L,M,depth]; omega
  have t : Pf Δ T 0 := get List.mem_cons_self
  have u : Pf (Δ.map (rename Fin.succ)) (L.imp (M.imp B)) 2 :=
    t.fresh.enlarge (max_le le_rfl (fit (st.trans (by decide)))) le_rfl
  have i := Force.comp (Force.addContext Γ T) (Strong.bind Δ M)
  have m : Pf Θ M 0 := get List.mem_cons_self
  have l : Pf Θ L 150 := lower (x:=y.succ) (y:=0) (G.map i) (carry i ly) m
  have f : Pf (L :: Θ) (B.imp A) d := (h sa).weaken (by
    intro p j
    rcases List.mem_cons.mp j with rfl|j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ j)))
  have v := ap (f.inlineProof l) (ap (ap (extra M u) l) m)
  exact v.impI.allI.impI.enlarge
    (by simp only [price,K,M,depth]; omega) (by omega)

theorem Read.ofBi (h : GuardRewrite.Bi Γ P (rel P U id) K d) : Read Γ U P d := by
  intro s
  have r := relSize P U
  exact h.backward.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl

theorem graphEntry (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (lx : Pf Γ (.mem x U) 0) (ly : Pf Γ (.mem y U) 0) : Read Γ U (entry R x y) 600 :=
  Read.ofBi (entryRead G lR (pad lx (by decide)) (pad ly (by decide)))

end Reverse
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseSteps
section



/-! # Reading the step witnesses in an arbitrary live graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open Q5Bounds.Choice.Relativize (rel)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
    {x y z w U R i j a b : Fin n} {P Q : HF.Formula n} {A : HF.Formula (n+1)}
namespace Reverse

abbrev shift (i : Fin n) := i.succ.succ.succ

theorem Read.triple {T : HF.Formula (n+3)}
    (h : ∀ {Δ : List (HF.Formula (n+3))}, Force.extend shift Γ Δ →
      Pf Δ (.mem 2 (shift U)) 0 → Pf Δ (.mem 1 (shift U)) 0 → Pf Δ (.mem 0 (shift U)) 0 →
      Read Δ (shift U) T d) :
    Read Γ U (ex (ex (ex T))) (d + 90) := by
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 U.succ.succ
  let N := HF.Formula.mem 0 (shift U)
  let Δ := L :: Γ.map (rename Fin.succ)
  let Θ := M :: Δ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ L) (Force.comp (Strong.bind Δ M) (Strong.bind Θ N))
  refine Read.existsIn (Read.existsIn (Read.existsIn ?_))
  exact h i (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem plusSteps (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (ly : Pf Γ (.mem y U) 0) : Read Γ U (AddAdvance.steps R y) 1060 := by
  let L := HF.Formula.mem 0 U.succ
  let Δ := L :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ L
  have k : Pf Δ L 0 := get List.mem_cons_self
  refine Read.members G ly (Read.triple (T:=AddAdvance.node (shift R.succ)
    (shift (0 : Fin (n+1))) 2 1 0) (d:=780) ?_)
  intro Θ e lv lj lw
  have b := G.map (Force.comp i e)
  have g : Pf Θ (.mem (shift R.succ) (shift U.succ)) 0 := carry (Force.comp i e) lR
  have t : Pf Θ (.mem (shift (0 : Fin (n+1))) (shift U.succ)) 0 := carry e k
  exact (graphEntry b g t lv).and ((Read.ofBi (successorRead b t lj)).and
    ((Read.ofBi (successorRead b lv lw)).and (graphEntry b g lj lw)))

/-- Multiplication advances the running value by the fixed first
operand. The addition proof must therefore be available after all
four fresh variables have been introduced. -/
theorem prodSteps (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (lx : Pf Γ (.mem x U) 0) (ly : Pf Γ (.mem y U) 0)
    (add : ∀ {m : Nat} {Δ : List (HF.Formula m)} {U x y z : Fin m}, Ground Δ U →
      Pf Δ (.mem x U) 0 → Pf Δ (.mem y U) 0 → Pf Δ (.mem z U) 0 →
      Read Δ U (plus x y z) 66000) :
    Read Γ U (MulAdvance.steps R x y) 66460 := by
  let L := HF.Formula.mem 0 U.succ
  let Δ := L :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ L
  have k : Pf Δ L 0 := get List.mem_cons_self
  refine Read.members G ly (Read.triple (T:=MulAdvance.node (shift R.succ) (shift x.succ)
    (shift (0 : Fin (n+1))) 2 1 0) (d:=66180) ?_)
  intro Θ e lv lj lw
  have b := G.map (Force.comp i e)
  have g : Pf Θ (.mem (shift R.succ) (shift U.succ)) 0 := carry (Force.comp i e) lR
  have X : Pf Θ (.mem (shift x.succ) (shift U.succ)) 0 := carry (Force.comp i e) lx
  have t : Pf Θ (.mem (shift (0 : Fin (n+1))) (shift U.succ)) 0 := carry e k
  exact (graphEntry b g t lv).and ((Read.ofBi (successorRead b t lj)).and
    ((add b lv X lw).and (graphEntry b g lj lw)))

end Reverse
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseFunctional
section


/-! # Functionality of a live graph in the ambient universe

An entry in a live graph makes the ordered pair live. Descending through
the unordered pair inside it puts both coordinates in the region, so
the three guards on relative functionality hold for any two entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit)
open GraphKit (depth)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open private parts bothMem from Hub.CodeSiteNumericPureCases
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y z U R i a c : Fin n}

private theorem liveParts (b : Ground Γ U) (lz : Pf Γ (.mem z U) d)
    (p : Pf Γ (doubleton x y z) 48) :
    Pf Γ (andF (.mem x U) (.mem y U)) (d+354) := by
  let L := HF.Formula.mem z U
  have h := bothMem (b.map (Force.addContext Γ L)) (z:=z)
    (get List.mem_cons_self) (extra L p)
  exact (h.1.andI h.2 (of_decide_eq_true rfl)).inlineProof lz

private theorem liveCoordinates (b : Ground Γ U) (lz : Pf Γ (.mem z U) 174)
    (p : Pf Γ (ordered x y z) 24) :
    Pf Γ (andF (.mem x U) (.mem y U)) 1002 := by
  let P := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let V := ex P :: Γ.map (rename Fin.succ)
  let e := Force.comp (Strong.bind Γ (ex P)) (Strong.bind V P)
  let G := b.map e
  have q : Pf (P :: V.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have r := q.right (of_decide_eq_true rfl)
  have l := liveParts G (z:=z.succ.succ) (carry e lz) (r.right (of_decide_eq_true rfl))
  have m := liveParts G (l.right (of_decide_eq_true rfl)) (r.left (of_decide_eq_true rfl))
  have v : Pf V (ex P) 0 := get List.mem_cons_self
  have h := v.exE (q:=andF (.mem x.succ U.succ) (.mem y.succ U.succ)) m
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact p.exE (p:=ex P) (q:=andF (.mem x U) (.mem y U)) h
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem liveEntry (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (p : Pf Γ (entry R x y) 0) : Pf Γ (andF (.mem x U) (.mem y U)) 1050 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 R.succ)
  let e := Strong.bind Γ P
  have q : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := lower (b.map e) (x:=R.succ) (carry e lR) (q.right (of_decide_eq_true rfl))
  have h := liveCoordinates (b.map e) l (q.left (of_decide_eq_true rfl))
  exact p.exE (p:=P) h (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem readInside (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (li : Pf Γ (.mem i U) 24) (la : Pf Γ (.mem a U) 24) (lc : Pf Γ (.mem c U) 24)
    (law : Pf Γ (rel ((entry R i a).imp ((entry R i c).imp (.eq a c))) U id) 9) :
    Pf Γ ((entry R i a).imp ((entry R i c).imp (.eq a c))) 615 := by
  let P := (entry R i a).imp ((entry R i c).imp (.eq a c))
  have m : Bi Γ P (rel P U id) K 614 :=
    (entryRead b lR li la).imp ((entryRead b lR li lc).imp (Bi.refl (.eq a c)))
  have sm : depth P ≤ 30 := by simp only [P,depth,AddSeed.entryDepth];decide
  have sz := relSize P U
  exact m.symm.use law (fit (by rw [depth];omega))

private theorem agreeOutside (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (law : Pf (.mem c U :: .mem a U :: .mem i U :: Γ)
      (rel ((entry R i a).imp ((entry R i c).imp (.eq a c))) U id) 9) :
    Pf Γ ((entry R i a).imp ((entry R i c).imp (.eq a c))) 3000 := by
  let W := HF.Formula.mem c U :: .mem a U :: .mem i U :: Γ
  let L := entry R i a
  let J := entry R i c
  let e := Force.comp (Force.addContext Γ (.mem i U)) (Force.comp
    (Force.addContext _ (.mem a U)) (Force.addContext _ (.mem c U)))
  have li : Pf W (.mem i U) 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have la : Pf W (.mem a U) 24 := get (.tail _ List.mem_cons_self)
  have lc : Pf W (.mem c U) 24 := get List.mem_cons_self
  have t := readInside (b.map e) (R:=R) (carry e lR) li la lc law
  have q : Pf (J :: L :: Γ) L 0 := get (.tail _ List.mem_cons_self)
  have r : Pf (J :: L :: Γ) J 0 := get List.mem_cons_self
  let f := Force.comp (Force.addContext Γ L) (Force.addContext _ J)
  have l := liveEntry (b.map f) (R:=R) (x:=i) (y:=a) (carry f lR) q
  have u := liveEntry (b.map f) (R:=R) (x:=i) (y:=c) (carry f lR) r
  have h : Pf (J :: L :: Γ) (L.imp (J.imp (.eq a c))) (1074+615) := by
    apply t.supplyAll le_rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact u.right (of_decide_eq_true rfl)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact l.right (of_decide_eq_true rfl)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact l.left (of_decide_eq_true rfl)
    exact get (.tail _ (.tail _ hp))
  exact (ap (ap h q) r).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem openGuard {P : HF.Formula (n+1)}
    (h : Pf Γ (.all (.imp (.mem 0 U.succ) P)) d) (s : depth P ≤ 1000) :
    Pf (.mem 0 U.succ :: Γ.map (rename Fin.succ)) P (d+3) := by
  have t := h.fresh.enlarge (max_le le_rfl (fit (by simp only [depth];omega))) le_rfl
  exact pad (ap (extra (.mem 0 U.succ) t) (get (d:=0) List.mem_cons_self)) (by omega)

theorem reverseFunctional (b : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (h : Pf Γ (rel (functional R) U id) 0) : Pf Γ (functional R) 65000 := by
  let P := (entry R.succ.succ.succ 2 1).imp ((entry R.succ.succ.succ 2 0).imp (.eq 1 0))
  have sm : depth P ≤ 30 := by simp only [P,depth,AddSeed.entryDepth];decide
  have sz : depth (rel P U.succ.succ.succ id) ≤ 60 :=
    (relSize P U.succ.succ.succ).trans (by omega)
  rw [functional,relBinder,relBinder,relBinder] at h
  have s := openGuard h (by simp only [depth];unfold P at sz;omega)
  have t := openGuard s (by simp only [depth];unfold P at sz;omega)
  have u := openGuard t (sz.trans (by decide))
  have fresh {m} (Δ : List (HF.Formula m)) : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  let e := Force.comp (fresh Γ) (Force.comp (fresh _) (fresh _))
  have r := agreeOutside (i:=2) (a:=1) (c:=0) (R:=R.succ.succ.succ) (b.map e) (carry e lR) u
  exact r.allI.allI.allI.enlarge
    (by simp only [price,depth,AddSeed.entryDepth];unfold K;omega) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseFunctional

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverse
section




/-! # A live iteration witnesses the ambient arithmetic graph

The three witnesses (graph, zero and starting value) are kept intact.
No correctness or numerical restriction on the graph is assumed beyond
the clauses printed in the relativized formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open Q5Bounds.Choice.Relativize (rel)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
    {x y z w U R i j a b : Fin n} {P Q : HF.Formula n} {A : HF.Formula (n+1)}
namespace Reverse

open Source.Forcing.Arithmetic (prodF)

private theorem readFunctional (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0) :
    Read Γ U (functional R) 65002 := by
  intro s
  let L := rel (functional R) U id
  have sz := relSize (functional R) U
  have t := reverseFunctional (G.map (Force.addContext Γ L)) (extra L lR)
    (get List.mem_cons_self)
  exact t.impI.enlarge (max_le le_rfl (fit (by simp only [L,depth]; omega))) le_rfl

private theorem state (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0)
    (la : Pf Γ (.mem a U) 0) (lb : Pf Γ (.mem b U) 0)
    (start : Read Γ U P d) (steps : Read Γ U Q e) :
    Read Γ U (andF (empty a) (andF P (andF (entry R a b)
      (andF (entry R y z) (andF (functional R) Q))))) (max (max d e) 65002 + 300) := by
  have h := (readFunctional G lR).and steps
  have u := (graphEntry G lR la lb).and ((graphEntry G lR ly lz).and h)
  exact ((Read.ofBi (emptyRead G la)).and (start.and u)).pad (by omega)

private theorem guards (G : Ground Γ U) (x y z : Fin n) (h : Read Γ U P d) :
    Read Γ U (andF (number x) (andF (number y) (andF (number z) P))) (max 2100 d + 180) := by
  have num (i : Fin n) := Read.ofBi (numberRead G i)
  exact ((num x).and ((num y).and ((num z).and h))).pad (by omega)

theorem addition (G : Ground Γ U) (_lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0) : Read Γ U (plus x y z) 66000 := by
  have run : Read Γ U (AddAdvance.run x y z) 65392 := by
    refine Read.triple (T:=AddAdvance.state 2 (shift x) (shift y) (shift z) 1 0)
      (d:=65302) ?_
    intro Δ e lR la lb
    have start : Read Δ (shift U) (.eq (shift x) 0) 2 :=
      Read.ofBi (GuardRewrite.Bi.refl _)
    have t : Pf Δ (.mem (shift y) (shift U)) 0 := carry e ly
    have u : Pf Δ (.mem (shift z) (shift U)) 0 := carry e lz
    exact state (G.map e) lR t u la lb start (plusSteps (G.map e) lR t)
  exact (guards G x y z run).pad (by decide)

theorem product (G : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0) : Read Γ U (prodF x y z) 68000 := by
  have run : Read Γ U (MulAdvance.run x y z) 66850 := by
    refine Read.triple (T:=MulAdvance.state 2 (shift x) (shift y) (shift z) 1 0)
      (d:=66760) ?_
    intro Δ e lR la lb
    have start := Read.ofBi (emptyRead (G.map e) lb)
    have r : Pf Δ (.mem (shift x) (shift U)) 0 := carry e lx
    have t : Pf Δ (.mem (shift y) (shift U)) 0 := carry e ly
    have u : Pf Δ (.mem (shift z) (shift U)) 0 := carry e lz
    exact state (G.map e) lR t u la lb start (prodSteps (G.map e) lR r t addition)
  exact (guards G x y z run).pad (by decide)

end Reverse

variable {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

theorem readOp (B : Tag.Supplied Γ G s Λ) (mul : Bool) (lx : Pf Γ (.mem x (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (lz : Pf Γ (.mem z (s 2)) 0)
    (v : Pf Γ (rel (op mul x y z) (s 2) id) 0) : Pf Γ (op mul x y z) (2^235) := by
  have h : Reverse.Read Γ (s 2) (op mul x y z) 68000 := by
    cases mul
    · exact (Reverse.addition B.ground lx ly lz).pad (by decide)
    · exact Reverse.product B.ground lx ly lz
  exact pad (ap (h ((opSmall ..).trans (by decide))) v) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmetic
section



/-! # Absoluteness of the arithmetic operations at the numerical scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (three)
open Strong (Pf K get extra)
open GraphKit (depth)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)

namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z : Fin n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem atThree (mul : Bool) (x y z U : Fin n) :
    rel (op mul 0 1 2) U (three x y z) = rel (op mul x y z) U id := by
  have h := relPre (three x y z) U id (op mul 0 1 2)
  rw [opMap] at h
  exact h.symm

theorem absolute (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (clause m) ∈ Λ) (mul : Bool)
    (lx : Pf Γ (.mem x (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (lz : Pf Γ (.mem z (s 2)) 0) :
    Bi Γ (rel (op mul 0 1 2) (s 2) (three x y z)) (op mul x y z) K (2^235+10) := by
  rw [atThree]
  have h := opSmall mul x y z
  have t := relSize (op mul x y z) (s 2)
  apply Bi.ofProofs
  · let T := rel (op mul x y z) (s 2) id
    have v : Pf (T::Γ) (op mul x y z) (2^235) := readOp (B.map (Force.addContext Γ T)) mul (extra T lx)
      (extra T ly) (extra T lz) (get List.mem_cons_self)
    exact v.impI.enlarge (by simp only [price,K,T,depth];omega) (by decide)
  · let T := op mul x y z
    have v : Pf (T::Γ) (rel T (s 2) id) 139000 := writeOp (x:=x) (y:=y) (z:=z) (B.map (Force.addContext Γ T))
      fees mul (get List.mem_cons_self)
    exact v.impI.enlarge (by simp only [price,K,T,depth];omega) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmetic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleChoose
section



/-! # Eliminating the two bounded existential witnesses at a binary term -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}
open Source.Forcing.Decoder (four four_map)
open GuardRewrite (neg)
open Least (refuteAll)
open Strong (fit)

def marked (P : HF.Formula 4) (U u v y : Fin n) : HF.Formula (n+2) :=
  andF (.eq 1 u.succ.succ) <| andF (.eq 0 v.succ.succ)
    (rename (four 1 0 y.succ.succ U.succ.succ) P)

private theorem markedSize {P : HF.Formula 4} (small : depth P ≤ 500) :
    depth (marked P U u v y) ≤ 510 := by
  simp only [marked,depth_and,depth,depth_rename]
  omega

theorem doubleChoose {P : HF.Formula 4} (E : Order.EqEnv Γ)
    (small : depth P ≤ 500) (lu : Pf Γ (.mem u U) 0) (lv : Pf Γ (.mem v U) 0) :
    Bi Γ (refuteAll U (refuteAll U.succ (marked P U u v y)))
      (rename (four u v y U) P) K 8000 := by
  let M := marked P U u v y
  let R := rename (four u v y U) P
  let L := HF.Formula.mem 0 U.succ
  let L' := HF.Formula.mem 0 U.succ.succ
  let Q := HF.Formula.all (L'.imp (M.imp .bot))
  let V := HF.Formula.all (L.imp ((Q.imp .bot).imp .bot))
  have sm : depth M ≤ 510 := markedSize small
  have sr : depth R ≤ 500 := by unfold R;rw [depth_rename];exact small
  have sq : depth Q ≤ 520 := by simp only [Q,L',depth];omega
  have sv : depth V ≤ 530 := by simp only [V,L,depth];omega
  apply Bi.ofProofs
  · let Δ := (R.imp .bot)::(V.imp .bot)::Γ
    let Ξ := (Q.imp .bot) :: L :: Δ.map (rename Fin.succ)
    let Θ := M :: L' :: Ξ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((((E.push _).push _).next _).push _).next _).push _
    have h : Pf Θ M 0 := get List.mem_cons_self
    have x₀ : Pf Θ (.eq 1 u.succ.succ) 24 := h.left (fit (sm.trans (by decide)))
    have h' := h.right (fit (sm.trans (by decide)))
    have s' : depth (andF (.eq 0 v.succ.succ) (rename (four (1 : Fin (n+2)) 0 y.succ.succ U.succ.succ) P)) ≤ 510 := by
      rw [depth_and,depth,depth_rename]; omega
    have x₁ : Pf Θ (.eq 0 v.succ.succ) 48 := h'.left (fit (by omega))
    have x₂ := h'.right (fit (by omega))
    have a : Order.AtRank.Agree K Θ (four 1 0 y.succ.succ U.succ.succ)
        (four u.succ.succ v.succ.succ y.succ.succ U.succ.succ) 64 := by
      have same (a : Fin (n+2)) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
        (show 2 ≤ 64 by decide)
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
      · exact ⟨pad x₀ (by decide),pad (Order.AtRank.symm (by decide) e x₀) (by decide)⟩
      · exact ⟨pad x₁ (by decide),pad (Order.AtRank.symm (by decide) e x₁) (by decide)⟩
      · exact ⟨same y.succ.succ,same y.succ.succ⟩
      · exact ⟨same U.succ.succ,same U.succ.succ⟩
    have m := Order.AtRank.congr e P (by unfold K;omega) _ _ a (by decide)
    have b : Pf Θ (rename Fin.succ (rename Fin.succ R)) 6300 := by
      unfold R
      rw [Line.rename_comp,Line.rename_comp,four_map]
      exact pad (ap m x₂) (by omega)

    have no : Pf Θ ((rename Fin.succ (rename Fin.succ R)).imp .bot) 0 :=
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have q : Pf Ξ Q 6400 :=
      (ap no b).impI.impI.allI.enlarge
        (by simp only [price,K,depth,L'];omega) (by decide)
    have bad := ap (get (Γ:=Ξ) (p:=Q.imp .bot) (d:=0) List.mem_cons_self) q
    have v' : Pf Δ V 6600 :=
      bad.impI.impI.allI.enlarge (by simp only [price,K,depth,L];omega) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=V.imp .bot) (d:=0) (.tail _ List.mem_cons_self)) v'
    exact clash.impI.classical.impI.enlarge (by simp only [price,K,depth];omega) (by decide)
  · let Δ := V::R::Γ
    have same (a : Fin n) := Order.AtRank.refl (k:=K) (by decide) ((E.push R).push V) a
    have yes : Pf Δ (andF (.eq u u) (andF (.eq v v) R)) 50 :=
      (same u).andI ((same v).andI (get (d:=0) (.tail _ List.mem_cons_self))
        (fit (by rw [depth_and,depth];omega))) (fit (by simp only [depth_and,depth];omega))
    have l := (get (Γ:=Δ) (p:=V) (d:=0) List.mem_cons_self).allE u
    have i := ap (l.enlarge (max_le le_rfl (fit (sv.trans (by decide)))) le_rfl) (extra V (extra R lu))
    let A := rename (Fin.cases u id) Q
    have s : depth A ≤ 520 := by unfold A;rw [depth_rename];exact sq
    have t := (get (Γ:=A::Δ) (p:=A) (d:=0) List.mem_cons_self).allE v
    have tt : Pf (A::Δ) ((HF.Formula.mem v U).imp ((andF (.eq u u) (andF (.eq v v) R)).imp .bot)) 2 := by
      have j := t.enlarge (max_le le_rfl (fit (s.trans (by decide)))) le_rfl
      let f : Fin (n+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ Fin.cases u id)
      have j' : Pf (A::Δ) (rename (atSlot v) (rename f (L'.imp (M.imp .bot)))) 2 := j
      have e : rename (atSlot v) (rename f (L'.imp (M.imp .bot))) =
          ((HF.Formula.mem v U).imp ((andF (.eq u u) (andF (.eq v v) R)).imp .bot)) := by
        simp only [M,marked,L',Line.rename_and,rename,Line.rename_comp,four_map]
        rfl
      rw [e] at j'
      exact j'
    have k := ap (ap tt (extra A (extra V (extra R lv)))) (extra A yes)
    have a : Pf Δ (A.imp .bot) 100 := k.impI.enlarge (by simp only [price,K,depth];omega) (by decide)
    change Pf Δ ((A.imp .bot).imp .bot) _ at i
    exact (ap i a).impI.impI.enlarge (by simp only [price,K,depth];omega) (by decide)

open Arithmetic (op opSmall opMap)
open private Arithmetic.agree from Hub.CodeSiteNumericPureCases

theorem resultUnique (A : Base Γ) (step : Pf Γ (op mul u v w) 0) (y : Fin n) :
    Bi Γ (op mul u v y) (.eq y w) K 25000 := by
  have s := opSmall mul u v y
  apply Bi.ofProofs
  · let L := op mul u v y
    have p := Arithmetic.agree (A.map (Force.addContext Γ L))
      (a:=y) (get List.mem_cons_self) (extra L step)
    exact p.impI.enlarge (by simp only [K,price,depth,L];omega) (by decide)
  · let N := HF.Formula.eq y w
    have e := A.eq.push N
    have same (a : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
      (show 2 ≤ 6 by decide)
    have q : Pf (N::Γ) (.eq y w) 0 := get List.mem_cons_self
    have a : Order.AtRank.Agree K (N::Γ) (three u v w) (three u v y) 6 := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
      · exact ⟨same u,same u⟩
      · exact ⟨same v,same v⟩
      · exact ⟨pad (Order.AtRank.symm (by decide) e q) (by decide),pad q (by decide)⟩
    have t := opSmall mul (0 : Fin 3) 1 2
    have k := Order.AtRank.congr e (op mul 0 1 2) (by unfold K;omega) _ _ a (by decide)
    rw [opMap,opMap] at k
    have out : Pf (N::Γ) (op mul u v y) 3000 := pad (ap k (extra N step)) (by omega)
    exact out.impI.enlarge (by simp only [N,K,price,depth];omega) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleChoose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleAdvance
section



/-! # Shifting an arbitrary internal slot by two

The graph for the numeral two exposes the predecessor one. We compute
the first increment and then use functionality of addition to identify
the second increment with the output already in the row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}
open DecoderArithmetic

private theorem secondStep (A : Base Γ) (l : Pf Γ (plus r x j) 0)
    (s : Pf Γ (successor x o) 0) (sum : Pf Γ (plus r o r') 0)
    (v : Pf Γ (successor j y) 0) : Pf Γ (successor j r') 23000 := by
  have q := Unpair.advanceSum (x:=r) (i:=x) (z:=j) (j:=o) (v:=y)
    A.facts.data l.arithmetic s.arithmetic v.arithmetic
  have eq := Unpair.LeftProof.sameAdd (x:=r) (y:=o) (u:=y) (v:=r')
    A.facts.data A.facts.compare (AddSeed.pad q (by decide)) sum.arithmetic
  have E := A.facts.data.basis.env
  have ag : AddAdvance.Agree Γ (two j y) (two j r') 22100 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨AddSeed.pad (E.refl _) (by decide),AddSeed.pad (E.refl _) (by decide)⟩
    exact ⟨AddSeed.pad eq (by decide),AddSeed.pad (E.symm eq) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact (AddSeed.ap h (v.arithmetic (e:=0))).enlarge (by decide) (by decide +kernel)

theorem readSecond (A : Base Γ) (nr : Pf Γ (number r) 0)
    (nj : Pf Γ (number j) 0) (step : Pf Γ (successor r j) 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (successor j r') 40000 := by
  rw [numeralF] at two
  refine pad (Row.Unary.Alignment.takeBoth (d:=39000) two (by simp only [numeralF,depth_ex,depth_and,AddAdvance.succDepth];exact of_decide_eq_true rfl)
    (by rw [AddAdvance.succDepth];decide) ?_) (by decide)
  intro Δ f one succ
  have l := plusOne (A.map f) one (Row.MP.numMap f nr) (v:=j.succ) (carry f step)
  refine pad (withSuccAt (d:=37000) (A.map f) (Row.MP.numMap f nj)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i _ next
  let L := plus r.succ.succ ((0 : Fin (n+1)).succ) j.succ.succ
  have h := Force.comp f i
  have sum' := carry h sum
  rw [Line.rename_plus] at sum'
  have k := secondStep ((A.map h).map (Force.addContext Θ L))
    (x:=((0 : Fin (n+1)).succ)) (j:=j.succ.succ) (o:=o.succ.succ) (r:=r.succ.succ)
    (y:=0) (get List.mem_cons_self) (extra L (carry i succ)) (extra L sum') (extra L next)
  have l' := carry i l
  rw [Line.rename_plus] at l'
  exact pad (k.inlineProof l') (by decide)

open private pushValue from Hub.CodeSiteNumericEmitRules

theorem moveOne (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (nr : Pf Γ (number r) 0) (nr' : Pf Γ (number r') 0)
    (step : Pf Γ (successor r r') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ r y) d) :
    Pf Γ (variableValue (s 2) (s 4) τ' r' y) (max d (2^233)+50) := by
  let P := variableValue (s 2) (s 4) τ r y
  have a := pushValue (v:=y) (B.map (Force.addContext Γ P)) add (extra P live) (extra P ord)
    (extra P fresh) (extra P nr) (extra P nr') (extra P step) (get List.mem_cons_self)
  have q := a.right (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact (val.cut q).enlarge (by simp only [K,price,depth,valueSize];decide) (by omega)

theorem previousHead (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (lit : Pf Γ (numeralF r 1) 0) :
    Pf Γ (variableValue (s 2) (s 4) τ₂ r a) (2^234+15000) := by
  rw [numeralF] at lit
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^234+14000) lit (by simp only [numeralF,depth_ex,depth_and,AddAdvance.succDepth];exact of_decide_eq_true rfl)
    (by rw [valueSize];decide) ?_) (by decide)
  intro Δ f zero step
  have l := carry f ord
  have u := carry f ord'
  rw [Order.renameOrdered] at l u
  let N := number (0 : Fin (n+1))
  have C := B.map f
  have j := Force.addContext Δ N
  have q : Pf (N::Δ) N 0 := get List.mem_cons_self
  have first := headValue (C.map j) add (extra N (carry f live)) (extra N (carry f arg))
    (extra N l) (extra N (carry f fresh)) q (extra N zero)
  have second := moveOne (C.map j) add (extra N (carry f fresh)) (extra N u)
    (extra N (carry f last)) q (extra N (Row.MP.numMap f nr)) (extra N step) first
  have nz := (Row.Rejection.Probe.literalNumber C.basis.facts (by decide : 0 ≤ 31)
    (zero.arithmetic (e:=24))).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  rw [valueMap]
  exact (nz.cut second).enlarge (by simp only [K,price,depth,AddAdvance.numDepth,valueSize];decide)
    (by decide)

theorem moveTwo (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (nr' : Pf Γ (number r') 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ r y) (2^234)) :
    Pf Γ (variableValue (s 2) (s 4) τ₂ r' y) (2^234+3000) := by
  refine pad (withSuccAt (d:=2^234+1500) B.basis nr (by rw [valueSize];decide) ?_) (by decide)
  intro Δ f nj step
  have l := carry f ord
  have u := carry f ord'
  have v := carry f val
  have w := carry f sum
  rw [Order.renameOrdered] at l u
  rw [valueMap] at v
  rw [Line.rename_plus] at w
  have k := readSecond (B.map f).basis (Row.MP.numMap f nr) nj step (mapLit f two) w
  have first := moveOne (B.map f) add (carry f live) l (carry f fresh)
    (Row.MP.numMap f nr) nj step v
  let P := successor 0 r'.succ
  have j := Force.addContext Δ P
  have second := moveOne ((B.map f).map j) add (extra P (carry f fresh)) (extra P u)
    (extra P (carry f last)) (extra P nj) (extra P (Row.MP.numMap f nr'))
    (get List.mem_cons_self) (extra P first)
  rw [valueMap]
  exact (k.cut second).enlarge (by simp only [K,price,depth,AddAdvance.succDepth,valueSize];decide)
    (by decide)

theorem twoTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ₂ N w r') (2^235+50000) := by
  refine pad (withSuccAt (d:=2^235+48000) B.basis nr
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f nj step
  have l := carry f ord
  have u := carry f ord'
  have v := carry f tr
  have w' := carry f sum
  rw [Order.renameOrdered] at l u
  rw [tracksMap] at v
  rw [Line.rename_plus] at w'
  have k := readSecond (B.map f).basis (Row.MP.numMap f nr) nj step (mapLit f two) w'
  have first := pushTracks (B.map f) add (carry f live) (carry f arg) l (carry f fresh) v step
  let P := successor 0 r'.succ
  let R := Tracks (s 2).succ (s 4).succ σ.succ τ₁.succ N.succ w.succ 0
  have j := Force.comp (Force.addContext Δ R) (Force.addContext _ P)
  have second := pushTracks ((B.map f).map j) add (extra P (extra R (carry f fresh)))
    (extra P (extra R (carry f arg'))) (extra P (extra R u))
    (extra P (extra R (carry f last))) (σ:=σ.succ) (N:=N.succ) (w:=w.succ) (r:=0) (r':=r'.succ)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  rw [tracksMap]
  have a := second.inlineProof (extra R k)
  have s₁ : depth R ≤ 250 := tracksSize ..
  have s₂ := tracksSize (s 2).succ (s 4).succ σ.succ τ₂.succ N.succ w.succ r'.succ
  exact (first.cut a).enlarge (by simp only [K,price,depth,Function.comp_apply,id_eq];unfold R at s₁;omega) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDouble
section








/-! # Semantic comparison beneath the two fresh heads of a sum or product -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}

open Arithmetic (op)
theorem alignedTwo (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Aligned Γ (s 2) (s 4) τ₂ η
      (three (.lit 1) (.lit 0) (MatrixEval.Table.plus (.var 20) (.lit 2)))
      (three a b y) (2^234+40000) := by
  intro m Δ f e i j h
  have o := carry e ord
  have t := carry e ord'
  rw [Order.renameOrdered] at o t
  have n := h.num.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have ix : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ix with rfl | rfl | rfl
  · exact pad (previousHead (B.map e) add (carry e live) (carry e arg) o
      (carry e fresh) t (carry e last) n h.val) (by decide)
  · exact pad (headValue (B.map e) add (carry e fresh) (carry e arg') t
      (carry e last) n h.val) (by decide)
  · let Q := variableValue (f (s 2)) (f (s 4)) (f τ₂) j (f y)
    let L := Q.imp .bot
    let k := Force.addContext Δ L
    have bad : Pf (L::Δ) .bot (2^234+3500) := by
      refine pad (Index.Emit.Value.openBinary (d:=2^234+3001) (op:=.add) (α:=.var 20) (β:=.lit 2)
        (h.map k) ?_) (by decide)
      intro r Ω g i u c a' b' sum
      let p := Force.comp e (Force.comp k i)
      have l := carry p ord
      have u' := carry p ord'
      rw [Order.renameOrdered] at l u'
      have old := alignedTarget (η:=η) B.basis target v p 0 u a'
      have w := moveTwo (B.map p) add (carry p live) l (carry p fresh) u' (carry p last)
        (a'.num.enlarge (by decide) le_rfl) (Row.MP.numMap (Force.comp k i) n)
        (o:=c) b'.val sum old
      have no := carry i (get (Γ:=L::Δ) (p:=L) (d:=0) List.mem_cons_self)
      unfold L Q at no
      rw [rename,valueMap] at no
      exact ap no w
    change Pf Δ Q _
    exact bad.impI.classical.enlarge
      (by simp only [L,Q,K,price,depth,valueSize];decide) (by decide)

open private MatrixEval.RejectRoot.Numeric.Emit.double MatrixEval.RejectRoot.Numeric.Emit.sum
  MatrixEval.RejectRoot.Numeric.Emit.prod from Hub.RootLink

def doubleBody (mul : Bool) := MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18)
  (MatrixEval.RejectRoot.Numeric.Emit.conj (.var 19)
    (MatrixEval.RejectRoot.Numeric.Emit.pure (three (.lit 1) (.lit 0)
      (MatrixEval.Table.plus (.var 20) (.lit 2))) (op mul 0 1 2)))

open private renameId from Hub.CodeSetBlock

private theorem timesCode : op true (0 : Fin 3) 1 2 = ArithmeticPath.canonical.mul := by
  have e : three (0 : Fin 3) 1 2 = id := by
    funext i
    have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases l with rfl | rfl | rfl <;> rfl
  change rename (three 0 1 2) ArithmeticPath.canonical.mul = _
  rw [e,renameId]

theorem doubleShape (mul : Bool) :
    Index.Emit.doubleCode mul =
      MatrixEval.RejectRoot.Numeric.Emit.ex (MatrixEval.RejectRoot.Numeric.Emit.ex (doubleBody mul)) := by
  cases mul
  · rfl
  · rw [doubleBody,timesCode]
    rfl

theorem bothBody (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Meaning Γ (s 2) (s 3) τ₂ η (doubleBody mul) (andF (.eq a u) (andF (.eq b v)
      (rel (op mul 0 1 2) (s 2) (three a b l)))) (2^236+8000) := by
  have h₁ := previousHead B add live arg ord fresh ord' last q.left.nw q.left.slotTag
  have h₂ := headValue B add fresh arg' ord' last q.right.nw q.right.slotTag
  have t₁ := twoTracks B add live arg ord fresh arg' ord' last nr tr q.left.tag q.left.sum
  have t₂ := twoTracks B add live arg ord fresh arg' ord' last nr tr q.right.tag q.right.sum
  have l := slotAnswer (η:=η) (k:=18) B left last q.left.nr q.left.nw q.nx q.left.nh
    q.left.key q.left.row t₁ h₁
  have m := slotAnswer (η:=η) (k:=19) B right last q.right.nr q.right.nw q.ny q.right.nh
    q.right.key q.right.row t₂ h₂
  exact meaningAnd B last l (meaningAnd B last m (readPure B add last (op mul 0 1 2)
    (alignedTwo (η:=η) B add live arg ord fresh arg' ord' last q.target val)))

def doubleTest (mul : Bool) (U u v l : Fin n) : HF.Formula (n+2) :=
  andF (.eq 1 u.succ.succ) (andF (.eq 0 v.succ.succ)
    (rel (op mul 0 1 2) U.succ.succ (three 1 0 l.succ.succ)))

theorem relOpSize (mul : Bool) (U u v y : Fin n) :
    depth (rel (op mul 0 1 2) U (three u v y)) ≤ 500 := by
  rw [Arithmetic.atThree]
  have h := Arithmetic.opSmall mul u v y
  exact (Arithmetic.relSize ..).trans (by omega)

theorem doubleTestSize (mul : Bool) (U u v l : Fin n) :
    depth (Least.refuteAll U (Least.refuteAll U.succ (doubleTest mul U u v l))) ≤ 1000 := by
  have h := relOpSize mul U.succ.succ 1 0 l.succ.succ
  simp only [Least.refuteAll,GuardRewrite.neg,doubleTest,depth_and,depth]
  omega

theorem doubleMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Meaning Γ (s 2) (s 3) τ η (Index.Emit.doubleCode mul)
      (Least.refuteAll (s 2) (Least.refuteAll (s 2).succ (doubleTest mul (s 2) u v l)))
      (2^236+36000) := by
  rw [doubleShape]
  refine meaningSome (η:=η) (d:=2^236+22000) B live
    (Least.refuteAll (s 2).succ (doubleTest mul (s 2) u v l)) ?_
  intro m Δ f e a τ₁ arg ord fresh
  simp only [Least.refuteAll,GuardRewrite.neg,rename]
  refine meaningSome (η:=f ∘ η) (d:=2^236+8000) (B.map e) fresh
    (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases a f)) (doubleTest mul (s 2) u v l)) ?_
  intro k Θ g j b τ₂ arg' ord' last
  have i := Force.comp e j
  have t := carry i tr
  have p := carry i left
  have h := carry i right
  have v' := carry i val
  have o := carry j ord
  rw [tracksMap] at t
  rw [emissionMap] at p h
  rw [valueMap] at v'
  rw [Order.renameOrdered] at o
  rw [Line.rename_comp,doubleTest,Line.rename_and,Line.rename_and,Tag.renameRel,SetArithmetic.three_map]
  exact bothBody (B.map i) add (carry i live) (carry j arg) o (carry j fresh)
    arg' ord' last (Row.MP.numMap i nr) t p h v' (q.map i)

/-! ## Closing the operation and its output -/
open Arithmetic (op opSmall)
open Least (refuteAll)
open Source.Forcing.Decoder (four)

theorem withHeads (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (suc : Pf Γ (op mul u v w) 0) :
    Bi Γ (refuteAll (s 2) (refuteAll (s 2).succ (doubleTest mul (s 2) u v y))) (.eq y w) K (2^236) := by
  have p := doubleChoose (y:=y) B.basis.eq (relOpSize mul (3 : Fin 4) 0 1 2) lu lv
  rw [marked,Tag.renameRel,Tag.renameRel,SetArithmetic.three_map,SetArithmetic.three_map] at p
  have t := Tag.bridge p (Arithmetic.absolute B fees mul lu lv ly)
    ((doubleTestSize mul (s 2) u v y).trans (by decide))
    ((relOpSize mul (s 2) u v y).trans (by decide)) ((opSmall mul u v y).trans (by decide))
  exact (Tag.bridge t (resultUnique B.basis suc y)
    ((doubleTestSize mul (s 2) u v y).trans (by decide))
    ((opSmall mul u v y).trans (by decide)) (by rw [depth];decide)).pad (by decide)

theorem doubleLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (op mul u v t) 0) (ly : Pf Γ (.mem l (s 2)) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z l) 0)
    (q : Index.Emit.DoubleFields Γ (s 2) H η r x y z p r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' mul) :
    Bi Γ (sat (s 2) (s 3) p τ) (.eq l t) K (2^236+37000) := by
  have sm := doubleTestSize mul (s 2) u v l
  have sem := (doubleMeaning B add live nr tr left right val q).read (Force.sameContext Γ) q.out sm
  rw [renameId] at sem
  have link := satCong (D:=s 3) (U:=s 2) (σ:=τ) B.basis (pad q.eq (by decide))
  have m := Tag.bridge link.symm sem (by rw [satDepth];decide)
    (by rw [satDepth];decide) (sm.trans (by decide))
  exact (Tag.bridge m (withHeads B fees lu lv ly step)
    (by rw [satDepth];decide) (sm.trans (by decide)) (by rw [depth];decide)).pad (by decide)

variable {k' : Fin n}

theorem doubleAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (c : DoubleCode Γ mul x y l i o t a b k')
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (Arithmetic.op mul u v W) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0) (nz : Pf Γ (number z) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h l p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z W) (2^237) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z W
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^236+2^232) := by
    refine pad (Index.Emit.double (d:=2^236+2^231) (B.basis.map e) (fixed.map e) mul
      (extra P c.zero) (extra P c.op) (extra P c.two)
      (extra P c.first) (extra P c.second) (extra P c.third) (extra P c.code)
      (extra P rz) (extra P row) ?_) (by decide)
    intro m Δ g ext η r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ p' fields
    have f := Force.comp e ext
    refine pad (withVariable (d:=2^236+38000) (B.map f) paid (carry f lt) (Row.MP.numMap f nz)
      (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Ξ j i₁ Y ly val
    have i₂ := Force.comp f i₁
    have t := carry i₂ tr
    have q := carry i₂ left
    have q' := carry i₂ right
    have st := carry i₂ step
    rw [Arithmetic.opMap] at st
    rw [tracksMap] at t
    rw [emissionMap] at q q'
    have bi := doubleLaw (B.map i₂) add fees (carry i₂ lt)
      (Row.MP.numMap i₂ nr) t q q' (carry i₂ lu) (carry i₂ lv) st ly val (fields.map i₁)
    have k := Tag.bridge bi (eqValue (v:=(j (g W))) (B.map i₂) (carry i₂ lt) (pad val (by decide)))
      (by rw [satDepth];decide) (by rw [depth];decide) (by rw [valueSize];decide)
    have ok := Tag.fromBi k (by rw [satDepth];decide) (by rw [valueSize];decide)
    have no := carry (Force.comp ext i₁) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact pad (ap no ok) (by decide)
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem doubleEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (c : DoubleCode Γ mul x y l i o t a b k')
    (left : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (right : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (lv : Pf Γ (.mem v (s 2)) 0)
    (step : Pf Γ (Arithmetic.op mul u v W) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w l W) (2^237+256) := by
  apply makeEmission
  intro m Δ f e τ r z p h lt nr nz _ _ rz row tr
  have h₀ := carry e left
  have h₁ := carry e right
  have k := carry e step
  rw [emissionMap] at h₀ h₁
  rw [Arithmetic.opMap] at k
  exact doubleAgreement (B.map e) add paid (fixed.map e) fees (c.map e)
    h₀ h₁ (carry e lu) (carry e lv) k lt nr nz rz row tr

open private Least.liveNum from Hub.CodeSiteNumericEmitRules
attribute [local irreducible] output emission total Least.someIn

theorem doubleOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (code : DoubleCode Γ mul x y l z o t a b c) (nl : Pf Γ (number l) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ y.succ 0)) 5200) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ l.succ 0)) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm : depth (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ l.succ 0)) ≤ 2000 := by
    rw [someDepth]
    exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)
  refine pad (withChild (d:=2^237+30000) sg left sm ?_) (by decide)
  intro m Δ g e u lu nu totalU emitU
  have ry := carry e right
  rw [resultRename] at ry
  refine pad (withChild (d:=2^237+18000) sg ry (by rwa [depth_rename]) ?_) (by decide)
  intro k Θ f i v lv nv totalV emitV
  refine pad (withDoubleAt (d:=2^237+12000) ((B.map e).map i).basis mul (Row.MP.numMap i nu) nv
    (by rwa [depth_rename,depth_rename]) ?_) (by decide)
  intro Ξ j nw step
  let t := Force.comp i j
  let k' := Force.comp e t
  let C := B.map k'
  have tu := carry t totalU
  have eu := carry t emitU
  have tv := carry j totalV
  have ev := carry j emitV
  rw [totalMap] at tu tv
  rw [emissionMap] at eu ev
  have totalW := doubleTotal C reg add (code.map k') (Row.MP.numMap k' nl)
    (Row.MP.numMap t nu) (Row.MP.numMap j nv) nw step tu tv
  have emitW := doubleEmission C add paid (fixed.map k') fees (code.map k') eu ev
    (carry t lu) (carry j lv) step
  rw [resultRename,resultRename,resultRename]
  exact pad (makeOutput sg (Least.liveNum C.ground nw) nw totalW emitW) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDouble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityMeaning
section


/-! # Reading equality through a single common witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Hub.RootLink
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Hub.RootLink
open private Line.rename_and from Hub.ClassCost
variable {w' x' h' o' z' r' u' τ' : Fin n}

private def shared (u v : Fin n) : HF.Formula (n+1) := andF (.eq 0 u.succ) (.eq 0 v.succ)

private theorem common (E : Order.EqEnv Γ) (lu : Pf Γ (.mem u U) 0) :
    Bi Γ (Least.refuteAll U (shared u v)) (HF.Formula.eq u v) K 100 := by
  let P := HF.Formula.eq u v
  let R := shared u v
  let Q := HF.Formula.all ((HF.Formula.mem 0 U.succ).imp (R.imp .bot))
  apply Bi.ofProofs
  · let Δ := (P.imp .bot)::(Q.imp .bot)::Γ
    let l := HF.Formula.mem 0 U.succ
    let Θ := R :: l :: Δ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((E.push _).push _).next _).push _
    have h : Pf Θ R 0 := get List.mem_cons_self
    have yx : Pf Θ (.eq 0 u.succ) 24 := h.left (of_decide_eq_true rfl)
    have yz : Pf Θ (.eq 0 v.succ) 24 := h.right (of_decide_eq_true rfl)
    have b := Order.AtRank.trans (by decide) e (Order.AtRank.symm (by decide) e yx) yz
    have no : Pf Θ ((rename Fin.succ P).imp .bot) 0 :=
      get (.tail _ (.tail _ List.mem_cons_self))
    have all : Pf Δ Q 48 :=
      (ap no b).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=Q.imp .bot) (d:=0)
      (.tail _ List.mem_cons_self)) all
    exact clash.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Δ := Q::P::Γ
    have w := Order.AtRank.refl (k:=K) (by decide) ((E.push P).push Q) u
    have yes : Pf Δ (andF (.eq u u) P) 26 :=
      w.andI (get (d:=0) (.tail _ List.mem_cons_self)) (of_decide_eq_true rfl)
    have t : Pf Δ ((HF.Formula.mem u U).imp ((andF (.eq u u) P).imp .bot)) 2 :=
      ((get (Γ:=Δ) (p:=Q) (d:=0) List.mem_cons_self).allE u).enlarge
        (of_decide_eq_true rfl) le_rfl
    exact (ap (ap t (extra _ (extra _ lu))) yes).impI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem equalMeaning (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y σ, Pf Δ (.mem y (f (s 2))) 0 → Pf Δ (ordered y (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) α (.eq y (f u)) d ∧
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) β (.eq y (f v)) d) :
    Meaning Γ (s 2) (s 3) τ η
      (MatrixEval.RejectRoot.Numeric.Emit.ex (MatrixEval.RejectRoot.Numeric.Emit.conj α β))
      (.eq u v) (max d (2^236)+19000) := by
  have both := meaningSome (η:=η) (d:=max (2^233) d + 4000)
    (α:=MatrixEval.RejectRoot.Numeric.Emit.conj α β)
    B live (shared u v) (by
      intro m Δ f e y σ ly ord fresh
      obtain ⟨l,r⟩ := child e y σ ly ord fresh
      rw [shared,Line.rename_and,rename,rename]
      exact (meaningAnd (B.map e) fresh l r).raise (by omega))
  constructor
  intro m Δ f e b val _
  have l := both.read e val (of_decide_eq_true rfl)
  have t := Tag.bridge l (common (v:=f v) (B.basis.map e).eq (carry e lu))
    (by rw [satDepth];decide) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact t.pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityMeaning
