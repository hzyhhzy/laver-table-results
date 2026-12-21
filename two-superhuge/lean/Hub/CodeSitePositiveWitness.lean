import Hub.CodeSiteComparisonDeny
import Hub.CodeRowTrailEnter
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowFlagCompare
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowLogicSpecial
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowUnaryLookupTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWitness
section






/-! # Naming the five witnesses for the rejected root test

Split the matrix code, combine its payload with the proof's header, and
choose one upper bound for all five registers. The parser's input remains
available under the same extension as the new comparison test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open Row.Rejection.Trail (above)
open GraphKit (depth_ex)
open DecoderArithmetic (unpair)
open private Line.rename_comp Line.rename_number Line.rename_pair from Hub.ClassCost
open private Row.Unary.Alignment.pair from Hub.CodeRowUnaryLookupBase
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z a p : Fin n}

theorem split (h : Pf Γ (Order.closed n unpair) (2^225))
    (nx : Pf Γ (number x) 0)
    (body : ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ i m, Row.Rejection.Probe.Parts Δ i m (g x) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^226) := by
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (DecoderArithmetic.Unpair.hit 0))))
    (2^225) at h
  have t := h.specialise x (by
    rw [price,depth,depth,DecoderArithmetic.Unpair.hitDepth,AddAdvance.numDepth]
    decide)
  rw [rename,Line.rename_number,DecoderArithmetic.Unpair.renameHit] at t
  let u := DecoderArithmetic.components (1 : Fin (n+2)) 0 (shiftSlots n 2 x)
  have r : Pf Γ (telescope n 2 u) (2^225+3) := pad (Strong.ap t nx) (by decide)
  have sm : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit x)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (openBlock (v:=.bot) r (body (Row.MP.Witness.into Γ x) 1 0 (Row.Rejection.Probe.Parts.atFork Γ x))
    sm (of_decide_eq_true rfl)) (by omega)

theorem combine (B : Input Γ G s x z p u a ν) (tag : Row.Rejection.Probe.Parts Γ i m x)
    (body : ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (pairF (g m) (g p) b) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+4400) := by
  have h := Row.Unary.Alignment.pair B.book.basis
    (tag.right.enlarge (by decide) (by decide)) (pad B.np (by decide))
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=d) h
    (by rw [depth_ex,depth_and,Row.MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ j nb pair
  exact body j 0 nb pair

theorem Data.map {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l}
    (D : Data Γ X x r i m h u b) (k : Force.extend g Γ Δ) :
    Data Δ (g X) (g x) (g r) (g i) (g m) (g h) (g u) (g b) := by
  have map {x y z : Fin n} (p : AddSeed.Pf Γ (pairF x y z) 48) :
      AddSeed.Pf Δ (pairF (g x) (g y) (g z)) 48 := by
    have a := DecoderArithmetic.Values.carry k p
    rwa [Line.rename_pair] at a
  exact ⟨DecoderArithmetic.Values.num k D.nX,
    DecoderArithmetic.Values.num k D.nx,
    DecoderArithmetic.Values.num k D.nr,
    DecoderArithmetic.Values.num k D.ni,
    DecoderArithmetic.Values.num k D.nm,
    DecoderArithmetic.Values.num k D.nh,
    DecoderArithmetic.Values.num k D.nu,
    DecoderArithmetic.Values.num k D.nb,
    map D.req,map D.tag,map D.proof,map D.body⟩

def Loaded (Γ : List (HF.Formula n)) (X i m h u b : Fin n) (d : Nat) : Prop :=
  ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
    Force.extend g Γ Δ → ∀ L,
    Pf Δ (stage.view (slots (g X) (g X) L (g i) (g m) (g h) (g u) (g b)) test) (2^234) →
    Pf Δ .bot d

private theorem bounded (A : Base Γ) (v : Data Γ X x r i m h u b)
    (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nums : ∀ t ∈ [i,m,h,u,b], AddSeed.Pf Γ (number t) 0)
    (body : Loaded Γ X i m h u b d) : Pf Γ .bot (d+2^234) := by
  refine above (Q:=.bot) (d:=d) A [i,m,h,u,b] (nums i List.mem_cons_self)
    nums (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro l Δ g e L nL lt
  have sm (t : Fin n) (j : t ∈ [i,m,h,u,b]) : Small Δ L (g t) (2^230) := by
    have nt := DecoderArithmetic.Values.num e (nums t j)
    have r := Small.mkFrom (A.map e).facts (AddSeed.pad nt (by decide))
      (AddSeed.pad nL (by decide)) (AddSeed.pad (lt t j) (by decide))
    exact ⟨pad r.num (by decide),pad r.lt (by decide)⟩
  have ref := carry e no
  rw [rename,rejectAt,Line.rename_comp] at ref
  have pass := facts (A.map e) (v.map e) ref ((v.map e).nX.enlarge (by decide) le_rfl)
    (nL.enlarge (by decide) (by decide))
    (sm i List.mem_cons_self)
    (sm m (.tail _ List.mem_cons_self))
    (sm h (.tail _ (.tail _ List.mem_cons_self)))
    (sm u (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (sm b (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact body e L pass.1

theorem load (B : Input Γ G s x z p u a ν) (tag : Row.Rejection.Probe.Parts Γ i m x)
    (nb : Pf Γ (number b) 0) (pair : Pf Γ (pairF m p b) 0)
    (body : Loaded Γ (s 1) i m p u b d) : Pf Γ .bot (d+2^234+48) := by
  let Δ := [number (s 1),number x,number (s 5),number i,number m,number p,number u,
    number b,pairF x (s 5) (s 1),pairF i m x,pairF p u (s 5),pairF m p b] ++ Γ
  have f : Force.extend id Γ Δ :=
    fun _ k => List.mem_append_right _ (Force.sameContext Γ _ k)
  have D : Data Δ (s 1) x (s 5) i m p u b :=
    ⟨AddSeed.get List.mem_cons_self,
    AddSeed.get (.tail _ List.mem_cons_self),
    AddSeed.get (.tail _ (.tail _ List.mem_cons_self)),
    AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))⟩
  have nums : ∀ t ∈ [i,m,p,u,b], AddSeed.Pf Δ (number t) 0 := by
    simp only [List.forall_mem_cons]
    exact ⟨AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))),by simp⟩
  have ready : Pf Δ .bot (d+2^234) := bounded (B.book.basis.map f) D
    (B.book.map f).no nums (fun e => body (Force.comp f e))
  have supply : ∀ q ∈ Δ, Pf Γ q 48 := by
    simp only [Δ,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨pad B.book.num (by decide),pad B.nx (by decide),pad B.book.root (by decide),
      tag.left.enlarge (by decide) le_rfl,tag.right.enlarge (by decide) le_rfl,
      pad B.np (by decide),pad B.nu (by decide),pad nb (by decide),pad B.request (by decide),
      tag.eq.enlarge (by decide) le_rfl,pad B.upper (by decide),pad pair (by decide),
      fun _ h => get h⟩
  exact pad (ready.supplyAll le_rfl supply) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonParse
section




/-! # The selected root gives the actual sentence and its body

The child parse may arrive with different numerical representatives.
Two uses of pairing injectivity identify its header and both components
of that header. A final substitution on the outermost pair retargets
the parse to the conclusion whose truth the decoder supplied.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open MatrixEval.RejectPath (Pattern)
open Row.Rejection.Probe
open Row.Rejection.Gate (baseContext)
open Row.MP.Tag (cancel)
open Row.MP.Tag.Shell (injective)
open private Row.MP.Tag.changeOutput
  from Hub.CodeDecoderMonotoneRows
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload
  from Hub.RejectPath
namespace Root
variable {Y W e p z u : Fin n} {t : Pattern} {k : Nat}

def Open (Γ : List (HF.Formula n)) (z a : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
  Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 →
  AddSeed.Pf Δ (numeralF (g z) 0) 0 →
  Logic.Read Δ b b b b (shell .x) (g a) → Pf Δ .bot d

private theorem retarget {v : Pattern} (C : Base Γ) (hz : Pf Γ (numeralF z 0) (2^226))
    (nb : Pf Γ (number b) 0) (h : Logic.Read Γ b b b b (.node t v) e)
    (eq : Pf Γ (.eq e a) (2^225)) (go : ∀ {m : Nat} {Δ : List (HF.Formula m)}
      {g : Fin n → Fin m}, Force.extend g Γ Δ → Pf Δ (number (g b)) 0 →
      AddSeed.Pf Δ (numeralF (g z) 0) 0 → Logic.Read Δ (g b) (g b) (g b) (g b)
        (.node t v) (g a) → Pf Δ .bot d) : Pf Γ .bot (d+2^228) := by
  cases h with
  | @pair l r _ _ _ nl nr p hl hr =>
    let N := numeralF z 0
    let P := pairF l r a
    have j := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) P)
    have q := go (g:=id) j (Row.MP.numMap j nb) (AddSeed.get (.tail _ List.mem_cons_self))
      (.pair (Row.MP.numMap j nl) (Row.MP.numMap j nr) (get List.mem_cons_self) (hl.map j) (hr.map j))
    have moved := Row.Rejection.Probe.Calc.movePair C p
      (pad (Order.AtRank.refl (by decide) C.eq l) (by decide))
      (pad (Order.AtRank.refl (by decide) C.eq r) (by decide)) eq
    exact pad ((q.inlineProof (Strong.extra N moved)).inlineProof hz) (by omega)

theorem read (A : Base Γ) (C : Row.MP.Context Γ U)
    (pairs : Pf Γ (pairF r p v) 0) (pa : Pf Γ (pairF z a p) 0)
    (h : Logic.Read Γ X Y Z W (code k) v) (body : Open Γ z a d) :
    Pf Γ .bot (d+2^228) := by
  change Logic.Read Γ X Y Z W (.node (Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload k)
    (.node (.lit 0) (shell (part k)))) v at h
  cases h with
  | pair _ _ top _ right =>
    cases right with
    | pair _ na head tag tree =>
      cases tag with
      | lit num =>
        have eq := (cancel injective C top pairs).2
        have head' := Row.MP.Tag.changeOutput C eq (pad head (by decide))
        obtain ⟨iz,ia⟩ := cancel injective C head' pa
        have hz := Calc.moveNumeral A 0 (by decide) (pad num (by decide)) (pad iz (by decide))
        obtain ⟨b,nb,_,law⟩ := outer.expose na tree
        exact retarget A hz nb law (pad ia (by decide)) (fun e => body e _)

private theorem rightSmall (P Q : HF.Formula n) (t : Pf Γ (andF P Q) (2^234))
    (small : depth (andF P Q) ≤ 2^245) : depth Q ≤ 2^245 ∧ Pf Γ Q (2^234+24) := by
  have lim : price (andF P Q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [GraphKit.depth_and] at small
  exact ⟨by omega, pad (t.right lim) (by decide)⟩

private theorem parseEnd {Q : HF.Formula n} (h : Pf Γ Q (2^234+24))
    (pass : Pf (Q :: Γ) .bot (d+2^228+2^240+64*11)) : Pf Γ .bot (d+2^241) :=
  pad (pass.inlineProof h) (by omega)

private theorem parseGeneric (A : Base Γ) (nv : Pf Γ (number v) 0)
    (pat : Nat → Pattern)
    (valid : ∀ j < 11, Logic.valid (pat j) = true ∧ Logic.compound (pat j) = true ∧
      Logic.cost (pat j) ≤ 8192)
    (pass : ∀ j < 11, Selector.Pass Γ (pat j) v (d+2^228))
    (testOK : Pf Γ (stage.view (slots X w L i r p u v)
        (.both (.neg (.eq (.var 7) (.lit 2))) (Pattern.select pat 11))) (2^234))
    (small : depth (stage.view (slots X w L i r p u v)
        (.both (.neg (.eq (.var 7) (.lit 2))) (Pattern.select pat 11))) ≤ 2^245) :
    Pf Γ .bot (d+2^241) := by
  let f := slots X w L i r p u v
  let q := stage.view f (Pattern.select pat 11)
  obtain ⟨sizeq,ok⟩ := rightSmall (stage.view f (.neg (.eq (.var 7) (.lit 2)))) q testOK small
  have ext := Force.addContext Γ q
  refine parseEnd ok ?_
  refine Selector.select (k:=11) (t:=stage) (f:=f) (A.map ext)
    ⟨.here,rfl,rfl⟩ (Strong.extra q nv) pat (get List.mem_cons_self) sizeq valid ?_
  intro j hj m Δ g e
  exact pass j hj (g:=g) (Force.comp ext e)

theorem parse (A : Base Γ) (C : Row.MP.Context Γ U)
    (pairs : Pf Γ (pairF r p v) 0) (pa : Pf Γ (pairF z a p) 0)
    (nv : Pf Γ (number v) 0)
    (testOK : Pf Γ (stage.view (slots X w L i r p u v) test) (2^234))
    (body : Open Γ z a d) : Pf Γ .bot (d+2^241) := by
  refine parseGeneric (X:=X) (w:=w) (L:=L) (i:=i) (r:=r) (p:=p) (u:=u)
    A nv (MatrixEval.RejectRoot.root ArithmeticPath.canonical)
    (fun j hj => size ⟨j,hj⟩) ?_ testOK (testDepth _)
  intro j hj m Δ g e X' Y' Z' W' pat
  refine read (k:=j) (A.map e) (C.map e) (Row.MP.Tag.mapPair e pairs)
    (Row.MP.Tag.mapPair e pa) pat ?_
  intro m₁ Λ b u
  exact body (g:=b ∘ g) (Force.comp e u)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonParse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveHeader
section


/-! # Exposing the two nested pair graphs of a decoded proof header

To pass the cursor p to the continuation, recover its number guard from
the graph of the inner pair. The decoder's witnesses z and u retain their
own number guards. Only these three numbers and two pair equations pass
through the handoff, so the goal can have the full scan depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

namespace ParseHead

def encoded (z a u r : Fin n) :=
  ex (andF (.eq 0 r.succ) (ex (ex (andF (Pairs.inside z.succ.succ.succ a.succ.succ.succ 1)
    (andF (.eq 0 u.succ.succ.succ) (pairF 1 0 2))))))

def tree (z a u r : Fin n) :=
  guard (andF (pairF z.succ a.succ 0) (pairF 0 u.succ r.succ))

theorem treeSize (z a u r : Fin n) : depth (tree z a u r) ≤ 800 := by
  rw [tree,DecoderArithmetic.Path.guard,depth_ex,depth_and,depth_and,
    DecoderLookup.numberDepth,Row.MP.Tag.size,Row.MP.Tag.size]
  decide

theorem treeMap (f : Fin n → Fin m) :
    rename f (tree z a u r) = tree (f z) (f a) (f u) (f r) := by
  rw [tree,DecoderArithmetic.Path.guard,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_pair,Line.rename_pair]
  rfl

open Row.MP.Witness.Reach.Pure (openTwo pairChange)
open private Row.Rejection.Trail.Pairs.term from Hub.CodeRowTrailEnter
open DecoderArithmetic (Build)
open DecoderArithmetic.Values (carry fit)
open AddSeed (Pf get pad extra)

private theorem inner (A : Base Γ) (g : Pf Γ (Pairs.inside z a p) 24)
    (outer : Pf Γ (pairF p u r) 5048) : Pf Γ (tree z a u r) 12000 := by
  have E := A.facts.data.basis.env
  have h₁ := Row.Rejection.Trail.Pairs.term A (pad g (by decide)) (pad (E.refl p) (by decide))
  let P := pairF z a p
  have n := Row.MP.Witness.Reach.Grow.outputGuard (x:=z) (y:=a) (z:=p)
    (Γ:=P :: Γ) (get List.mem_cons_self)
  have u : Build (P :: Γ) (tree z a u r) AddSeed.K 5108 := by
    apply Build.one (d:=5096) p
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_pair,Line.rename_pair]
    exact (DecoderArithmetic.done n).and ((DecoderArithmetic.done
      (show Pf (P :: Γ) P 0 from get List.mem_cons_self)).and (DecoderArithmetic.done (extra P outer)))
  exact pad ((u (fit ((treeSize ..).trans (by decide)))).inlineProof h₁) (by decide)

theorem read (A : Base Γ) (h : Pf Γ (encoded z a u r) 0) :
    Pf Γ (tree z a u r) 13000 := by
  have sz : depth (encoded z a u r) ≤ 2000 := by
    simp only [encoded,Pairs.inside,depth_ex,depth_and,Row.MP.Tag.size,depth]
    decide
  unfold encoded at h sz
  refine pad (Row.Rejection.Probe.read (T:=tree z a u r) (e:=12500) h sz
    ((treeSize ..).trans (by decide)) ?_) (by decide)
  intro Δ l eq q
  rw [treeMap]
  rw [depth_ex,depth_and] at sz
  refine pad (openTwo (T:=tree z.succ a.succ u.succ r.succ) (e:=12000) q (by omega)
    ((treeSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ j left right outer
  have B := A.map (Force.comp l j)
  have e : Pf Ξ (.eq 2 r.succ.succ.succ) 24 := carry j eq
  have m := pairChange (x:=1) (y:=0) (z:=2) (i:=1) (j:=u.succ.succ.succ)
    (w:=r.succ.succ.succ) B (pad (B.facts.data.basis.env.refl 1) (by decide))
    right (pad e (by decide)) outer
  rw [treeMap]
  exact inner B left m

end ParseHead

open Strong (Pf K pad get carry extra fit)
open ParseHead (tree encoded treeSize)

private theorem splitHeader (A : Base Γ) (h : Pf Γ (encoded z a u r) 0)
    (sm : price Q+64 ≤ Strong.K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ p, Pf Δ (number p) 0 → Pf Δ (pairF (l z) (l a) p) 0 →
      Pf Δ (pairF p (l u) (l r)) 0 → Pf Δ (rename l Q) d) : Pf Γ Q (d+15000) := by
  let W := encoded z a u r
  have g := ParseHead.read (z:=z) (a:=a) (u:=u) (r:=r)
    (A.map (Force.addContext Γ W)) (AddSeed.get List.mem_cons_self)
  have w := (g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof h
  let T := tree z a u r
  let j := Force.addContext Γ T
  have b := treeSize z a u r
  have q : Pf (T :: Γ) Q (d+48+96) := by
    refine Native.take (d:=d+48) (get List.mem_cons_self) b sm ?_
    intro Δ e nt p
    refine Native.fields p (Native.inside b) ?_
    intro Ξ c f s
    have u := Strong.carry c nt
    rw [Line.rename_number] at u
    exact go (Force.comp j (Force.comp e c)) 0 u f s
  exact pad (q.inlineProof w) (by omega)

theorem withHeader (A : Base Γ) (h : Pf Γ (pairAt head r a) 144) (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ z p u, Pf Δ (number z) 0 → Pf Δ (number p) 0 → Pf Δ (number u) 0 →
      Pf Δ (pairF z (l a) p) 0 → Pf Δ (pairF p u (l r)) 0 → Pf Δ (rename l Q) d) :
    Pf Γ Q (d+2^226) := by
  let Y := encoded 1 a.succ.succ 0 r.succ.succ
  let H := guard (guard Y)
  have b : depth H ≤ 800 := by
    simp only [H,Y,DecoderArithmetic.Path.guard,encoded,Pairs.inside,depth_ex,depth_and,
      Row.MP.Tag.size,DecoderLookup.numberDepth,depth]
    decide
  have size : price Q+64 ≤ Strong.K := by unfold price Strong.K; omega
  have body : Pf (H :: Γ) Q (d+15000+96+96) := by
    refine Native.take (d:=d+15000+96) (get List.mem_cons_self) b size ?_
    intro Δ e nz h₁
    refine Native.take (d:=d+15000) h₁ (Native.inside b) (Native.lifted size) ?_
    intro Ξ j nu h₂
    let l := Force.comp (Force.addContext Γ H) (Force.comp e j)
    refine splitHeader (z:=1) (u:=0) (r:=r.succ.succ) (a:=a.succ.succ) (A.map l)
      h₂ (Native.lifted (Native.lifted size)) ?_
    intro k Λ g i p np left right
    have zz := Row.MP.numMap (Force.comp j i) nz
    have uu := Row.MP.numMap i nu
    rw [Line.rename_comp,Line.rename_comp]
    have body := go (Force.comp l i) (g 1) p (g 0) zz np uu left right
    exact body
  exact pad (body.inlineProof h) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveHeader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveOpen
section




/-! # Reducing the prepared comparison to its current scanner input

Use the original matrix argument and the designated root. The terminal
answer supplies satisfaction of the root formula at the assigned empty
stack. Both existential openings extend the context in which that answer
already holds. Keeping the full context map makes every paid test
available to the comparison at its destination.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open HistoryAgreement (background)
open Row.MP (sat satMap satAt)
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.numbersAt from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1} {ν : Fin n}
  {s : Fin 6 → Fin n}

def Read (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ slots) x z p u a ν → Pf Γ (positive (ρ 6)) (2^244+2^243)

private theorem onHeader {ρ : Fin 7 → Fin n}
    (run : Read Ω G) (ext : Force.extend ρ (history (background Ω) G) Γ)
    (B : Tag.Book Γ G (ρ ∘ slots))
    (nx : Pf Γ (number x) 0) (req : Pf Γ (pairF x (ρ 3) (ρ 6)) 0)
    (na : Pf Γ (number a) 0) (nν : Pf Γ (number ν) 0)
    (zero : Pf Γ (empty ν) 0) (res : Pf Γ (sat (ρ 0) (ρ 1) a ν) 0)
    (hdr : Pf Γ (pairAt head (ρ 3) a) 144) :
    Pf Γ (positive (ρ 6)) (2^244+2^243+2^226) := by
  refine withHeader (Q:=positive (ρ 6)) (d:=2^244+2^243) (r:=ρ 3) (a:=a) B.basis hdr (positiveDepth (ρ 6)) ?_
  intro m Δ l e z p u nz np nu lft rgt
  have w := carry e res
  rw [satMap] at w
  rw [positiveMap]
  have i := Row.MP.Tag.mapPair e req
  have j := B.map e
  have b : Input Δ G ((l ∘ ρ) ∘ slots) (l x) z p u (l a) (l ν) :=
    ⟨j,Row.MP.numMap e nx,nz,np,nu,Row.MP.numMap e na,Row.MP.numMap e nν,
      carry e zero,i,lft,rgt,w⟩
  exact run (ρ:=l ∘ ρ) (x:=l x) (z:=z) (p:=p) (u:=u) (a:=l a) (ν:=l ν) (Force.comp ext e) b

theorem onRoot {ρ : Fin 7 → Fin n}
    (run : Read Ω G) (ext : Force.extend ρ (history (background Ω) G) Γ)
    (B : Tag.Book Γ G (ρ ∘ slots))
    (na : Pf Γ (number a) 0) (nν : Pf Γ (number ν) 0)
    (zero : Pf Γ (empty ν) 0) (res : Pf Γ (sat (ρ 0) (ρ 1) a ν) 0)
    (hdr : Pf Γ (pairAt head (ρ 3) a) 144) :
    Pf Γ (positive (ρ 6)) (2^244+2^243+2^226+2^226) := by
  have q : Pf Γ (pairAt Line.requestRoot (ρ 6) (ρ 3)) 144 := B.request
  refine withRequest (Q:=positive (ρ 6)) (d:=2^244+2^243+2^226) (r:=ρ 3) (X:=ρ 6) B.basis q (positiveDepth (ρ 6)) ?_
  intro m Δ l e x nx req
  have v := carry e hdr
  rw [Children.renamePairAt] at v
  have w := carry e res
  rw [satMap] at w
  rw [positiveMap]
  have i := Row.MP.numMap e na
  have j := Row.MP.numMap e nν
  exact onHeader (ρ:=l ∘ ρ) (x:=x) (a:=l a) (ν:=l ν) run (Force.comp ext e) (B.map e) nx req i j
    (carry e zero) w v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositive
section


/-! # Discharging the premises of the root comparison -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open HistoryAgreement (background)
open Row.MP (sat satMap satAt)
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.numbersAt from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1} {ν : Fin n}
  {s : Fin 6 → Fin n}

private theorem satEq : Prepared.response = sat (0 : Fin 7) 1 4 5 := by
  rw [Prepared.response,Line.Ground.response,Line.rename_comp,Source.Forcing.Decoder.four_map]
  exact satAt 0 1 4 5

private theorem positiveEq : Prepared.positive = positive (6 : Fin 7) := by
  rw [Prepared.positive,Line.Ground.positive,Line.rename_comp]
  rfl

theorem comparison (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (small : depth G ≤ 2^245) (run : Read Ω G) :
    Pf (Prepared.response :: history (background Ω) G) Prepared.positive stageCost := by
  let Θ := history (background Ω) G
  let S := Prepared.response
  let Q := number (4 : Fin 7)
  let R := number (5 : Fin 7)
  let W := empty (5 : Fin 7)
  let Ξ := W :: R :: Q :: S :: Θ
  have h := Prepared.numbersAt (background Ω) G
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt] at h
  have r₁ := Prepared.Field.right h
  have r₂ := Prepared.Field.right r₁
  have r₄ := Prepared.Field.right (Prepared.Field.right r₂)
  have head : Pf Θ (pairAt head 3 4) 120 := Prepared.Field.pf (Prepared.Field.left r₄)
  have zero : Pf Θ W 144 := Prepared.Field.pf
    (Prepared.Field.right (Prepared.Field.right r₄))
  have na : Pf Θ Q 48 := Prepared.Field.pf (Prepared.Field.left r₁)
  have nν : Pf Θ R 72 := Prepared.Field.pf (Prepared.Field.left r₂)
  have ext : Force.extend id Θ Ξ :=
    fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Θ _ hp))))
  have sat₀ : Pf Ξ S 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  unfold S at sat₀
  rw [satEq] at sat₀
  have h₀ := onRoot (n:=7) (Γ:=Ξ) (Ω:=Ω) (G:=G) (ρ:=id) (a:=4) (ν:=5) run ext ((Tag.book inc small).map ext)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) sat₀
    (pad (extra W (extra R (extra Q (extra S head)))) (by decide))
  rw [positiveEq]
  exact pad (((h₀.inlineProof (extra R (extra Q (extra S zero)))).inlineProof
    (extra Q (extra S nν))).inlineProof (extra S na)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRecover
section




/-! # The actual root sentence is the positive shell of an arithmetic body

An accepted root cannot fail the shape comparison. Open the positive
comparison at the very header used by the decoder, so the resulting
syntax certificate and satisfaction proof have one common conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open HistoryAgreement (background)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic (unpair)
open private HistoryAgreement.inputsToHistory
  from Hub.CodeRowLogicSpecialDiv
open private Row.Input.liftClosed from Hub.CodeRowInputBook
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z a p : Fin n}

theorem recover (B : Input Γ G s x z p u a ν)
    (law : Pf Γ (Order.closed n unpair) (2^225)) (body : Open Γ z a d) :
    Pf Γ .bot (d+2^241+2^240) := by
  refine pad (split (d:=d+2^241+2^234+48+4400) law B.nx ?_) (by omega)
  intro l Δ g j i m tag
  refine combine (d:=d+2^241+2^234+48) (B.map j) tag ?_
  intro t Θ f k b nb pair
  have h := Force.comp j k
  refine load (B.map h) (tag.map k) nb pair ?_
  intro r Ξ o e L test
  have he := Force.comp h e
  have D := B.map he
  have A := D.book.basis
  have C := Row.Rejection.Gate.baseContext A D.book.ground
  refine parse (d:=d) (X:=o (f (g (s 1)))) (w:=o (f (g (s 1)))) (L:=L) (i:=o (f i))
    (u:=o (f (g u))) A C (Row.MP.Tag.mapPair e pair) D.lower (Row.MP.numMap e nb) test ?_
  intro n' Γ' m' j'
  exact body (g:=m' ∘ o ∘ f ∘ g) (Force.comp he j')

def Read (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν → ∀ b, Pf Γ (number b) 0 →
    AddSeed.Pf Γ (numeralF z 0) 0 →
    Row.Rejection.Probe.Logic.Read Γ b b b b (shell .x) a →
    Pf Γ (positive (ρ 6)) (2^244+2^242)

theorem toRead {Ω : List (HF.Formula 1)} (inc : ∀ v ∈ Parse.extras, v ∈ Ω)
    (run : Read Ω G) : Comparison.Read Ω G := by
  intro n Γ ρ x z p u a ν ext B
  let q := positive (ρ 6)
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have law := (Parse.basis inc).2.split.enlarge
      (show AddSeed.K ≤ Strong.K by decide) (show 2^224+347 ≤ 2^225 by decide)
  have t := carry (Force.comp (HistoryAgreement.inputsToHistory (background Ω) G)
    (Force.comp ext j)) law
  rw [Row.Input.liftClosed] at t
  have bad : Pf (r :: Γ) .bot (2^244+2^242+1+2^241+2^240) := by
    refine recover (d:=2^244+2^242+1) (B.map j) t ?_
    intro l Δ g e b nb zero tree
    have k := Force.comp j e
    have good := run (ρ:=g ∘ ρ) (x:=g x) (z:=g z) (p:=g p) (u:=g u)
      (a:=g a) (ν:=g ν) (Force.comp ext k) (B.map k) b nb zero tree
    have no := carry e (show Pf (r :: Γ) r 0 from get List.mem_cons_self)
    rw [show r = (positive (ρ 6)).imp .bot from rfl,rename,positiveMap] at no
    exact Strong.ap no good
  have sz := positiveDepth (ρ 6)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [r,q,price,Strong.K,depth]
  omega
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRecover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveConj
section







/-! # The propositional connectives in the numerical existential

This sentence uses only implication and falsity for both negation and
conjunction. The decoder gates for these two opcodes give the truth
laws at any current stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open Row.Rejection.Probe
open Row.Rejection.Gate (binary constant)
open Row.MP (sat satDepth satMap)
open Row.Propositional (law lawSize)
open MatrixEval.RejectPath (Pattern)
open HistoryAgreement.Graph (Ground)
open Strong (ap)
open GuardRewrite (Bi)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  from Hub.RejectPath
open MatrixEval.RejectRoot (neg bot conj imp all)
variable {σ U D t a y : Fin n} {q v : Pattern}

private theorem arrow (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (imp q v) a) (D : Fin n) :
    ∃ x y, Pf Γ (number x) 0 ∧ Pf Γ (number y) 0 ∧ Logic.Read Γ b b b b q x ∧
    Logic.Read Γ b b b b v y ∧
    Bi Γ (sat U D a σ) ((sat U D x σ).imp (sat U D y σ)) Strong.K (2^233+24) := by
  cases tree with
  | pair _ _ root tag body =>
    cases tag with
    | lit t =>
      cases body with
      | @pair x y _ _ _ nx ny data left right =>
        have h := binary (D:=D) 7 (by decide) A G live (pad na (by decide))
          (pad nx (by decide)) (pad ny (by decide)) t root data
        have size : price (law (sat U D a σ) ((sat U D x σ).imp (sat U D y σ))) ≤ Strong.K :=
          by simp only [price,Strong.K,law,depth_and,depth,satDepth]; decide
        exact ⟨x,y,nx,ny,left,right,.ofProofs (h.left size) (h.right size)⟩

private theorem falsum (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b bot a) (D : Fin n) :
    Bi Γ (sat U D a σ) .bot Strong.K (2^233) := by
  cases tree with
  | pair nt nx root tag body =>
    cases tag with
    | lit t =>
      cases body with
      | lit z =>
        have no := constant (D:=D) false A G live (pad na (by decide)) (pad nt (by decide))
          (pad nx (by decide)) t root z
        let R := (sat U D a σ).imp .bot
        have y : Pf (R :: .bot :: Γ) .bot 0 := get (.tail _ List.mem_cons_self)
        refine .ofProofs no (y.impI.classical.impI.enlarge ?_ (by decide))
        simp only [price,R,Strong.K,depth,satDepth]
        decide

theorem deny (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (neg q) a) (D : Fin n) :
    ∃ x, Pf Γ (number x) 0 ∧ Logic.Read Γ b b b b q x ∧
    Bi Γ (sat U D a σ) ((sat U D x σ).imp .bot) Strong.K (2^233+50) := by
  obtain ⟨x,y,nx,ny,l,r,t⟩ := arrow A G live na tree D
  have j := (Bi.refl (sat U D x σ)).imp (falsum A G live ny r D)
  let P := sat U D a σ
  let Q := (sat U D x σ).imp .bot
  have u := (t.push P).use (get (d:=0) List.mem_cons_self)
    (by simp only [price,Strong.K,depth,satDepth];decide)
  have u' := (j.push P).use u (by simp only [price,Strong.K,depth,satDepth];decide)
  have w := (j.symm.push Q).use (get (d:=0) List.mem_cons_self)
    (by simp only [price,Strong.K,depth,satDepth];decide)
  have w' := (t.symm.push Q).use w (by simp only [price,Strong.K,depth,satDepth];decide)
  refine ⟨x,nx,l,.ofProofs (u'.impI.enlarge ?_ (by decide)) (w'.impI.enlarge ?_ (by decide))⟩ <;>
    simp only [price,P,Q,Strong.K,depth,satDepth] <;> decide

theorem conjuncts (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (conj q .x) a)
    (accepted : Pf Γ (sat U D a σ) 0) :
    ∃ x, Pf Γ (number x) 0 ∧ Logic.Read Γ b b b b q x ∧
    Pf Γ (sat U D x σ) (2^233+100) ∧ Pf Γ (sat U D b σ) (2^233+100) := by
  obtain ⟨y,ny,rest,t⟩ := deny A G live na tree D
  obtain ⟨x,z,nx,nz,left,right,k⟩ := arrow A G live ny rest D
  obtain ⟨v,_,body,r⟩ := deny A G live nz right D
  cases body
  have w := t.use accepted (by simp only [price,Strong.K,depth,satDepth];decide)
  have w' := k.not.use w (by simp only [price,Strong.K,GuardRewrite.neg,depth,satDepth];decide)
  have w'' := ((Bi.refl (sat U D x σ)).imp r).not.use w'
    (by simp only [price,Strong.K,GuardRewrite.neg,depth,satDepth];decide)
  have pair : Pf Γ (andF (sat U D x σ) (sat U D b σ)) (2^233+64) := pad w'' (by decide)
  have sz : price (andF (sat U D x σ) (sat U D b σ)) ≤ Strong.K :=
    by simp only [price,Strong.K,depth_and,satDepth];decide
  exact ⟨x,nx,left,pad (pair.left sz) (by decide),pad (pair.right sz) (by decide)⟩
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveConj

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveExist
section


/-! # Opening the existential under the decoder's actual assignment

Assume a refutation at every putative answer. Each stack extension
then refutes the conjunction of its guard and body. The decoder turns
these refutations back into a universal, contradicting the root.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open Row.Rejection.Probe
open Row.Rejection.Gate (binary constant)
open Row.MP (sat satDepth satMap)
open Row.Propositional (law lawSize)
open MatrixEval.RejectPath (Pattern)
open HistoryAgreement.Graph (Ground)
open Strong (ap)
open GuardRewrite (Bi)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  from Hub.RejectPath
open MatrixEval.RejectRoot (neg bot conj imp all)
variable {σ U D t a y : Fin n} {q v : Pattern}

open Row.Rejection (vary onStacks onStacksSize)
open Row.Rejection.Gate (universal)
open Row.Rejection.Term (inRegion)

private theorem eliminate (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (shell .x) a)
    (accepted : Pf Γ (sat U D a σ) 0)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ w τ c, Pf Δ (.mem w (g U)) 0 → Pf Δ (ordered w (g σ) τ) 0 →
      Pf Δ (.mem τ (g U)) 8192 → Pf Δ (number c) 0 →
      Logic.Read Δ (g b) (g b) (g b) (g b) guard c →
      Pf Δ (sat (g U) (g D) c τ) (2^233+100) →
      Pf Δ (sat (g U) (g D) (g b) τ) (2^233+100) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^234)+10000) := by
  obtain ⟨y,ny,rest,bi⟩ := deny (q:=all (neg (conj guard .x))) A G live na tree D
  have bad := bi.use accepted (by simp only [price,Strong.K,depth,satDepth];decide)
  cases rest with
  | @pair t x _ _ _ nt nx pair tag child =>
    cases tag with
    | lit op =>
      have law' := universal (D:=D) A G live (pad ny (by decide)) (pad nt (by decide))
        (pad nx (by decide)) op pair
      have cost := lawSize (show depth (sat U D y σ) ≤ 800 from by rw [satDepth];decide)
        ((onStacksSize U D x σ).trans (by decide))
      have step : Pf Γ (onStacks U D x σ) (max d (2^234)+100+9000) := by
        refine vary (d:=max d (2^234)+100) G live ?_
        intro l Δ g e w τ uw h lτ
        obtain ⟨z,nz,p,k⟩ := deny (q:=conj guard .x) (A.map e) (G.map e) lτ
          (Row.MP.numMap e nx) (child.map e) (g D)
        let Q := sat (g U) (g D) z τ
        let j := Force.addContext Δ Q
        obtain ⟨c,nc,t,r,o⟩ := conjuncts (q:=guard) (b:=g b) (D:=g D) (a:=z) (σ:=τ)
          ((A.map e).map j) ((G.map e).map j) (extra Q lτ) (extra Q nz) (p.map j)
          (get List.mem_cons_self)
        have out := body (g:=id ∘ g) (Force.comp e j) w τ c (extra Q uw) (extra Q h) (extra Q lτ) nc t r o
        have no : Pf Δ (Q.imp .bot) (d+2) :=
          out.impI.enlarge (by simp only [price,Strong.K,Q,depth,satDepth];decide) le_rfl
        exact pad (k.symm.use no (by simp only [price,Strong.K,depth,satDepth];decide)) (by omega)
      exact pad (ap bad (ap (law'.right (fit (cost.trans (by decide)))) step)) (by omega)

variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p : Fin n}

theorem takeGuard (B : Input Γ G s x z p u a ν) (tree : Logic.Read Γ b b b b (shell .x) a)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ w τ c, Pf Δ (.mem w (g (s 2))) 0 → Pf Δ (ordered w (g ν) τ) 0 →
      Pf Δ (.mem τ (g (s 2))) 0 → Pf Δ (.mem (g ν) (g (s 2))) 0 → Pf Δ (number c) 0 →
      Logic.Read Δ (g b) (g b) (g b) (g b) guard c →
      Pf Δ (sat (g (s 2)) (g (s 3)) c τ) 0 →
      Pf Δ (sat (g (s 2)) (g (s 3)) (g b) τ) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  have live := inRegion B.book.ground (pad B.nν (by decide))
  refine pad (eliminate (d:=d+2^234) B.book.basis B.book.ground (pad live (by decide))
    B.na tree B.sat ?_) (by omega)
  intro l Δ g e w τ c uw ord lt nc q guardSat resultSat
  let P := sat (g (s 2)) (g (s 3)) c τ
  let R := sat (g (s 2)) (g (s 3)) (g b) τ
  let U := HF.Formula.mem τ (g (s 2))
  let V := HF.Formula.mem (g ν) (g (s 2))
  let Θ := P :: R :: U :: V :: Δ
  have k : Force.extend id Δ Θ :=
    fun _ j => .tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Δ _ j))))
  have r := body (g:=id ∘ g) (Force.comp e k) w τ c (carry k uw) (carry k ord)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (Row.MP.numMap k nc) (q.map k) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have supply : ∀ z ∈ Θ, Pf Δ z (2^233+100) := by
    simp only [Θ,List.forall_mem_cons]
    exact ⟨guardSat,resultSat,pad lt (by decide),pad (carry e live) (by decide),fun _ h => get h⟩
  exact pad (r.supplyAll le_rfl supply) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveExist

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveReadAnswer
section


/-! # The comparison at an actual numerical answer

This is the remaining positive search obligation once the existential
has supplied both a witness and the stack in which its body holds.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open HistoryAgreement (background)
open Row.MP (sat)
open Row.Rejection.Probe
open Source.Forcing.Arithmetic.Test (numeralF)

def AnswerAt (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν → ∀ b, Pf Γ (number b) 0 →
    AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Pf Γ (positive (ρ 6)) (2^244+2^241)

def Guarded (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {w ν τ b c : Fin n},
    Force.extend ρ (history (background Ω) G) Γ → Tag.Book Γ G (ρ ∘ Prepared.slots) →
    Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (.mem ν (ρ 0)) 0 → Pf Γ (number c) 0 →
    Logic.Read Γ b b b b guard c → Pf Γ (sat (ρ 0) (ρ 1) c τ) 0 →
    Pf Γ (number w) (2^238)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveReadAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSupply
section



/-! # Using an internal numerical table to close the answer branch

The table objects are chosen inside the derivation. Their addresses can
therefore be fresh, and the consumer is proved for all extensions of the
actual input frame. The only numerical facts added on entry are the two
already checked by the input parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open HistoryAgreement (background)
open Row.Rejection.Probe
open Row.MP (sat)

def Delivers (Γ : List (HF.Formula n)) (X x r w : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 2^245 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ L l c M, Answer Δ (g X) (g x) (g r) (g w) L l c M →
      Pf Δ (rename g Q) (2^244)) →
    Pf Γ Q (2^244+2^240)

def Tables (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Delivers Γ (ρ 6) x (ρ 3) w

theorem toAnswer {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (tables : Tables Ω G) : AnswerAt Ω G := by
  intro n Γ ρ x z p u a ν ext B b nb zero tree w τ mw stack live nw ok
  let N := number (ρ 6)
  let R := number (ρ 3)
  let Δ := R :: N :: Γ
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) R)
  have nX : Pf Δ N 0 := get (.tail _ List.mem_cons_self)
  have nr : Pf Δ R 0 := get List.mem_cons_self
  have carryHist := Force.comp ext e
  have table := tables (Q:=positive (ρ 6)) carryHist (B.map e) nX nr b
    (Strong.extra R (Strong.extra N nb)) (AddSeed.extra R (AddSeed.extra N zero))
    (tree.map e) w τ (Strong.extra R (Strong.extra N mw))
    (Strong.extra R (Strong.extra N stack)) (Strong.extra R (Strong.extra N live))
    (Strong.extra R (Strong.extra N nw)) (Strong.extra R (Strong.extra N ok))
  have out : Pf Δ (positive (ρ 6)) (2^244+2^240) := by
    refine table (positiveDepth _) ?_
    intro m Λ g j L l c M ans
    have C := B.map (Force.comp e j)
    rw [positiveMap]
    exact ans.proof C.book.basis (Row.MP.numMap j nX).arithmetic
      C.nx.arithmetic (Row.MP.numMap j nr).arithmetic C.request.arithmetic
  exact pad ((out.inlineProof (Strong.extra N B.book.root)).inlineProof B.book.num) (by decide)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTableInductionAnswer
section




/-! # Tabulating the answer of the arithmetic evaluator

A finite evaluation supplies a semantic address predicate, its length,
and one positive row. The two test derivations can read any address via
the universal equations of the table. The same equations turn the
positive semantic row into an actual divisor of this particular product.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Trail (above)
open Row.Rejection.Probe.Logic.Special
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Values (num)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost

variable {F : HF.Formula 5} {η : Fin 4 → Fin n}

structure Result (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (x w l : Fin n) : Prop where
  nl : AddSeed.Pf Γ (number l) 0
  atAnswer : ∃ z o y i h a u, AddSeed.Pf Γ (number z) 512 ∧
    AddSeed.Pf Γ (numeralF z 0) 24 ∧ AddSeed.Pf Γ (number o) 512 ∧
    AddSeed.Pf Γ (numeralF o 1) 24 ∧ AddSeed.Pf Γ (number y) 512 ∧
    AddSeed.Pf Γ (pairF w z y) 48 ∧ Alignment.Address Γ 1 i x y o h a u ∧
    AddSeed.Pf Γ (number i) 0 ∧ AddSeed.Pf Γ (.mem i l) 0 ∧
    Pf Γ (Strong.test F η i) (2^242)

def Evaluates (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x r w l : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L M v c, AddSeed.Pf Δ (number L) 0 → AddSeed.Pf Δ (number M) 0 →
      AddSeed.Pf Δ (number v) 0 → AddSeed.Pf Δ (number c) 0 →
      AddSeed.Pf Δ (successor v c) 0 →
      AddSeed.Pf Δ (.mem (g l) L) 0 → AddSeed.Pf Δ (.mem c L) 0 →
      AddSeed.Pf Δ (.mem M L) 0 → Pf Δ (TableInduction.rows F (g ∘ η) (g l) M v) 0 →
      Fits Δ (scan.view (cells (g X) (g x) (g r) (g w) L (g l) c M) testTerms) (2^243) ∧
      Fits Δ (scan.view (cells (g X) (g x) (g r) (g w) L (g l) c M) testFormulas) (2^243)

theorem deliverAt (A : Base Γ) (G : Ground Γ U) (reg : Registered Γ F)
    (nX : AddSeed.Pf Γ (number X) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (nr : AddSeed.Pf Γ (number r) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (ans : Result Γ F η x w l) (valid : Evaluates Γ F η X x r w l)
    {Q : HF.Formula n} (sq : depth Q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ L l c M, Answer Δ (g X) (g x) (g r) (g w) L l c M →
      Pf Δ (rename g Q) (2^244+1)) : Pf Γ Q (2^244+2^236+16) := by
  obtain ⟨z,o,y,i,h,a,u,nz,zero,no,one,ny,pr,addr,ni,lt,truth⟩ := ans.atAnswer
  let N := Q.imp .bot
  have e := Force.addContext Γ N
  have paid := reg.map e
  have fail : Pf (N::Γ) .bot (2^244+2^236) := by
    refine pad (TableInduction.withCode (q:=.bot) (d:=2^244+5302+2^234)
      (A.map e) (G.map e) paid.common paid.product paid.filter paid.size
      (AddSeed.pad (num e ans.nl) (by decide)) η (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f j M v c nm nv nc step law
    let xs := [f X,f x,f r,f l,c,M]
    have t := Force.comp e j
    have nums : ∀ x ∈ xs, AddSeed.Pf Δ (number x) 0 := by
      simp only [xs,List.forall_mem_cons]
      exact ⟨num j (num e nX),num j (num e nx),num j (num e nr),num j (num e ans.nl),nc,nm,by simp⟩
    refine above (Q:=.bot) (d:=2^244+5302) (A.map t) xs nm nums (by simp [xs])
      (of_decide_eq_true rfl) ?_
    intro m₁ Θ g k L nL bounds
    have tk := Force.comp t k
    have ni₂ := num tk ni
    refine Counter.factorAt (d:=2^244+2) (A.map tk) (AddSeed.pad (num k nm) (by decide))
      ni₂ ?_
    intro m₂ Ξ q j₂ s b D md
    have t₂ := Force.comp k j₂
    have t₃ := Force.comp j t₂
    have t₄ := Force.comp e t₃
    have A' := A.map t₄
    have sm (y : Fin m) (a : y ∈ xs) : Small Ξ (q L) (q (g y)) (2^230) := by
      have h := Small.mkFrom A'.facts (AddSeed.pad (num t₂ (nums y a)) (by decide))
        (AddSeed.pad (num j₂ nL) (by decide))
        (AddSeed.pad (DecoderArithmetic.Values.carry j₂ (bounds y a)) (by decide))
      exact ⟨pad h.num (by decide),pad h.lt (by decide)⟩
    have code := carry t₂ law
    rw [TableInduction.renameRows] at code
    have hit := carry t₄ truth
    rw [Strong.renameTest] at hit
    have il := DecoderArithmetic.Values.carry t₄ lt
    have read := TableInduction.read reg.size code md il
    have size := TableInduction.equationSize (σ:=(q ∘ g) ∘ f ∘ η) reg.size
      (q (g v)) (q (g (f i))) D
    have out := ap (read.right (Strong.fit (size.trans (by decide)))) hit
    have jL := num j₂ nL
    have cl := DecoderArithmetic.Values.carry j₂ (bounds c (by simp [xs]))
    have ll := DecoderArithmetic.Values.carry j₂ (bounds (f l) (by simp [xs]))
    have ml := DecoderArithmetic.Values.carry j₂ (bounds M (by simp [xs]))
    have sc := DecoderArithmetic.Values.succMap t₂ step
    have nm₂ := num t₂ nm
    have nv₂ := num t₂ nv
    have nc₂ := num t₂ nc
    have nl₄ := num t₄ ans.nl
    have tests := valid t₄ (q L) (q (g M)) (q (g v)) (q (g c))
      jL nm₂ nv₂ nc₂ sc ll cl ml code
    have init := DecoderArithmetic.Values.carry t₄ zero
    have endLit := DecoderArithmetic.Values.carry t₄ one
    have pair := DecoderArithmetic.Values.carry t₄ pr
    rw [Line.rename_num] at init endLit
    rw [Line.rename_pair] at pair
    have fin := body t₄ (q L) (q (g (f l))) (q (g c)) (q (g M))
      ⟨AddSeed.pad (num t₄ nw) (by decide),AddSeed.pad jL (by decide),
        AddSeed.pad nl₄ (by decide),AddSeed.pad nc₂ (by decide),
        AddSeed.pad nm₂ (by decide),sm (f x) (by simp [xs]),sm (f r) (by simp [xs]),
        sm (f X) (by simp [xs]),sm (f l) (by simp [xs]),sm c (by simp [xs]),sm M (by simp [xs]),
        cl,tests.1,tests.2,_,_,_,_,_,_,_,_,_,_,_,num t₄ nz,init,num t₄ no,endLit,num t₄ ny,
        pair,sc,addr.map t₄,md,il,pad out (by decide)⟩
    have noQ := carry t₃ (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at noQ
    rw [rename] at noQ
    exact ap noQ fin
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [N,price,Strong.K,depth]
  omega

/-- A semantic proof may introduce the finite set and its length in a
later extension, including under the two root non-rejection tests. -/
def Provides (Γ : List (HF.Formula n)) (X x r w : Fin n) : Prop :=
  (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ F η l, Registered Δ F → Result Δ F η (f x) (f w) l →
      Evaluates Δ F η (f X) (f x) (f r) (f w) l →
      Pf Δ .bot (2^244+2^237)) → Pf Γ .bot (2^244+2^239)

open HistoryAgreement (background)
open Row.Rejection.Probe
open Row.MP (sat)

def Semantic (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Provides Γ (ρ 6) x (ρ 3) w

theorem toTables {Ω : List (HF.Formula 1)} {G : HF.Formula 1} (run : Semantic Ω G) :
    Tables Ω G := by
  intro n Γ ρ x z p u a ν ext B nX nr b nb zero tree w τ mw stack live nw ok Q sq use
  let N := Q.imp .bot
  have j := Force.addContext Γ N
  have fail : Pf (N :: Γ) .bot (2^244+2^239) := by
    refine run (Force.comp ext j) (B.map j) (Strong.extra N nX) (Strong.extra N nr)
      b (Strong.extra N nb) (AddSeed.extra N zero) (tree.map j)
      w τ (Strong.extra N mw) (Strong.extra N stack) (Strong.extra N live)
      (Strong.extra N nw) (Strong.extra N ok) ?_
    intro m Δ f e F η l reg ans valid
    have t := Force.comp j e
    have C := B.map t
    have nX' := Row.MP.numMap t nX
    have nr' := Row.MP.numMap t nr
    have nw' := Row.MP.numMap t nw
    refine pad (deliverAt (Q:=.bot) C.book.basis C.book.ground reg
      nX'.arithmetic C.nx.arithmetic nr'.arithmetic nw'.arithmetic ans valid
      (of_decide_eq_true rfl) ?_) (by decide)
    intro k Θ g y L l c M rows
    have j' := Force.comp e y
    have neg := carry j' (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at neg
    rw [rename] at neg
    have j'' := Force.comp j j'
    have delivered := use j'' L l c M rows
    exact ap neg delivered
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [N,price,Strong.K,depth]
  omega

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTableInductionAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticScan
section



/-! # Reading both semantic predicates at the actual numerical request

The two scans use different radii and products. Their outputs refer to
the original sets. Cutting those facts into the context allows the
decoder to use them with the received set-theoretic truth assertion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

/-- A single separation template suffices to compress any given set
    of addresses. The last three environment slots are unused. -/
def member : HF.Formula 5 := .mem 0 1

theorem testMember (i H : Fin n) :
    Strong.test member (fun _ => H) i = .mem i H := rfl

def Hit (Γ : List (HF.Formula n)) (H x y z : Fin n) : Prop :=
  ∃ i h r b, Address Γ 1 i x y z h r b ∧ Pf Γ (.mem i H) 0

theorem Hit.map (a : Hit Γ H x y z) (e : Force.extend g Γ Δ) :
    Hit Δ (g H) (g x) (g y) (g z) := by
  obtain ⟨i,h,r,b,addr,p⟩ := a
  exact ⟨g i,g h,g r,g b,addr.map e,carry e p⟩

structure Observed (Γ : List (HF.Formula n)) (H S x z b : Fin n) : Prop where
  emitted : Hit Γ H z x b
  grammar : ∃ o, AddSeed.Pf Γ (number o) 0 ∧ AddSeed.Pf Γ (numeralF o 1) 0 ∧
    Hit Γ S o z x

theorem Observed.map (a : Observed Γ H S x z b) (e : Force.extend g Γ Δ) :
    Observed Δ (g H) (g S) (g x) (g z) (g b) := by
  obtain ⟨o,no,one,valid⟩ := a.grammar
  exact ⟨a.emitted.map e,g o,DecoderArithmetic.Values.num e no,Index.liftNum e one,valid.map e⟩

structure Scans (Γ : List (HF.Formula n)) (H S X x r b u w : Fin n) : Prop where
  paid : Registered Γ member
  emission : Index.Emission Γ member (fun _ => H) X x b u w
  grammar : Index.Grammar Γ member (fun _ => S) X x r w

theorem Scans.map (a : Scans Γ H S X x r b u w) (e : Force.extend g Γ Δ) :
    Scans Δ (g H) (g S) (g X) (g x) (g r) (g b) (g u) (g w) := by
  refine ⟨a.paid.map e,?_,?_⟩
  · intro k Θ f i
    exact a.emission (Force.comp e i)
  · intro k Θ f i
    exact a.grammar (Force.comp e i)

private theorem attach {i H : Fin n} (hit : Pf Γ (.mem i H) (2^242))
    (body : Pf (.mem i H :: Γ) .bot d) : Pf Γ .bot (max d (2^242) + 3) := by
  have t : price ((HF.Formula.mem i H).imp .bot) ≤ Strong.K := by
    simp [price,depth,Strong.K]
  exact (hit.cut body).enlarge (max_le (max_le le_rfl t) le_rfl) (by omega)

/-- The two closure tests guarantee both concrete addresses with the
    actual x and b, at hypothesis height zero, in one extension. -/
theorem Scans.inspect (a₀ : Scans Γ H S (σ 1) x (σ 5) b u w)
    (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nr : Pf Γ (number (σ 5)) 0) (nb : Pf Γ (number b) 0)
    (nw : Pf Γ (number w) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Observed Δ (g H) (g S) (g x) (g z) (g b) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^242) + 2^236 + 6) := by
  refine pad (Index.matchRowOf (d:=max d (2^242)+2^235+6) C zero tree nb nw
    a₀.paid a₀.emission ?_) (by omega)
  intro m Δ f e i h r y addr he
  refine pad (attach (i:=i) (H:=f H) (d:=max d (2^242)+2^235+3) he ?_) (by omega)
  have ext := Force.addContext Δ (HF.Formula.mem i (f H))
  have k := Force.comp e ext
  have seen : Hit (.mem i (f H) :: Δ) (f H) (f z) (f x) (f b) :=
    ⟨i,h,r,y,addr.map ext,get List.mem_cons_self⟩
  have captured := a₀.map k
  refine pad (Index.grammarRow (d:=max d (2^242)+3) (C.map k) (Index.liftNum k zero)
    (Row.MP.numMap (a:=σ 5) k nr) (Row.MP.numMap k nw) captured.paid captured.grammar ?_) (by omega)
  intro m₁ Θ g j o l t s y no one pos hs
  refine attach (i:=l) (H:=g (f S)) (d:=d) hs ?_
  have add := Force.addContext Θ (HF.Formula.mem l (g (f S)))
  have h' := Force.comp j add
  exact body (Force.comp k h') ⟨seen.map h',o,DecoderArithmetic.Values.num add no,
    Index.liftNum add one,l,t,s,y,pos.map add,get List.mem_cons_self⟩
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticCan
section


/-! # An arithmetic finiteness certificate for a semantic evaluation

Both the set and its numerical bound are internal witnesses. The bound
is required only on numerical members, so the eliminator takes the
number guard for the address that is being requested. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open GraphKit (depth_ex depth_and)
open Strong (fit room extra bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost

def contains (W l : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 W.succ) (.mem 0 l.succ)))

def finite (W : Fin n) : HF.Formula n :=
  ex (andF (number 0) (contains W.succ 0))

def accepts (good : HF.Formula 1) (W : Fin n) :=
  rename (fun _ => W) good

def can (good : HF.Formula 1) (i : Fin n) : HF.Formula n :=
  ex (andF (.mem i.succ 0) (andF (finite 0) (accepts good 0)))

variable {good : HF.Formula 1}

theorem renameContains (g : Fin n → Fin m) (W l : Fin n) :
    rename g (contains W l) = contains (g W) (g l) := by
  rw [contains,rename,rename,Line.rename_number]
  rfl

theorem renameAccepts (g : Fin n → Fin m) (W : Fin n) :
    rename g (accepts good W) = accepts good (g W) := by
  rw [accepts,Line.rename_comp]
  rfl

theorem renameCan (g : Fin n → Fin m) (i : Fin n) :
    rename g (can good i) = can good (g i) := by
  rw [can,Line.rename_ex,Line.rename_and,Line.rename_and,finite,Line.rename_ex,
    Line.rename_and,Line.rename_number,renameContains,renameAccepts]
  rfl

theorem canSize (s : depth good ≤ 1000) (i : Fin n) :
    depth (can good i) ≤ 1100 := by
  simp only [can,accepts,finite,contains,depth_ex,depth_and,depth,AddAdvance.numDepth,depth_rename]
  omega

structure Bounded (Γ : List (HF.Formula n)) (good : HF.Formula 1) (W l : Fin n) : Prop where
  nl : AddSeed.Pf Γ (number l) 0
  span : Pf Γ (contains W l) 0
  valid : Pf Γ (accepts good W) 0

theorem Bounded.map (u : Bounded Γ good W l) (e : Force.extend g Γ Δ) :
    Bounded Δ good (g W) (g l) := by
  have a := carry e u.span
  have b := carry e u.valid
  rw [renameContains] at a
  rw [renameAccepts] at b
  exact ⟨DecoderArithmetic.Values.num e u.nl,a,b⟩

theorem Bounded.low {h : Nat} (u : Bounded Γ good W l)
    (ni : AddSeed.Pf Γ (number i) 512) (hit : Pf Γ (.mem i W) h) :
    Pf Γ (.mem i l) (max h 512+2) := by
  have p := (u.span.allE i).enlarge
    (max_le le_rfl (fit (of_decide_eq_true rfl))) le_rfl
  rw [rename,Line.rename_number] at p
  exact pad (ap (ap p (ni.enlarge (by decide) le_rfl)) hit) (by omega)

private theorem splitLimit {Γ : List (HF.Formula n)} (W : Fin n)
    (p : Pf Γ (finite W) 48)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ (contains W.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+150) := by
  let N := number (0 : Fin (n+1))
  let H := contains W.succ 0
  let P := andF N H
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (bind Γ P) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) H))
  have h : Pf Θ P 0 := get List.mem_cons_self
  have u := use j (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have s : depth P ≤ 100 := of_decide_eq_true rfl
  have c := fit (s.trans (by decide))
  have t := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  exact pad (p.exE (q:=.bot) (p:=P) t (room (by rw [depth_ex];omega))
    (of_decide_eq_true rfl)) (by omega)

/-- Open the two existential witnesses, cut in the numerical guard,
    and specialise the resulting bound to this exact address. -/
theorem withCan {k : Nat} (s : depth good ≤ 1000) (ni : AddSeed.Pf Γ (number i) 0)
    (p : Pf Γ (can good i) k)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ W l, Bounded Δ good W l →
      Pf Δ (.mem (g i) W) 0 → AddSeed.Pf Δ (.mem (g i) l) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max k d + 1000) := by
  let H := HF.Formula.mem i.succ 0
  let R := accepts good (0 : Fin (n+1))
  let B := andF (finite 0) R
  let P := andF H B
  let Θ := P :: Γ.map (rename Fin.succ)
  have cost : depth (ex P) ≤ 1100 := canSize s i
  have sm : depth P ≤ 1100 := by rw [depth_ex] at cost;omega
  have sb : depth B ≤ 1100 := by unfold P at sm;rw [depth_and] at sm;omega
  have h : Pf Θ P 0 := get List.mem_cons_self
  have c := fit (sm.trans (by decide))
  have cb := fit (sb.trans (by decide))
  have core : Pf Θ .bot (d+850) := by
    have both : Pf Θ B 24 := h.right c
    refine pad (splitLimit (d:=d+700) 0 (both.left cb) ?_) (by omega)
    intro Δ e nl span
    let Y := HF.Formula.mem i.succ.succ 1
    let A := accepts good (1 : Fin (n+2))
    let Q := HF.Formula.mem i.succ.succ 0
    have add := Force.comp (Force.addContext Δ Y) (Force.addContext (Y::Δ) A)
    have all := Force.comp (Force.comp (bind Γ P) e) add
    have t : Bounded (A::Y::Δ) good 1 0 :=
      ⟨AddSeed.extra A (AddSeed.extra Y nl),extra A (extra Y span),get List.mem_cons_self⟩
    have x : Pf (A::Y::Δ) Y 0 := get (.tail _ List.mem_cons_self)
    have u := DecoderArithmetic.Values.num all ni
    have low := t.low (i:=i.succ.succ) (AddSeed.pad u (by decide)) x
    have j := Force.addContext (A::Y::Δ) Q
    have out := use (Force.comp all j) 1 0 (t.map j) (extra Q x) (AddSeed.get List.mem_cons_self)
    have ok := carry e (both.right cb)
    rw [renameAccepts] at ok
    have hit : Pf Δ Y 24 := carry e (h.left c)
    exact pad (((out.inlineProof low).inlineProof (extra Y ok)).inlineProof hit) (by omega)
  exact pad (p.exE (q:=.bot) (p:=P) core (room (cost.trans (by decide)))
    (of_decide_eq_true rfl)) (by omega)
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticCan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeExtent
section





/-! # Fitting the nested schema keys into the ordinary address box

An outer validity key is n. A transfer key is J(k,J(n,d)), where k is
0 or 1. A common maximum of r and J(31,J(r,r)) handles both cases.
We choose it prior to the construction of the table and independently
of all the registers at which the scanner will later test its entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Counter (chooseLabel join insidePair literalLess)
open DecoderArithmetic
open DecoderArithmetic.Unpair (before)
open private Line.rename_or from Hub.ClassCost
variable {R : Fin n}

structure Extent (Γ : List (HF.Formula n)) (r R : Fin n) : Prop where
  nr : AddSeed.Pf Γ (number r) 0
  nR : AddSeed.Pf Γ (number R) 0
  sr : AddSeed.Pf Γ (before r R) (2^225)
  nested : ∃ t p z, AddSeed.Pf Γ (numeralF t 31) 0 ∧ AddSeed.Pf Γ (pairF r r p) 0 ∧
    AddSeed.Pf Γ (pairF t p z) 0 ∧ AddSeed.Pf Γ (number z) 0 ∧ AddSeed.Pf Γ (before z R) (2^225)

private theorem beforeMap (e : Force.extend f Γ Δ) (p : AddSeed.Pf Γ (before x y) d) :
    AddSeed.Pf Δ (before (f x) (f y)) d := by
  have h := Values.carry e p
  rw [before,Line.rename_or,rename,rename] at h
  exact h

theorem Extent.map (h : Extent Γ r R) (e : Force.extend f Γ Δ) :
    Extent Δ (f r) (f R) := by
  obtain ⟨t,p,z,a,j,b,nz,le⟩ := h.nested
  have a' := Values.carry e a
  have j' := Values.carry e j
  have b' := Values.carry e b
  rw [Line.rename_num] at a'
  rw [Line.rename_pair] at j' b'
  exact ⟨Values.num e h.nr,Values.num e h.nR,beforeMap e h.sr,
    f t,f p,f z,a',j',b',Values.num e nz,beforeMap e le⟩

theorem withExtent (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, Extent Δ (f r) R → Pf Δ .bot d) :
    Pf Γ .bot (d+70000) := by
  refine pad (chooseLabel (j:=31) (Q:=.bot) (d:=d+19000)
    A (by decide) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ g e t nt lit
  have nr' := AddSeed.pad (e:=512) (Values.num e nr) (by decide)
  refine pad (join (d:=d+15300) (A.map e) nr' nr' ?_) (by omega)
  intro Θ j np pair
  have a := Force.comp e j
  refine join (d:=d+12000) (A.map a) (AddSeed.pad (Values.num j nt) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro Ξ i nz tag
  have b := Force.comp a i
  have cr := Values.num b nr
  let xs := [Fin.succ (Fin.succ (g r)),0]
  have nums : ∀ x ∈ xs, AddSeed.Pf Ξ (number x) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨cr,nz,fun _ h => by cases h⟩
  refine Trail.maximum (Q:=.bot) (d:=d) (A.map b) xs nz nums (of_decide_eq_true rfl) ?_
  intro Φ o R nR hi
  have le (x) (h : x ∈ xs) : AddSeed.Pf Φ (before x R) (2^225) :=
    AddSeed.pad (hi x h) (by change 2^223*2+4 ≤ 2^225;decide)
  have l := Values.carry (Force.comp j (Force.comp i o)) lit
  have p := Values.carry (Force.comp i o) pair
  have q := Values.carry o tag
  rw [Line.rename_num] at l
  rw [Line.rename_pair] at p q
  exact use (Force.comp b o) R ⟨Values.num (Force.comp b o) nr,nR,le _ (by simp [xs]),
    t.succ.succ,Fin.succ 0,0,l,p,q,Values.num o nz,le _ (by simp [xs])⟩

private theorem liftLt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (h : Pf Γ (.mem a x) d) (le : AddSeed.Pf Γ (before x y) (2^225)) :
    Pf Γ (.mem a y) (d+2^226) := by
  let L := HF.Formula.mem a x
  have i := Force.addContext Γ L
  have t := MP.Strict.strictWeak (x := a) (e:=0) (A.map i).facts
    (AddSeed.pad (Values.num i nx) (by decide)) (AddSeed.pad (Values.num i ny) (by decide))
    (AddSeed.get List.mem_cons_self) (AddSeed.extra L le)
  exact pad ((t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof h) (by omega)

theorem Extent.plain (cap : Extent Γ r R) (A : Base Γ) (lt : Pf Γ (.mem a r) d) :
    Pf Γ (.mem a R) (d+2^226) := liftLt A cap.nr cap.nR lt cap.sr

theorem Extent.key {j : Nat} (cap : Extent Γ r R) (A : Base Γ) (hj : j < 31)
    (lab : Pf Γ (numeralF h j) 24) (outer : Pf Γ (pairF h w i) 24)
    (inner : Pf Γ (pairF x y w) 24)
    (lx : Pf Γ (.mem x r) d) (ly : Pf Γ (.mem y r) d) :
    Pf Γ (.mem i R) (max d (2^225)+2^227) := by
  obtain ⟨t,p,z,a,g,b,nz,le⟩ := cap.nested
  let N := numeralF h j
  have B := A.map (Force.addContext Γ N)
  have lt := literalLess (x:=h) B hj (by decide)
    (AddSeed.get List.mem_cons_self) (AddSeed.extra N (AddSeed.pad a (by decide)))
  have l := (lt.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lab
  have u := insidePair A inner g lx ly
  exact pad (liftLt A nz cap.nR (insidePair A outer b l u) le) (by omega)

/-! # Decoding and refuting the requested row -/

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MP.Witness.Reach.Pure (Mod Div)
open SetArithmetic (Slots)
open MatrixEval (E)
open Probe.Logic.Special.Counter
open Flag.Read (Reg)
open Trail (Stage Fits)
open DecoderArithmetic.Values (num)
variable {B : SortContext sig} {st : Stage B m} {ρ : Fin m → Fin n}
  {α β γ : E} {c X Y : Fin n}

theorem readEntry (A : Base Γ) (table : Table Γ U T D l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots ρ st.reg 2 l) (rc : Reg st.slots ρ st.reg 3 c)
    (rm : Reg st.slots ρ st.reg 4 M)
    (dz : Coordinate Γ st ρ α z) (aa : Coordinate Γ st ρ β x) (bb : Coordinate Γ st ρ γ y)
    (src : Pf Γ (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (row form U T D z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view ρ (.lt (Probe.Logic.Special.Counter.location j α β γ) (.var 2))
  let R := st.view ρ (.ex 11 (Probe.Logic.Special.Counter.payload (divisor (Probe.Logic.Special.Counter.location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read (form:=form) (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=ρ) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := rowSize form U T D z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (row form U T D z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

theorem fromRow (A : Base Γ) (tab : Table Γ U T D l M v)
    (step : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (rl : Flag.Register st ρ 2 l) (rc : Flag.Register st ρ 3 c)
    (rm : Flag.Register st ρ 4 M)
    (cw : Input Γ st ρ α z) (ca : Input Γ st ρ β x) (cb : Input Γ st ρ γ y)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ) :: Γ)
       (row form U T D z x y) (2^232+25000) := by
  let H := st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)
  let F := row form U T D z x y
  let N := F.imp .bot
  have i := Force.comp (Force.addContext Γ H) (Force.addContext (H :: Γ) N)
  have bad : Pf (N::H::Γ) .bot (2^232+24000) := by
    refine pad (chooseLabel (Q:=.bot) (j:=if form then 1 else 0)
      (d:=2^232+15500) (A.map i) (by split <;> decide) (of_decide_eq_true rfl) ?_)
      (by split <;> decide)
    intro u Δ g e label nl tag
    let j := Force.comp i e
    change Pf Δ .bot _
    refine pad (locate (k:=if form then 1 else 0) (d:=2^232+2) (A.map j)
      (AddSeed.pad (num j nm) (by decide)) (AddSeed.pad nl (by decide)) (AddSeed.pad tag (by decide))
      (num j cw.nat) (num j ca.nat) (num j cb.nat) ?_) (by decide)
    intro u' Θ o k idx r w₀ s X Y addr md
    let tr := Force.comp e k
    let ex := Force.comp i tr
    have has := carry tr (get (Γ:=N::H::Γ) (p:=H) (d:=0) (.tail _ List.mem_cons_self))
    have no := carry tr (get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold H Stage.view at has
    rw [Line.rename_comp] at has
    unfold N F at no
    rw [rename,rowMap,rename] at no
    have ht := readEntry (form:=form) (A.map ex) (tab.map ex)
      (DecoderArithmetic.Values.succMap ex step) addr md
      (rl.map (o ∘ g)) (rc.map (o ∘ g)) (rm.map (o ∘ g))
      (cw.point ex) (ca.point ex) (cb.point ex) has
      (by rw [Stage.view,depth_rename] at sm ⊢; exact sm)
    exact pad (ap no ht) (by decide)
  have s : depth F ≤ 203 := rowSize ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem literal {j : Nat} (nx : AddSeed.Pf Γ (number x) 0)
    (lit : AddSeed.Pf Γ (numeralF x j) 0) (hj : j ≤ 1) :
    Input Γ st ρ (.lit j) x := by
  refine ⟨AddSeed.pad nx (by decide),?_⟩
  intro m Δ f i
  have p := DecoderArithmetic.Values.carry i lit
  rw [Line.rename_num] at p
  exact Coordinate.lit (p.enlarge (by decide) (by decide)) hj

theorem miss (A : Base Γ) (tab : Table Γ U T D l M v)
    (step : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (rl : Flag.Register st ρ 2 l) (rc : Flag.Register st ρ 3 c)
    (rm : Flag.Register st ρ 4 M) (rx : Flag.Register st ρ 10 x)
    (nx : AddSeed.Pf Γ (number x) 0) (live : Pf Γ (.mem s U) 0)
    (no : Pf Γ ((sat U D x s).imp .bot) 0) :
    Fits Γ (st.view ρ (.neg (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0)))) (2^233) := by
  let P := st.view ρ (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0))
  change Fits Γ (P.imp .bot) _
  intro size
  rw [depth] at size
  have bad : Pf (P::Γ) .bot (2^232+27000) := by
    let i := Force.addContext Γ P
    refine pad (chooseLabel (j:=0) (Q:=.bot) (d:=2^232+25500)
      (A.map i) (by decide) (of_decide_eq_true rfl) ?_) (by decide)
    intro u Δ g e z nz ez
    have j := Force.comp i e
    have got := carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P Stage.view at got
    rw [Line.rename_comp] at got
    have arg : Input Δ st (g ∘ ρ) (.var 10) (g x) :=
      Input.reg (.reg (rx.map g) (AddSeed.pad (num j nx) (by decide))) (by decide)
    have raw := fromRow (form:=true) (A.map j) (tab.map j)
      (DecoderArithmetic.Values.succMap j step) (num j nm)
      (rl.map g) (rc.map g) (rm.map g) (literal nz ez (by decide)) arg
      (literal nz ez (by decide)) (by
        have hp : depth P ≤ 2^245 := by omega
        unfold P Stage.view at hp
        rw [depth_rename] at hp
        rw [Stage.view,depth_rename]; exact hp)
    have v : Pf Δ (valid (g U) (g D) (g x)) (2^232+25000) := raw.inlineProof got
    have h := (v.allE (g s)).enlarge (max_le le_rfl
      (fit ((validSize ..).le.trans (by decide)))) le_rfl
    rw [rename,rename,satMap] at h
    have denied := carry j no
    rw [rename,satMap,rename] at denied
    exact pad (ap denied (ap h (carry j live))) (by decide)
  exact bad.impI.enlarge (max_le le_rfl (by unfold price Strong.K;rw [depth];omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeExtent
