import Hub.CodeRowShiftRead
import Hub.CodeSiteTagSchemeIntro
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowLogicSpecialSlots
import Hub.CodeRowTrailEnter
import Hub.CodeRowLogicOpen
import Hub.CodeJointLocalRow
import Hub.CodeRowShiftApp
import Hub.CodeRowUnarySubstReadEntry
import Hub.CodeRowLogicSpecialKind
import Hub.CodeRowLogicVacuous
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowLogicSpecial
import Hub.CodeRowDecoderWitness
import Hub.CodeRowReportAssemble
import Hub.TermVector
import Hub.CodeRowReportRequest
import Hub.CodeRowFlagLow
import Hub.CodeRowGateRejectKey
import Hub.CodeRowFlagCompare
import Hub.CodeRowMPTagInjective
import Hub.CodeSiteNumericLeastBase
import Hub.CodeSiteTagSchemeRules
import Hub.CodeSitePositiveNumeric
import Hub.CodeSetBlock
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowUnarySubstDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter29
section




/-! # Generalization at the actual arity and formula codes

The substitution register and the comparison depth can both use
the same zero. The search can then ask for an arbitrary upper bound
on the comparison table. This bound is unrelated to the depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (decoderHeader rootNum lookupBase additional)
open Rejection.Probe (Tester Parts Bounded LineData One.slots One.stage)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One (sendSmall checked29 successor29)
open Rejection.Probe.One.Counter (Missing zeroLess)
open SetArithmetic (rename)
open Strong (Pf get carry pad extra fit room)
open GraphKit (depth depth_and)
open Alignment (scanned scannedSize scannedMap)
open private Line.rename_num from Hub.ClassCost
open private toRow from Hub.CodeRowLogicSpecial
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c v s : Fin n} {g : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c v : Fin n) : Prop where
  ctx : Force.extend f parsed Γ
  check : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ packet)
  tag : Pf Γ (numeralF (f (packet 5)) 29) 0
  num : Pf Γ (number v) 0
  zero : Pf Γ (empty v) 0
  header : Parts Γ c (f (packet 10)) (f (packet 6))

theorem Data.map (t : Data Γ f c v) (e : Force.extend g Γ Δ) : Data Δ (g ∘ f) (g c) (g v) := by
  have a := carry e t.tag
  rw [Line.rename_num] at a
  exact ⟨Force.comp t.ctx e,t.check.map e,a,MP.numMap e t.num,carry e t.zero,t.header.map e⟩

theorem Data.seed (t : Data Γ f c v) : Force.extend (f ∘ packet) Rejection.seeded Γ :=
  Force.comp (Force.comp toRow (into hypotheses (loc 10))) t.ctx

theorem Data.parts (t : Data Γ f c v) :
    Parts Γ (f 1) (f 0) (f (packet 10)) ∧
    Parts Γ (f 5) (f 4) (f (packet 4)) ∧ Parts Γ (f 3) (f 2) (f 5) := by
  let e := Force.comp (into hypotheses (loc 10)) t.ctx
  let i := Force.comp (Force.addContext (opened (initial 2) 4) (atAll loc 0)) e
  let j := Force.comp (into (fork (initial 2) 4) 1) i
  exact ⟨(Parts.atFork hypotheses (loc 10)).map t.ctx,
    (Parts.atFork (initial 2) 4).map j, (Parts.atFork (fork (initial 2) 4) 1).map i⟩

theorem Data.arity (t : Data Γ f c v) : Pf Γ (successor c (f 3)) (2^238+8210) :=
  successor29 (lookupBase.map t.seed) t.check t.tag t.num t.zero
    t.header t.parts.1 t.parts.2.1 t.parts.2.2

abbrev missing29 (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c v s : Fin n) :=
  Missing Γ (f ∘ packet) c (f 3) v (f 2) (f 0) (f 1) (f 4) s

theorem refute29 (t : Data Γ f c v) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : missing29 Γ f c v s) : Pf Γ .bot (2^238+4096+4096) := by
  refine t.check.refute ns ?_
  intro m Δ g e L Z l D M B line bound
  have w := t.map e
  have A := lookupBase.map w.seed
  have small := zeroLess A (DecoderArithmetic.Values.num e ns) w.zero.arithmetic B.nl bound
  have z : Pf Δ (numeralF (g v) 0) 0 := by rw [numeralF]; exact w.zero
  have pair := checked29 (Z:=Z) (l:=l) (D:=D) (M:=M) A B line w.tag w.num.arithmetic
    z small w.header w.parts.1 w.parts.2.1 w.parts.2.2
  exact sendSmall pair.1 pair.2 (miss e A L Z l D M B bound)

end Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter29

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRows29
section



/-! # A complete unary comparison table yields generalization

The cut for the successor equation shares its test with the later
countertable test. Their heights combine by maximum. The header is
opened only once, before either test is called.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (decoderHeader rootNum lookupBase additional)
open Rejection.Probe (Tester Parts Bounded LineData One.slots One.stage)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One (sendSmall checked29 successor29)
open Rejection.Probe.One.Counter (Missing zeroLess)
open SetArithmetic (rename)
open Strong (Pf get carry pad extra fit room)
open GraphKit (depth depth_and)
open Alignment (scanned scannedSize scannedMap)
open private Line.rename_num from Hub.ClassCost
open private toRow from Hub.CodeRowLogicSpecial
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c v s : Fin n} {g : Fin n → Fin m}

def requested (f : Fin 23 → Fin n) (v : Fin n) :=
  scanned true true (f (packet (site 2))) (f (packet (site 4))) (f (packet (site 3)))
    (f 3) v (f 2) (f 0)

theorem requestedMap (g : Fin n → Fin m) :
    rename g (requested f v) = requested (g ∘ f) (g v) :=
  scannedMap g

theorem requestedSize (f : Fin 23 → Fin n) (v : Fin n) : depth (requested f v) ≤ 1503 :=
  scannedSize ..

theorem Data.conflict (run : Alignment.Countertables) (t : Data Γ f c v)
    (fees : Paid Γ additional) (no : Pf Γ ((requested f v).imp .bot) 0) :
    Pf Γ .bot (2^238+2^237+8) := by
  let S := successor c (f 3)
  let e := Force.addContext Γ S
  have w := t.map e
  have bad : Pf (S::Γ) .bot (2^238+2^237) := by
    refine run (head:=true) (c:=c) (d:=f 3) (v:=v) (x:=f 2) (y:=f 0)
      (a:=f 1) (r:=f 4) (N:=f 3) w.seed (fees.map e) w.tag w.num w.zero
      (w.header.left.enlarge (by decide) (by decide))
      (w.parts.2.2.left.enlarge (by decide) (by decide))
      (w.parts.2.2.right.enlarge (by decide) (by decide))
      (w.parts.1.right.enlarge (by decide) (by decide))
      (get List.mem_cons_self) rfl (by intro h; contradiction) (extra S no) ?_
    intro m Δ g j s ns miss
    exact refute29 (w.map j) ns miss
  exact (t.arity.cut bad).enlarge (of_decide_eq_true rfl) (by decide)

theorem fromData (run : Alignment.Countertables) (e : Force.extend f parsed Γ)
    (test : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ packet))
    (fees : Paid Γ additional) (tag : Pf Γ (numeralF (f (packet 5)) 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Pf Γ (empty v) 0)
    (no : Pf Γ ((requested f v).imp .bot) 0) :
    Pf Γ .bot (2^238+2^237+1024) := by
  have i := Force.comp (Force.comp toRow (into hypotheses (loc 10))) e
  have h := carry i decoderHeader
  rw [indexMap] at h
  refine pad (Rejection.Probe.Binder.withHeader (h:=2^238+2^237+8) h
    (MP.numMap i rootNum) ?_) (by decide)
  intro m Δ g k c head
  have a := carry k tag
  have b := carry k no
  rw [Line.rename_num] at a
  rw [rename,requestedMap,rename] at b
  exact Data.conflict run (f:=g ∘ f) (v:=g v)
    ⟨Force.comp e k,test.map k,a,MP.numMap k nv,carry k zero,head⟩ (fees.map k) b

theorem fromCountertables (run : Alignment.Countertables) : Rows := by
  intro Δ e _ paid test m Θ f j v nv zero
  let R := requested f v
  let C := R.imp .bot
  let T := numeralF (f (packet 5)) 29
  let extra := Force.comp (Force.addContext Θ C) (Force.addContext (C::Θ) T)
  have k : Force.extend f parsed Θ := Force.comp e j
  have b := Force.comp k extra
  have i := Force.comp j extra
  have deny : Pf (T::C::Θ) .bot (2^238+2^237+1024) := by
    exact fromData (f:=f) run b
      (test.map i) (paid.map i)
      (get List.mem_cons_self) (v:=v) (Strong.extra T (Strong.extra C nv))
      (Strong.extra T (Strong.extra C zero)) (get (.tail _ List.mem_cons_self))
  have o := Force.comp (into (initial 2) 4) (into (fork (initial 2) 4) 1)
  have l := Force.comp o (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  have t := carry (Force.comp l (Force.comp (into hypotheses (loc 10)) k)) Rejection.tagAt29
  rw [Line.rename_num] at t
  have h : Pf (C::Θ) .bot (2^224+(2^238+2^237+1024)) := deny.inlineProof (Strong.extra C t)
  change Pf Θ R (2^239)
  apply h.impI.classical.enlarge _ (by decide)
  have sm : depth R ≤ 1503 := requestedSize ..
  change max (max Strong.K (price (C.imp .bot))) (price R) ≤ Strong.K
  simp only [C,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRows29

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuery
section



/-! # Every term and instance present in the equality axiom is requested -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Special (Query)

theorem termQuery (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0) (sel : x = X ∨ x = Y) :
    Query Γ f 0 x x x := by
  refine ⟨by decide,⟨25, by decide, by decide, tag⟩,?_⟩
  intro m Δ g e A L O l D M c o r line a no lit so
  have name := mapLit e tag
  have read := h.map e
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay read
  have b := (a.below A r.nl (AddSeed.pad line.head (by decide)) r.head).2
  obtain ⟨sx,sy,sz,sw⟩ := data.bounds A r.nl a.right b
  have choose : g x = g X ∨ g x = g Y := sel.imp (congrArg g) (congrArg g)
  have small : Trail.Small Δ L (g x) (2^230) := by
    rcases choose with eq|eq
    · exact eq.symm ▸ sx
    · exact eq.symm ▸ sy
  refine ⟨g X,g Y,g Z,g W,⟨so,so,small,small,sx,sy,sz,sw⟩,?_⟩
  exact askTerm (f:=g ∘ f) A read name line.label a.right
    (AddSeed.pad no (by decide)) (AddSeed.pad lit (by decide)) choose

theorem formQuery (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (sel : (x = X ∧ y = Z) ∨ (x = Y ∧ y = W)) :
    Query Γ f 1 x (f 4) y := by
  refine ⟨by decide,⟨25, by decide, by decide, tag⟩,?_⟩
  intro m Δ g e A L O l D M c o r line a no lit so
  have name := mapLit e tag
  have read := h.map e
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay read
  have b := (a.below A r.nl (AddSeed.pad line.head (by decide)) r.head).2
  obtain ⟨sx,sy,sz,sw⟩ := data.bounds A r.nl a.right b
  have su := smallOf A r.nl (AddSeed.pad line.payload (by decide)) r.payload (by decide)
  have choose : (g x = g X ∧ g y = g Z) ∨ (g x = g Y ∧ g y = g W) :=
    sel.imp (And.imp (congrArg g) (congrArg g)) (And.imp (congrArg g) (congrArg g))
  obtain ⟨st,sp⟩ : Trail.Small Δ L (g x) (2^230) ∧ Trail.Small Δ L (g y) (2^230) := by
    rcases choose with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact ⟨sx,sz⟩
    · rw [a,b]; exact ⟨sy,sw⟩
  refine ⟨g X,g Y,g Z,g W,⟨st,so,su,sp,sx,sy,sz,sw⟩,?_⟩
  exact askForm (f:=g ∘ f) A read name line.label a.right line.payload
    (AddSeed.pad no (by decide)) (AddSeed.pad lit (by decide)) choose

/-- Both substitutions use the *same* value and hence the same extension
of the original assignment. The left comparison is applied backwards
and the right comparison forwards. -/
theorem fromSubstitute {ps : List (HF.Formula 5)} (sub : Special.Substitute ps) :
    Transfer ps := by
  intro n Γ f e paid test tag X Y Z W h v hx hy
  obtain ⟨_,_,_,⟨_,_,nx,ny,_⟩,forms⟩ := parse h
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have ux := Term.outputLive (Refl.terms e) live (pad nx (by decide)) hx
  refine pad (Term.atExtension (d:=Special.transferCost+64) (decoderGround.map e) live ux
    (by simp only [depth,satDepth];decide) ?_) (by decide)
  intro m Δ g ext τ b pair tr
  rw [rename, MP.satMap, MP.satMap]
  have ie := Force.comp e ext
  have name := mapLit ext tag
  have read := h.map ext
  have vx := carry ext hx
  have vy := carry ext hy
  rw [Term.tripleMap] at vx vy
  have arg := MP.numMap ext (Special.annotation e)
  have left := sub (f:=g ∘ f) ie (paid.map ext) (test.map ext)
    (g X) _ (g Z) (g v) τ (termQuery read name (.inl rfl))
    (formQuery read name (.inl ⟨rfl,rfl⟩))
    (pad (MP.numMap ext nx) (by decide)) arg (MP.numMap ext forms.left) vx b pair tr
  have right := sub (f:=g ∘ f) ie (paid.map ext) (test.map ext)
    (g Y) _ (g W) (g v) τ (termQuery read name (.inr rfl))
    (formQuery read name (.inr ⟨rfl,rfl⟩))
    (pad (MP.numMap ext ny) (by decide)) arg (MP.numMap ext forms.right) vy b pair tr
  let P := sat (g (f (site 2))) (g (f (site 3))) (g Z) (g (f 9))
  have val := ap (extra P right.1) (ap (extra P left.2) (get (d:=0) List.mem_cons_self))
  exact pad (Recognize.close (p:=P) (by rw [satDepth];decide)
    (by rw [satDepth];decide) val) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuery

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowReportPositive
section



/-! # The positive header and payload comparisons of badMP

Read the actual registers after the seven witness choices. The two
positive tests have depth one and three in the pair expression tree.
The latter uses the four given equations at their common outputs. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Assembly
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail (Fits)
open Calc (Tree)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v U A J B p G q H r s : Fin n}

theorem positiveHeader (base : Base Γ) (nh : Pf Γ (number h) 0) (a : Parts Γ U A h) :
    Fits Γ (stage.view (slots L Z X l D M i h k v U A J B p G q) header) (2^237) := by
  have t : Tree Γ stage.slots (slots L Z X l D M i h k v U A J B p G q) stage.reg
      (.bin .pair (.var 9) (.var 10)) h 1 :=
    .node (pad nh (by decide)) a.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad a.left (by decide)))
      (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad a.right (by decide)))
  exact (Tree.checkVar (t:=stage) (j:=6) base
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ (pad nh (by decide)) t (by decide)).pad (by decide)

theorem positivePayload (base : Base Γ) (nv : Pf Γ (number v) 0)
    (o : Parts Γ r s v) (a : Parts Γ H p r) (b : Parts Γ J B H) (c : Parts Γ G q s) :
    Fits Γ (stage.view (slots L Z X l D M i h k v U A J B p G q) payload) (2^237) := by
  let f := slots L Z X l D M i h k v U A J B p G q
  have left : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 11) (.var 12)) (.var 13)) r 2 :=
    .node (pad o.left (by decide)) a.eq
      (.node (pad a.left (by decide)) b.eq
        (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (pad b.left (by decide)))
        (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad b.right (by decide))))
      (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad a.right (by decide)))
  have right : Tree Γ stage.slots f stage.reg (.bin .pair (.var 14) (.var 15)) s 2 :=
    .node (pad o.right (by decide)) c.eq
      (.reg ⟨.there (.here),rfl,rfl⟩ (pad c.left (by decide)))
      (.reg ⟨.here,rfl,rfl⟩ (pad c.right (by decide)))
  have t := Tree.node (pad nv (by decide)) o.eq left right
  exact (Tree.checkVar (t:=stage) (j:=8) base
    ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad nv (by decide)) t (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Assembly
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowReportPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointDecoderRows
section


/-! # Using the decoder registrations in the final row

The input plan has already installed the eleven decoder tests. Their
filter laws lie behind the image and monotonicity laws in the base
list. Only additional tests need to be registered by the caller.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

theorem retainDecoderTests (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ (DecoderLookup.tests ++ ps) ++ [Mono.test],
      closedAtInput (Filter.law p) ∈ baseList (Mono.Extra.install ps Ω) := by
  rw [List.append_assoc]
  intro p hp
  rcases List.mem_append.mp hp with k | k
  · exact .tail _ (.tail _ (DecoderLookup.supplied (Mono.Extra.install ps Ω) p k))
  exact retainTests ps Ω p k

theorem withDecoderTests (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (rows (DecoderLookup.tests ++ ps))) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω))))))
      (Mono.Extra.row ((DecoderLookup.tests ++ ps) ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  rw [openedRows] at t
  refine Mono.Extra.assemble ?_ (retainDecoderTests ps Ω) (p.complete o) o t
  rw [List.append_assoc]
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact (DecoderLookup.small j).trans (by decide)
  rcases List.mem_append.mp j with k | k
  · exact s _ k
  obtain rfl := List.mem_singleton.mp k
  exact DecoderArithmetic.Monotone.small

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointDecoderRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointRowAssembly
section

































/-! # Final proof-row inputs after the two histories have been compared -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open LaverWA0

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (D bindSlots)
open Recognize (budget move)

open MP (laws)

theorem checkedScan : Probe.Shared := Trail.scanner Flag.arithmetic

theorem checkedTags : TagReport laws := Probe.Shared.tags checkedScan

/-- The same search handles the bad-implication branch. The arithmetic
path extension and the comparison of the two histories have no external
premises here. -/
theorem checkedMP : D (.eq 5 3 :: tableOf laws)
    (Recognize.twoChildren Recognize.site 10 9 7) budget :=
  let checks : Probe.MPAtoms :=
    ⟨@Probe.Assembly.positiveHeader,@Probe.Assembly.positivePayload,@Probe.rejectImplication⟩
  MP.Witness.fromChecks MP.Witness.Reach.extendHistory
    (Probe.Shared.mp checkedScan checks.localMP) MP.Tag.Shell.verified

/-- Every propositional schema uses the circuit extracted from the
actual syntax tree, including repeated occurrences. -/
theorem checkedProp (i : Nat) (hi : i < 20) :
    D (numeralF 5 i :: tableOf registered)
      (move (Propositional.test Propositional.Layout.canonical i)) budget :=
  withLaws reorder (Propositional.toTest hi (Probe.Logic.checkedCircuit checkedScan additional hi))

abbrev QuantRow (i : Nat) := D (numeralF 5 (20+i) :: tableOf registered)
    (move (bindSlots 8 (Quantified.matrix i))) budget

theorem checkedDistribution : QuantRow 1 :=
  withLaws reorder (Probe.Logic.checkedDistribution checkedScan additional)

theorem checkedReflexivity : QuantRow 6 := by
  refine withLaws reorder (Probe.Logic.checkedTagged checkedScan (i:=6) (by decide) ?_)
  intro n Γ f e paid test tag X Y Z W h
  exact Probe.Logic.reflexivity h e (paid.tests _ List.mem_cons_self)

/-- All seven logical rows, including substitution under binders. -/
theorem DecoderChecks.quant (i : Nat) (hi : i < 7) : QuantRow i := by
  have sub : Probe.Logic.Special.Substitute additional :=
    Probe.Logic.Special.Alignment.fromCounter (Probe.Logic.Special.Counter.tables
      Probe.Logic.Special.Counter.checkedRows)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact withLaws reorder (Probe.Logic.Special.checked20 checkedScan
      (Probe.Logic.Special.fromSubstitute sub (.inl rfl)))
  · exact checkedDistribution
  · exact withLaws reorder (Probe.Logic.Vac.close22 checkedScan
      (Probe.Logic.Vac.stableOfScan Probe.Logic.Vac.checkedRows (.inl rfl)))
  · exact withLaws reorder (Probe.Logic.Special.checked23 checkedScan
      (Probe.Logic.Special.fromSubstitute sub (.inr rfl)))
  · exact withLaws reorder (Probe.Logic.Vac.close24 checkedScan
      (Probe.Logic.Vac.stableOfScan Probe.Logic.Vac.checkedRows (.inr rfl)))
  · refine withLaws reorder (Probe.Logic.checkedTagged checkedScan (i:=5) (by decide) ?_)
    intro n Γ f e paid test tag X Y Z W h
    exact Probe.Logic.substitution List.mem_cons_self
      (Probe.Logic.Equal.fromSubstitute sub) e paid test tag h
  · exact checkedReflexivity

open Search.Reflection.Operation.Forward.Joint

/-- The decoder tests require no extra row certificates. In particular,
the vector used by tag 31 need not have externally standard length. -/
theorem DecoderChecks.tests : TestsFor registered :=
  let counter : Unary.Alignment.Countertables := Probe.One.Counter.checkedRows
  let unary : Unary.Comparisons :=
    ⟨Unary.Generalization.fromCountertables counter,
     Unary.Weaken.fromCountertables counter,
     Unary.Subst.fromCountertables Probe.One.Counter.Sub.actualSubstitution⟩
  let u := unary.transfers.tests checkedScan
  let mp := fun p h => retainLookup p (includeMP p h)
  ⟨Mono.reportIncl mp checkedTags, withLaws mp checkedMP,
    u.1, u.2.1, u.2.2, checkedProp, DecoderChecks.quant⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointRowAssembly

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer
section






/-! # The formula component of the grammar set

A formula address must give an answer at every matching emission and
every assignment. Keep the output bit arbitrary, so a caller can use
its own representative of zero or one. Both polarities are needed when
checking compound formulas.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

def signed (good : HF.Formula 1) (U D x b σ y o : Fin n) : HF.Formula n :=
  andF ((sat U D b σ).imp ((numeralF o 1).imp (CanHit good 1 x y o)))
    (((sat U D b σ).imp .bot).imp ((numeralF o 0).imp (CanHit good 1 x y o)))

def clause (good : HF.Formula 1) (i H U T D N z x b σ y o : Fin n) : HF.Formula n :=
  (index 1 i N z x).imp <| (entryF 1 H z x b).imp <|
  (number N).imp <| (number z).imp <| (numeralF z 0).imp <|
  (number x).imp <| (number b).imp <| (number y).imp <| (number o).imp <|
  (Assigned good T σ N z y).imp <| signed good U D x b σ y o

def each (U : Fin n) (p : HF.Formula (n+1)) := HF.Formula.all (.imp (.mem 0 U.succ) p)

def formula (good : HF.Formula 1) : HF.Formula 5 :=
  each 2 <| each 3 <| each 4 <| each 5 <| each 6 <| each 7 <| each 8 <|
    clause good 7 8 9 10 11 6 5 4 3 2 1 0

/-- The term part shares all four parameters and the same grammar set. -/
def test (good : HF.Formula 1) (term : HF.Formula 5) := andF (formula good) term

theorem signedMap (g : Fin n → Fin m) :
    rename g (signed good U D x b σ y o) =
    signed good (g U) (g D) (g x) (g b) (g σ) (g y) (g o) := by
  simp only [signed, Line.rename_and, rename, satMap, Line.rename_num, canHitMap]

theorem clauseMap (g : Fin n → Fin m) :
    rename g (clause good i H U T D N z x b σ y o) =
    clause good (g i) (g H) (g U) (g T) (g D) (g N) (g z) (g x) (g b) (g σ) (g y) (g o) := by
  simp only [clause, rename, indexMap, entryMap, Line.rename_number, Line.rename_num,
    assignedMap, signedMap]

theorem signedSize (sg : depth good ≤ 1000) (U D x b σ y o : Fin n) :
    depth (signed good U D x b σ y o) ≤ 1140 := by
  have h := canHitSize sg (k:=1) (by decide) x y o
  have z : depth (numeralF o 0) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  have w : depth (numeralF o 1) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  simp only [signed,depth_and,depth,Row.MP.satDepth]
  omega

private theorem step {P Q : HF.Formula n} {r k : Nat}
    (a : depth P ≤ r) (b : depth Q ≤ k) : depth (P.imp Q) ≤ max r k + 1 := by
  rw [depth]
  exact Nat.succ_le_succ (max_le_max a b)

theorem clauseSize (sg : depth good ≤ 1000) (i H U T D N z x b σ y o : Fin n) :
    depth (clause good i H U T D N z x b σ y o) ≤ 1200 := by
  have h := signedSize sg U D x b σ y o
  have r := assignedSize sg T σ N z y
  have v := indexSize (j:=1) (by decide) i N z x
  have t := entrySize (k:=1) (by decide) H z x b
  have w : depth (numeralF z 0) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  have num (v : Fin n) : depth (number v) ≤ 19 := (AddAdvance.numDepth v).le
  exact (step v (step t (step (num N) (step (num z) (step w (step (num x) (step (num b)
    (step (num y) (step (num o) (step r h)))))))))).trans (by decide)

theorem formulaSize (sg : depth good ≤ 1000) : depth (formula good) ≤ 1240 := by
  have h := clauseSize (n:=12) sg 7 8 9 10 11 6 5 4 3 2 1 0
  have next {j} {p : HF.Formula (j+1)} {d : Nat} (u : Fin j) (l : depth p ≤ d) :
      depth (each u p) ≤ d + 2 := by
    simp only [each,depth]
    omega
  exact (next 2 (next 3 (next 4 (next 5 (next 6 (next 7 (next 8 h))))))).trans (by decide)

private theorem inner {p : HF.Formula (m+1)} {u : Fin m} {h : Nat}
    (t : depth (each u p) ≤ h) : depth p ≤ h := by
  simp only [each,depth] at t
  omega

private theorem next {p : HF.Formula (m+1)} {ρ : Fin m → Fin n} {u : Fin m}
    (a : Pf Γ (rename ρ (each u p)) d) (arg : Fin n) (l : Pf Γ (.mem arg (ρ u)) e)
    (sz : depth (each u p) ≤ 4000) :
    Pf Γ (rename (Fin.cases arg ρ) p) (max (d+2) e+1) := by
  have h := a.specialise arg (fit sz)
  rw [rename, rename] at h
  exact ap h l

open private live from Hub.CodeSiteNumericLeastBase

theorem applyFormula (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (ev : Pf Γ (Strong.test (formula good) (four H U T D) i) 75)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nx : AddSeed.Pf Γ (number x) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ls : Pf Γ (.mem σ U) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (no : AddSeed.Pf Γ (number o) 0) :
    Pf Γ (clause good i H U T D N z x b σ y o) 2100 := by
  have h := formulaSize sg
  unfold Strong.test formula at ev
  unfold formula at h
  have p := next ev N (live gr (AddSeed.pad nN (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p z (live gr (AddSeed.pad nz (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p x (live gr (AddSeed.pad nx (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p b (live gr (AddSeed.pad nb (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p σ ls (by omega)
  have h := inner h
  have p := next p y (live gr (AddSeed.pad ny (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p o (live gr (AddSeed.pad no (by decide))) (by omega)
  rw [clauseMap] at p
  exact pad p (by decide)

theorem size (sg : depth good ≤ 1000) (sr : depth R ≤ 3000) :
    depth (test good R) ≤ 3010 := by
  rw [test,depth_and]
  have := formulaSize sg
  omega

theorem read (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0)
    (hit : Pf Γ (.mem i S) 0) :
    Pf Γ (Strong.test (formula good) (four H U T D) i) 75 ∧
    Pf Γ (Strong.test R (four H U T D) i) 75 := by
  have v := (Least.readAt ((size sg sr).trans (by decide)) law hit).2
  unfold Strong.test test at v
  rw [Line.rename_and] at v
  have h := formulaSize sg
  exact ⟨v.left (fit (by simp only [depth_and,depth_rename]; omega)),
    v.right (fit (by simp only [depth_and,depth_rename]; omega))⟩

private theorem up {p : HF.Formula n} (h : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  h.enlarge (by decide) le_rfl

/-- Read both answers before choosing a polarity. This also works on
the children of a negation or of a bounded quantifier. -/
theorem answers (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (gr : Ground Γ U) (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nx : AddSeed.Pf Γ (number x) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (no : AddSeed.Pf Γ (number o) 0)
    (grammar : Hit Γ S N z x) (emission : Hit Γ H z x b)
    (ls : Pf Γ (.mem σ U) 0) (a : Pf Γ (Assigned good T σ N z y) 0) :
    Pf Γ (signed good U D x b σ y o) 2200 := by
  obtain ⟨i,_,_,_,addr,hit⟩ := grammar
  obtain ⟨j,_,_,_,addr',hit'⟩ := emission
  have h := applyFormula sg gr (read sg sr law hit).1 nN nz nx nb ls ny no
  have v := ap (ap h (addr.read (by decide))) (entered (by decide) addr' hit')
  have w := ap (ap (ap v (up nN)) (up nz)) (up zero)
  have t := ap (ap (ap (ap w (up nx)) (up nb)) (up ny)) (up no)
  exact pad (ap t a) (by decide)

theorem formulaAnswer (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (gr : Ground Γ U) (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0) :
    FormulaAnswer Γ good H S U T D := by
  intro m Δ f e N z x b σ y o nN nz zero nx nb ny no one gram emit ls asn pos
  have w := carry e law
  rw [Strong.renameLaw, four_map] at w
  have v := answers sg sr (gr.map e) w nN nz zero nx nb ny no gram emit ls asn
  exact pad (ap (ap (v.left (fit ((signedSize sg ..).trans (by decide)))) pos) (up one))
    (by decide)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWide
section



/-! # Recover both operands at the heights of the numerical scanners

The graph of the right operand is opened with the left operand already
on the stack. In the second extension the two equalities refer to
the same interpretation of the original registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open private Logic.Special.Counter.knownTree Logic.Special.Counter.amount
  from Hub.CodeRowLogicVacuous
open private endpoints from Hub.CodeRowFlagCompare
variable {C : SortContext sig} {n m j k : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage C m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

private def relation (strict : Bool) (x y : Fin n) : HF.Formula n :=
  if strict then .mem x y else .eq x y

private theorem read320 (strict : Bool) (A : Base Γ)
    (l : Tree Γ t.slots f t.reg a x 320) (r : Tree Γ t.slots f t.reg b y 320)
    (u : Pf Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b strict)) 0)
    (sm : depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b strict)) ≤ 2^245) :
    Pf Γ (relation strict x y) (2^237) := by
  let N := (relation strict x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (321*2^228+500) := by
    have v := extra N u
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=321*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=321*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    have lx := Logic.Special.Counter.knownTree l (Force.comp e j₁)
      (A.map (Force.comp e j₁)) t.slots (g ∘ f) t.reg x'
      (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (Logic.Special.Counter.amount 320) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := Logic.Special.Counter.knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have no : Pf Θ ((relation strict (k (g x)) (k (g y))).imp .bot) 0 := by
      have neg := carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
      cases strict <;> exact neg
    cases strict
    · rw [if_neg (by decide : ¬false = true)] at cmp
      have xy := endpoints (s:=t.slots) (x:=k x') (z:=y') (f:=k ∘ g ∘ f) A' (by
        rw [show k ∘ Fin.cases x' (g ∘ f) = Fin.cases (k x') (k ∘ g ∘ f) from
          funext (Fin.cases rfl fun _ => rfl)] at cmp
        exact cmp)
      have p := Order.AtRank.trans (by decide) A'.eq (Order.AtRank.symm (by decide) A'.eq hx) xy
      have direct := Order.AtRank.trans (by decide) A'.eq p hy
      exact pad (ap no direct) (by unfold Logic.Special.Counter.amount; decide)
    · rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,
        Probe.ltAtMap] at cmp
      have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
      have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
      have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
      exact pad (ap no direct) (by unfold Logic.Special.Counter.amount; decide)
  exact bad.impI.classical.enlarge (by cases strict <;> exact of_decide_eq_true rfl) (by decide)

theorem Tree.readEq320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.eq a b)) 0) (sm : depth (t.view f (.eq a b)) ≤ 2^245)
    (hj : j ≤ 320) (hk : k ≤ 320) : Pf Γ (.eq x y) (2^237) :=
  read320 (t:=t) false A (l.raise hj) (r.raise hk) u sm

theorem Tree.readLt320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245)
    (hj : j ≤ 320) (hk : k ≤ 320) : Pf Γ (.mem x y) (2^237) :=
  read320 (t:=t) true A (l.raise hj) (r.raise hk) u sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWide

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideRow
section






/-! # Reading a row with a compound address in a numerical scan

Use the same tree both to check the length guard and to read the
divisor inside the fresh quotient slot. The bounded product then
returns the predicate registered at this address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open MatrixEval (E)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage)
open Row.Rejection.Probe.Calc (Tree avoids)
open Strong (Pf pad carry get extra)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div divSizeSmall divRename)
open Counter (Known addressExpr divisor payload)
open private Counter.knownTree Counter.amount
  from Hub.CodeRowLogicVacuous
open private renameId from Hub.CodeSetBlock
variable {n m k : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 5} {σ : Fin 4 → Fin n}
  {R l M c v i s u B z a b h r w : Fin n}
  {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n} {α β γ : E}

private theorem wideDivisorKnown (rm : Flag.Register t f 4 M) (md : Mod Γ M i s u B)
    (ix : Tree Γ t.slots f t.reg α i 320) :
    Known Γ t.slots f t.reg (divisor α) B (2^237) := by
  have a : Pf Γ (successor i s) 24 := md.first.enlarge (by decide) (by decide)
  have b := md.product.enlarge (show AddSeed.K ≤ Strong.K by decide) (show 0 ≤ 24 by decide)
  have c : Pf Γ (successor u B) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^237) (Known.next
    (Known.mul (Known.reg rm) (Known.next (Counter.knownTree ix) a) b) c)
    (by unfold Counter.amount;decide) ext

private theorem wideDivisorAt (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (md : Mod Γ M i s u B)
    (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (ix : Tree Γ t.slots f t.reg α i 320) (fresh : avoids 11 α)
    (src : Pf Γ (t.view f (.ex 11 (payload (divisor α)))) 24)
    (sm : depth (t.view f (.ex 11 (payload (divisor α)))) ≤ 2^245) :
    Pf Γ (Div B v) (2^237+2^231+200) := by
  refine Counter.openAccount (d:=2^237+2^231) src sm ((divSizeSmall ..).trans (by decide)) ?_
  intro m' Δ g e q nq h size
  rw [divRename]
  let f' : Fin (m+1) → Fin m' := Fin.cases q (g ∘ f)
  have a : Flag.Register (t.push 11) f' 11 q := ⟨.here,rfl,rfl⟩
  have mod : Known Δ (t.push 11).slots f' (t.push 11).reg (divisor α) (g B) (2^237) :=
    wideDivisorKnown (t:=t.push 11) (f:=f') ((rm.map g).push q (by decide))
      (md.map e) ((ix.map e).install q fresh)
  exact Known.divide (st:=t.push 11) (f:=f') (d:=2^237) (A.map e) (md.map e) nq
    (DecoderArithmetic.Values.succMap e sc) ((rc.map g).push q (by decide)) a mod h size

theorem Sheet.readRow320 (sheet : Sheet Γ P σ R l M c v) (A : Base Γ)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (az : Tree Γ t.slots f t.reg α z 317)
    (aa : Tree Γ t.slots f t.reg β a 317) (ab : Tree Γ t.slots f t.reg γ b 317)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (sm : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) : Pf Γ (Strong.test P σ i) (2^239) := by
  refine pad (Counter.withAddress (t:=t) (d:=2^238+2^232) A tag az aa ab addr ?_) (by decide)
  intro Δ e ix
  let idx := addressExpr k α β γ
  let low := t.view f (.lt idx (.var 2))
  let check := t.view f (.ex 11 (payload (divisor idx)))
  have q := carry e src
  rw [renameId] at q
  change Pf Δ (andF low check) 0 at q
  change depth (andF low check) ≤ 2^245 at sm
  have cost : price (andF low check) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have fresh : avoids 11 idx := ⟨trivial,fz,fa,fb⟩
  have lit := wideDivisorAt (A.map e) (DecoderArithmetic.Values.succMap e sheet.step) (md.map e)
    rc rm ix fresh (q.right cost) (by change depth check ≤ 2^245;omega)
  have j := Force.addContext Δ low
  have le : Pf (low::Δ) (.mem i l) (2^237) :=
    Tree.readLt320 (t:=t) (f:=f) (k:=0) (A.map (Force.comp e j)) (ix.map j)
      (.reg rl (AddSeed.pad (DecoderArithmetic.Values.num (Force.comp e j) sheet.nl) (by decide)))
      (get List.mem_cons_self) (by change depth low ≤ 2^245; omega) (by decide) (by decide)
  let H := HF.Formula.mem i l
  have ad := Force.addContext Δ H
  have tr : Force.extend id Γ (H::Δ) := Force.comp e ad
  have u := (sheet.map tr).packed.read (md.map tr) (AddSeed.get List.mem_cons_self) (extra H lit)
  exact pad (u.inlineProof (le.inlineProof (q.left cost))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideEntry
section



/-! # Recovering the existential address from a positive row

The row is checked in an extension where the tag, address and modulus
are actual numbers. Only the address escapes, existentially quantified
in the original table's entry formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Hub.ClassCost
variable {n m d k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c a b x : Fin n} {α β γ : E} {p : P}

theorem Sheet.readEntry320 (table : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 317)
    (ta : Tree Γ t.slots f t.reg β a 317) (tb : Tree Γ t.slots f t.reg γ b 317)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (size : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) :
    Pf Γ (entryF k W x a b) (2^239+24000) := by
  let N := (entryF k W x a b).imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (2^239+22000) := by
    refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=2^239+16000)
      (A.map e) (by omega) (of_decide_eq_true rfl) ?_) (by omega)
    intro m₁ Δ₁ g₁ j₁ h nh tag
    let j := Force.comp e j₁
    refine pad (Counter.locate (k:=k) (d:=2^239+100) (A.map j)
      (AddSeed.pad (num j table.nm) (by decide)) (AddSeed.pad nh (by decide))
      (AddSeed.pad tag (by decide)) (num j tx.numeric) (num j ta.numeric) (num j tb.numeric) ?_)
      (by omega)
    intro o Θ r j₂ i u y s q t' addr md
    let all := Force.comp j j₂
    have source := carry all src
    rw [Stage.view,Line.rename_comp] at source
    have hit : Pf Θ (.mem i (r (g₁ W))) (2^239) :=
      (table.map all).readRow320 (t:=t) (A.map all)
        (rl.map _) (rc.map _) (rm.map _) (tx.map all) (ta.map all) (tb.map all)
        fx fa fb (by omega : k ≤ 31) addr md source
        (by rw [Stage.view,depth_rename] at size ⊢;exact size)
    have h := carry (Force.comp j₁ j₂) no
    unfold N at h
    rw [rename,entryMap,rename] at h
    exact pad (ap h (entered hk addr hit)) (by omega)
  have small := entrySize hk W x a b
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [N,price,K,depth]
  omega

theorem Sheet.requireEntry320 (table : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 317)
    (ta : Tree Γ t.slots f t.reg β a 317) (tb : Tree Γ t.slots f t.reg γ b 317)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (entryF k W x a b) 0 → Fits Θ (t.view f p) d) :
    Fits Γ (t.view f (.imp (MatrixEval.Table.row k α β γ) p)) (max d (2^239+24000)+6) := by
  let H := t.view f (MatrixEval.Table.row k α β γ)
  let D := entryF k W x a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  have z := (table.map e).readEntry320 (t:=t) (f:=f) (A.map e) rl rc rm hk
    (tx.map e) (ta.map e) (tb.map e) fx fa fb (get List.mem_cons_self)
    (by change depth H ≤ _;omega)
  have hd : depth D ≤ 190 := entrySize hk W x a b
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) z).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitEval
section



/-! # Evaluate the arithmetic expressions of the two scans

The trace exposes the actual arithmetic witnesses independently of the
bounded scanner. Its height gives a scanner tree, while its number of
nodes pays for producing all the witnesses in a common context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (plus row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Hub.ClassCost
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}

open private Probe.Calc.literalChoice from Hub.CodeRowLogicSpecialKind
open Probe.Logic.Special
open Root.ScanSize (height)

def Regs (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (η : Nat → Fin n)
    (k : Nat) : Prop :=
  ∀ j, 15 ≤ j → j ≤ k → Register t f j (η j) ∧ AddSeed.Pf Γ (number (η j)) 0

theorem Regs.map (r : Regs Γ t f η k) (e : Force.extend g Γ Δ) :
    Regs Δ t (g ∘ f) (g ∘ η) k :=
  fun j lo hi => ⟨(r j lo hi).1.map g,num e (r j lo hi).2⟩

inductive Eval (Γ : List (HF.Formula n)) (η : Nat → Fin n) : E → Fin n → Prop
  | var (j : Nat) (num : AddSeed.Pf Γ (number (η j)) 0) : Eval Γ η (.var j) (η j)
  | lit {x : Fin n} {j : Nat} (bound : j ≤ 31) (num : AddSeed.Pf Γ (number x) 0)
      (p : AddSeed.Pf Γ (numeralF x j) 0) : Eval Γ η (.lit j) x
  | pair {α β : E} {x y z : Fin n} (l : Eval Γ η α x) (r : Eval Γ η β y)
      (num : AddSeed.Pf Γ (number z) 0) (p : AddSeed.Pf Γ (pairF x y z) 0) :
      Eval Γ η (.bin .pair α β) z
  | add {α β : E} {x y z : Fin n} (l : Eval Γ η α x) (r : Eval Γ η β y)
      (num : AddSeed.Pf Γ (number z) 0) (p : AddSeed.Pf Γ (VonNeumannArithmetic.plus x y z) 0) :
      Eval Γ η (.bin .add α β) z

theorem Eval.numeric (h : Eval Γ η α x) : AddSeed.Pf Γ (number x) 0 := by
  cases h with
  | var _ p | lit _ p _ | pair _ _ p _ | add _ _ p _ => exact p

theorem Eval.map (h : Eval Γ η α x) (e : Force.extend g Γ Δ) : Eval Δ (g ∘ η) α (g x) := by
  induction h with
  | var j h => exact .var j (num e h)
  | lit b h q => exact .lit b (num e h) (liftNum e q)
  | pair _ _ h q l r =>
    have m := DecoderArithmetic.Values.carry e q
    rw [Line.rename_pair] at m
    exact .pair l r (num e h) m
  | add _ _ h q l r =>
    have m := DecoderArithmetic.Values.carry e q
    rw [Line.rename_plus] at m
    exact .add l r (num e h) m

def legal (k : Nat) : E → Bool
  | .var j => decide (15 ≤ j ∧ j ≤ k)
  | .lit j => decide (j ≤ 31)
  | .bin .mul _ _ => false
  | .bin _ a b => legal k a && legal k b

def units : E → Nat
  | .var _ | .lit _ => 1
  | .bin _ a b => units a + units b + 1

def Cheap (k : Nat) (a : E) := legal k a = true ∧ height a ≤ 312 ∧ units a ≤ 2^200

instance (k : Nat) (a : E) : Decidable (Cheap k a) := by unfold Cheap; infer_instance

theorem Cheap.avoids (h : Cheap k α) : avoids 11 α := by
  have s := h.1
  clear h
  induction α with
  | var j => simp [legal] at s; change j ≠ 11; omega
  | lit => trivial
  | bin op a b l r =>
    cases op <;> simp only [legal,Bool.and_eq_true,Bool.false_eq_true] at s
    all_goals first | contradiction | exact ⟨l s.1,r s.2⟩

private theorem actual (A : Base Γ) (r : Regs Γ t f η k) (s : legal k α = true)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x, Eval Δ (g ∘ η) α x → Pf Δ .bot d) :
    Pf Γ .bot (d+units α*100000) := by
  induction α generalizing n d with
  | var j =>
    simp only [legal,decide_eq_true_eq] at s
    exact pad (go (Force.sameContext Γ) (η j) (.var j (r j s.1 s.2).2)) (by omega)
  | lit j =>
    simp only [legal,decide_eq_true_eq] at s
    refine pad (Probe.Calc.literalChoice (d:=d) A s ?_) (by rw [units];omega)
    intro m Δ f i x nx lit
    exact go i x (.lit s nx lit)
  | bin op a b l z =>
    have h : legal k a = true ∧ legal k b = true := by
      cases op <;> simp only [legal,Bool.and_eq_true,Bool.false_eq_true] at s
      all_goals first | contradiction | exact s
    refine pad (l (d:=d+3300+units b*100000) A r h.1 ?_) (by rw [units];omega)
    intro m Δ f i x lft
    refine z (d:=d+3300) (A.map i) (r.map i) h.2 ?_
    intro m' Θ g e y rgt
    have left := lft.map e
    have j := Force.comp i e
    have nx := AddSeed.pad left.numeric (by decide : 0 ≤ 512)
    have ny := AddSeed.pad rgt.numeric (by decide : 0 ≤ 512)
    cases op with
    | mul => cases s
    | add =>
      refine Counter.add (d:=d) (A.map j) nx ny ?_
      intro Θ' t n p
      exact go (Force.comp j t) 0 (.add (left.map t) (rgt.map t) n p)
    | pair =>
      refine Counter.join (d:=d) (A.map j) nx ny ?_
      intro Θ' t n p
      exact go (Force.comp j t) 0 (.pair (left.map t) (rgt.map t) n p)

private theorem atHeight (h : Eval Γ η α x) (r : Regs Γ t f η k)
    (s : legal k α = true) (ht : height α ≤ j) :
    Tree Γ t.slots f t.reg α x j := by
  induction h generalizing j with
  | var i n =>
    simp only [legal,decide_eq_true_eq] at s
    exact .reg (r i s.1 s.2).1 (AddSeed.pad n (by decide))
  | lit b n h => exact .lit (AddSeed.pad n (by decide)) b (AddSeed.pad h (by decide))
  | pair _ _ n p l r | add _ _ n p l r =>
    simp only [legal,Bool.and_eq_true] at s
    rw [height] at ht
    cases j with
    | zero => omega
    | succ j =>
      exact .binary (AddSeed.pad n (by decide)) (AddSeed.pad p (by decide))
        (l s.1 (by omega)) (r s.2 (by omega))

theorem withValue (A : Base Γ) (r : Regs Γ t f η k) (ok : Cheap k α)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x, Eval Δ (g ∘ η) α x → Tree Δ t.slots (g ∘ f) t.reg α x 312 →
      Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225) := by
  intro sz
  let N := (t.view f q).imp .bot
  have i := Force.addContext Γ N
  have no := actual (d:=d+1) (A.map i) (r.map i) ok.1 (by
    intro m Δ g e x h
    have j := Force.comp i e
    have y := go j x h (atHeight h (r.map j) ok.1 ok.2.1)
    have stop := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at stop
    rw [rename,Stage.view,Line.rename_comp,rename] at stop
    exact pad (ap stop (y (by rw [Stage.view,depth_rename] at sz ⊢;exact sz))) (by omega))
  apply no.impI.classical.enlarge _ (by have := ok.2.2;omega)
  simp only [N,price,K,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitEval

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarWrite
section




/-! # Writing any positive entry inside a scanner's radius

Open the given entry just once and use its address throughout.
The three strict inequalities imply the address fits in the sheet.
This order avoids choosing a second representative of the entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}

theorem Sheet.writeEntry320 (sheet : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (win : Window Γ L R l M c)
    (lim : t.Limit f L) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 312)
    (ta : Tree Γ t.slots f t.reg β a 312) (tb : Tree Γ t.slots f t.reg γ b 312)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lx : Pf Γ (.mem x R) d) (la : Pf Γ (.mem a R) d) (lb : Pf Γ (.mem b R) d)
    (hit : Pf Γ (entryF k W x a b) e) :
    Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (max (max e d) (2^231) + 2^229) := by
  intro size
  let P := t.view f (MatrixEval.Table.row k α β γ)
  let N := P.imp .bot
  let H := entryF k W x a b
  let e₁ := Force.addContext Γ H
  let ext := Force.comp e₁ (Force.addContext (H::Γ) N)
  have no : Pf (N::H::Γ) N 0 := get List.mem_cons_self
  have src : Pf (N::H::Γ) H 0 := get (.tail _ List.mem_cons_self)
  let cost := max d (2^231)
  have bad : Pf (N::H::Γ) .bot (cost+10000) := by
    refine pad (Root.Proof.withEntry (Q:=.bot) (d:=cost+6100) hk src
      (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g j i h r w ni present addr
    let i₀ := Force.comp ext j
    refine pad (Counter.factorAt (d:=cost+600) (A.map i₀)
      (num i₀ (AddSeed.pad sheet.nm (by decide))) ni ?_) (by omega)
    intro u Θ g' j' s y z md
    let h' := Force.comp i₀ j'
    have cap := (sheet.capacity.map h').bound (A.map h') (addr.map j') (by omega)
      (carry h' lx) (carry h' la) (carry h' lb)
    let I := HF.Formula.mem (g' i) (g' (g l))
    let bump := Force.addContext Θ I
    let whole := Force.comp h' bump
    let F : Fin n → Fin u := g' ∘ g
    have proof := carry (Force.comp j' bump) present
    have here := addr.map (Force.comp j' bump)
    have q := (sheet.map whole).writeRow320 (A.map whole) (lim.map F)
      (rl.map F) (rc.map F) (rm.map F) (AddSeed.pad (win.map whole).nL (by decide))
      (win.map whole).cut (tx.map whole) (ta.map whole) (tb.map whole) fx fa fb
      (by omega : k ≤ 31) here (md.map bump)
      (AddSeed.get List.mem_cons_self) (d:=0) proof
    have deny := carry (Force.comp j (Force.comp j' bump)) no
    unfold N P at deny
    rw [rename,Stage.view,Line.rename_comp,rename] at deny
    have clash := ap deny (q (by rw [Stage.view,depth_rename] at size ⊢;exact size))
    exact (cap.cut clash).enlarge (of_decide_eq_true rfl) (by unfold cost;omega)
  change Pf Γ P _
  change depth P ≤ _ at size
  have sh : depth H ≤ 190 := entrySize hk ..
  have out : Pf (H::Γ) P (cost+10010) := by
    refine bad.impI.classical.enlarge ?_ (by omega)
    simp only [N,price,K,depth]
    omega
  refine (hit.cut out).enlarge ?_ (by unfold cost;omega)
  change max (max K (price (H.imp P))) K ≤ K
  simp only [price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarGuard
section



/-! # One source guard controls all three output coordinates -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction DecoderArithmetic
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)

open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}

theorem guard320 (A : Base Γ)
    (tr : Tree Γ t.slots f t.reg (.var 14) R 312)
    (tx : Tree Γ t.slots f t.reg α x 312)
    (ta : Tree Γ t.slots f t.reg β a 312)
    (tb : Tree Γ t.slots f t.reg γ b 312)
    (go : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'}, Force.extend g Γ Δ →
      Pf Δ (.mem (g x) (g R)) (2^225) → Pf Δ (.mem (g a) (g R)) (2^225) →
      Pf Δ (.mem (g b) (g R)) (2^225) → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f (.imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ)
      (.var 14)) q)) (max d (2^237)+50000) := by
  intro size
  let expr := MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ
  let P := t.view f (.lt expr (.var 14))
  let Q := t.view f q
  let N := Q.imp .bot
  change depth (P.imp Q) ≤ 2^245 at size
  rw [depth] at size
  let cost := max d (2^237)
  suffices bad : Pf (N::P::Γ) .bot (cost+24000) by
    have src : Pf (P::Γ) Q (cost+24100) := by
      refine bad.impI.classical.enlarge ?_ (by omega)
      simp only [price,N,Strong.K,depth]
      omega
    change Pf Γ (P.imp Q) _
    refine src.impI.enlarge ?_ (by unfold cost; omega)
    simp only [price,Strong.K,depth]
    omega
  have s := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  refine pad (Counter.add (d:=cost+20500) (A.map s)
    (num s tx.numeric) (num s ta.numeric) ?_) (by omega)
  intro Δ i np first
  have u := Force.comp s i
  refine pad (Counter.add (d:=cost+17101) (A.map u) (AddSeed.pad np (by decide))
    (num u tb.numeric) ?_) (by omega)
  intro Θ k ny last
  have twice := Force.comp i k
  have ext := Force.comp u k
  have test := carry twice (get (Γ:=N::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self))
  have no := carry twice (get (Γ:=N::P::Γ) (p:=N) (d:=0) List.mem_cons_self)
  unfold N Q at no
  unfold P at test
  rw [Stage.view,Line.rename_comp] at test
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have fst := AddSeed.pad (Unpair.plusMap k first) (show 0 ≤ 48 by decide)
  have snd := AddSeed.pad last (show 0 ≤ 48 by decide)
  have mid := Tree.add (AddSeed.pad (num k np) (by decide)) fst (tx.map ext) (ta.map ext)
  have total := Tree.add (AddSeed.pad ny (by decide)) snd mid ((tb.map ext).raise (by decide : 312 ≤ 313))
  have less := Tree.readLt320 (t:=t) (A.map ext) total (tr.map ext) test
    (by have aux : depth (t.view f (.lt expr (.var 14))) ≤ 2^245 := by change depth P ≤ 2^245;omega
        rw [Stage.view,depth_rename] at aux ⊢; exact aux) (by decide) (by decide)
  let H := HF.Formula.mem (0 : Fin (n+2)) R.succ.succ
  have bump := Force.addContext Θ H
  have full := Force.comp ext bump
  obtain ⟨sx,sa,sb⟩ := Counter.separateSum (A.map full)
    (num full tx.numeric) (num full ta.numeric) (AddSeed.pad (num (Force.comp k bump) np) (by decide))
    (num full tb.numeric) (AddSeed.pad (num bump ny) (by decide)) (num full tr.numeric)
    (AddSeed.extra H fst) (AddSeed.extra H snd) (AddSeed.get List.mem_cons_self)
  have w := go full (sx.enlarge (by decide) le_rfl) (sa.enlarge (by decide) le_rfl)
    (sb.enlarge (by decide) le_rfl)
  have answer := w (by
    have aux : depth (t.view f q) ≤ 2^245 := by change depth Q ≤ 2^245; omega
    rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  exact (less.cut (ap (extra H no) answer)).enlarge (of_decide_eq_true rfl) (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBase
section



/-! # The grammar has four instruction shapes

The closure premise concerns only the number registers, the arithmetic
operations in the constructors, and the entries of S. The finite sheet
and its radius are chosen later.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

inductive TreeRule
  | hit (k : Nat) (α β γ : E)
  | seen (k : Nat) (α β γ : E) (p : TreeRule)
  | lt (α β : E) (p : TreeRule)
  | both (p q : TreeRule)

namespace TreeRule

def Valid (Γ : List (HF.Formula n)) (W : Fin n) (η : Nat → Fin n) : TreeRule → Prop
  | .hit k α β γ => ∀ x a b, Eval Γ η α x → Eval Γ η β a → Eval Γ η γ b →
      Pf Γ (entryF k W x a b) (2^239)
  | .seen k α β γ p => ∀ x a b, Eval Γ η α x → Eval Γ η β a → Eval Γ η γ b →
      Pf Γ (entryF k W x a b) 0 → Valid Γ W η p
  | .lt α β p => ∀ x a, Eval Γ η α x → Eval Γ η β a →
      Pf Γ (.mem x a) 0 → Valid Γ W η p
  | .both p q => Valid Γ W η p ∧ Valid Γ W η q

def render : TreeRule → P
  | .hit k α β γ =>
    .imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ) (.var 14))
      (MatrixEval.Table.row k α β γ)
  | .seen k α β γ p => .imp (MatrixEval.Table.row k α β γ) p.render
  | .lt α β p => .imp (.lt α β) p.render
  | .both p q => .both p.render q.render

def check : TreeRule → Bool
  | .hit k α β γ => decide (k ≤ 1 ∧ Cheap 18 α ∧ Cheap 18 β ∧ Cheap 18 γ)
  | .seen k α β γ p => decide (k ≤ 1 ∧ Cheap 18 α ∧ Cheap 18 β ∧ Cheap 18 γ) && p.check
  | .lt α β p => decide (Cheap 18 α ∧ Cheap 18 β) && p.check
  | .both p q => p.check && q.check

def cost : TreeRule → Nat
  | .hit .. => 1
  | .seen _ _ _ _ p | .lt _ _ p => p.cost + 1
  | .both p q => max p.cost q.cost + 1

def stable (p : TreeRule) (Γ : List (HF.Formula n)) (W : Fin n) (η : Nat → Fin n) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
    Force.extend g Γ Δ → p.Valid Δ (g W) (g ∘ η)
end TreeRule

open MatrixEval (bvar zero succ binary equal ltCode exCode allCode)

def body : TreeRule :=
  let n := E.var 15
  let d := E.var 16
  let x := E.var 17
  let y := E.var 18
  let z := E.lit 0
  let j := fun (a b : E) => MatrixEval.Coding.pair a b
  let T := TreeRule.seen 0 n
  let A := TreeRule.seen 1 n z
  let f := TreeRule.hit 1 n z
  let u := TreeRule.hit 0 n d
  .both (.lt x n (u (bvar (MatrixEval.Table.plus x d)))) <|
  .both (u (zero E)) <|
  .both (T d x (u (succ x))) <|
  .both (T d x (T d y (.both (u (binary 2 x y)) (u (binary 3 x y))))) <|
  .both (f (j z z)) <| .both (f (j (.lit 1) z)) <|
  .both (T z x (T z y (f (equal x y)))) <|
  .both (T (.lit 1) x (T (.lit 1) y (f (ltCode x y)))) <|
  .both (A x (f (j (.lit 4) x))) <|
  .both (.lt (.lit 4) d (.lt d (.lit 9) (A x (A y (f (j d (j x y))))))) <|
  T (.lit 2) x (.seen 1 (MatrixEval.Table.plus n (.lit 1)) z y
    (.both (f (exCode x y)) (f (allCode x y))))

def Closed (Γ : List (HF.Formula n)) (S : Fin n) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η : Nat → Fin o, (∀ j, 15 ≤ j → j ≤ 18 → AddSeed.Pf Δ (number (η j)) 0) →
      body.Valid Δ (g S) η

theorem bodyOk : body.check ∧ body.cost ≤ 18 := by decide +kernel

theorem renderBody : MatrixEval.RejectRoot.Numeric.rules =
    P.all 15 (.all 16 (.all 17 (.all 18 body.render))) := rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarExecute
section


/-! # One traversal of the bounded language of closure rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

structure Frame (Γ : List (HF.Formula n)) (W : Fin n) (t : Stage C m) (f : Fin m → Fin n)
    (η : Nat → Fin n) (L R l M c v : Fin n) : Prop where
  A : Base Γ
  sheet : Sheet Γ Root.member (fun _ => W) R l M c v
  window : Window Γ L R l M c
  regs : Regs Γ t f η 18
  limit : t.Limit f L
  radius : Register t f 14 R
  len : Register t f 2 l
  value : Register t f 3 c
  factor : Register t f 4 M

theorem Frame.map (h : Frame Γ W t f η L R l M c v) (e : Force.extend g Γ Δ) :
    Frame Δ (g W) t (g ∘ f) (g ∘ η) (g L) (g R) (g l) (g M) (g c) (g v) :=
  ⟨h.A.map e,h.sheet.map e,h.window.map e,h.regs.map e,h.limit.map g,h.radius.map g,
    h.len.map g,h.value.map g,h.factor.map g⟩

private theorem withTriple (h : Frame Γ W t f η L R l M c v)
    (ok : Cheap 18 α) (oa : Cheap 18 β) (ob : Cheap 18 γ)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ x a b, Eval Δ (g ∘ η) α x → Eval Δ (g ∘ η) β a → Eval Δ (g ∘ η) γ b →
      Tree Δ t.slots (g ∘ f) t.reg α x 312 → Tree Δ t.slots (g ∘ f) t.reg β a 312 →
      Tree Δ t.slots (g ∘ f) t.reg γ b 312 → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225+2^225+2^225) := by
  refine withValue (d:=d+2^225+2^225) h.A h.regs ok ?_
  intro o Δ g i x nx tx
  refine withValue (d:=d+2^225) (h.A.map i) (h.regs.map i) oa ?_
  intro o' Θ g' j a na ta
  let z := Force.comp i j
  refine withValue (d:=d) (h.A.map z) (h.regs.map z) ob ?_
  intro o'' Φ g'' r b nb tb
  let z' := Force.comp j r
  exact go (Force.comp z r) (g'' (g' x)) (g'' a) b (nx.map z') (na.map r)
    nb (tx.map z') (ta.map r) tb

private theorem below (h : Frame Γ W t f η L R l M c v)
    (tx : Tree Γ t.slots f t.reg α x 312) (ta : Tree Γ t.slots f t.reg β a 312)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem x a) 0 → Fits Δ (t.view f q) d) :
    Fits Γ (t.view f (.imp (.lt α β) q)) (max d (2^237)+12) := by
  let r := t.view f (.lt α β)
  let e := Force.addContext Γ r
  let H := HF.Formula.mem x a
  have body := go (Force.addContext Γ H) (get List.mem_cons_self)
  intro sm
  change depth (.imp r (t.view f q)) ≤ 2^245 at sm
  have u := sm
  rw [depth] at u
  have low : Pf (r::Γ) H (2^237) :=
    Tree.readLt320 (t:=t) (f:=f) (h.A.map e) (tx.map e) (ta.map e)
      (get List.mem_cons_self) (by change depth r ≤ _;omega) (by decide) (by decide)
  have act := body.imp (by rw [depth]; unfold H; rw [depth]; omega)
  exact (ap (extra r act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by omega)

theorem execute {r : TreeRule} (h : Frame Γ W t f η L R l M c v) (ok : r.check)
    (valid : r.stable Γ W η) :
    Fits Γ (t.view f r.render) (2^239 + 2^231*r.cost) := by
  induction r generalizing n with
  | hit k α β γ =>
    rw [TreeRule.check,decide_eq_true_eq] at ok
    obtain ⟨hk,hx,ha,hb⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withTriple (d:=2^239+2^229+50000) h hx ha hb ?_) (by decide)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := h.map i
    have r : Tree Δ t.slots (g ∘ f) t.reg (.var 14) (g R) 312 :=
      .reg y.radius (AddSeed.pad y.sheet.nr (by decide))
    refine Fits.pad (Stage.guard320 (d:=2^239+2^229) y.A r tx ta tb ?_) (by decide)
    intro o' Θ g' j lx la lb
    have w := h.map (Force.comp i j)
    have out := valid (Force.comp i j)
    rw [TreeRule.Valid] at out
    have src := out (g' x) (g' a) (g' b) (ex.map j) (ea.map j) (eb.map j)
    exact w.sheet.writeEntry320 w.A w.window w.limit w.len w.value w.factor hk
      (tx.map j) (ta.map j) (tb.map j) hx.avoids ha.avoids hb.avoids lx la lb src
  | seen k α β γ p ih =>
    simp only [TreeRule.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hk,hx,ha,hb⟩,tail⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withTriple (d:=2^239+2^231*p.cost+30000) h hx ha hb ?_) (by omega)
    intro o Δ g i x a b ex ea eb tx ta tb
    have y := h.map i
    refine Fits.pad (y.sheet.requireEntry320 (d:=2^239+2^231*p.cost)
      y.A y.len y.value y.factor hk (tx.raise (by decide)) (ta.raise (by decide))
      (tb.raise (by decide)) hx.avoids ha.avoids hb.avoids ?_) (by omega)
    intro Θ j hit
    refine ih (y.map j) tail ?_
    intro _ _ g' j'
    let z := Force.comp j j'
    have src := valid (Force.comp i z)
    rw [TreeRule.Valid] at src
    have q := carry j' hit
    rw [entryMap] at q
    exact src (g' x) (g' a) (g' b) (ex.map z) (ea.map z) (eb.map z) q
  | lt α β p ih =>
    simp only [TreeRule.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hx,ha⟩,tail⟩ := ok
    rw [TreeRule.render,TreeRule.cost]
    refine Fits.pad (withValue (d:=2^239+2^231*p.cost+12+2^225) h.A h.regs hx ?_) (by omega)
    intro o Δ g i x ex tx
    refine withValue (d:=2^239+2^231*p.cost+12) (h.A.map i) (h.regs.map i) ha ?_
    intro o' Θ g' j a ea ta
    let y := Force.comp i j
    refine Fits.pad (below (d:=2^239+2^231*p.cost) (h.map y) (tx.map j) ta ?_) (by omega)
    intro Φ k low
    refine ih (h.map (Force.comp y k)) tail ?_
    intro _ _ g'' b
    have src := valid (Force.comp y (Force.comp k b))
    rw [TreeRule.Valid] at src
    exact src (g'' (g' x)) (g'' a) (ex.map (Force.comp j (Force.comp k b)))
      (ea.map (Force.comp k b)) (carry b low)
  | both p q lft rgt =>
    rw [TreeRule.check,Bool.and_eq_true] at ok
    have u := lft h ok.1 (fun e => (show p.Valid _ _ _ ∧ q.Valid _ _ _ by
      simpa only [TreeRule.Valid] using valid e).1)
    have w := rgt h ok.2 (fun e => (show p.Valid _ _ _ ∧ q.Valid _ _ _ by
      simpa only [TreeRule.Valid] using valid e).2)
    rw [TreeRule.render,TreeRule.cost]
    exact (Stage.both (u:=t) (f:=f) (p:=p.render) (q:=q.render) u w).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarExecute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammar
section


/-! # Supply the four register slots and run the complete syntax scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

open Trail (Small start)
variable {S : Fin n}

private theorem fourSlots (h : Closed Γ W) (A : Base Γ)
    (sheet : Sheet Γ Root.member (fun _ => W) R l M c v)
    (win : Window Γ L R l M c) (lim : t.Limit f L) (radius : Register t f 14 R)
    (len : Register t f 2 l) (val : Register t f 3 c) (factor : Register t f 4 M)
    (j z x y : Fin n) (hj : Small Γ L j 0) (hz : Small Γ L z 0)
    (hx : Small Γ L x 0) (hy : Small Γ L y 0) :
    Fits Γ (((t.two 15 16).two 17 18).view (Stage.args4 f j z x y) body.render) (2^240) := by
  let r : Nat → Fin n := fun i => if i = 15 then j else if i = 16 then z else if i = 17 then x else y
  have p : Regs Γ ((t.two 15 16).two 17 18) (Stage.args4 f j z x y) r 18 := by
    intro i lo hi
    rcases (show i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨⟨.there (.there (.there .here)),rfl,rfl⟩,hj.num.arithmetic⟩
    · exact ⟨⟨.there (.there .here),rfl,rfl⟩,hz.num.arithmetic⟩
    · exact ⟨⟨.there .here,rfl,rfl⟩,hx.num.arithmetic⟩
    · exact ⟨⟨.here,rfl,rfl⟩,hy.num.arithmetic⟩
  have frame : Frame Γ W ((t.two 15 16).two 17 18) (Stage.args4 f j z x y) r L R l M c v :=
    ⟨A,sheet,win,p,((((lim.push j 15).push z 16).push x 17).push y 18),
      ((((radius.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((len.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((val.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((factor.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide))⟩
  refine (execute frame bodyOk.1 ?_).pad (by have := bodyOk.2;omega)
  intro o Δ g i
  exact h i (g ∘ r) (fun k low high => (p.map i k low high).2)

theorem checked (A : Base Γ) (h : Closed Γ S) (X x r w : Fin n) :
    Index.Grammar Γ Root.member (fun _ => S) X x r w := by
  intro o Δ g i R l M c v L sheet win
  let f := index (g X) (g x) (g r) (g w) L R l c M
  have lim : tested.Limit f L :=
    ((((((start L (g w) (g X)).push (g x) 9).push (g r) 10).push R 14).push l 2).push c 3).push M 4
  have rr : Register tested f 14 R := ⟨.there (.there (.there .here)),rfl,rfl⟩
  have rl : Register tested f 2 l := ⟨.there (.there .here),rfl,rfl⟩
  have rc : Register tested f 3 c := ⟨.there .here,rfl,rfl⟩
  have rm : Register tested f 4 M := ⟨.here,rfl,rfl⟩
  rw [renderBody]
  refine Fits.pad (Stage.twice (i:=15) (j:=16) (d:=2^240+16) lim ?_) (by decide)
  intro m Θ k a j z hj hz
  refine Stage.twice (i:=17) (j:=18) (d:=2^240) (t:=tested.two 15 16)
    (f:=Stage.args2 (k ∘ f) j z) (((lim.map k).push j 15).push z 16) ?_
  intro o' Φ b u xx yy hx hy
  rw [Stage.args2Map]
  let E := Force.comp a u
  have t := Force.comp i E
  have old : Closed Φ (b (k (g S))) := fun e => h (Force.comp t e)
  exact fourSlots old (A.map t) (sheet.map E) (win.map E) (lim.map (b ∘ k))
    (rr.map _) (rl.map _) (rc.map _) (rm.map _) (b j) (b z) xx yy
    (hj.map u) (hz.map u) hx hy

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammar
