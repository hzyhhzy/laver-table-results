import Hub.CodeRowFlagCompare
import Hub.CodeRowTrailProof
import Hub.CodeRowMPTagInjective
import Hub.CodeRowMPReachModulusOpen
import Hub.CodeRowReportRequest
import Hub.CodeHistoryAgreementPaid
import Hub.CodeRowLogicOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagLow
section






/-! # Inverting the address test in a bounded flag

Open the two bounded operands. The right operand is the length
register. Replacing it by the register in the final inequality
leaves the graph of the actual left operand and its length bound
available together in the extended context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_rename)
open MatrixEval.Limited (wks graph)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Probe.Calc (test openBound openRegister)
open Strong (Pf pad)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {x y z l : Fin n} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}

private theorem registerBound (A : Base Γ) (h : Pf Γ (Probe.ltAt x y) 0)
    (q : Pf Γ (.eq y l) (2^225)) : Pf Γ (.mem x l) (2^226) := by
  let R := Probe.ltAt x y
  have v := Probe.ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ R)).facts
    (AddSeed.get List.mem_cons_self)
  have b := v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have lt := b.inlineProof h
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq x
  exact pad (Strong.ap (Order.AtRank.mem (by decide) A.eq r q) lt) (by decide)

theorem openLow (A : Base Γ) (a : Trail.Prepared t) (reg : Register t ρ 2 l)
    (h : Pf Γ (t.view ρ (low k)) 48)
    (use : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, AddSeed.Pf Δ (number x) 0 →
      AddSeed.Pf Δ (.mem x (g l)) 0 →
      Pf Δ (test t.slots.bind (Fin.cases x (g ∘ ρ))
        (graph (wks t.reg) MatrixEval.Limited.top (index k))) 0 →
      depth (test t.slots.bind (Fin.cases x (g ∘ ρ))
        (graph (wks t.reg) MatrixEval.Limited.top (index k))) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^228) := by
  have sm : depth (t.view ρ (low k)) ≤ 2^245 := by
    apply (a.bound ρ (low k)).trans
    rw [show Line.ScreenDepth.cost (low k) = Line.ScreenDepth.cost (low 0) by rfl]
    decide +kernel
  let T := t.view ρ (low k)
  have j := Force.addContext Γ T
  have b : Pf (T :: Γ) .bot (d+2^227+480) := by
    have v : Pf (T :: Γ) T 0 := Strong.get List.mem_cons_self
    change Pf _ (test t.slots ρ (MatrixEval.Limited.compareAt t.reg (index k) (.var 2) true)) 0 at v
    change depth (test t.slots ρ (MatrixEval.Limited.compareAt t.reg (index k) (.var 2) true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=d+2^227+240) v sm le_rfl ?_
    intro m₁ Δ f j₁ x nx left tail size small
    refine openBound (d:=d+2^227) tail small le_rfl ?_
    intro m₂ Θ g j₂ y _ right cmp _ _
    have r := Force.comp j (Force.comp j₁ j₂)
    have A' := A.map r
    obtain ⟨i,hi,hl⟩ := reg
    have eq := openRegister (s:=t.slots.bind) (ρ:=wks t.reg)
      (f:=g ∘ Fin.cases x (f ∘ ρ)) (x:=y) (y:=g (f l))
      A' 2 (.there i) (by rw [wks,hi]; rfl) (by rw [← hl]; rfl) right
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have bound := registerBound (x:=g x) A' cmp eq
    let U := HF.Formula.mem (g x) (g (f l))
    have route := Force.comp r (Force.addContext Θ U)
    have proof := Strong.carry j₂ left
    rw [test,Line.rename_comp,show g ∘ Fin.cases x (f ∘ ρ) =
      Fin.cases (g x) ((g ∘ f) ∘ ρ) from funext (Fin.cases rfl fun _ => rfl)] at proof
    rw [test,depth_rename] at size
    have result := use (g:=g ∘ f) route (g x) (AddSeed.extra U (DecoderArithmetic.Values.num j₂ nx))
      (AddSeed.get List.mem_cons_self) (Strong.extra U proof)
      (by rw [test,depth_rename]; exact size)
    exact pad (result.inlineProof bound) (by omega)
  exact pad (b.inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowFlagWrite
section




/-! # Reading the length test of a flag in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad carry extra get)
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open SetArithmetic (rename)
open private Line.rename_comp from Hub.ClassCost
open private DecoderArithmetic.Path.boundMap from Hub.CodeDecoderReachOpen

variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {s : Trail.Stage B m} {f : Fin m → Fin n} {k : Nat}
    {a l o i j p t z : Fin n}

private theorem lowSize (r : Trail.Prepared s) (f : Fin m → Fin n) (k : Nat) :
    depth (s.view f (low k)) ≤ 2^50 :=
  (r.bound f (low k)).trans (of_decide_eq_true rfl)

theorem writeLow (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 2 l)
    (b : IndexRows Γ a l o i j p t z) : Pf Γ (s.view f (low k)) (2^230) := by
  have g : Tree Γ s.slots f s.reg (.var 2) l 0 := .reg v b.nl.arithmetic
  exact Tree.checkLess (t:=s) A (b.tree u) g b.lt.arithmetic (by decide) (by decide)
    ((lowSize r f k).trans (by decide))

theorem indexCompare (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 2 l)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) :
    Comparison Γ (DecoderArithmetic.Path.bound a l) (s.view f (low k)) := by
  constructor
  · intro bound
    refine pad (openIndex (Q:=s.view f (low k)) (h:=2^230) A na nl bound
      (lowSize r f k) ?_) (by decide)
    intro m Δ g j o i j' p t z rows
    rw [Trail.Stage.view,Line.rename_comp]
    exact writeLow (A.map j) r (u.map g) (v.map g) rows
  · intro h
    let P := (DecoderArithmetic.Path.bound a l).imp .bot
    have g := Force.addContext Γ P
    have no : Pf (P::Γ) P 0 := get List.mem_cons_self
    have bad : Pf (P::Γ) .bot (2^232+401+2^228) := by
      refine openLow (d:=2^232+401) (A.map g) r v (extra P h) ?_
      intro m Δ α j x _ lt t st
      refine parseIndex (d:=401) (A.map (Force.comp g j)) s.slots (α ∘ f) s.reg
        (k:=k) (a:=α a) (z:=x) (u.map α) t st ?_
      intro m' Θ β y o i j' p w eo ei ej first middle last
      have L : Pf Θ (.mem (β x) (β (α l))) 0 :=
        (DecoderArithmetic.Values.carry y lt).enlarge (by decide) le_rfl
      have c := closePairs (A.map (Force.comp g (Force.comp j y))) eo ei ej first middle last L
      have neg := carry (Force.comp j y) no
      unfold P at neg
      rw [rename,DecoderArithmetic.Path.boundMap,rename] at neg
      exact Strong.ap neg c
    apply bad.impI.classical.enlarge _ (by decide)
    have sm := MP.Witness.Reach.Grow.small a l
    simp only [P,price,depth,Strong.K]
    omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowFlagWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady
section






/-! # A single cut pays for the comparison table selected later -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
/-- Both directions of the index and product comparisons are internal
derivations. The quotient is the witness already in the search register. -/
theorem Flag.arithmetic : Flag.Arithmetic :=
  Flag.ofExpressions (@Flag.indexCompare) (fun A r ra rD rM rq na nD nM nq =>
    ⟨Flag.writeProduct A r ra rD rM rq na nD nM nq, Flag.readProduct A r ra rD rM rq⟩)

end Q5Bounds.Frontend.SetProof.Row.Rejection

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
open Q5Bounds.Q5.Lower
open LaverWA0
open MatrixEval (P)
open MatrixEval.RejectPath
open Strong (Pf get)
open GraphKit (depth)
open private upUnary localUnary localInstance from Hub.CodeRowReportRequest
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

theorem install {r : Nat} {q : HF.Formula n} (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject r) (dh : r ≤ 2^230)
    (hf : Force.extend f seeded Γ) (size : depth q ≤ 2^245)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester p Δ f → Pf Δ q d) :
    Pf Γ q (max (2^242+1000) d+3) := by
  have a := TestLaw.intro Flag.arithmetic loc path dh hf
  have i := Force.addContext Γ (law p f)
  have h : Force.extend f seeded (law p f :: Γ) := fun a e => .tail _ (hf a e)
  have b := use _ i (tester loc h (get List.mem_cons_self))
  apply (a.cut b).enlarge _ (by omega)
  have u := lawDepth (f:=f) loc
  simp only [Strong.K,price,depth]
  omega

theorem withInstance (hf : Force.extend f seeded Γ)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester Inst.bad Δ f → Pf Δ .bot (2^242)) :
    Pf Γ .bot (2^242+1010) :=
  Strong.pad (install localInstance (((Expand.right MatrixEval.RejectChecks.plain
      (report Inst.bad)).chain (Expand.left Inst.combined (report Unary.bad))).chain upUnary)
    (by decide) hf (of_decide_eq_true rfl) use) (by decide)

theorem withUnary {q : HF.Formula n} (hf : Force.extend f seeded Γ) (size : depth q ≤ 2^245)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester Unary.bad Δ f → Pf Δ q d) :
    Pf Γ q (max (2^242+1000) d+3) :=
  install localUnary ((Expand.right Inst.combined (report Unary.bad)).chain upUnary)
    (by decide) hf size use

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScan
section



/-! # Arbitrarily large tests for the theory branch

A proof row ordinarily excludes tag 27 while using the finished book.
Here the scanner instead receives the decoded fields of the active line
directly, before the theory law has been established. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open MatrixEval.RejectPath
open private Line.rename_comp from Hub.ClassCost
open private Row.Rejection.Probe.TestLaw.failure from Hub.CodeRowReportRequest
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {z : Fin n}

private theorem up : Expand (report TheoryCode.bad) MatrixEval.reject 28 := by
  have first : Expand (report TheoryCode.bad) Unary.full 2 :=
    Expand.right Unary.combined (report TheoryCode.bad)
  have next : Expand Unary.full MatrixEval.RejectRoot.Numeric.combined 13 :=
    Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad
  exact (first.chain next).chain
    (Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot)

abbrev LineAt (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) :=
  Probe.LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4)

private theorem conflict (A : Base Γ) (a : LineAt Γ f)
    (no : Pf Γ ((Row.Recognize.rejectAt (f 12)).imp .bot) 24)
    (nz : AddSeed.Pf Γ (number z) 0)
    (fail : Probe.FailureAbove TheoryCode.bad Γ f z) :
    Pf Γ .bot (2^242) := by
  have hit := Trail.searchAbove
    (Trail.comparisonsLifted Flag.arithmetic Trail.comparisons) fits A a nz
    (fun ext L Z l D M lim sz => fail ext L Z l D M lim (a.map ext) sz)
  have promote := up.search.reindex (fun _ => f 12)
  have report := promote.use hit (by rw [depth_rename]; exact searchSmall)
  exact pad (ap no report) (by decide)

theorem scan (A : Base Γ) (a : LineAt Γ f)
    (no : Pf Γ ((Row.Recognize.rejectAt (f 12)).imp .bot) 24) :
    Pf Γ (Probe.TestLaw.law TheoryCode.bad f) (2^242+1000) := by
  let t := number (0 : Fin (n+1))
  let Δ := t :: Γ.map (rename Fin.succ)
  let b := Probe.TestLaw.statement TheoryCode.bad (Fin.succ ∘ f) 0
  let N := b.imp .bot
  have i : Force.extend Fin.succ Γ (N :: Δ) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have m : AddSeed.Pf (N :: Δ) (number 0) 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have y := carry i no
  rw [Row.Recognize.rejectAt,rename,Line.rename_comp,rename] at y
  have r := conflict (f:=Fin.succ ∘ f) (A.map i) (a.map i) y m
    (Row.Rejection.Probe.TestLaw.failure fits (get (p:=N) List.mem_cons_self))
  have s : depth b ≤ 2^101 := Probe.TestLaw.statementDepth fits
  have u : depth t ≤ 1000 := (DecoderLookup.numberDepth ..).le.trans (by decide)
  apply r.impI.classical.impI.allI.enlarge
  · simp only [price,depth,N]
    unfold Strong.K
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
section




/-! # From an active theory leaf to the rank's axiom checks

The site supplies the header and tables independently of the claim on
theory leaves. Open the active line, identify its root from that header
and recover a reusable check above every requested test bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach head)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open HistoryAgreement (background)
open HistoryAgreement.Graph (tagScope tagShape)
open MatrixEval.RejectPath
open private Line.rename_comp Line.rename_number Line.rename_and
  from Hub.ClassCost
open private Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {G : HF.Formula 1}
  {i y σ u v h k z : Fin n}

variable {Λ : List (HF.Formula 0)}

/-- Additional closed separation and induction laws used by the
finite-table computations. -/
structure Supplied (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (Λ : List (HF.Formula 0)) : Prop extends Book Γ G s where
  laws : ∀ p ∈ Λ, Order.closed n p ∈ Γ

theorem Supplied.map (a : Supplied Γ G s Λ) (e : Force.extend g Γ Δ) :
    Supplied Δ G (g ∘ s) Λ :=
  ⟨a.toBook.map e,fun _ i => DecoderArithmetic.Values.closedMap e (a.laws _ i)⟩

def registers (X r v i y σ h k z : Fin n) (j : Fin 17) : Fin n :=
  match j.val with
  | 16 => r
  | 12 => X
  | 11 => i
  | 10 => y
  | 9 => σ
  | 7 => v
  | 6 => h
  | 5 => k
  | _ => z

def ReadAt (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {i y σ v h k z : Fin n},
    Supplied Γ G s Λ → Probe.LineData Γ (s 1) (s 5) v i h k z →
    Pf Γ (numeralF k 27) 0 → AddSeed.Pf Γ (number y) 0 → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ (pairAt head i y) 0 →
    Pf Γ (Probe.TestLaw.law TheoryCode.bad (registers (s 1) (s 5) v i y σ h k z)) 0 →
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^243+2^241+2^240)

private theorem onFields (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (nv : Pf Γ (.eq v (s 5)) 145) (ni : Pf Γ (number i) 24) (ny : Pf Γ (number y) 48)
    (live : Pf Γ (.mem σ (s 2)) 256)
    (path : Pf Γ (pairAt reach v i) 96) (line : Pf Γ (pairAt head i y) 96)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 100000) (nz : Pf Γ (number z) 0)
    (tag : Pf Γ (numeralF k 27) 24) (shape : Pf Γ (Row.Recognize.shape i h k z) 300) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244) := by
  let rows : List (HF.Formula n) :=
    [number (s 1), number (s 5), pairAt Line.requestRoot (s 1) (s 5), .eq v (s 5),
     number i, pairAt reach v i, number h, number k, number z, Row.Recognize.shape i h k z,
     numeralF k 27, number y, .mem σ (s 2), pairAt head i y]
  let Ω := rows ++ Γ
  have e : Force.extend id Γ Ω := fun _ h => List.mem_append_right _ (Force.sameContext Γ _ h)
  have row (j : Fin 14) : AddSeed.Pf Ω (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left _ (List.get_mem rows j))
  have more (j : Fin 14) : Pf Ω (rows.get j) 0 :=
    get (List.mem_append_left _ (List.get_mem rows j))
  have a : Probe.LineData Ω (s 1) (s 5) v i h k z :=
    ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩
  let r := registers (s 1) (s 5) v i y σ h k z
  let law := Probe.TestLaw.law TheoryCode.bad r
  have f := Force.addContext Ω law
  have checked := scan (f:=r) (B.basis.map e) a (B.map e).no
  have out := work (s:=s) (i:=i) (y:=y) (σ:=σ) (v:=v) (h:=h) (k:=k) (z:=z)
    (B.map (Force.comp e f)) (a.map f) (Strong.extra _ (more 10)) (AddSeed.extra _ (row 11))
    (Strong.extra _ (more 12)) (Strong.extra _ (more 13)) (get List.mem_cons_self)
  refine pad ((out.inlineProof checked).supplyAll (e:=100000) le_rfl ?_) (by decide)
  simp only [Ω,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad B.num (by decide),pad B.root (by decide),pad B.request (by decide),pad nv (by decide),
    pad ni (by decide),pad path (by decide),pad nh (by decide),nk,pad nz (by decide),
    pad shape (by decide),pad tag (by decide),pad ny (by decide),pad live (by decide),
    pad line (by decide),fun _ hu => get hu⟩

private theorem onTag (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (t : Pf Γ (Children.theoryTag i) 0)
    (w : Children.Details Γ s i y σ u v 96)
    (ni : Pf Γ (number i) 24) (ny : Pf Γ (number y) 48) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244+500) := by
  obtain ⟨left,right⟩ := B.identify w
  have live := ap (Order.AtRank.mem (k:=Strong.K) (by decide) B.basis.eq
    (Order.AtRank.refl (by decide) B.basis.eq σ) left) w.assigned
  refine openTag B.basis t ((Row.MP.satDepth ..).le.trans (by decide)) ?_
  intro m Δ f e h k z nh nk nz tag shape
  rw [Row.MP.satMap]
  have a := carry e w.path
  have b := carry e w.header
  rw [Children.renamePairAt] at a b
  exact onFields work (B.map e) (carry e right) (Row.MP.numMap e ni) (Row.MP.numMap e ny)
    (pad (carry e live) (by decide)) a b nh nk nz tag shape

private theorem onActive (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (t : Pf Γ (Children.theoryTag i) 0) (r : Pf Γ (Children.active s i y σ) 0) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244+1000) := by
  obtain ⟨ni,ny⟩ := Children.numbers r
  refine pad (Children.withRow (e:=2^244+500) r
    ((Row.MP.satDepth ..).le.trans (by decide)) ?_) (by decide)
  rw [Row.MP.satMap]
  have e := Children.intoOpened Γ (Children.body s i y σ)
  have h := carry e t
  rw [Children.theoryTag,Line.rename_comp] at h
  exact onTag work (B.map e) h (Children.openedDetails Γ s i y σ)
    (Row.MP.numMap e ni) (Row.MP.numMap e ny)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStack
section



/-! # A finite prefix of an actual assignment stack

Only the slots corresponding to bound variables constrain the assignment.
The tail can be any live object, including an older assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open CodeInduction Row.Rejection
open Strong (Pf pad carry get extra)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {ρ : Fin k → Fin n} {G : HF.Formula 1}
  {U σ a z X Y Z W : Fin n} {Λ : List (HF.Formula 0)}

def Stack (Γ : List (HF.Formula n)) (U : Fin n) :
    {k : Nat} → Fin n → (Fin k → Fin n) → Prop
  | 0, _, _ => True
  | _+1, σ, ρ => ∃ τ, Pf Γ (.mem τ U) 0 ∧ Pf Γ (.mem (ρ 0) U) 0 ∧
      Pf Γ (ordered (ρ 0) τ σ) 0 ∧ Stack Γ U τ (ρ ∘ Fin.succ)

theorem Stack.map (u : Stack Γ U σ ρ) (e : Force.extend g Γ Δ) :
    Stack Δ (g U) (g σ) (g ∘ ρ) := by
  induction k generalizing σ with
  | zero => trivial
  | succ k ih =>
    rw [Stack] at u ⊢
    obtain ⟨τ,l,h,p,q⟩ := u
    have a := carry e p
    rw [Order.renameOrdered] at a
    exact ⟨g τ,carry e l,carry e h,a,ih q⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
section



/-! # Literal codes of open pure formulas

The assignment stack represents the de Bruijn variables. The code does
not mention the slot containing that stack. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open MatrixEval.RejectPath (Pattern)
open WholenessProof (lang)
open SetArithmetic (rename)
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_rename)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk from Q5Bounds.Theory.WholenessProof
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  from Hub.RejectPath
variable {n m k : Nat}

def index (i : Fin k) : Pattern := .node (.lit 0) (.lit i.val)

def code : {k : Nat} → HF.Formula k → Pattern
  | _, .bot => .node (.lit 0) (.lit 0)
  | _, .mem i j => .node (.lit 2) (.node (index i) (.node (index j) (.lit 0)))
  | _, .eq i j => .node (.lit 3) (.node (index i) (index j))
  | _, .imp p q => .node (.lit 7) (.node (code p) (code q))
  | _, .all p => .node (.lit 9) (code p)

theorem tupleCode (p : HF.Formula k) {B : SortContext lang}
    (v : Fin k → Term lang B [] ())
    (scope : ∀ i, ∃ j : Variable B (), v i = .bvar j ∧ j.index = i.val) :
    Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (LaverWA0.WholenessProof.onTuple p v) =
      code p := by
  induction p generalizing B with
  | bot => rfl
  | eq i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple,es,et,code,index,index,← a,← b]
    rfl
  | mem i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple,es,et,code,index,index,← a,← b]
    rfl
  | imp p q ih jh =>
    rw [LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,
      ih v scope,jh v scope,code]
  | all p ih =>
    rw [LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,code]
    refine congrArg (Pattern.node (.lit 9)) (ih _ ?_)
    intro i
    refine Fin.cases ⟨.here,rfl,rfl⟩ ?_ i
    intro j
    obtain ⟨s,e,u⟩ := scope j
    refine ⟨.there s,?_,congrArg Nat.succ u⟩
    simp only [Fin.cases_succ,Function.comp_apply,e]
    rfl

theorem patternCode (p : HF.Formula 0) : pattern p = code p :=
  tupleCode p (B:=[]) Fin.elim0 (fun i => i.elim0)

theorem renameRel (p : HF.Formula k) (U : Fin n) (ρ : Fin k → Fin n) (g : Fin n → Fin m) :
    rename g (rel p U ρ) = rel p (g U) (g ∘ ρ) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh => rw [rel,rename,ih,jh,rel]
  | all p ih =>
    rw [rel,rename,rename,rename,ih,rel]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p (g U).succ) ?_))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem depthRel (p : HF.Formula k) (U : Fin n) (ρ : Fin k → Fin n) (u : Fin m)
    (η : Fin k → Fin m) : depth (rel p U ρ) = depth (rel p u η) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh =>
    rw [rel,rel,depth,depth,ih U ρ u η,jh U ρ u η]
  | all p ih =>
    simp only [rel,depth]
    rw [ih U.succ _ u.succ (Fin.cases 0 (Fin.succ ∘ η))]

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
