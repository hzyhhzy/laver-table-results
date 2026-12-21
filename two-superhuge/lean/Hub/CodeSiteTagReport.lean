import Hub.CodeRowFlagLow
import Hub.CodeRowTrailProof
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
import Hub.CodeRowReportAssemble
import Hub.CodeRowLogicOpen
import Hub.CodeSitePositiveWitness
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowLogicReflMatrix
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowBinderAlignPush
import Hub.CodeRowGateRejectKey
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowFlagCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagReport
section





/-! # The two operands of the theory test

Convert the active-line header to the actual input of the selector.
A failed fixed-axiom check and a missing schema at this same search
limit yield the tested disjunct of the theory report. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf pad carry ap get extra)
open MatrixEval.RejectPath
open MatrixEval (P)
open Row.MP.Witness.Mismatch (index indexMap short)
open Probe.Logic (stage)
open Trail (Stage Fits)
open Trail.Loaded (loaded)
open private Row.Input.liftClosed from Hub.CodeRowInputBook
open private Row.Rejection.headerFromFields from Hub.CodeRowReportAssemble
open private Row.Rejection.Probe.Logic.replayHeader from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
open private Line.rename_comp Line.rename_number Line.rename_and Line.rename_num
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {L Z l D M c : Fin n}

private def data : List (HF.Formula 17) :=
  Row.Recognize.shape 11 6 5 4 :: pairAt head 11 10 ::
    (NumberSetup.seed :: Row.MP.laws).map (Order.closed 17)

private theorem dataBase : Base data := by
  have cl : ∀ p ∈ NumberSetup.seed :: Row.MP.laws, Order.closed 17 p ∈ data :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  refine ⟨?_,cl⟩
  have v := DecoderArithmetic.Commutative.rowFacts
    (Ξ:=DecoderArithmetic.Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro p hp
  change p ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at hp
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
  rw [Row.Input.liftClosed]
  rcases List.mem_cons.mp j with rfl|j
  · exact cl _ List.mem_cons_self
  exact cl _ (.tail _ (.tail _ (.tail _ j)))

theorem readHeader (A : Base Γ) (a : LineAt Γ f)
    (line : Pf Γ (pairAt head (f 11) (f 10)) 0) :
    Pf Γ (Row.MP.Witness.Mismatch.index (f 6) (f 10)) (2^228) := by
  have h := Row.Rejection.headerFromFields dataBase (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  have t := h.subst f
  rw [indexMap] at t
  refine pad (t.supplyAll (e:=0) (by decide) ?_) (by decide)
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [renameShape]
    exact a.fields.enlarge (by decide) le_rfl
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [Children.renamePairAt]
    exact line
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp hp
  rw [Row.Input.liftClosed]
  exact get (A.closed _ i)

def failed : P := .both (.neg TheoryCode.fixed) TheoryCode.missing
private def rest : P := .both Probe.Logic.header failed
private def annotated : P := .neg (.eq (.var 8) (.lit 0))

theorem report (A : Base Γ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineAt Γ f) (a : Probe.Parts Γ c (f 10) (f 6))
    (tag : Pf Γ (numeralF (f 5) 27) 0)
    (miss : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) failed) d) :
    Pf Γ (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))
      (max (2^230) d+800) := by
  let τ := Probe.Logic.slots f L Z l D M c
  let σ := Probe.pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have sizes := a.below A b.nl (AddSeed.pad r.head (by decide)) b.head
  have left := Probe.smallOf A b.nl a.left sizes.1 (by decide)
  have right := Probe.smallOf A b.nl a.right sizes.2 (by decide)
  have equality : Fits Γ (stage.view τ Probe.Logic.header) (2^230) :=
    Row.Rejection.Probe.Logic.replayHeader A r.head a
  have test := Stage.both equality miss
  have u := Stage.pick (j:=10) (p:=rest) (lim.push c 9) right test
  have v := Stage.pick (j:=9) (p:=.ex 10 rest) lim left u
  have w := Stage.right annotated v
  let N := Trail.Native.tag (f 5) 27
  have t : Pf Γ N 64 := by
    refine pad (Deriv.exI (p:=andF (.eq 0 (f 5).succ) (numeralF 0 27)) (d:=32)
      (f 5) ?_ (by
        rw [price, GraphKit.depth_ex,depth_and,depth, Strong.K]
        have := Probe.literalSizeAll (0 : Fin (n+1)) 27
        omega)) (by decide)
    rw [Line.rename_and,Line.rename_num]
    exact pad ((Order.AtRank.refl (k:=Strong.K) (by decide) A.eq (f 5)).andI tag
      (by rw [price, depth_and, depth, Strong.K]; have := Probe.literalSizeAll (atSlot (f 5) 0) 27; omega)) (by decide)
  have e := Force.addContext Γ N
  have label : Pf (N :: Γ) (loaded.view σ (Trail.Loaded.tag 27)) (2^220) :=
    (Trail.Loaded.atTag (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)).view (A.map e)
      (by decide) (get List.mem_cons_self)
  have out := Stage.both (Trail.done (label.inlineProof t)) w
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have s := fits
  unfold Trail.Local at s
  have final : Fits Γ (loaded.view σ TheoryCode.bad) (max (2^230) d+800) :=
    out.pad (by omega)
  exact final ((ready.bound σ TheoryCode.bad).trans (by omega))

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagReport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch
section




/-! # The fixed and schematic cases of the theory test

The bound for testing a schema can depend on a counterexample.
The selected search limit need only exceed that bound. The equality
test for a fixed axiom is opened at the same limit as the schema test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad carry get ap extra)
open Trail (Fits Stage)
open Probe.Logic (stage)
open Row.MP (sat)
open Row.MP.Witness.Mismatch (short)
open private Line.rename_number Line.rename_num from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {σ z L Z l D M c : Fin n} {Λ : List (HF.Formula 0)}

def FixedRead (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Probe.Parts Γ c (f 10) (f 6) →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.fixed) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.fixed) ≤ 2^245 →
    Pf Γ (sat (s 2) (s 3) (f 10) σ) (2^243)

def Counter (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M c,
    Probe.Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Probe.Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (.mem (g z) L) 0 →
    Fits Δ (stage.view (Probe.Logic.slots (g ∘ f) L Z l D M c) TheoryCode.missing) (2^243)

def SchemeRead (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n} {σ : Fin n},
    Supplied Γ G s Λ → AddSeed.Pf Γ (number (f 10)) 0 → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, AddSeed.Pf Δ (number z) 0 → Counter Δ (g ∘ f) z → Pf Δ .bot (2^243+2^240)) →
    Pf Γ .bot (2^243+2^241)

private theorem failFixed {u p : HF.Formula n}
    (no : Pf Γ (p.imp .bot) 0)
    (run : depth u ≤ 2^245 → Pf (u::Γ) p (2^243)) :
    Fits Γ (u.imp .bot) (2^243+3) := by
  intro h
  have sub : depth u ≤ 2^245 := by rw [depth] at h; omega
  exact (ap (extra u no) (run sub)).impI.enlarge
    (max_le le_rfl (by unfold price Strong.K; omega)) (by decide)

private theorem missWith (p q₀ : MatrixEval.P) (fixed : ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Probe.Parts Γ c (f 10) (f 6) →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) p) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) p) ≤ 2^245 →
    Pf Γ (sat (s 2) (s 3) (f 10) σ) (2^243)) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (a : Probe.Parts Γ c (f 10) (f 6))
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (q : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) q₀) (2^243)) :
    Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) (.both (.neg p) q₀)) (2^243+40) := by
  let τ := Probe.Logic.slots f L Z l D M c
  let u := stage.view τ p
  have r : Fits Γ (u.imp .bot) (2^243+3) := by
    refine failFixed no ?_
    intro sub
    have e := Force.addContext Γ u
    exact fixed (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      (A.map e) (extra u live) (b.map e) (a.map e) (get List.mem_cons_self) sub
  exact (Stage.both (u:=stage) (f:=τ) (p:=.neg p) (q:=q₀) r q).pad (by decide)

private theorem miss (fixed : FixedRead G Λ) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (a : Probe.Parts Γ c (f 10) (f 6))
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (q : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.missing) (2^243)) :
    Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) failed) (2^243+40) :=
  missWith (f:=f) (Z:=Z) (l:=l) (D:=D) (M:=M) TheoryCode.fixed TheoryCode.missing fixed A b a live no q

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRunner
section




/-! # A false sentence at a theory node requires a failed schema test

Build a table large enough for the successor of the claimed sentence
code. The scanner may choose any larger search limit. Its four existential
witnesses are selected before the invocation. The terminal row cannot
appear in this table, because that would give truth on the actual stack.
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

open MatrixEval.RejectPath
open Trail (Fits Small Stage)
open DecoderArithmetic.Values (num)
open Probe.Logic.Special.Counter (Packet withPacket)
open Comparison (Sheet Registered allocate)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {F : Fin 17 → Fin n} {L Z L₀ D₀ M₀ R c σ : Fin n}

def runner := (((Probe.Logic.stage.push 14).push 2).push 3).push 4

def slots (ρ : Fin 12 → Fin n) (r l c M : Fin n) : Fin 16 → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (Fin.cases r ρ)))

def tests : MatrixEval.P := .both (TheoryCode.rules 0) (.both (TheoryCode.rules 1) TheoryCode.closeRules)
def absent : MatrixEval.P := .neg (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0))
def covers : MatrixEval.P := .lt (.var 10) (.var 14)

structure Active (Γ : List (HF.Formula n)) (G : HF.Formula 1) (Λ : List (HF.Formula 0))
    (S : Fin 6 → Fin n) (L r R l M c v : Fin n) : Prop where
  book : Supplied Γ G S Λ
  box : Extent Γ r R
  sheet : Sheet Γ code (four (S 2) (S 4) (S 3) (S 2)) R l M c v
  nL : AddSeed.Pf Γ (number L) 0
  sr : Small Γ L r (2^230)
  sl : Small Γ L l (2^230)
  sc : Small Γ L c (2^230)
  sm : Small Γ L M (2^230)

theorem Active.map (run : Active Γ G Λ S L r R l M c v) (e : Force.extend f Γ Δ) :
    Active Δ G Λ (f ∘ S) (f L) (f r) (f R) (f l) (f M) (f c) (f v) := by
  have tbl := run.sheet.map e
  rw [four_map] at tbl
  exact ⟨run.book.map e,run.box.map e,tbl,num e run.nL,run.sr.map e,run.sl.map e,
    run.sc.map e,run.sm.map e⟩

def Checks (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L →
    Fits Γ (runner.view (slots ρ r l c M) tests) (2^242)

theorem send {ρ : Fin 12 → Fin n} (cls : Checks G Λ)
    (a : Active Γ G Λ S L r R l M c v) (lim : Probe.Logic.stage.Limit ρ L)
    (here : Flag.Register Probe.Logic.stage ρ 10 x)
    (nx : AddSeed.Pf Γ (number x) 0) (low : AddSeed.Pf Γ (.mem x r) 0)
    (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) x σ).imp .bot) 0) :
    Fits Γ (Probe.Logic.stage.view ρ TheoryCode.missing) (2^243) := by
  let τ := slots ρ r l c M
  have rx : Flag.Register runner τ 10 x :=
    (((here.push r (by decide)).push l (by decide)).push c (by decide)).push M (by decide)
  have fail : Fits Γ (runner.view τ absent) (2^233) :=
    miss (st:=runner) (ρ:=τ) (s:=σ) (U:=S 2) (D:=S 3) (T:=S 4) (x:=x)
      (c:=c) (M:=M) (l:=l) a.book.basis a.sheet.packed a.sheet.step a.sheet.nm
      ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ rx nx live deny
  have tx : Probe.Calc.Tree Γ runner.slots τ runner.reg (.var 10) x 0 :=
    .reg rx (AddSeed.pad nx (by decide))
  have tr : Probe.Calc.Tree Γ runner.slots τ runner.reg (.var 14) r 0 :=
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (AddSeed.pad a.box.nr (by decide))
  have ok : Fits Γ (runner.view τ covers) (2^230) :=
    Probe.Calc.Tree.checkLess (t:=runner) a.book.basis tx tr (AddSeed.pad low (by decide))
      (by decide) (by decide)
  let p : MatrixEval.P := .both covers (.both tests absent)
  have b := lim.push r 14
  have y := b.push l 2
  have w := Stage.pick (j:=4) (p:=p) (y.push c 3) a.sm
    (Stage.both ok (Stage.both (cls a ρ lim) fail))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) y a.sc w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) b a.sl j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim a.sr i).pad (by decide)

theorem run (cls : Checks G Λ) (book : Supplied Γ G S Λ)
    (box : Extent Γ r R) (sheet : Sheet Γ code (four (S 2) (S 4) (S 3) (S 2)) R l M c v)
    (packet : Packet Γ z r l c M) (nx : AddSeed.Pf Γ (number (F 10)) 0)
    (low : AddSeed.Pf Γ (.mem (F 10) r) 0) (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) (F 10) σ).imp .bot) 0) :
    Prepared.Tag.Counter Γ F z := by
  intro m Δ g e L Z l₀ D₀ M₀ h b _ H
  have s := sheet.map e
  rw [four_map] at s
  have u := book.map e
  have a : Active Δ G Λ (g ∘ S) L (g r) (g R) (g l) (g M) (g c) (g v) :=
    ⟨u,box.map e,s,b.nl,packet.radius.access e u.basis packet.index b.nl H,
      packet.length.access e u.basis packet.index b.nl H,
      packet.value.access e u.basis packet.index b.nl H,
      packet.modulus.access e u.basis packet.index b.nl H⟩
  have no := carry e deny
  rw [rename,satMap,rename] at no
  have n := num e nx
  exact send (σ:=g σ) (x:=g (F 10)) cls a (Probe.Logic.limit (g ∘ F) L Z l₀ D₀ M₀ h)
    (Probe.Logic.read10 (g ∘ F) L Z l₀ D₀ M₀ h) n (DecoderArithmetic.Values.carry e low)
    (carry e live) no

private theorem setup (cls : Checks G Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ)
    (book : Supplied Γ G S Λ) (nx : AddSeed.Pf Γ (number (F 10)) 0)
    (nr : AddSeed.Pf Γ (number r) 0) (low : AddSeed.Pf Γ (.mem (F 10) r) 0)
    (live : Pf Γ (.mem σ (S 2)) 0)
    (deny : Pf Γ ((sat (S 2) (S 3) (F 10) σ).imp .bot) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, AddSeed.Pf Δ (number z) 0 → Prepared.Tag.Counter Δ (g ∘ F) z → Pf Δ .bot d) :
    Pf Γ .bot (max (d+24000) (2^233)+80000+70000) := by
  refine withExtent (d:=max (d+24000) (2^233)+80000) book.basis nr ?_
  intro m Δ g e R box
  have t := book.map e
  have ok : Registered Δ code :=
    ⟨t.laws _ h₁,t.laws _ h₂,t.laws _ h₃,codeSize.trans (by decide)⟩
  refine allocate (d:=d+24000) t.basis t.ground ok (four (g (S 2)) (g (S 4)) (g (S 3)) (g (S 2)))
    box.nR ?_
  intro k Θ i j l M c v tbl
  rw [four_map] at tbl
  have h := Force.comp e j
  refine withPacket (q:=.bot) (d:=d) (book.basis.map h) (num h nr) tbl.nl tbl.nc tbl.nm
    (of_decide_eq_true rfl) ?_
  intro Ξ b z packet
  have a := Force.comp h b
  have no := carry a deny
  rw [rename,satMap,rename] at no
  have s := tbl.map b
  rw [four_map] at s
  have nx' := num a nx
  refine use a z packet.index ?_
  exact run (S:=(id ∘ i ∘ g) ∘ S) (σ:=i (g σ)) (F:=(id ∘ i ∘ g) ∘ F) cls
    (book.map a) (box.map (Force.comp j b)) s packet nx'
    (DecoderArithmetic.Values.carry a low) (carry a live) no

theorem finish (cls : Checks G Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ) : SchemeRead G Λ := by
  intro n Γ S F σ book nx live deny use
  refine pad (Trail.nextNumber (Q:=.bot) (d:=2^243+2^240+200000) book.basis nx
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g i r nr step
  let L := HF.Formula.mem (g (F 10)) r
  have e := Force.addContext Δ L
  have a := Force.comp i e
  have no := carry a deny
  rw [rename,satMap,rename] at no
  have nx' := num a nx
  have hit := setup (d:=2^243+2^240) (σ:=g σ) (F:=g ∘ F)
    cls h₁ h₂ h₃ (book.map a) nx' (num e nr) (AddSeed.get List.mem_cons_self)
    (carry a live) no (fun j => use (Force.comp a j))
  have eq := (book.basis.map i).facts.data.basis.env.refl (g (F 10))
  have b := DecoderArithmetic.Unpair.right (p:=.mem (g (F 10)) (g (F 10))) eq
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have l := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad step (by decide)) (g (F 10))).2 b
  exact pad (hit.inlineProof (l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRunner

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTruth
section






/-! # Composing truth equations in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi rank)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {p q r : HF.Formula n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {a b t x y z U D σ : Fin n} {Λ : List (HF.Formula 0)}

theorem toBi (h : Pf Γ (law p q) d) (u : depth p ≤ 2000) (v : depth q ≤ 2000) :
    Bi Γ p q K (d+24) := by
  have m : price (law p q) ≤ K := by simp only [law,price,K,depth_and,depth]; omega
  exact .ofProofs (h.left m) (h.right m)

theorem fromBi (h : Bi Γ p q K d) (u : depth p ≤ 2000) (v : depth q ≤ 2000) :
    Pf Γ (law p q) (d+24) := by
  have sm : price (law p q) ≤ K := by simp only [law,price,K,depth_and,depth]; omega
  have z : rank K p q ≤ K := by simp only [rank,price,depth,K]; omega
  exact pad ((h.forward.enlarge z le_rfl).andI (h.backward.enlarge z le_rfl) sm) (by omega)

theorem bridge (h : Bi Γ p q K d) (i : Bi Γ q r K e) (u : depth p ≤ 2000)
    (v : depth q ≤ 2000) (w : depth r ≤ 2000) :
    Bi Γ p r K (max d e+6) := by
  have first {a b c : HF.Formula n} {l m : Nat}
      (x : Bi Γ a b K l) (y : Bi Γ b c K m)
      (sa : depth a ≤ 2000) (sb : depth b ≤ 2000) (sc : depth c ≤ 2000) :
      Pf Γ (a.imp c) (max l m+6) := by
    have arg : Pf (a :: Γ) a 0 := get List.mem_cons_self
    have mid := (x.push a).use arg (fit (by rw [depth];omega))
    have out := (y.push a).use mid (fit (by rw [depth];omega))
    apply out.impI.enlarge
    · simp only [price,depth,K]; omega
    · omega
  exact .ofProofs (first h i u v w) (pad (first i.symm h.symm w v u) (by omega))

theorem atFalse (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nt : Pf Γ (number t) 0) (nz : Pf Γ (number z) 0)
    (tag : Pf Γ (numeralF t 0) 0) (pair : Pf Γ (pairF t z a) 0)
    (zero : Pf Γ (numeralF z 0) 0) :
    Bi Γ (sat (s 2) (s 3) a σ) .bot K (2^233) := by
  have out := Gate.constant (D:=s 3) false A.basis A.ground
    (pad live (by decide)) (pad num (by decide)) (pad nt (by decide)) (pad nz (by decide))
    tag pair zero
  refine .ofProofs out ?_
  have f : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
  have z := satDepth (s 2) (s 3) a σ
  apply (extra ((sat (s 2) (s 3) a σ).imp .bot) f).impI.classical.impI.enlarge
  · simp only [price,depth,K,z]; decide
  · decide

theorem atImp (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (tag : Pf Γ (numeralF t 7) 0) (pair : Pf Γ (pairF t b a) 0)
    (sub : Pf Γ (pairF x y b) 0)
    (hs : depth p ≤ 1024) (ht : depth q ≤ 1024)
    (child₁ : Bi Γ (sat (s 2) (s 3) x σ) p K d)
    (child₂ : Bi Γ (sat (s 2) (s 3) y σ) q K e) :
    Bi Γ (sat (s 2) (s 3) a σ) (p.imp q) K (max (2^233+24) (max d e+7)+6) := by
  let lhs := (sat (s 2) (s 3) x σ).imp (sat (s 2) (s 3) y σ)
  have u : Pf Γ (law (sat (s 2) (s 3) a σ) lhs) (2^233) :=
    Gate.binary 7 (by decide) A.basis A.ground (pad live (by decide)) (pad num (by decide))
      (pad nx (by decide)) (pad ny (by decide)) tag pair sub
  have small : depth lhs ≤ 2000 := by rw [depth,satDepth,satDepth];decide
  have pv : depth (sat (s 2) (s 3) a σ) ≤ 2000 := by rw [satDepth];decide
  exact bridge (toBi u pv small) (child₁.imp child₂) pv small (by rw [depth];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTruth

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStackLookup
section







/-! # Bound variables read from a concrete stack

Drop one stack head for each successor in the literal index. The code
of the preceding variable is constructed in the enlarged context, so
the same induction applies even if that code is absent from the source.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {ρ : Fin k → Fin n} {G : HF.Formula 1}
  {U σ a z X Y Z W : Fin n} {Λ : List (HF.Formula 0)}

open GuardRewrite.Lookup (tripleDepth)
open Row.Unary.Alignment (withTagZero equalUse takeBoth)
open private Line.rename_num from Hub.ClassCost

private theorem predIndex {i : Nat} (A : Row.MP.Witness.Reach.Base Γ)
    (hi : i+1 ≤ 31) (index : Pf Γ (numeralF z (i+1)) 0)
    {Q : HF.Formula n} (small : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (numeralF x i) 0 → Pf Δ (successor x (f z)) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+24000) := by
  have sz := Probe.literalSizeAll z (i+1)
  rw [numeralF] at index sz
  refine pad (takeBoth (Q:=Q) (d:=d+23000) index (by omega) small ?_) (by omega)
  intro Δ j t p
  let P := number (0 : Fin (n+1))
  let R := numeralF (0 : Fin (n+1)) i
  have h : Pf Δ P (700*i+200) := by
    have u := Probe.literalNumber (x:=0)
      (A.map (Force.comp j (Force.addContext Δ R))).facts (show i ≤ 31 by omega)
      (AddSeed.get List.mem_cons_self)
    exact pad ((u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof t) (by omega)
  have r := go (Force.comp j (Force.addContext Δ P)) 0 (get List.mem_cons_self)
    (extra P t) (extra P p)
  exact pad (r.inlineProof h) (by omega)

private theorem lookupAt (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (i : Fin k)
    (bound : i.val ≤ 31) (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0)
    (index : Pf Γ (numeralF z i.val) 0) :
    Pf Γ (tripleF (s 4) a σ (ρ i)) (2^232 + 40000*i.val) := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    rw [Stack] at w
    obtain ⟨τ,l,h,o,v⟩ := w
    cases i using Fin.cases with
    | zero =>
      change Pf Γ (numeralF z 0) 0 at index
      rw [numeralF] at index
      exact pad (Row.Unary.Lookup.top B.basis B.ground (B.laws _ p) (pad B.terms (by decide))
        (pad live (by decide)) h o (pad na (by decide)) tag index) (by rw [Fin.val_zero];decide)
    | succ i =>
      rw [Fin.val_succ] at bound index ⊢
      refine pad (predIndex (d:=2^232+40000*i.val+10008) B.basis bound index
        (by rw [tripleDepth];decide) ?_) (by omega)
      intro m Δ f e x nx ix step
      rw [Term.tripleMap]
      refine withTagZero (d:=2^232+40000*i.val+8) (B.basis.map e) (pad nx (by decide))
        (by rw [tripleDepth];decide) ?_
      intro t Θ r j b nb prev
      rw [Term.tripleMap]
      have g := Force.comp e j
      have C := B.map g
      have ord := carry g o
      rw [Order.renameOrdered] at ord
      have z' : Pf Θ (successor (r x) (r (f z))) 0 := carry j step
      have cur := Row.MP.Tag.mapTag g tag
      have paths : Term.SameLookup Θ (r (f σ)) (r (f τ)) (r (f a)) b := Row.Unary.Lookup.boundTail C.basis C.ground (pad ord (by decide))
        (C.laws _ p) (Row.MP.numMap j nx) z' cur prev
      have e' := Term.transferRaw C.basis C.ground (pad C.terms (by decide))
        (pad (carry g l) (by decide)) (pad (carry g live) (by decide)) (pad nb (by decide))
        (pad (Row.MP.numMap g na) (by decide)) prev cur (by decide) (by decide)
        (fun a t => (paths a t).symm)
      have ix' := carry j ix
      rw [Line.rename_num] at ix'
      have old := ih C (carry g l) (v.map g) i (by omega) nb prev ix'
      exact pad (equalUse e' old) (by omega)

theorem lookup (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (i : Fin k)
    (bound : i.val ≤ 31) (na : Pf Γ (number a) 0)
    (read : Probe.Logic.Read Γ X Y Z W (.node (.lit 0) (.lit i.val)) a) :
    Pf Γ (tripleF (s 4) a σ (ρ i)) (2^234) := by
  cases read with
  | @pair t v _ _ _ _ _ outer l r =>
    cases l with
    | lit tag =>
      cases r with
      | lit index =>
        let P := tagged 0 a v
        let e := Force.addContext Γ P
        have y := lookupAt (B.map e) p (extra P live) (w.map e) i bound
          (extra P na) (z:=v) (get List.mem_cons_self) (extra P index)
        exact pad (y.inlineProof (Gate.taggedAt (by decide) tag outer)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStackLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagLeaf
section




/-! # Decoding the two kinds of atomic formulas -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
open Probe.Logic.Special
open Probe.Logic.Special.Alignment (Atomic)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a b c r t x y z X Y Z W U D σ : Fin n} {Λ : List (HF.Formula 0)}

private theorem indexTag (i : Fin k) (r : Read Γ X Y Z W (index i) a) :
    ∃ b, Pf Γ (tagged 0 a b) 64 := by
  cases r with
  | @pair t b _ _ _ _ _ pair l _ =>
    cases l with
    | lit label => exact ⟨b,pad (Gate.taggedAt (by decide) label pair) (by decide)⟩

def AtomicStep : Prop :=
  ∀ {n op : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {σ a i j k l x y : Fin n},
    Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 → (op = 2 ∨ op = 3) →
    Atomic Γ op a i j → Pf Γ (tagged 0 i k) 64 → Pf Γ (tagged 0 j l) 64 →
    Pf Γ (tripleF (s 4) i σ x) (2^234) → Pf Γ (tripleF (s 4) j σ y) (2^234) →
    Pf Γ (law (sat (s 2) (s 3) a σ) (Alignment.rel op x y)) (2^235)

private theorem leaf {op : Nat} (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (hij : i.val ≤ 31 ∧ j.val ≤ 31)
    (hk : op = 2 ∨ op = 3) (a' : Atomic Γ op a x y)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (l : Read Γ X Y Z W (index i) x) (r : Read Γ X Y Z W (index j) y) :
    Bi Γ (sat (s 2) (s 3) a σ) (Alignment.rel op (ρ i) (ρ j)) K (2^235+24) := by
  obtain ⟨_,left⟩ := indexTag i l
  obtain ⟨_,right⟩ := indexTag j r
  have eq := atomic B live hk a' left right
    (lookup B p live w i hij.1 nx l) (lookup B p live w j hij.2 ny r)
  exact toBi eq (by rw [satDepth];decide) (by rw [Alignment.relSize];decide)

theorem atEquality (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (good : literal (code (.eq i j)) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code (.eq i j)) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (.eq (ρ i) (ρ j)) K (2^235+24) := by
  have valid : i.val ≤ 31 ∧ j.val ≤ 31 := by simpa [code,literal,index] using good
  rw [code] at read
  cases read with
  | @pair t r _ _ _ _ _ outer l u =>
    cases l with
    | lit tag =>
      cases u with
      | @pair x y _ _ _ nx ny sub f g =>
        have m : Atomic Γ 3 a x y :=
          ⟨pad na (by decide),pad nx (by decide),pad ny (by decide),t,r,y,tag,outer,sub,rfl⟩
        exact leaf atomic B p live w i j valid (.inr rfl) m nx ny f g

theorem atMember (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (good : literal (code (.mem i j)) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code (.mem i j)) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (.mem (ρ i) (ρ j)) K (2^235+24) := by
  have valid : i.val ≤ 31 ∧ j.val ≤ 31 := by simpa [code,literal,index] using good
  rw [code] at read
  cases read with
  | @pair t r _ _ _ _ _ outer l u =>
    cases l with
    | lit tag =>
      cases u with
      | @pair x b _ _ _ nx _ sub f v =>
        cases v with
        | @pair y z _ _ _ ny _ pair g v =>
          cases v with
          | lit zero =>
            have m : Atomic Γ 2 a x y :=
              ⟨pad na (by decide),pad nx (by decide),pad ny (by decide),t,r,b,tag,outer,sub,
                by rw [if_pos rfl]; exact ⟨z,zero,pair⟩⟩
            exact leaf atomic B p live w i j valid (.inl rfl) m nx ny f g

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagLeaf

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagQuant
section



/-! # One universally quantified pure formula

Each live argument admits an ordered stack extension. In the other
direction the supplied stack need not be the extension chosen by that
existence proof, so the body is checked with the actual ordered pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi rank)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Hub.CodeRowGateRejectKey
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {a h t x y z U D σ : Fin n} {Λ : List (HF.Formula 0)}

private def across (h σ : Fin n) (p : HF.Formula n) : HF.Formula n :=
  .all (.imp (ordered h.succ σ.succ 0) (rename Fin.succ p))

private theorem acrossSize (h σ : Fin n) {p : HF.Formula n} (small : depth p ≤ 1024) :
    depth (across h σ p) ≤ 1050 := by
  rw [across,depth,depth,DecoderLookup.orderedDepth,depth_rename]
  omega

private theorem remove (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (arg : Pf Γ (.mem h U) 0) {p : HF.Formula n} (sm : depth p ≤ 1024) :
    Bi Γ (across h σ p) p K 10000 := by
  let b := across h σ p
  let R := ordered h.succ σ.succ 0
  let P := andF (.mem 0 U.succ) R
  have sz := acrossSize h σ sm
  have x : Pf (b :: Γ) b 0 := get List.mem_cons_self
  have un : Pf ((b :: Γ).map (rename Fin.succ)) (R.imp (rename Fin.succ p)) 2 :=
    x.fresh.enlarge (max_le le_rfl (fit (by exact sz.trans (by decide)))) le_rfl
  have pair : Pf (P :: (b :: Γ).map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have witness := Row.Rejection.chooseStack G (pad live (by decide)) arg
  have out := (extra b witness).exE (p:=P) (q:=p)
    (ap (extra P un) (pair.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl)
    (Strong.room (by omega))
  have y : Pf ((p :: Γ).map (rename Fin.succ)) (rename Fin.succ p) 0 :=
    get (List.mem_map_of_mem List.mem_cons_self)
  refine .ofProofs ?_ ?_
  · apply out.impI.enlarge _ (by decide)
    simp only [price,depth,K,b]; omega
  · apply (extra R y).impI.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K,R,depth_rename,DecoderLookup.orderedDepth]
    omega

theorem atAll (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nt : Pf Γ (number t) 0) (nx : Pf Γ (number x) 0)
    (tag : Pf Γ (numeralF t 9) 0) (pair : Pf Γ (pairF t x a) 0)
    {p : HF.Formula (n+1)} (sm : depth p ≤ 1024)
    (child : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Fin.succ ∘ Fin.succ) Γ Δ →
      Pf Δ (.mem 1 (s 2).succ.succ) 0 → Pf Δ (ordered 1 σ.succ.succ 0) 0 →
      Pf Δ (.mem 0 (s 2).succ.succ) 0 →
      Bi Δ (sat (s 2).succ.succ (s 3).succ.succ x.succ.succ 0)
        (rename Fin.succ p) K d) :
    Bi Γ (sat (s 2) (s 3) a σ) (.all (.imp (.mem 0 (s 2).succ) p)) K
      (max (2^233+24) (max (d+9000) 10000+21)+6) := by
  let H := HF.Formula.mem 0 (s 2).succ
  let R := ordered 1 σ.succ.succ 0
  let T := HF.Formula.mem 0 (s 2).succ.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  let Θ := R :: Δ.map (rename Fin.succ)
  let J := sat (s 2).succ.succ (s 3).succ.succ x.succ.succ 0
  let Q := rename Fin.succ p
  have l := Gate.universal (D:=s 3) A.basis A.ground (pad live (by decide))
    (pad num (by decide)) (pad nt (by decide)) (pad nx (by decide)) tag pair
  have a₀ : depth (sat (s 2) (s 3) a σ) ≤ 2000 := by rw [satDepth];decide
  have b₀ := (onStacksSize (s 2) (s 3) x σ).trans (by decide : 500 ≤ 2000)
  have e := Strong.bind Γ H
  have i := Force.comp e (Strong.bind Δ R)
  have arg : Pf Δ H 0 := get List.mem_cons_self
  have h : Pf Θ (.mem 1 (s 2).succ.succ) 0 := Strong.raise R arg
  have pair : Pf Θ R 0 := get List.mem_cons_self
  have added : Pf Θ T 8448 :=
    liveStack (h:=1) (x:=σ.succ.succ) (τ:=0) (A.ground.map i)
      (pad (carry i live) (by decide)) h pair
  have j := Force.comp i (Force.addContext Θ T)
  have b : Bi (T :: Θ) J Q K d := child j
    (extra T h) (extra T pair) (get List.mem_cons_self)
  have now : Bi Θ J Q K (d+8985) := by
    have sz : rank K J Q ≤ K := by
      simp only [rank,J,Q,price,K,depth,depth_rename,satDepth]
      omega
    apply Bi.ofProofs
    · exact pad ((b.forward.enlarge sz le_rfl).inlineProof added) (by omega)
    · exact pad ((b.backward.enlarge sz le_rfl).inlineProof added) (by omega)
  have r : Bi Δ (.all (.imp R J)) (across 0 σ.succ p) K (d+9000) :=
    now.guard.all
  have q := remove (U:=(s 2).succ) (h:=0) (σ:=σ.succ) (A.ground.map e) (carry e live) arg sm
  have body := bridge r q (by simp only [R,J,depth,satDepth,DecoderLookup.orderedDepth];decide)
    ((acrossSize 0 σ.succ sm).trans (by decide)) (sm.trans (by decide))
  exact bridge (toBi l a₀ b₀) body.guard.all a₀ b₀ (by rw [depth,depth,depth];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagQuant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStructural
section



/-! # Reading an open, fixed formula in the decoder

The induction works for every live assignment stack that carries the
free variables in order. In the quantifier case a new stack comes from
the caller, with a new variable in its head. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
open Probe.Logic.Special
open Probe.Logic.Special.Alignment (Atomic)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a b c r t x y z X Y Z W U D σ : Fin n} {Λ : List (HF.Formula 0)}

def score (q : HF.Formula n) := 2^235 + 10000 + 20000 * depth q

theorem readAtStack (atomic : AtomicStep)
    (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (rel q (s 2) ρ) K (score (rel q (s 2) ρ)) := by
  induction q generalizing n with
  | bot =>
    rw [code] at read
    cases read with
    | pair nt nz pair label payload =>
      cases label with
      | lit tag =>
        cases payload with
        | lit zero =>
          exact (atFalse B live na nt nz tag pair zero).pad (by unfold score;omega)
  | eq i j =>
    exact (atEquality atomic B p live w i j valid na read).pad (by unfold score;omega)
  | mem i j =>
    exact (atMember atomic B p live w i j valid na read).pad (by unfold score;omega)
  | imp u v ih jh =>
    rw [rel,depth] at sm
    have vu : literal (code u) = true ∧ literal (code v) = true := by
      simpa [code,literal] using valid
    rw [code] at read
    cases read with
    | pair _ _ parent label payload =>
      cases label with
      | lit tag =>
        cases payload with
        | pair nx ny sub l r =>
          have f := ih B live w (by omega) vu.1 nx l
          have g := jh B live w (by omega) vu.2 ny r
          exact (atImp B live na nx ny tag parent sub (by omega) (by omega) f g).pad
            (by unfold score;rw [rel,depth];omega)
  | all u ih =>
    let η : Fin (_+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ ρ)
    let b := rel u (s 2).succ η
    have low : depth b ≤ 1024 := by
      rw [rel,depth,depth] at sm
      unfold b η; omega
    have lit : literal (code u) = true := by simpa [code,literal] using valid
    rw [code] at read
    cases read with
    | @pair t x _ _ _ nt nx pair label r =>
      cases label with
      | lit tag =>
        have result := atAll (p:=b) (d:=score b) B live na nt nx tag pair low (by
          intro Δ g arg ord fresh
          let F := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
          let env := Fin.succ ∘ η
          have stack : Stack Δ (F (s 2)) 0 env := by
            rw [Stack]
            exact ⟨F σ,carry g live,arg,ord,w.map g⟩
          have l : depth (rel u (F (s 2)) env) ≤ 1024 :=
            (depthRel ..).le.trans low
          have a := ih (s:=F ∘ s) (σ:=0) (ρ:=env) (B.map g) fresh stack l lit
            (Row.MP.numMap g nx) (r.map g)
          unfold b
          rw [renameRel]
          have z := depthRel u (F (s 2)) env (s 2).succ η
          exact a.pad (by unfold score;change _ + 20000 * depth (rel u (F (s 2)) env) ≤ _;omega))
        refine result.pad ?_
        unfold score b η
        rw [rel,depth,depth]
        omega

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStructural

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomDiagram
section




/-! # Reading the two operands of a fixed atomic formula in a supplied diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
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
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Hub.ClassCost
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Hub.CodeRowLogicReflMatrix
variable {op : Nat} {h w i' j' : Fin n}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse)
open GuardRewrite (Bi)
variable {ρ : Fin 6 → Fin n}

open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Hub.ClassCost
open private Equal.forwardAt from Hub.CodeRowLogicReflMatrix
open private Quantified.takeGuard Quantified.reverseAt
  from Hub.CodeComposeCut
variable {R : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem atomicReading (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Supplied Γ R ρ Λ)
    (live : Pf Γ (.mem s (ρ 2)) 8192) (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (meaning op (ρ 4) s i j)) (2^232+8192) := by
  obtain ⟨_,_,_,tag,out,_⟩ := H.code
  have truth := Gate.atomShort (D:=ρ 3) A G live H.parent hk tag out
  have sm := fit (p:=law (sat (ρ 2) (ρ 3) a s) (entry (ρ 3) a s)) (by
    simp only [law,depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide)
  have sz : depth (rename (three s a (ρ 4)) atomTest) ≤ 2000 := by
    rw [depth_rename]
    decide +kernel
  have diag := B.diagram
  have bnd := Line.diagram_depth
  unfold Line.diagramF at diag bnd
  obtain ⟨uu,rr⟩ := Quantified.takeGuard diag s live bnd
  obtain ⟨vv,tt⟩ := Quantified.takeGuard (e:=512) uu a (by rw [Line.rename_number]; exact H.parent) rr
  have f := Equal.forwardAt vv tt
  have b := Quantified.reverseAt vv tt
  rw [Line.rename_comp,SetArithmetic.three_map] at f b
  have h := meaningSize op (ρ 4) s i j
  have l := H.unfolded (Gate.baseContext A G) hk sz (h.trans (by decide))
  have r := H.enter hk (h.trans (by decide)) sz
  let P := sat (ρ 2) (ρ 3) a s
  let Q := meaning op (ρ 4) s i j
  have u := ap (extra P l) (ap (extra P f)
    (ap (extra P (truth.left sm)) (get (d:=0) List.mem_cons_self)))
  have v := ap (extra Q (truth.right sm)) (ap (extra Q b)
    (ap (extra Q r) (get (d:=0) List.mem_cons_self)))
  have u' := Recognize.close ((satDepth ..).le.trans (by decide)) (h.trans (by decide)) u
  have v' := Recognize.close (h.trans (by decide)) ((satDepth ..).le.trans (by decide)) v
  exact pad (u'.andI v' (fit (by simp only [depth_and,depth,satDepth];omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomDiagram

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomValue
section


/-! # Decoder variables have one value at the current stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open Propositional (law)
open Term (tripleMap)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i j k l a x y u v σ : Fin n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)}

theorem singleValue (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number i) 512) (code : Pf Γ (tagged 0 i k) 64)
    (given : Pf Γ (tripleF (s 4) i σ x) (2^234)) (other : Pf Γ (tripleF (s 4) i σ u) 48) :
    Pf Γ (.eq u x) (2^234+16) := by
  let P := tagged 0 i k
  let Q := tripleF (s 4) i σ x
  let T := tripleF (s 4) i σ u
  have e := Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext _ Q))
    (Force.addContext _ T)
  have h := Term.variableUnique (a:=i) (σ:=σ) (x:=x) (y:=u) (i:=0) (r:=k)
    (B.basis.map e) (B.ground.map e)
    (pad (extra T (extra Q (extra P B.terms))) (by decide))
    (pad (extra T (extra Q (extra P live))) (by decide))
    (extra T (extra Q (extra P num))) (get (.tail _ (.tail _ List.mem_cons_self))) (by decide)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have a := ap (Recognize.close (p:=T) (of_decide_eq_true rfl) (of_decide_eq_true rfl) h)
    (extra Q (extra P other))
  have b := ap (Recognize.close (p:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl) a)
    (extra P given)
  exact pad (ap (Recognize.close (p:=P) ((MP.Tag.tagSize (by decide) i k).trans (by decide))
    (of_decide_eq_true rfl) b) code) (by decide)

theorem transportRelation (E : Order.EqEnv Γ)
    (l : Pf Γ (.eq u x) (2^234+16)) (r : Pf Γ (.eq v y) (2^234+16))
    (z : Pf Γ (rel op u v) 48) : Pf Γ (rel op x y) (2^234+128) := by
  have a : Order.AtRank.Agree Strong.K Γ (two u v) (two x y) (2^234+21) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have q := Order.AtRank.congr E (rel op 0 1)
    (by rw [relSize]; decide) _ _ a (by decide)
  rw [relMap,relMap,relSize] at q
  exact pad (ap q z) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom
section


/-! # The atomic laws on the exact two stack entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open Propositional (law)
open Term (tripleMap)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_and
  from Hub.ClassCost
variable {n m op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i j k l a x y u v σ : Fin n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)}

private theorem atPair (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (H : Atomic Γ op a i j)
    (ti : Pf Γ (tagged 0 i k) 64) (tj : Pf Γ (tagged 0 j l) 64)
    (left : Pf Γ (tripleF (s 4) i σ x) (2^234))
    (right : Pf Γ (tripleF (s 4) j σ y) (2^234)) :
    Move Γ (tuple op (s 4) σ i j u v) (rel op x y) (2^234+130) := by
  intro p q
  let P := tuple op (s 4) σ i j u v
  obtain ⟨i',b,_,sm⟩ := MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) p
  obtain ⟨j',t,_⟩ := MP.parts b sm
  have N := B.map (Force.addContext Γ P)
  have eu := singleValue N (extra P live) (extra P H.left) (extra P ti) (extra P left)
    (pad i' (by decide))
  have ev := singleValue N (extra P live) (extra P H.right) (extra P tj) (extra P right) j'
  exact Recognize.close p q (transportRelation (Gate.baseContext N.basis N.ground).env eu ev t)

/-- Both terms denote variables. Their given values therefore agree
with any values chosen by the atomic clause of the diagram. -/
theorem atom (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j)
    (ti : Pf Γ (tagged 0 i k) 64) (tj : Pf Γ (tagged 0 j l) 64)
    (left : Pf Γ (tripleF (s 4) i σ x) (2^234))
    (right : Pf Γ (tripleF (s 4) j σ y) (2^234)) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel op x y)) (2^235) := by
  have eq := atomicReading B.basis B.ground B (pad live (by decide)) hk H
  let P := sat (s 2) (s 3) a σ
  let Q := rel op x y
  have sq : depth Q ≤ 2000 := (relSize ..).le.trans (by decide)
  have sp : depth P ≤ 2000 := (satDepth ..).le.trans (by decide)
  have m := meaningSize op (s 4) σ i j
  have sm := fit (p:=law P (meaning op (s 4) σ i j)) (by simp only [law,depth_and,depth];omega)
  have fwd : Move Γ (meaning op (s 4) σ i j) (rel op x y) (2^234+130+54+54) := by
    refine Move.eliminate (Move.eliminate ?_)
    have fresh {m} (D : List (HF.Formula m)) :
        Force.extend Fin.succ D (D.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
    have e := Force.comp (fresh Γ) (fresh _)
    have L := carry e left
    have R := carry e right
    rw [tripleMap] at L R
    rw [relMap,relMap]
    have ii := MP.Tag.mapTag e ti
    have jj := MP.Tag.mapTag e tj
    exact atPair (u:=1) (v:=0) (B.map e) (carry e live) (H.map e)
      ii jj L R
  have new : Build (Q :: Γ) (meaning op (s 4) σ i j) Strong.K (2^234+72) := by
    apply Build.two x y
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done (extra Q left)).and ((done (extra Q right)).and (done
      (get (Γ:=Q::Γ) (p:=Q) (d:=0) List.mem_cons_self)))
  have lr := ap (extra P (fwd (m.trans (by decide)) sq)) (ap (extra P (eq.left sm))
    (get (d:=0) List.mem_cons_self))
  have rl := ap (extra Q (eq.right sm)) (new (fit (m.trans (by decide))))
  exact pad ((Recognize.close sp sq lr).andI (Recognize.close sq sp rl)
    (fit (by
      simp only [P,Q,depth_and,depth,satDepth,relSize]; decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedOpen
section



/-! # Fixed-code graph inversion without four placeholder registers

A closed literal tree never reads a metavariable. Redirecting every
unused register to the conclusion therefore preserves the expression
bounds and the graphs at every pair. This allows reuse of the ordinary
pattern reader with the conclusion in each placeholder slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval (Arg E)
open MatrixEval.Limited (graph wks bound)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open Strong (Pf pad extra get)
open Probe.Logic (stage expr valid cost Read Args)
open Probe.Unread (Output)
open Row.MP.Witness.Reach (Base)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.matchesCode
  from Hub.SubstReject
open MatrixEval.RejectPath.TheoryCode (matchesCode)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {f : Fin 17 → Fin n} {L Z l D M c : Fin n} {t : Pattern}

private def values (t : Pattern) :=
  t.read (E.lit 0) (.lit 0) (.lit 0) (.lit 0)

private theorem admissible (ok : literal t = true) : valid t = true := by
  induction t with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    rw [valid,ih ok.1,jh ok.2]; rfl
  | lit => exact ok
  | _ => cases ok

private theorem sameBound (ok : literal t = true) (ρ τ : Nat → Arg B) :
    bound ρ (values t) = bound τ (expr t) := by
  induction t with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    change bound ρ (.bin .pair (values a) (values b)) = bound τ (.bin .pair (expr a) (expr b))
    rw [bound,bound,ih ok.1,jh ok.2]
  | lit => rfl
  | _ => cases ok

private theorem sameGraph (ok : literal t = true) (ρ τ : Nat → Arg B) (z : Arg B) :
    graph ρ z (values t) = graph τ z (expr t) := by
  induction t generalizing B with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    change graph ρ z (.bin .pair (values a) (values b)) =
      graph τ z (.bin .pair (expr a) (expr b))
    rw [graph,graph,sameBound ok.1 ρ τ,sameBound ok.2 (wks ρ) (wks τ),
      ih ok.1 (wks ρ) (wks τ),jh ok.2 (wks (wks ρ)) (wks (wks τ))]
  | lit => rfl
  | _ => cases ok

theorem openFixed (p : HF.Formula 0) (good : safe p) (A : Base Γ)
    (na : Pf Γ (number (f 10)) 0)
    (a : Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c)
      (matchesCode (WholenessProof.pureSentence p))) 0)
    (size : depth (stage.view (Probe.Logic.slots f L Z l D M c)
      (matchesCode (WholenessProof.pureSentence p))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      Read Δ (g (f 10)) (g (f 10)) (g (f 10)) (g (f 10)) (pattern p) (g (f 10)) →
      Pf Δ .bot d) :
    Pf Γ .bot (d+2^226*127000+2^230) := by
  obtain ⟨ok,comp,lim⟩ := good
  let F := Probe.Logic.slots f L Z l D M c
  refine Probe.Calc.readTest (s:=stage) (f:=F) (G:=f 10) (a:=values (pattern p))
    A 10 .here rfl rfl a size le_rfl ?_
  intro m Δ g e x z eq out small
  let R := fun _ : Nat => wks stage.reg 10
  let U : Fin 13 → Fin m := Fin.cases x (g ∘ F)
  let S := stage.slots.bind
  let ρ := wks stage.reg
  have nr := Row.MP.numMap e na
  have ar : Args Δ S U R (g (f 10)) (g (f 10)) (g (f 10)) (g (f 10)) :=
    ⟨⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,
      nr,nr,nr,nr⟩
  rw [sameGraph ok (wks ρ) (wks R)] at out small
  refine pad (Probe.Logic.decode (pattern p) (admissible ok) (r:=z) (a:=g (f 10))
    (d:=d) (A.map e) ar nr (pad eq (by decide)) out small ?_) (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ lim) d)
  intro k Θ h j u _ _ parse atRoot
  have link := atRoot comp
  subst u
  exact body (Force.comp e j) parse

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedSelect
section




/-! # The closed-axiom selector

Use the eight literal comparisons in the actual selector, discharging
the empty final alternative by impossibility of less than zero. Every
selected pattern is read at the address of the line's conclusion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval (P)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get extra ap carry)
open Probe.Logic (stage Read)
open Row.MP (sat)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.matchesCode
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.anyCore
  from Hub.SubstReject
open MatrixEval.RejectPath.TheoryCode (matchesCode anyCore)
open private Line.rename_and from Hub.ClassCost
variable {n d e : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)} {p q : P}

def Available (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}, Supplied Γ G s Λ →
    Pf Γ (rename (fun _ => s 2) rankF) 512

/-- A closed-code truth lemma at a live assignment. -/
def Interpretation (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {a σ : Fin n},
    Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 → Pf Γ (number a) 0 →
    ∀ p : HF.Formula 0, safe p → depth (closedAt p) ≤ 1024 →
    Pf Γ (rename (fun _ => s 2) (closedAt p)) 1000 →
    Read Γ a a a a (pattern p) a → Pf Γ (sat (s 2) (s 3) a σ) (2^237)

private theorem member {u : HF.Formula 1} (ps : List (HF.Formula 1)) (i : u ∈ ps)
    (small : depth (ps.foldr andF collectionF) ≤ 1024)
    (ρ : Fin 1 → Fin n) (h : Pf Γ (rename ρ (ps.foldr andF collectionF)) d) :
    depth u ≤ 1024 ∧ Pf Γ (rename ρ u) (d+24*ps.length) := by
  induction ps generalizing d with
  | nil => cases i
  | cons p ps ih =>
    have k : price (rename ρ ((p :: ps).foldr andF collectionF)) ≤ Strong.K := by
      rw [price,depth_rename,Strong.K]
      omega
    rw [List.foldr_cons,Line.rename_and] at h k
    rw [List.foldr_cons,depth_and] at small
    rw [List.length_cons]
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨by omega,pad (h.left k) (by omega)⟩
    obtain ⟨dep,r⟩ := ih i (by omega) (h.right k)
    exact ⟨dep,pad r (by omega)⟩

private def RulesOut (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : P) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ (number (f 10)) 0 → Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0 →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) p) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) p) ≤ 2^245 → Pf Γ .bot d

private theorem split (x : RulesOut G Λ p d) (y : RulesOut G Λ q e) :
    RulesOut G Λ (.either p q) (max d e + 10) := by
  intro n Γ s f σ L Z l D M c A live num no t z
  let r := Probe.Logic.slots f L Z l D M c
  let a := stage.view r p
  let b := stage.view r q
  change Pf Γ (orF a b) 0 at t
  change depth (orF a b) ≤ _ at z
  rw [DecoderLookup.orDepth] at z
  have branch {u : P} {j : Nat} (h : RulesOut G Λ u j) (depthU : depth (stage.view r u) ≤ 2^245) :
      Pf Γ ((stage.view r u).imp .bot) (j+2) := by
    let w := stage.view r u
    have now := h (f:=f) (σ:=σ) (s:=s) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      (A.map (Force.addContext Γ w)) (extra w live) (extra w num) (extra w no)
      (get List.mem_cons_self) depthU
    apply now.impI.enlarge _ le_rfl
    simp only [price,depth,Strong.K,w]
    omega
  exact pad (ap (branch y (by change depth b ≤ _; omega))
    (ap t (branch x (by change depth a ≤ _; omega)))) (by omega)

private abbrev scanCost := 2^237 + 1000 + 2^226*127000 + 2^230

private theorem selected (k : Available G Λ) (work : Interpretation G Λ)
    (p : HF.Formula 0) (small : safe p) (i : closedAt p ∈ fixedLaws) :
    RulesOut G Λ (matchesCode (WholenessProof.pureSentence p)) scanCost := by
  intro n Γ s f σ L Z l D M c A live num no t size
  refine openFixed (f:=f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
    (d:=2^237+1000) p small A.basis num t size ?_
  intro m Δ g h r
  obtain ⟨low,truth⟩ := member fixedLaws i rankDepth _ (k (A.map h))
  have result := work (A.map h) (carry h live) (Row.MP.numMap h num) p small low
    (pad truth (by decide)) r
  have neg := carry h no
  rw [rename,Row.MP.satMap,rename] at neg
  exact pad (ap neg result) (by decide)

private theorem coreList (k : Available G Λ) (work : Interpretation G Λ)
    (xs : List PureZFCore.Axiom) (incl : ∀ x ∈ xs, x ∈ core) :
    RulesOut G Λ (anyCore xs) (scanCost + 10*xs.length) := by
  induction xs with
  | nil =>
    intro n Γ s f σ L Z l D M c A _ _ _ t sm
    exact pad (Probe.Logic.emptyCase (s:=stage) (f:=Probe.Logic.slots f L Z l D M c)
      A.basis t sm) (by decide)
  | cons a xs ih =>
    have i := incl a List.mem_cons_self
    have mem : closedAt (PureZFCore.sentence a) ∈ fixedLaws :=
      .tail _ (.tail _ (List.mem_map_of_mem (f:=fun a => closedAt (PureZFCore.sentence a)) i))
    have v : RulesOut G Λ _ _ := split (selected k work _ (coreSafe a) mem)
      (ih (fun x j => incl x (.tail _ j)))
    rw [anyCore,List.length_cons]
    intro n Γ s f σ L Z l D M c A live num no t small
    exact pad (v (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      A live num no t small) (by omega)

theorem fixedRead (k : Available G Λ) (work : Interpretation G Λ) : FixedRead G Λ := by
  have choice : RulesOut G Λ _ _ := selected k work _ choiceSafe (.tail _ List.mem_cons_self)
  have huge : RulesOut G Λ _ _ := selected k work _ hugeSafe List.mem_cons_self
  have h : RulesOut G Λ _ _ := split (coreList k work core (fun _ i => i)) (split choice huge)
  intro n Γ s f σ L Z l D M c A live _ parts t sz
  let N := (sat (s 2) (s 3) (f 10) σ).imp .bot
  let w := number (f 10)
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) w)
  have b := h (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c) (A.map e)
    (extra w (extra N live)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra w (extra N t)) sz
  have u : Pf Γ w 48 := parts.right.enlarge (by decide) le_rfl
  apply (b.inlineProof (extra N u)).impI.classical.enlarge _ (by decide)
  simp only [N,price,depth,Strong.K,Row.MP.satDepth]
  decide

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClose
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

open private onActive from Hub.CodeRowFlagLow
private theorem exportLaw {a b c : HF.Formula (n+3)}
    (t : Pf (a :: b :: GuardRewrite.lift (GuardRewrite.lift (GuardRewrite.lift Γ))) c (2^244+1000))
    (sm : depth (.all (.all (.all (.imp b (.imp a c))))) ≤ 900) :
    Pf Γ (.all (.all (.all (.imp b (.imp a c))))) stageCost := by
  apply t.impI.impI.allI.allI.allI.enlarge _ (by decide)
  simp only [price, depth, Strong.K] at sm ⊢
  omega

private theorem byCases {Λ : List (HF.Formula 0)} (B : Supplied Γ G s Λ) (work : ReadAt G Λ) :
    Pf Γ (rename (two (s 2) (s 3)) Line.theoryF) stageCost := by
  let f : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  have ext : Force.extend f Γ (tagScope Γ (s 3)) := by
    intro p hp
    unfold f
    rw [← Line.rename_comp,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hp))))
  have u : depth (rename (two (s 2) (s 3)) Line.theoryF) ≤ 900 :=
    (depth_rename ..).le.trans Line.theory_depth
  rw [tagShape] at u ⊢
  refine exportLaw ?_ u
  exact onActive (i:=2) (y:=1) (σ:=0) work (B.map ext)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))

open private HistoryAgreement.inputsToHistory from Hub.CodeRowLogicSpecialDiv

theorem finish {Λ : List (HF.Formula 0)} {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ p ∈ Λ, closedAtInput p ∈ Ω)
    (small : depth G ≤ 2^245) (work : ReadAt G Λ) :
    Pf (history (background Ω) G) (rename (two 0 1) Line.theoryF) stageCost :=
  by
  refine byCases (s:=slots) ⟨book inc small,?_⟩ work
  intro p hp
  apply DecoderArithmetic.Values.closedMap (HistoryAgreement.inputsToHistory (background Ω) G)
  exact List.mem_append_right _ (laws p hp)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTester
section


/-! # Using a saved test on a decoded line

Open the five witnesses at the caller's actual table code. The proof
of the local failure may then use the seven bounds and the complete
decoded line at height zero. All those hypotheses are discharged
together, so their cost is paid once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Probe Probe.TestLaw
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Hub.ClassCost

open Prepared (telescope shiftSlots telescopeDepth)
open MatrixEval (P)
open GraphKit (depth depth_and)
open private Line.rename_ex Line.rename_and from Hub.ClassCost

variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

open private Row.Rejection.Probe.TestLaw.split from Hub.CodeRowReportRequest

private theorem read (loc : Trail.Local p) (hf : LineAt Γ f)
    (a₀ : Pf Γ (fields p f z L Z l D M) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+512) := by
  have s0 := fieldsDepth (f:=f) (z:=z) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) loc
  unfold fields at s0 a₀
  obtain ⟨v1,a1,s1⟩ := Row.Rejection.Probe.TestLaw.split a₀ s0
  obtain ⟨v2,a2,s2⟩ := Row.Rejection.Probe.TestLaw.split a1 s1
  obtain ⟨v3,a3,s3⟩ := Row.Rejection.Probe.TestLaw.split a2 s2
  obtain ⟨v4,a4,s4⟩ := Row.Rejection.Probe.TestLaw.split a3 s3
  obtain ⟨v5,a5,s5⟩ := Row.Rejection.Probe.TestLaw.split a4 s4
  obtain ⟨v6,a6,s6⟩ := Row.Rejection.Probe.TestLaw.split a5 s5
  obtain ⟨v7,a7,s7⟩ := Row.Rejection.Probe.TestLaw.split a6 s6
  let N := (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot
  let rows : List (HF.Formula n) := [number L, .mem (f 12) L, .mem (f 11) L,
    .mem (f 6) L, .mem (f 5) L, .mem (f 4) L, .mem z L, N]
  let Δ := rows ++ Γ
  have row (j : Fin 8) : AddSeed.Pf Δ (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left _ (List.get_mem rows j))
  have h : Force.extend id Γ Δ :=
    fun _ i => List.mem_append_right _ (Force.sameContext Γ _ i)
  have no : Pf Δ N 0 := get (List.mem_append_left _ (List.get_mem rows (7 : Fin 8)))
  have b := fail h L Z l D M ⟨row 0,row 1,row 2,row 3,row 4,row 5⟩ (hf.map h) (row 6)
  refine pad ((ap no b).supplyAll (e:=288) le_rfl ?_) (by omega)
  intro u i
  rcases List.mem_append.mp i with hr|hr
  · clear i
    revert u
    simp only [rows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨pad v1 (by decide),
      pad v2 (by decide),
      pad v3 (by decide),
      pad v4 (by decide),
      pad v5 (by decide),
      pad v6 (by decide),
      pad v7 (by decide),pad a7 (by decide)⟩
  exact get hr

private theorem useAt (loc : Trail.Local p) (hf : LineAt Γ f)
    (a : Pf Γ (law p f) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+4096) := by
  have s : price (law p f) ≤ Strong.K := by
    have := lawDepth (f:=f) loc
    unfold price Strong.K
    omega
  have u := (a.allE z).enlarge (max_le le_rfl s) le_rfl
  rw [rename,Line.rename_number,statementMap] at u
  have h : Pf Γ (statement p f z) 3 := ap u (nz.enlarge (by decide) le_rfl)
  have sm : price (statement p f z)+64 ≤ Strong.K := by
    have := statementDepth (f:=f) (z:=z) loc
    unfold price Strong.K
    omega
  let g := shiftSlots n 5
  let W := fields p (g ∘ f) (g z) 4 3 2 1 0
  have e : Force.extend g Γ (W :: Γ.map (rename g)) := fun _ i => .tail _ (List.mem_map_of_mem i)
  refine pad (Prepared.openBlock (v:=.bot) (m:=5) (u:=W) (e:=d+512) h ?_ sm
    (of_decide_eq_true rfl)) (by omega)
  refine read (f:=g ∘ f) (z:=g z) (L:=4) (Z:=3) (l:=2) (D:=1) (M:=0) loc
    (hf.map e) (get List.mem_cons_self) ?_
  intro k Θ σ j
  exact fail (Force.comp e j)

theorem tester (loc : Trail.Local p) (hf : LineAt Γ f)
    (a : Pf Γ (law p f) 0) : Tester p Γ f := by
  constructor
  intro m Δ g z d e nz fail
  have b := carry e a
  rw [lawMap] at b
  exact useAt loc (hf.map e) b nz fail

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTester

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClassify
section




/-! # A common limit for the fixed axiom and schema tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad carry get ap extra)
open Trail (Fits Stage)
open Probe.Logic (stage)
open Row.MP (sat)
open Row.MP.Witness.Mismatch (short)
open private Line.rename_number Line.rename_num from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {σ z L Z l D M c : Fin n} {Λ : List (HF.Formula 0)}



private theorem atHeader (fixed : FixedRead G Λ) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineAt Γ f) (tag : Pf Γ (numeralF (f 5) 27) 0)
    (num : AddSeed.Pf Γ (number (f 10)) 0) (line : Pf Γ (pairAt head (f 11) (f 10)) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (table : Counter Γ f z) (under : AddSeed.Pf Γ (.mem z L) 0) :
    Pf Γ (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))
      (2^243+2^239) := by
  let U := andF (number 0) (pairF 0 (f 10).succ (f 6).succ)
  let Θ := U :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ U
  have w : AddSeed.Pf Θ U 0 := AddSeed.get List.mem_cons_self
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,Row.MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Probe.Parts Θ 0 (f 10).succ (f 6).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.pad (DecoderArithmetic.Values.num e num) (by decide),
      AddSeed.pad (w.right sm) (by decide)⟩
  have t := carry e tag
  rw [Line.rename_num] at t
  have neg := carry e no
  rw [rename,Row.MP.satMap,rename] at neg
  have absent := table e L.succ Z.succ l.succ D.succ M.succ 0 (b.map e) a
    (DecoderArithmetic.Values.carry e under)
  have wrong := miss (f:=Fin.succ ∘ f) (s:=Fin.succ ∘ s) (σ:=σ.succ)
    (L:=L.succ) (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) (c:=0)
    fixed (A.map e) (b.map e) a (carry e live) neg absent
  have denied : Pf Θ (rename Fin.succ
      (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))) (2^243+1000) := by
    rw [Probe.badMap]
    exact pad (report (f:=Fin.succ ∘ f) (L:=L.succ) (Z:=Z.succ)
      (l:=l.succ) (D:=D.succ) (M:=M.succ) (c:=0)
      (A.basis.map e) (b.map e) (r.map e) a t wrong) (by decide)
  have hd := readHeader A.basis r line
  exact pad (hd.exE (p:=U) (q:=Probe.bad TheoryCode.bad L Z (f 12) l D M
     (f 11) (f 6) (f 5) (f 4)) denied
    (Strong.room ((short ..).trans (by decide))) (Probe.localPrice fits ..)) (by decide)

theorem Counter.map (v : Counter Γ f z) (e : Force.extend g Γ Δ) :
    Counter Δ (g ∘ f) (g z) :=
  fun u => v (Force.comp e u)

private theorem deny (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) (A : Supplied Γ G s Λ)
    (tag : Pf Γ (numeralF (f 5) 27) 0)
    (num : AddSeed.Pf Γ (number (f 10)) 0) (line : Pf Γ (pairAt head (f 11) (f 10)) 0)
    (live : Pf Γ (.mem σ (s 2)) 0) (test : Probe.Tester TheoryCode.bad Γ f)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0) :
    Pf Γ .bot (2^243+2^241) := by
  refine scheme (f:=f) A num live no ?_
  intro m Δ g e z nz q
  refine pad (test.run (d:=2^243+2^239) e nz ?_) (by decide)
  intro w Θ h i L Z l D M b p t
  have k := Force.comp e i
  have tagged := carry k tag
  rw [Line.rename_num] at tagged
  have row := carry k line
  rw [Children.renamePairAt] at row
  have neg := carry k no
  rw [rename,Row.MP.satMap,rename] at neg
  have mn := DecoderArithmetic.Values.num k num
  exact atHeader (f:=h ∘ g ∘ f) (s:=h ∘ g ∘ s) (σ:=h (g σ))
    (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M)
    fixed (A.map k) b p tagged mn row
    (carry k live) neg (q.map i) t

theorem classify (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) : ReadAt G Λ := by
  intro n Γ s i y σ v h k z A r tag num live line law
  let f := registers (s 1) (s 5) v i y σ h k z
  let N := (sat (s 2) (s 3) y σ).imp .bot
  have test := tester (f:=f) fits r law
  have e := Force.addContext Γ N
  have out := deny (f:=f) (s:=s) (σ:=σ) fixed scheme (A.map e) (extra N tag)
    (AddSeed.extra N num) (extra N line) (extra N live) (test.map e) (get List.mem_cons_self)
  apply out.impI.classical.enlarge
  · simp only [N,price,depth,Strong.K,Row.MP.satDepth]; decide
  · decide

theorem discharge {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ p ∈ Λ, closedAtInput p ∈ Ω)
    (small : depth G ≤ 2^245) (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  finish inc laws small (classify fixed scheme)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClassify

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret
section





/-! # Uniform truth of the fixed axioms

Read a closed axiom at any live stack, whose relevant prefix in this
case is empty. One bound works for all eight patterns, including
Choice and the unbounded superhuge axiom. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
open Probe.Logic.Special
open Probe.Logic.Special.Alignment (Atomic)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a b c r t x y z X Y Z W U D σ : Fin n} {Λ : List (HF.Formula 0)}

private theorem short (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel q (s 2) ρ)) (2^236) := by
  have atomic : AtomicStep := fun b l hk a x y u v => atom b l hk a x y u v
  have r := readAtStack atomic B p live w q sm valid na read
  exact pad (fromBi r (by rw [satDepth];decide) (by omega)) (by unfold score; omega)

theorem semantic (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel q (s 2) ρ)) (2^237) := by
  exact pad (short B p live w q sm valid na read) (by decide)

theorem interpretation (p : adjoinF ∈ Λ) : Interpretation G Λ := by
  intro n Γ s a σ B live num q safe sm truth read
  obtain ⟨ok,_,_⟩ := safe
  rw [patternCode] at read ok
  have small : depth (rel q (s 2) Fin.elim0) ≤ 1024 :=
    (depthRel q (s 2) Fin.elim0 (0 : Fin 1) (Fin.succ : Fin 0 → Fin 1)).le.trans sm
  have valid := short (ρ:=Fin.elim0) B p live (by trivial) q small ok num read
  have v : Pf Γ (rel q (s 2) Fin.elim0) 1000 := by
    unfold closedAt at truth
    rw [renameRel] at truth
    rw [show (fun _ : Fin 1 => s 2) ∘ (Fin.succ : Fin 0 → Fin 1) = Fin.elim0 from funext (fun i => i.elim0)] at truth
    exact truth
  have t := toBi valid (by rw [satDepth];decide) (by omega)
  exact pad (t.symm.use v (fit (by rw [depth,satDepth];omega))) (by decide)

theorem fixed (k : Available G Λ) (p : adjoinF ∈ Λ) :
    FixedRead G Λ :=
  fixedRead k (interpretation p)

theorem atRank : Available rankF Λ := by
  intro n Γ s B
  exact pad B.rank (by decide)

open private Line.rename_and from Hub.ClassCost

theorem atConjunction {extra : HF.Formula 1} (sm : depth extra ≤ 2^245) :
    Available (andF rankF extra) Λ := by
  intro n Γ s B
  have v := B.rank
  have m : price (rename (fun _ => s 2) (andF rankF extra)) ≤ K := by
    have := rankDepth
    rw [price,depth_rename,depth_and,K]
    omega
  rw [Line.rename_and] at v m
  exact pad (v.left m) (by decide)

/-- Exact tag obligation, with only the schema tests and the choice of
the rank remaining. -/
theorem theory {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ u ∈ Λ, closedAtInput u ∈ Ω) (small : depth G ≤ 2^245)
    (k : Available G Λ) (p : adjoinF ∈ Λ)
    (scheme : SchemeRead G Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  discharge inc laws small (fixed k p) scheme

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret
