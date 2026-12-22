import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicMissingIndex
import Hub.CodeRowLogicSpecialKind
import Hub.CodeSiteTagSchemeIntro
import Hub.SubstReject
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowShiftRead
import Hub.CodeRowLogicVacuous
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowReportRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReadEntry
section




/-! # Recovering the semantic field from a successful scan

Choose the label, the three arithmetic address pairs and the modulus
under a temporary denial of the field. Every extension transports
the coordinates of the scan together with this denial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open MatrixEval (E)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Logic.Special.Counter (Coordinate chooseLabel locate)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j : Nat} {Γ : List (HF.Formula n)}
  {f : Fin m → Fin n} {x y z a w v U T D M l c : Fin n}
  {α β γ : E} {st : Trail.Stage B m}

theorem shiftCoord {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (src : Coordinate Γ st f α z) (e : Force.extend g Γ Δ) :
    Coordinate Δ st (g ∘ f) α (g z) := by
  constructor
  · intro _ _ _ i A C _ u h b y keep p s
    exact src.here (Force.comp e i) A u h b y
      (fun k => keep ((show Flag.Register st f _ _ from k).map g)) p s
  · intro _ _ _ i y
    exact src.under (Force.comp e i) y

theorem read (A : Base Γ) (data : Compressed Γ U T D a w l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0) (hj : j ≤ 4)
    (rl : Flag.Register st f 2 l) (rc : Flag.Register st f 3 c) (rm : Flag.Register st f 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (nm : AddSeed.Pf Γ (number M) 512) (nz : AddSeed.Pf Γ (number z) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (src : Pf Γ (st.view f (MatrixEval.Table.row j α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row j α β γ)) ≤ 2^245) :
    Pf Γ (field j U T D a w z x y) (2^232+30000) := by
  let R := field j U T D a w z x y
  let P := R.imp .bot
  let i := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^232+1+15200+1500*j+1000) := by
    refine chooseLabel (j:=j) (Q:=.bot) (d:=2^232+1+15200) (A.map i) (by omega)
      (of_decide_eq_true rfl) ?_
    intro m Δ g e o no tag
    have t := Force.comp i e
    refine locate (d:=2^232+1) (A.map t) (DecoderArithmetic.Values.num t nm)
      (AddSeed.pad no (by decide)) (AddSeed.pad tag (by decide)) (DecoderArithmetic.Values.num t nz)
      (DecoderArithmetic.Values.num t nx) (DecoderArithmetic.Values.num t ny) ?_
    intro r Θ h b index d' y' s u B addr md
    have k := Force.comp e b
    have q := Force.comp i k
    have p := carry q src
    rw [Trail.Stage.view,Line.rename_comp] at p
    have hit := readEntry (st:=st) (f:=(h ∘ g) ∘ f) (A.map q) (data.map q)
      (DecoderArithmetic.Values.succMap q sc) hj addr md (rl.map _) (rc.map _) (rm.map _)
      (shiftCoord dz q) (shiftCoord aa q) (shiftCoord bb q) p
      (by rw [Trail.Stage.view,depth_rename] at sm ⊢; exact sm)
    have no := carry k (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P R at no
    rw [rename,fieldMap,rename] at no
    exact ap no hit
  have sz : depth R ≤ 196 := fieldBound ..
  change Pf Γ R _
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [P,price,Strong.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReadEntry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBuild
section




/-! # The compressed comparison table for free substitution

Separate the semantic rows at the chosen length. The arithmetic product
for the resulting subset supplies the data bits. Its successor is the
value stored in the scanner's register. The bound used by the tester
is a maximum of the four numbers actually passed to the scanner.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad carry get room)
open DecoderArithmetic
open DecoderArithmetic.Values (num)
open Row.Unary.Subst.Finite (Compressed code codeSize)
open Logic (Paid)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {N W x : Fin n}
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_pair from Hub.ClassCost

theorem withCompressed (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Logic.Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Logic.Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF code) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D : Fin n) (pr : AddSeed.Pf Γ (pairF N W x) 0)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Compressed Δ (f U) (f T) (f D) (f N) (f W) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let σ := Source.Forcing.Decoder.four U T D x
  let P := Strong.law code l.succ 0 (Fin.succ ∘ σ)
  let Θ := P :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ P
  have small := codeSize.trans (show 210 ≤ 1000 by decide)
  have y := Strong.separate pay₃ small l σ
  have result : Pf Θ (rename Fin.succ q) (max d (2^232+2^230)+10000) := by
    refine Logic.Finite.build (d:=d) (A.map j) (G.map j) (Values.closedMap j pay₁)
      (Values.closedMap j pay₂) (Values.num j nl) 0 (by rw [depth_rename];exact sq) ?_
    intro m Δ g e M v nm nv s
    have t := carry e (get (Γ:=Θ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P σ at t
    rw [Strong.renameLaw,
       Source.Forcing.Decoder.four_map,Source.Forcing.Decoder.four_map] at t
    rw [Line.rename_comp]
    have pr' := Values.carry (Force.comp j e) pr
    rw [Line.rename_pair] at pr'
    exact body (Force.comp j e) M v nm nv ⟨g x.succ,g 0,pr',t,s⟩
  exact pad (y.exE (p:=P) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem build (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D : Fin n) (pr : AddSeed.Pf Γ (pairF N W x) 0) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v c, Packet Δ s (g r) (g l) c M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
      Compressed Δ (g U) (g T) (g D) (g N) (g W) (g l) M v → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  have test : code ∈ additional := by simp [additional]
  refine withCompressed (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ test) (AddSeed.pad nl (by decide)) T D pr sz ?_
  intro m Δ f e M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map e) nv sz' ?_
  intro k Θ g i c nc sc
  have j := Force.comp e i
  refine Logic.Special.Counter.withPacket (A.map j) (num j nr) (num j nl) nc (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have v' := Force.comp j h
  have sc' := DecoderArithmetic.Values.carry h sc
  rw [renameId] at sc'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have z := use v' s (g M) (g v) c
    ⟨packet.index,packet.radius,packet.length,packet.value,packet.modulus⟩ nm nv'
    (num h nc) sc' ((H.map i).map h)
  rw [Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectSub
section



/-! # Selecting a free-substitution node

The vector occupies the first field of the payload. The premise and
its header are read from the second field using the same registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open MatrixEval (P)
open MatrixEval.RejectPath.Unary (selectTest)
open Trail (Fits Stage)
open Calc (Tree)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e : Fin n}

private def generalize : P :=
  match selectTest with
  | .either g _ => g
  | q => q

private def weaken : P :=
  match selectTest with
  | .either _ (.either w _) => w
  | q => q

theorem select31 (A : Base Γ)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nu : Pf Γ (number u) 0)
    (tag : Strong.Pf Γ (numeralF k 31) 0)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have hd : Tree Γ stage.slots f stage.reg (.bin .pair (.var 9) (.var 21)) h 1 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (pad header.left (by decide)))
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (pad header.right (by decide)))
  have ch : Tree Γ stage.slots f stage.reg
      (.bin .pair (.var 12) (.bin .pair (.bin .pair (.var 10) (.var 13)) (.var 23))) u 3 :=
    .node (pad nu (by decide)) outer.eq
      (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ (pad outer.left (by decide)))
      (.node (pad outer.right (by decide)) child.eq
        (.node (pad child.left (by decide)) payload.eq
          (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (pad payload.left (by decide)))
          (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (pad payload.right (by decide))))
        (.reg ⟨.here,rfl,rfl⟩ (pad child.right (by decide))))
  have hp := Tree.checkVar (t:=stage) (f:=f) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
    (pad nh (by decide)) hd (by decide)
  have cp := Tree.checkVar (t:=stage) (f:=f) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    (pad nu (by decide)) ch (by decide)
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 31))) (2^230) :=
    tagLiteral A 31 (by decide) nk tag
  exact (Stage.right generalize (Stage.right weaken (Stage.both kt (Stage.both hp cp)))).pad
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectSub

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySendSub
section



/-! # Testing substitution at the search limit

Each field of the substitution line lies below the limit chosen by the scanner.
The auxiliary register is unused at tag 31, so the vector can fill both slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits)
open AddSeed (pad)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y r b e w w' : Fin n}

theorem limits31 (A : Base Γ) (lim : Bounded Γ L X i h k u)
    (line : LineData Γ X w w' i h k u)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e) :
    Limits Γ L c d v x y v r := by
  have hd := header.below A lim.nl (pad line.head (by decide)) lim.head
  have ot := outer.below A lim.nl (pad line.payload (by decide)) lim.payload
  have ch := child.below A lim.nl outer.right ot.2
  have pl := payload.below A lim.nl child.left ch.1
  have vec := smallOf A lim.nl outer.left ot.1 (by decide)
  exact ⟨smallOf A lim.nl header.left hd.1 (by decide),
    smallOf A lim.nl payload.left pl.1 (by decide), vec,
    smallOf A lim.nl payload.right pl.2 (by decide),
    smallOf A lim.nl header.right hd.2 (by decide), vec,
    smallOf A lim.nl child.right ch.2 (by decide)⟩

theorem send31 (A : Base Γ) (lim : Bounded Γ L X i h k u)
    (line : LineData Γ X w w' i h k u)
    (tag : Strong.Pf Γ (numeralF k 31) 0)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e)
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y v r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Strong.Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  send (limits31 A lim line header outer child payload)
    (select31 A line.head line.label line.payload tag header outer child payload) miss

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySendSub

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterSub
section



/-! # The substitution test at the decoder's actual vector and premise

First obtain the conclusion arity from the line's header. The caller can then
choose a table code using that arity. The rejection test later supplies a
limit exceeding the table code and all the fields of the line.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (seeded decoderHeader rootNum lookupBase additional)
open Row.Rejection.Probe (Tester Parts Bounded)
open Row.Rejection.Probe.One (slots stage send31)
open Rejection.Probe.Logic (Paid)
open SetArithmetic (rename)
open Strong (Pf get carry pad)
open GraphKit (depth_and)
open private Line.rename_num from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c s : Fin n} {g : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c : Fin n) : Prop where
  ctx : Force.extend f hypotheses Γ
  check : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ loc)
  tag : Pf Γ (numeralF (f (loc 5)) 31) 0
  header : Parts Γ c (f (loc 10)) (f (loc 6))

theorem Data.map (t : Data Γ f c) (e : Force.extend g Γ Δ) : Data Δ (g ∘ f) (g c) := by
  have a := carry e t.tag
  rw [Line.rename_num] at a
  exact ⟨Force.comp t.ctx e,t.check.map e,a,t.header.map e⟩

theorem Data.parts (t : Data Γ f c) :
    Parts Γ (f 5) (f 4) (f (loc 4)) ∧ Parts Γ (f 3) (f 2) (f 4) ∧ Parts Γ (f 1) (f 0) (f 3) := by
  have u := Force.addContext (opened substitution 0) (atAll loc 0)
  have e := Force.comp u t.ctx
  have k := Force.comp (into (fork substitution 0) 1) e
  have i := Force.comp (into substitution 0) k
  exact ⟨(Parts.atFork (initial 0) 4).map i,(Parts.atFork substitution 0).map k,
    (Parts.atFork (fork substitution 0) 1).map e⟩

/-- The bounded table test which remains after the syntax has been decoded.
The vector is slot 5, the premise arity and body are slots 1 and 0. -/
def Missing (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Data Δ (g ∘ f) (g c) → ∀ L Z l D M,
    Bounded Δ L (g (f (loc 12))) (g (f (loc 11))) (g (f (loc 6)))
      (g (f (loc 5))) (g (f (loc 4))) →
    AddSeed.Pf Δ (.mem (g s) L) 0 →
    Rejection.Trail.Fits Δ (stage.view (slots L Z (g (f (loc 12))) l D M
      (g (f (loc 11))) (g (f (loc 6))) (g (f (loc 5))) (g (f (loc 4)))
      (g c) (g (f 1)) (g (f 5)) (g (f 0)) (g (f (loc 10))) (g (f 5)) (g (f 2)))
      MatrixEval.RejectPath.Unary.missing) (2^238)

theorem refute31 (t : Data Γ f c) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : Missing Γ f c s) : Pf Γ .bot (2^239+4096) := by
  refine t.check.refute ns ?_
  intro m Δ g e L Z l D M lim line bound
  have w := t.map e
  obtain ⟨outer,child,payload⟩ := w.parts
  exact send31 (lookupBase.map (Force.comp toRow w.ctx)) lim line w.tag w.header outer child
    payload (miss e w L Z l D M lim bound)

/-- The arity is an input to the assignment and countertable construction. -/
theorem atHeader (use : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 23 → Fin n}
    {c : Fin n}, Data Γ f c → Paid Γ additional →
      Pf Γ (reassign (f (loc (site 2))) (f (loc (site 3))) (f (loc 8))
        (f 0) (f (loc 10)) (f (loc 9))) (2^240)) : Rows := by
  intro Δ e i paid test label
  let U := andF (number 0) (pairF 0 (loc 10).succ (loc 6).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (loc 10).succ
  have k := Strong.bind Δ U
  have u := Force.comp k (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (loc 10).succ (loc 6).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have h := carry u label
  rw [tag,Line.rename_num] at h
  have t : Data (N :: Θ) Fin.succ 0 := ⟨Force.comp e u,test.map u,h,a⟩
  have nt : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ loc) (a:=10) (Force.comp i k) rootNum
  have r := (use t (paid.map u)).inlineProof nt
  have hd := carry i decoderHeader
  rw [indexMap] at hd
  refine pad (hd.exE (p:=U) (e:=512+2^240)
    (q:=reassign (loc (site 2)) (loc (site 3)) (loc 8) 0 (loc 10) (loc 9)) ?_
    (Strong.room ((short ..).trans (by decide)))
    (Strong.room ((Alignment.reassignSize ..).trans (by decide)))) (by decide)
  rw [Alignment.reassignMap]
  exact r

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterSub

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRead
section



/-! # Joint use of the two required substitution rows

Vector validity produces a new assignment in the live universe.
Apply the formula comparison at depth zero to that same assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad get carry fit ap room bind)
open MP (sat satDepth satMap)
open Propositional (law)
open Recognize (site)
open Row.Rejection (lookupBase liveAssignment additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Special.Alignment (zeroBound)
open Alignment (takeBoth reassignSize reassignMap)
open private Line.rename_and from Hub.ClassCost
open private Weaken.same from Hub.CodeRowShiftValue

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U V T D N v i a w t s x y z g : Fin n} {formula : Bool}

open DecoderArithmetic (done) in
theorem atDepthZero (E : Order.EqEnv Γ) (aliasEq : Pf Γ (.eq V U) 145)
    (ez : Pf Γ (empty z) 0) (live : Pf Γ (.mem t U) 8192)
    (h : Pf Γ (compare true U T D N v z x y) d) (w : Pf Γ (valid U T N v) e) :
    Pf Γ (reassign U D V x y t) (max d e + 10000) := by
  let R := andF (settled U.succ T.succ N.succ v.succ 0 t.succ) (.mem 0 U.succ)
  let Δ := R :: Γ.map (rename Fin.succ)
  have tR : depth (ex R) ≤ 189 := assignSize U T N v t
  have r : Pf Δ R 0 := get List.mem_cons_self
  have ss := fit (show depth R ≤ 4000 by rw [depth_ex] at tR; omega)
  have l := r.right ss
  have m := (done (r.left ss)).and ((done l).and ((done (Strong.raise R live)).and
    (done (zeroBound (z:=z.succ) (Strong.raise R ez) T.succ 0 t.succ))))
  have a₀ : Pf Δ (aligned U.succ T.succ N.succ v.succ z.succ 0 t.succ) 8264 :=
    m (fit ((alignedSize U.succ T.succ N.succ v.succ z.succ 0 t.succ).trans (by decide)))
  have p := Strong.raise R h
  rw [compareMap] at p
  have b := compareUse p a₀
  change Pf Δ (law (sat U.succ D.succ x.succ 0)
    (sat U.succ D.succ y.succ t.succ)) _ at b
  have g := b.left (fit (by simp only [depth_and,depth,satDepth]; decide))
  have k := E.map (bind Γ R)
  have l' := ap (Order.AtRank.mem (by decide) k (Order.AtRank.refl (by decide) k 0)
    (Order.AtRank.symm (by decide) k (Strong.raise R aliasEq))) l
  have sz := reassignSize U D V x y t
  have out : Pf Δ (rename Fin.succ (reassign U D V x y t)) (max d 8264+10+24+24+12) := by
    rw [reassignMap]
    apply Deriv.exI 0 _ (fit ((reassignSize U.succ D.succ V.succ x.succ y.succ t.succ).trans (by decide)))
    rw [Line.rename_and,rename,rename,satMap,satMap]
    apply pad (l'.andI g (fit (by simp only [depth_and,depth,satDepth]; decide)))
    omega
  exact pad ((validAt w live).exE (p:=R) (q:=reassign U D V x y t) out
    (room (tR.trans (by decide))) (room (sz.trans (by decide)))) (by omega)

def AtZero : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 23 → Fin n} {c z}, Data Γ f c →
    Paid Γ additional → Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (compare true (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
      (f 1) (f 5) z (f 0) (f (loc 10))) (2^239+2^238) ∧
    Pf Γ (valid (f (loc (site 2))) (f (loc (site 4))) (f 1) (f 5)) (2^239+2^238)

theorem AtZero.rows (r : AtZero) : Rows := by
  refine atHeader ?_
  intro n Γ f c h fees
  have e := Force.comp toRow h.ctx
  have A := lookupBase.map e
  have zero := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (d:=2^239+2^238+10000) zero (of_decide_eq_true rfl)
    ((reassignSize ..).trans (by decide)) ?_) (by decide)
  intro Δ j nz ez
  obtain ⟨q,w⟩ := r (h.map j) (fees.map j) nz ez
  rw [reassignMap]
  exact atDepthZero (A.map j).eq (carry (Force.comp e j) Weaken.same) ez
    (carry (Force.comp e j) liveAssignment) q w

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRows
section



/-! # Reading substitution at a failed comparison

The same scan certifies two independent facts. The vector can supply an
assignment and the formulas agree at that assignment. Either failure is
enough to produce a rejection table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Recognize (site)
open Row.Rejection (lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)

open Strong (Pf get carry pad extra)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c z : Fin n} {g : Fin n → Fin m}

def request (formula : Bool) (U T D N v z x y : Fin n) :=
  if formula then compare true U T D N v z x y else valid U T N v

theorem requestSize (formula : Bool) (U T D N v z x y : Fin n) :
    depth (request formula U T D N v z x y) ≤ 196 := by
  cases formula
  · exact (validSize ..).trans (by decide)
  exact compareSize ..

def Countertables : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y r z : Fin n},
    Force.extend f Rejection.seeded Γ → Paid Γ additional →
    Pf Γ (numeralF (f 5) 31) 0 → Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (number c) 512 → Pf Γ (number d) 512 → Pf Γ (number v) 512 →
    Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ ((request formula (f (site 2)) (f (site 4)) (f (site 3)) d v z x y).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Rejection.Probe.One.Counter.Missing Δ (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g v) (g r) s →
      Pf Δ .bot (2^239+4096)) →
    Pf Γ .bot (2^239+2^237)

theorem Data.result (h : Data Γ f c) (fees : Paid Γ additional)
    (run : Countertables) (formula : Bool) (nz : Pf Γ (number z) 0)
    (ez : Pf Γ (empty z) 0) :
    Pf Γ (request formula (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
      (f 1) (f 5) z (f 0) (f (loc 10))) (2^239+2^238) := by
  let P := request formula (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
    (f 1) (f 5) z (f 0) (f (loc 10))
  let R := P.imp .bot
  let e := Force.addContext Γ R
  have w := h.map e
  have p := w.parts
  have bad : Pf (R :: Γ) .bot (2^239+2^237) := by
    refine run (f:=f ∘ loc) (formula:=formula) (c:=c) (d:=f 1) (v:=f 5)
      (x:=f 0) (y:=f (loc 10)) (r:=f 2) (z:=z)
      (Force.comp toRow w.ctx) (fees.map e) w.tag (extra R nz) (extra R ez)
      (w.header.left.enlarge (by decide) (by decide))
      (p.2.2.left.enlarge (by decide) (by decide))
      (p.1.left.enlarge (by decide) (by decide))
      (p.2.2.right.enlarge (by decide) (by decide))
      (w.header.right.enlarge (by decide) (by decide)) (get List.mem_cons_self) ?_
    intro m Δ g i s ns miss
    refine refute31 (w.map i) ns ?_
    intro k Θ l j a
    exact miss j (lookupBase.map (Force.comp toRow a.ctx))
  change Pf Γ P _
  apply bad.impI.classical.enlarge _ (by decide)
  have hp : depth P ≤ 196 := requestSize ..
  change max (max Strong.K (price (R.imp .bot))) (price P) ≤ Strong.K
  simp only [R,price,depth,Strong.K]
  omega

theorem fromCountertables (run : Countertables) : Rows := by
  apply AtZero.rows
  intro n Γ f c z h fees nz ez
  exact ⟨h.result fees run true nz ez,h.result fees run false nz ez⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReady
section





/-! # The substitution packet at an arbitrary later scan

The failed goal is either formula agreement at depth zero or validity of
the replacement vector. Both failures use the same five-field predicate,
with the same arity and vector. Only the address of the failed test varies.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Length)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Subst (request compareMap validMap Countertables)
open Row.Unary.Subst.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {formula : Bool}
  {c d v x y z R l C M w s r : Fin n}

structure Record (Γ : List (HF.Formula n)) (formula : Bool) (f : Fin 17 → Fin n)
    (c d v x y z R l C M w : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  label : AddSeed.Pf Γ (numeralF (f 5) 31) 0
  parent : Pf Γ (number c) 512
  length : Length Γ R l
  range : ∃ i j, Wide Γ R z i j x y v d
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number w) 0
  value : AddSeed.Pf Γ (number C) 0
  succ : AddSeed.Pf Γ (successor w C) 0
  data : Compressed Γ (f (site 2)) (f (site 4)) (f (site 3)) d v l M w
  denied : Pf Γ ((request formula (f (site 2)) (f (site 4)) (f (site 3)) d v z x y).imp .bot) 0

theorem requestMap {U T D : Fin n} (g : Fin n → Fin m) :
    rename g (request formula U T D d v z x y) =
      request formula (g U) (g T) (g D) (g d) (g v) (g z) (g x) (g y) := by
  cases formula
  · exact validMap g
  exact compareMap (formula:=true) g

theorem Record.map (u : Record Γ formula f c d v x y z R l C M w) (j : Force.extend g Γ Δ) :
    Record Δ formula (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g z) (g R) (g l) (g C) (g M) (g w) := by
  have t := Strong.carry j u.denied
  rw [rename,requestMap,rename] at t
  have z := carry j u.label
  rw [Line.rename_num] at z
  obtain ⟨i,h,p⟩ := u.range
  exact ⟨Force.comp u.scope j,u.paid.map j,z,MP.numMap j u.parent,
    u.length.map j,⟨g i,g h,p.map j⟩,num j u.size,
    num j u.factor,num j u.prod,num j u.value,succMap j u.succ,u.data.map j,t⟩

def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y z R l C M w : Fin n},
    Record Γ formula f c d v x y z R l C M w →
    ∀ L Z l₀ D M₀ r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound ∧
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.closeCheck) bound ∧
    Fits Γ (check.view σ fails) bound

theorem Record.missing (u : Record Γ formula f c d v x y z R l C M w)
    (t : Checks) (p : Packet Γ s R l C M) : Missing Γ f c d v x y v r s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ bounds H
  obtain ⟨i,h,pref⟩ := u.range
  obtain ⟨s₁,s₂,s₃,s₄⟩ := p.access j A bounds.nl H
  have guards := (pref.map j).tests (L:=L) (Z:=Z) (X:=g (f 12)) (l₀:=l₀) (D:=D) (M₀:=M₀)
    (j:=g (f 11)) (h:=g (f 6)) (k:=g (f 5)) (u:=g (f 4)) (c:=g c)
    (t:=g v) (r:=g r) (l:=g l) (C:=g C) (M:=g M) A
  exact ⟨guards.1,guards.2.1,guards.2.2,t (u.map j) L Z l₀ D M₀ (g r)
    bounds s₁ s₂ s₃ s₄⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReady

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstTables
section


/-! # Choosing the five-family countertable before the search limit

Temporary number hypotheses allow the arithmetic lemmas to operate
at the smaller rank. The arity and vector are paired only once, before
Separation. The packet retains that same pairing equation at every scan.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (join withLength)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num)
open SetArithmetic (rename)
open Recognize (site)
open Row.Unary.Subst (Countertables)
open private Line.rename_num from Hub.ClassCost

theorem tables (checks : Checks) : Countertables := by
  intro n Γ f formula c d v x y r z e paid tag nz zero nc nd nv nx ny denied run
  have A := lookupBase.map e
  have zero' : AddSeed.Pf Γ (numeralF z 0) 24 := by
    rw [numeralF]
    exact zero.arithmetic
  let Q := number v
  have a := Force.addContext Γ Q
  suffices Pf (Q :: Γ) .bot (2^239+100000+2^228) from pad (this.inlineProof nv) (by decide)
  refine withWide (v:=v) (A.map a) (num a nz.arithmetic) (AddSeed.extra Q zero')
    (Strong.extra Q nx) (Strong.extra Q ny) (AddSeed.get List.mem_cons_self)
    (Strong.extra Q nd) ?_
  intro m Δ g i R u b nr sp
  have j := Force.comp a i
  refine pad (withLength (d:=2^239+85000) (Force.comp e j) nr ?_) (by decide)
  intro k Θ h j₀ len nl cap
  have tr := Force.comp j j₀
  have span := sp.map j₀
  refine pad (Logic.Special.Counter.join (d:=2^239+75000) (A.map tr) span.nd span.nv ?_) (by decide)
  intro Ξ j₁ _ pair
  have ext := Force.comp tr j₁
  have scp := Force.comp e ext
  refine pad (build (q:=.bot) (d:=2^239+4096)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map ext)
    (num j₁ (num j₀ nr)) (num j₁ nl)
    (h (g (f (site 4)))).succ (h (g (f (site 3)))).succ pair (of_decide_eq_true rfl) ?_) (by decide)
  intro k₁ Φ t j₂ s M w C packet nm nw nC succ data
  have total := Force.comp ext j₂
  have no := Strong.carry total denied
  rw [rename,requestMap,rename] at no
  have tag' := Strong.carry total tag
  rw [Line.rename_num] at tag'
  let F := t ∘ Fin.succ ∘ h ∘ g
  have record : Record Φ formula (F ∘ f) (F c) (F d) (F v) (F x) (F y) (F z)
      (t (h R).succ) (t len.succ) C M w :=
    ⟨Force.comp e total,paid.map total,tag'.arithmetic,MP.numMap total nc,
      (cap.map j₁).map j₂,⟨t (h u).succ,t (h b).succ,(span.map j₁).map j₂⟩,num j₂ (num j₁ nl),
      nm,nw,nC,succ,data,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstTables

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDeny
section



/-! # Excluding the actual requested substitution row

If the denial is at the formula, the scanner reads tag 1 at (0,x,y).
If the denial is at the vector, it reads tag 4 at (arity,vector,0).
Only the second disjunct needs the literal comparison with 31.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad get extra ap)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Row.Rejection.Flag (Register)
open Logic.Special.Counter (Coordinate absent)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {σ : Fin 21 → Fin n} {formula : Bool}
  {c d v x y z R l C M w : Fin n}

private theorem Record.compareTag (u : Record Γ formula f c d v x y z R l C M w)
    (rk : Register check σ 7 (f 5)) :
    Fits Γ (check.view σ (.eq (.var 7) (.lit 31))) (2^231) := by
  intro size
  let K := number (f 5)
  have A := lookupBase.map u.scope
  have j := Force.addContext Γ K
  have nk : AddSeed.Pf (K::Γ) K 512 := AddSeed.get List.mem_cons_self
  have t : Calc.Tree (K::Γ) check.slots σ check.reg (.lit 31) (f 5) 0 :=
    .lit nk (by decide) (AddSeed.extra K (AddSeed.pad u.label (by decide)))
  have ok := Calc.Tree.checkVar (t:=check) (j:=7) (A.map j) rk nk t (by decide) size
  exact pad (ok.inlineProof ((tagNumber A.facts u.label).enlarge (by decide) le_rfl)) (by decide)

private theorem Record.first (u : Record Γ true f c d v x y z R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C) (rm : Register check σ 4 M)
    (rx : Register check σ 13 x) (ry : Register check σ 21 y) :
    Fits Γ (check.view σ (absent 1)) (2^233) := by
  let Q := check.view σ (row 1 (.lit 0) (.var 13) (.var 21))
  change Fits Γ (Q.imp .bot) _
  intro size
  obtain ⟨_,_,wid⟩ := u.range
  have i := Force.addContext Γ Q
  have p := wid.map i
  have hit := read (st:=check) (f:=σ) (α:=.lit 0) (β:=.var 13) (γ:=.var 21)
    (j:=1) (lookupBase.map (u.map i).scope) (u.data.map i) (u.map i).succ (by decide) rl rc rm
    (Coordinate.lit (j:=0) (p.span.zero.enlarge (by decide) le_rfl) (by decide))
    (Coordinate.reg rx (by decide)) (Coordinate.reg ry (by decide))
    (AddSeed.pad (u.map i).factor (by decide)) p.span.nz p.span.nx p.span.ny
    (get List.mem_cons_self) (by change depth Q ≤ _; rw [depth] at size; omega)
  apply (ap (extra Q u.denied) hit).impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K; omega)

private theorem Record.second (u : Record Γ false f c d v x y z R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C) (rm : Register check σ 4 M)
    (rd : Register check σ 10 d) (rv : Register check σ 12 v) :
    Fits Γ (check.view σ (.neg (row 4 (.var 10) (.var 12) (.lit 0)))) (2^233) := by
  let Q := check.view σ (row 4 (.var 10) (.var 12) (.lit 0))
  change Fits Γ (Q.imp .bot) _
  intro size
  obtain ⟨_,_,wid⟩ := u.range
  have i := Force.addContext Γ Q
  have p := wid.map i
  have hit := read (st:=check) (f:=σ) (α:=.var 10) (β:=.var 12) (γ:=.lit 0)
    (j:=4) (lookupBase.map (u.map i).scope) (u.data.map i) (u.map i).succ (by decide) rl rc rm
    (Coordinate.reg rd (by decide)) (Coordinate.reg rv (by decide))
    (Coordinate.lit (j:=0) (p.span.zero.enlarge (by decide) le_rfl) (by decide))
    (AddSeed.pad (u.map i).factor (by decide)) p.nd p.nv p.span.nz
    (get List.mem_cons_self) (by change depth Q ≤ _; rw [depth] at size; omega)
  apply (ap (extra Q u.denied) hit).impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K; omega)

theorem Record.failed (u : Record Γ formula f c d v x y z R l C M w)
    (L Z l₀ D M₀ r : Fin n) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Fits Γ (check.view σ fails) bound := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have rl : Register check σ 2 l := ⟨.there (.there .here),rfl,rfl⟩
  have rc : Register check σ 3 C := ⟨.there .here,rfl,rfl⟩
  have rm : Register check σ 4 M := ⟨.here,rfl,rfl⟩
  cases formula
  · have tag := u.compareTag (σ:=σ) ⟨.there (.there (.there (.there (.there (.there
      (.there (.there (.there (.there (.there (.there .here))))))))))),rfl,rfl⟩
    have miss := u.second rl rc rm ⟨.there (.there (.there (.there (.there
      (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
      ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
    exact (Stage.right (absent 1) (Stage.both tag miss)).pad (by decide)
  have miss := u.first rl rc rm
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  exact (Stage.left (.both (.eq (.var 7) (.lit 31))
    (.neg (row 4 (.var 10) (.var 12) (.lit 0)))) miss).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDeny

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryOutput
section


/-! # Table registers at the entry to the unary closure scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {head : Bool} {c d v x y N R l C M w : Fin n}

theorem Record.output (u : Record Γ head f c d v x y N R l C M w)
    {L Z l₀ D M₀ a r : Fin n}
    (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (small : Trail.Small Γ L C (2^230)) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Logic.Special.Counter.Output Γ check σ L R l M C w ∧
    Calc.Tree Γ check.slots σ check.reg (.var 14) R 3 := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have k := ((((((h.push c 9).push d 10).push v 12).push x 13).push y 21).push a 22).push r 23
    exact (((k.push R 14).push l 2).push C 3).push M 4
  obtain ⟨_,_,wide⟩ := u.range
  exact ⟨⟨lookupBase.map u.scope,lim,⟨.there (.there .here),rfl,rfl⟩,
      ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      AddSeed.pad u.size (by decide),AddSeed.pad u.factor (by decide),
      AddSeed.pad u.value (by decide),AddSeed.pad bounds.nl (by decide),
      small,u.succ,u.length⟩,
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ wide.span.nr⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace
section



/-! # The substitution branch under a binder or strengthening

The original label is still in register 7 after all six quantifiers.
A comparison with a different literal would identify two numbers, one
of which is a strict member of the other.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Logic.Special.Counter (literalLess remainingPrice)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open private Line.rename_num from Hub.ClassCost

variable {n m i j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {k y : Fin n}

private theorem distinct (A : Base Γ) (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (a : AddSeed.Pf Γ (numeralF k i) 24) (b : AddSeed.Pf Γ (numeralF y j) 24)
    (h : AddSeed.Pf Γ (.eq y k) 0) : AddSeed.Pf Γ .bot 65000 := by
  have E := A.facts.data.basis.env
  have hit : AddSeed.Pf Γ (.mem k k) 64000 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact AddSeed.pad (AddSeed.ap (E.mem (E.refl k) h) (literalLess A lt hj a b)) (by omega)
    exact AddSeed.pad (AddSeed.ap (E.mem h (E.refl k)) (literalLess A gt hi b a)) (by omega)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE k).allE k).mp hit).mp hit).enlarge (of_decide_eq_true rfl) (by decide)

private theorem rejectLiteral (A : Base Γ) (reg : Flag.Register t f 7 k)
    (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (tag : AddSeed.Pf Γ (numeralF k i) 0)
    (src : Pf Γ (t.view f (.eq (.var 7) (.lit j))) 0)
    (sm : depth (t.view f (.eq (.var 7) (.lit j))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  obtain ⟨u,hu,hk⟩ := reg
  refine pad (Calc.readTest (s:=t) (f:=f) (a:=.lit j) (d:=2^226) A 7 u hu hk src sm le_rfl ?_)
    (by decide)
  intro m Δ g e x y eq right _
  have num := Calc.openLiteral (A.map e) j hj right
  have tag' := DecoderArithmetic.Values.carry e tag
  rw [Line.rename_num] at tag'
  let V := numeralF y j
  have bad := distinct ((A.map e).map (Force.addContext Δ V)) hi hj ne
    (AddSeed.pad (AddSeed.extra V tag') (by decide)) (y:=y) (AddSeed.get List.mem_cons_self)
    (AddSeed.extra V eq.arithmetic)
  exact pad ((bad.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof num) (by decide)

theorem wrongGuard (A : Base Γ) (reg : Flag.Register t f 7 k)
    (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (tag : AddSeed.Pf Γ (numeralF k i) 0) (p : P) :
    Fits Γ (t.view f (.imp (.eq (.var 7) (.lit j)) p)) remainingPrice := by
  let q := t.view f (.eq (.var 7) (.lit j))
  let r := t.view f p
  change Fits Γ (q.imp r) _
  intro size
  rw [depth] at size
  have e := Force.addContext Γ q
  have bad := rejectLiteral (A.map e) reg hi hj ne (AddSeed.extra q tag)
    (get List.mem_cons_self) (by change depth q ≤ _; omega)
  apply (extra (r.imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

theorem sixTag {f : Fin 17 → Fin n} {L Z l₀ D M₀ c d v i₀ j₀ a₀ r R l C M : Fin n}
    {s : Nat} (g : Fin n → Fin s) (h a b x y w : Fin s) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v i₀ j₀ a₀ r) R l C M
    Flag.Register check.six (Stage.args6 (g ∘ σ) h a b x y w) 7 (g (f 5)) :=
  ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))))))),rfl,rfl⟩

theorem noReplace : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.replace remainingPrice := by
  intro n Γ f head c d v i₀ j₀ N R l C M w u L Z l₀ D M₀ a₀ r _ _ _ _ _
    σ m Δ g e h a b x y k _ _ _ _ _ _
  have reg : Flag.Register check.six (Stage.args6 (g ∘ σ) h a b x y k) 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=a₀) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g h a b x y k
  unfold Stage.Clause.replace Stage.Clause.atTag
  exact wrongGuard (lookupBase.map (u.map e).scope) reg
    (i:=if head then 29 else 30) (j:=31) (by split <;> decide) (by decide)
    (by split <;> decide) (u.map e).label _

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRules
section



/-! # Free substitution at the scan boundary

Only the tag 31 variable clause applies. The two tag 29 clauses and
the tag 30 clause have false antecedents, independently of the table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {formula : Bool} {c d v x y z R l C M w : Fin n}

theorem Record.output (u : Record Γ formula f c d v x y z R l C M w)
    {L Z l₀ D M₀ r : Fin n}
    (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (small : Trail.Small Γ L C (2^230)) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Logic.Special.Counter.Output Γ check σ L R l M C w ∧
    Calc.Tree Γ check.slots σ check.reg (.var 14) R 3 := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have k := ((((((h.push c 9).push d 10).push v 12).push x 13).push y 21).push v 22).push r 23
    exact (((k.push R 14).push l 2).push C 3).push M 4
  obtain ⟨_,_,wide⟩ := u.range
  exact ⟨⟨lookupBase.map u.scope,lim,⟨.there (.there .here),rfl,rfl⟩,
      ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      AddSeed.pad u.size (by decide),AddSeed.pad u.factor (by decide),
      AddSeed.pad u.value (by decide),AddSeed.pad bounds.nl (by decide),
      small,u.succ,u.length⟩,
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ wide.span.nr⟩

open Logic.Special.Counter (remainingPrice)
open Trail (Stage Small Fits)
open MatrixEval (P)
open Trail.Stage (Test)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 21 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y z R l C M w : Fin n},
    Record Γ formula f c d v x y z R l C M w →
    ∀ L Z l₀ D M₀ r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    test Γ L σ

theorem inactive {j : Nat} {e : MatrixEval.E} {p : P} (hj : j < 31) :
    Need fun Γ L σ => Test Γ check σ L (Stage.Clause.atTag j e p) remainingPrice := by
  intro n Γ f formula c d v i₀ j₀ z R l C M w u L Z l₀ D M₀ r _ _ _ _ _
    σ m Δ g h t a b x y k _ _ _ _ _ _
  have reg : Row.Rejection.Flag.Register check.six (Stage.args6 (g ∘ σ) t a b x y k) 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=v) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g t a b x y k
  exact wrongGuard (lookupBase.map (u.map h).scope) reg
    (i:=31) (j:=j) le_rfl (by omega) (by omega) (u.map h).label _

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableCode
section




/-! # Evaluating both codes in a variable comparison

The arithmetical pairing proof and the semantic label use the same
output number. Likewise the register plus the literal one is the same
number as the successor used to shift a free-variable index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open DecoderArithmetic.Values (num carry)
open private Calc.fromOne from Hub.CodeRowReportRequest

theorem atVariableTag (A : Base Γ) (small : j ≤ 2)
    (arg : Tree Γ t.slots f t.reg α i 2) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ a, AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged j a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair (.lit j) α) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+10000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+9900) := by
    refine pad (chooseLabel (j:=j) (d:=d+4000) (Q:=.bot) (A.map s) (by omega)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh lit
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (Logic.Special.Counter.join (d:=d+700) (A.map se)
      (AddSeed.pad nh (by decide)) (num se arg.numeric) ?_) (by omega)
    intro Θ r na pair
    have tag := carry r lit
    rw [Line.rename_num] at tag
    let T := tagged j 0 (g i).succ
    have proof := Rejection.Gate.taggedAt (k:=j) (t:=h.succ) (by omega)
      (tag.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have v := Force.addContext Θ T
    have w := Force.comp e (Force.comp r v)
    have m := Force.comp s w
    have out := body m 0 (AddSeed.extra T na) (get List.mem_cons_self)
      (Tree.node (AddSeed.extra T (AddSeed.pad na (by decide)))
        (AddSeed.extra T (AddSeed.pad pair (by decide)))
        (.lit (num (Force.comp r v) (AddSeed.pad nh (by decide))) (by omega)
          (AddSeed.extra T (AddSeed.pad tag (by decide)))) (arg.map m))
    have nn := Strong.carry w (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn out).inlineProof proof) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

theorem atVariable (A : Base Γ) (small : j ≤ 1)
    (arg : Tree Γ t.slots f t.reg α i 2) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ a, AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged j a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair (.lit j) α) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+10000) :=
  atVariableTag (t:=t) A (by omega) arg size body

def nextIndex := MatrixEval.Table.plus (.var 16) (.lit 1)

theorem atNextIndex (A : Base Γ)
    (arg : Tree Γ t.slots f t.reg α i 1) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ k, Pf Δ (successor (g i) k) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Table.plus α (.lit 1)) k 2 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+40000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+39900) := by
    refine pad (chooseLabel (j:=1) (d:=d+36000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh lit
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (Logic.Special.Counter.add (d:=d+30000) (A.map se)
      (num se arg.numeric) (AddSeed.pad nh (by decide)) ?_) (by omega)
    intro Θ r na sum
    have tag := carry r lit
    rw [Line.rename_num] at tag
    let T := successor (g i).succ 0
    have proof := Calc.fromOne (A.map (Force.comp se r)).facts sum tag
    have v := Force.addContext Θ T
    have w := Force.comp e (Force.comp r v)
    have m := Force.comp s w
    have out := body m 0 (get List.mem_cons_self)
      (Tree.add (AddSeed.extra T (AddSeed.pad na (by decide)))
        (AddSeed.extra T (AddSeed.pad sum (by decide))) (arg.map m)
        (.lit (num (Force.comp r v) (AddSeed.pad nh (by decide))) (by decide)
          (AddSeed.extra T (AddSeed.pad tag (by decide)))))
    have nn := Strong.carry w (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn out).inlineProof
      (proof.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableFrame
section


/-! # Writing two tagged variables into a binder comparison table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open Row.Unary.Alignment (scanned scannedVariables scannedBothMap)
open Row.Unary.Alignment.Finite (Compressed)
open Logic (Paid)
open DecoderArithmetic.Values (num succMap)
variable {head : Bool} {r : Fin n}

structure VarFrame (Γ : List (HF.Formula n)) (head : Bool) (t : Stage B m)
    (f : Fin m → Fin n) (z i r : Fin n) : Prop where
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  arg : Tree Γ t.slots f t.reg (.var 16) i 1
  limit : Tree Γ t.slots f t.reg (.var 10) r 3
  num : Pf Γ (number i) 0
  record : ∃ ρ : Fin 17 → Fin n, ∃ L R l M C w c N,
    Force.extend ρ seeded Γ ∧ Paid Γ additional ∧
    Output Γ t f L R l M C w ∧ Tree Γ t.slots f t.reg (.var 14) R 3 ∧
    Compressed Γ head (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N l M w ∧
    Pf Γ (number c) 512 ∧ Pf Γ (successor c N) 0 ∧ r = (if head then N else c)

theorem VarFrame.map (F : VarFrame Γ head t f z i r) (e : Force.extend g Γ Δ) :
    VarFrame Δ head t (g ∘ f) (g z) (g i) (g r) := by
  obtain ⟨ρ,L,R,l,M,C,w,c,N,k,fees,out,rad,data,nc,next,arity⟩ := F.record
  exact ⟨F.pos.map e,F.arg.map e,F.limit.map e,MP.numMap e F.num,g ∘ ρ,g L,g R,g l,g M,g C,g w,g c,g N,
    Force.comp k e,fees.map e,out.map e,rad.map e,data.map e,MP.numMap e nc,
    Strong.carry e next,by rw [arity,apply_ite g]⟩

theorem VarFrame.base (F : VarFrame Γ head t f z i r) : Base Γ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := F.record
  exact out.A

/-- Semantic variable matching in the direction in which the source
code compares the two operands. The child arity and the parent arity
are available when choosing the semantic row. -/
def MatchVar (Γ : List (HF.Formula n)) (head : Bool) (r z a b : Fin n) :=
  ∀ U T D N c, Base Γ → Pf Γ (number c) 512 → Pf Γ (successor c N) 0 →
    r = (if head then N else c) → Pf Γ (scanned head false U T D N z a b) 4750

def varCost := 2^232 + 2^224 + 2^220 + 100000

theorem VarFrame.write (F : VarFrame Γ head t f z i r)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 1 a k) 0) {j' : Fin n} (tb : Pf Γ (tagged j b j') 0) (hj : j ≤ 1)
    (aa : Tree Γ t.slots f t.reg α a 3) (bb : Tree Γ t.slots f t.reg β b 3)
    (fa : avoids 11 α) (fb : avoids 11 β)
    (sem : MatchVar Γ head r z a b) :
    Fits Γ (t.view f (Stage.Clause.hit 0 α β)) (varCost-30000) := by
  obtain ⟨ρ,L,R,l,M,C,w,c,N,scope,fees,out,rad,data,nc,next,arity⟩ := F.record
  have direct := sem (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N c out.A nc next arity
  have both := scannedVariables out.A (decoderGround.map scope)
    (fees.tests _ List.mem_cons_self) (Logic.Refl.terms scope)
    (na.enlarge (by decide) (by decide)) (nb.enlarge (by decide) (by decide))
    ta tb (by decide) hj direct
  intro size
  refine pad (chooseLabel (j:=0) (d:=2^232+12000+2^224+2^220) out.A
    (by decide) size ?_) (by unfold varCost;decide)
  intro u Δ g e h nh zero
  have issue : Issue Δ 0 (g z) (g a) (g b) h (g l) (g M) (g w) (2^232+12000) := by
    intro m Θ j ext idx v y s u B addr md il
    have eq := Strong.carry (Force.comp e ext) both
    rw [scannedBothMap] at eq
    exact pad ((data.map (Force.comp e ext)).write (form:=false) addr
      ((contextAt scope).map (Force.comp e ext)) md il eq) (by decide)
  have step := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (F.pos.map e) (aa.map e) (bb.map e)
    fa fb (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact step (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem VarFrame.compare (F : VarFrame Γ head t f z i r) {i' : Fin n}
    (l : Tree Γ t.slots f t.reg α k 2) (b : Tree Γ t.slots f t.reg β i' 2)
    (hj : j ≤ 1) (fa : avoids 11 α) (fb : avoids 11 β)
    (sem : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ a b, Pf Δ (tagged 1 a (g k)) 0 → Pf Δ (tagged j b (g i')) 0 →
      MatchVar Δ head (g r) (g z) a b) :
    Fits Γ (t.view f (Stage.Clause.hit 0 (Stage.Clause.free α)
      (MatrixEval.Coding.pair (.lit j) β))) varCost := by
  intro size
  refine pad (atVariable (d:=varCost-20000) (t:=t) (j:=1) F.base (by decide) l size ?_)
    (by unfold varCost;decide)
  intro u Δ g e x nx tx aa
  refine atVariable (t:=t) (d:=varCost-30000) (F.base.map e) hj (b.map e)
    (by rw [depth_rename];exact size) ?_
  intro v Θ h s y ny ty bb
  have p := Force.comp e s
  have q := MP.Tag.mapTag s tx
  have ok := (F.map p).write (DecoderArithmetic.Values.num s nx) ny q ty hj (aa.map s) bb
    ⟨trivial,fa⟩ ⟨trivial,fb⟩ (sem p (h x) y q ty)
  rw [Line.rename_comp,Stage.view,Line.rename_comp]
  exact ok (by rw [Stage.view,depth_rename] at size ⊢;exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBook
section



/-! # Using a compressed substitution table under scanner binders

The assignment still identifies the table in the decoded line. All
arithmetic and semantic reads refer to that assignment, including in
the body of a guard with extra hypotheses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

abbrev entry (ρ : Fin 17 → Fin n) (N V : Fin n) (j : Nat) (z a b : Fin n) :=
  field j (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V z a b

structure Book (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (N V L R : Fin n) : Prop where
  scope : Force.extend ρ seeded Γ
  paid : Logic.Paid Γ additional
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  table : ∃ l M C w, Output Γ t f L R l M C w ∧
    Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M w

theorem Book.map (q : Book Γ t f ρ N V L R) (i : Force.extend g Γ Δ) :
    Book Δ t (g ∘ f) (g ∘ ρ) (g N) (g V) (g L) (g R) := by
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  exact ⟨Force.comp q.scope i,q.paid.map i,q.radius.map i,
    g l,g M,g C,g w,out.map i,data.map i⟩

theorem Book.base (q : Book Γ t f ρ N V L R) : MP.Witness.Reach.Base Γ :=
  lookupBase.map q.scope

private theorem issue (scope : Force.extend ρ seeded Γ)
    (data : Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M v)
    (hj : j ≤ 4) (proof : Pf Γ (entry ρ N V j z a b) d) (h : Fin n) :
    Issue Γ j z a b h l M v (max d (2^225)+3600) := by
  intro m Θ g ext idx v y s u B addr md il
  have p := carry ext proof
  rw [entry,fieldMap] at p
  exact (data.map ext).write hj addr ((contextAt scope).map ext) md il p

theorem Book.hit (q : Book Γ t f ρ N V L R) (hj : j ≤ 1)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (left : Tree Γ t.slots f t.reg α a 3) (right : Tree Γ t.slots f t.reg β b 3)
    (fa : avoids 11 α) (fb : avoids 11 β)
    (proof : Pf Γ (entry ρ N V j z a b) d) :
    Fits Γ (t.view f (Stage.Clause.hit j α β))
      (max d (2^231)+2^224+2^220+13000) := by
  intro sz
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  refine pad (chooseLabel (j:=j)
    (d:=max (max d (2^225)+3600) (2^231)+2^224+2^220) out.A (by omega) sz ?_) (by omega)
  intro u Δ g e h nh label
  have p := carry e proof
  rw [entry,fieldMap] at p
  have fwd := (out.map e).hit (j:=j) (by omega)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (pos.map e) (left.map e) (right.map e) fa fb (q.radius.map e)
    (issue (Force.comp q.scope e) (data.map e) (by omega : j ≤ 4) p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Book.write (q : Book Γ t f ρ N V L R) (hj : j ≤ 4)
    (p₁ : Field Γ t f R α z) (p₂ : Field Γ t f R β a) (p₃ : Field Γ t f R γ b)
    (proof : Pf Γ (entry ρ N V j z a b) d) :
    Fits Γ (t.view f (row j α β γ)) (max d (2^231+2^225)+2^224+40000) := by
  intro sz
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  refine pad (chooseLabel (j:=j)
    (d:=max (max (2^231+2^225) (max d (2^225)+3600)) (2^230+2^226) + 2^224 + 17000)
    out.A (by omega) sz ?_) (by omega)
  intro u Δ g e h nh label
  have p := carry e proof
  rw [entry,fieldMap] at p
  have fwd := (out.map e).write (j:=j) (by omega)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (p₁.tree.map e) (p₂.tree.map e) (p₃.tree.map e) p₁.free p₂.free p₃.free
    (carry e p₁.below) (carry e p₂.below) (carry e p₃.below)
    (issue (Force.comp q.scope e) (data.map e) hj p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Book.premise (q : Book Γ t f ρ N V L R) (hj : j ≤ 4)
    (dz : Coordinate Γ t f α z) (da : Coordinate Γ t f β a) (db : Coordinate Γ t f γ b)
    (nz : AddSeed.Pf Γ (number z) 512) (na : AddSeed.Pf Γ (number a) 512)
    (nb : AddSeed.Pf Γ (number b) 512)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (entry ρ N V j z a b) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (.imp (row j α β γ) p)) (max d (2^232+30000)+6) := by
  obtain ⟨l,M,C,w,out,data⟩ := q.table
  let H := t.view f (row j α β γ)
  let D := entry ρ N V j z a b
  let e := Force.addContext Γ H
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := read (st:=t) (f:=f) (out.A.map e) (data.map e)
    (DecoderArithmetic.Values.succMap e out.succ) hj out.len out.val out.factor
    (shiftCoord (g:=id) dz e) (shiftCoord (g:=id) da e) (shiftCoord (g:=id) db e)
    (AddSeed.extra H out.nfactor) (AddSeed.extra H nz) (AddSeed.extra H na) (AddSeed.extra H nb)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  have hd : depth D ≤ 196 := fieldBound ..
  have act := (body (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth]; omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBook

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraGuard
section



/-! # Turning a scanner guard into a bound on the computed coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

def guardAt (α : E) (p : P) := P.imp (.lt α (.var 14)) p

theorem ExtraFrame.guard (F : ExtraFrame Γ t f L R a b x y)
    (value : Compute Γ t f α k e) (hk : k ≤ 3) (ha : avoids 11 α)
    (run : ∀ {v : Nat} {Δ : List (HF.Formula v)} {g : Fin n → Fin v},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg α z 3 →
      Pf Δ (.mem z (g R)) (2^231) → Field Δ t (g ∘ f) (g R) α z →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f (guardAt α p)) (d+e+20) := by
  let H := t.view f (.lt α (.var 14))
  let Q := t.view f p
  let N := Q.imp .bot
  change Fits Γ (H.imp Q) _
  intro size
  rw [depth] at size
  have ih := Force.addContext Γ H
  have a := Force.addContext (H::Γ) N
  have i := Force.comp ih a
  have no : Pf (N::H::Γ) .bot (d+2+e) := by
    refine value i (F.base.map i) ?_
    intro v Δ g j z tree
    have whole : Force.extend g Γ Δ := Force.comp i j
    have h := Strong.carry j (Strong.get (Γ:=N::H::Γ) (p:=H) (d:=0)
      (.tail _ List.mem_cons_self))
    have nq := Strong.carry j (Strong.get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N Q Stage.view at nq
    unfold H Stage.view at h
    rw [rename,rename,Line.rename_comp] at nq
    rw [Line.rename_comp] at h
    have hs : depth (t.view (g ∘ f) (.lt α (.var 14))) ≤ 2^245 := by
      unfold H Stage.view at size
      rw [depth_rename] at size
      rw [Stage.view,depth_rename]
      omega
    have qs : depth (t.view (g ∘ f) p) ≤ 2^245 := by
      have l : depth Q ≤ 2^245 := by omega
      unfold Q Stage.view at l
      rw [depth_rename] at l
      rw [Stage.view,depth_rename]
      exact l
    have tr : Tree Δ t.slots (g ∘ f) t.reg α z 3 := tree.raise hk
    have lt := Tree.readLess (t:=t) (F.base.map whole) tr (F.radius.map whole) h hs
    exact pad (Strong.ap nq (run whole z tr lt ⟨tr, pad lt (by decide), ha⟩ qs)) (by omega)
  apply no.impI.classical.impI.enlarge _ (by omega)
  simp only [price,Strong.K,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtra
section


/-! # All six auxiliary rules for generalisation and weakening

The vector operations occupy labels 2, 3 and 4. The same writer works
for both rules. In the first clause the leading entry is smaller than
the radius because its enclosing pair already fits.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

namespace Aux
def zE := E.lit 0
def aE := E.var 16
def bE := E.var 17
def xE := E.var 18
def yE := E.var 19

def first := guardAt consExpr (row 2 consExpr zE aE)
def tail := P.imp (row 2 bE xE yE) (guardAt consExpr (guardAt succExpr
  (guardAt yE (row 2 consExpr succExpr yE))))
def free := P.imp (.lt aE (.var 9)) (guardAt freeExpr (row 3 zE freeExpr zE))
def app := P.imp (row 3 zE aE zE) (guardAt appExpr (row 3 zE appExpr zE))
def nil := guardAt zE (row 4 zE zE zE)
def more := P.imp (row 3 zE aE zE) (.imp (row 4 xE bE zE)
  (guardAt succExpr (guardAt consExpr (row 4 succExpr consExpr zE))))

def checks := P.both first (.both tail (.both free (.both app (.both nil more))))

theorem same : MatrixEval.RejectPath.Unary.extraCheck = Stage.loop4 checks := rfl

private theorem consSafe : avoids 11 consExpr := by
  change True ∧ (16 ≠ (11:Nat) ∧ 17 ≠ (11:Nat))
  decide

private theorem nextSafe : avoids 11 succExpr := by
  change (18 ≠ (11:Nat)) ∧ True
  decide

theorem firstRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f first) (2^232) := by
  refine Fits.pad (F.guard (d:=2^231+2^229) F.cons (by decide) consSafe ?_) (by decide)
  intro v Δ g i c tree small fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  have bound := Tree.firstLess (t:=t) cur.base tree cur.ta cur.radius.numeric small
  exact cur.write (by decide) (by decide) fc zero ⟨cur.ta,bound,show 16 ≠ (11:Nat) by decide⟩

theorem tailRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f tail) (2^232) := by
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229+2^227) F.cons
    (by decide) consSafe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  refine Fits.pad (cur.guard (d:=2^231+2^229+20) cur.next (by decide) nextSafe ?_) (by decide)
  intro w Θ h e s _ _ fs
  have later := cur.map e
  refine later.guard (d:=2^231+2^229) (k:=0) (Compute.reg later.ty)
    (by decide) (show 19 ≠ (11:Nat) by decide) ?_
  intro v' Ξ j k u _ _ fy
  exact (later.map k).write (by decide) (by decide) ((fc.map e).map k) (fs.map k) fy

theorem freeRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f free) (2^232) := by
  have safe : avoids 11 freeExpr := by
    change True ∧ (16 ≠ (11:Nat))
    decide
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229) F.fr (by decide) safe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  exact cur.write (by decide) (by decide) zero fc zero

theorem appRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f app) (2^232) := by
  have safe : avoids 11 appExpr := by
    change True ∧ (16 ≠ (11:Nat) ∧ True)
    decide
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229) F.app (by decide) safe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  exact cur.write (by decide) (by decide) zero fc zero

theorem nilRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f nil) (2^232) := by
  obtain ⟨_,zero⟩ := F.empty
  exact (skipPremise (.lt zE (.var 14)) (F.write (j:=4) (by decide) (by decide)
    zero zero zero)).pad (by decide)

theorem moreRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f more) (2^232) := by
  refine Fits.pad (skipPremise _ (skipPremise _ (F.guard (d:=2^231+2^229+2^227)
    F.next (by decide) nextSafe ?_))) (by decide)
  intro v Δ g i s _ _ fs
  have cur := F.map i
  refine Fits.pad (cur.guard (d:=2^231+2^229) cur.cons (by decide) consSafe ?_) (by decide)
  intro w Θ h e c _ _ fc
  have later := cur.map e
  obtain ⟨_,zero⟩ := later.empty
  exact later.write (by decide) (by decide) (fs.map e) fc zero

theorem allRows : Extra checks := by
  intro n m B Γ t f L R a b x y F
  exact (Stage.both (firstRow F) (Stage.both (tailRow F) (Stage.both (freeRow F)
    (Stage.both (appRow F) (Stage.both (nilRow F) (moreRow F)))))).pad (by decide)
end Aux

theorem auxiliary : ChecksFor MatrixEval.RejectPath.Unary.extraCheck :=
  Aux.same.symm ▸ fromExtra Aux.checks Aux.allRows

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtra

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstScan
section



/-! # Substitution tables at the auxiliary scan
All four input registers start in the ambient natural-number bound.
The arithmetic zero in each address is the zero of the source span.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Row.Rejection.Flag (Register)
open Source.Forcing.Arithmetic.Test (numeralF)
open Logic.Special.Counter (separateSum)
variable {x y : Fin n}

structure Scan (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (N V L R z a b x y : Fin n) : Prop where
  book : Book Γ t f ρ N V L R
  ra : Register t f 16 a
  rb : Register t f 17 b
  rx : Register t f 18 x
  ry : Register t f 19 y
  na : AddSeed.Pf Γ (number a) 512
  nb : AddSeed.Pf Γ (number b) 512
  nx : AddSeed.Pf Γ (number x) 512
  ny : AddSeed.Pf Γ (number y) 512
  nz : AddSeed.Pf Γ (number z) 512
  zero : Pf Γ (empty z) 0
  less : Pf Γ (.mem z R) (2^231+2^225)

theorem Scan.map (w : Scan Γ t f ρ N V L R z a b x y) (e : Force.extend g Γ Δ) :
    Scan Δ t (g ∘ f) (g ∘ ρ) (g N) (g V) (g L) (g R) (g z) (g a) (g b) (g x) (g y) := by
  exact ⟨w.book.map e,w.ra.map g,w.rb.map g,w.rx.map g,w.ry.map g,
    DecoderArithmetic.Values.num e w.na, DecoderArithmetic.Values.num e w.nb,
    DecoderArithmetic.Values.num e w.nx, DecoderArithmetic.Values.num e w.ny,
    DecoderArithmetic.Values.num e w.nz,carry e w.zero,carry e w.less⟩

theorem Scan.zeroLit (w : Scan Γ t f ρ N V L R z a b x y) : Pf Γ (numeralF z 0) 0 := by
  rw [numeralF]; exact w.zero

theorem Scan.literal (w : Scan Γ t f ρ N V L R z a b x y) : Pf Γ (numeralF z 0) 24 :=
  pad w.zeroLit (by decide)

theorem Scan.empty (w : Scan Γ t f ρ N V L R z a b x y) :
    Field Γ t f R (.lit 0) z :=
  ⟨.lit w.nz (by decide) w.zeroLit.arithmetic,w.less,trivial⟩

theorem Book.guard (q : Book Γ t f ρ N V L R)
    (val : Tree Γ t.slots f t.reg α z 3) (safe : avoids 11 α)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem z R) (2^231) → Field Δ t f R α z → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (guardAt α p)) (d+2) := by
  let H := t.view f (.lt α (.var 14))
  let e := Force.addContext Γ H
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have lt := Tree.readLess (t:=t) (f:=f) (q.base.map e) (val.map e) (q.radius.map e)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  exact (body e lt ⟨val.map e,pad lt (by decide),safe⟩).imp size

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPacket
section


/-! # Running the vector checks at the substitution packet's actual registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Logic.Special.Counter (separateSum)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Logic.Special.Counter.pushOutput from Hub.CodeRowLogicVacuous

def Scan.Run : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
    {N V L R z a b x y : Fin n}, Scan Γ t f ρ N V L R z a b x y →
      Fits Γ (t.view f Aux.checks) (2^237+2^235+2^233)

theorem scanPacket (run : Scan.Run) :
    Need fun Γ _ σ => Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound := by
  intro n Γ f formula c d v h k z R l C M w u L Z l₀ D M₀ r bounds _ _ small _ σ
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) bounds small
  rw [Aux.same]
  refine Fits.pad (Stage.fourChecks (d:=2^237+2^235+2^233+24) out.1.lim ?_) (by decide)
  intro m Δ g j a b x y ha hb hx hy
  have p := u.map j
  obtain ⟨_,_,wide⟩ := p.range
  have q := wide.span
  have e : Pf Δ (empty (g z)) 24 := by
    have s := q.zero
    rw [numeralF] at s
    exact s.enlarge (by decide) le_rfl
  have less := (separateSum (lookupBase.map p.scope) q.nz q.nx q.ni q.ny q.na q.nr
    q.first q.last q.hit).1
  let ρ := Stage.args4 (g ∘ σ) a b x y
  let ext := Force.addContext Δ (empty (g z))
  have o := Logic.Special.Counter.pushOutput (out.1.map j) a 16 (by decide)
  have o := Logic.Special.Counter.pushOutput o b 17 (by decide)
  have o := Logic.Special.Counter.pushOutput o x 18 (by decide)
  have o := Logic.Special.Counter.pushOutput o y 19 (by decide)
  have book : Book Δ check.four ρ (g ∘ f) (g d) (g v) (g L) (g R) :=
    ⟨p.scope,p.paid,.reg ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ q.nr,g l,g M,g C,g w,o,p.data⟩
  have inputs : Scan (empty (g z)::Δ) check.four ρ (g ∘ f) (g d) (g v) (g L) (g R)
      (g z) a b x y :=
    ⟨book.map ext,⟨.there (.there (.there (.here))),rfl,rfl⟩,⟨.there (.there (.here)),rfl,rfl⟩,⟨.there (.here),rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      (carry ext ha.num).arithmetic,(carry ext hb.num).arithmetic,
      (carry ext hx.num).arithmetic,(carry ext hy.num).arithmetic,
      AddSeed.extra (empty (g z)) q.nz,get List.mem_cons_self,
      AddSeed.extra (empty (g z)) less |>.enlarge (by decide) (by decide)⟩
  intro size
  exact pad ((run inputs size).inlineProof e) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPacket
