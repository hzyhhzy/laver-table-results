import Hub.CodeRowLogicSpecialKind
import Hub.TermVector
import Hub.CodeRowLogicReflCode
import Hub.CodeRowLogicMultipleConflict
import Hub.CodeRowUnarySubstDecode
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowTrailProof

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex
section



/-! # Evaluating the address and modulus at the missing row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Hub.ClassCost
open Alignment (Address)
open MP.Witness.Reach.Pure (Mod)
open Source.Forcing.Arithmetic (prodF)
open private Counter.binary from Hub.CodeRowLogicSpecialKind
open private DecoderArithmetic.Unpair.prodDepth from Hub.CodeAddSeedMul
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

variable {M i t : Fin n} {k : Nat}

theorem factorAt (A : Base Γ) (nm : AddSeed.Pf Γ (number M) 512)
    (ni : AddSeed.Pf Γ (number i) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s u B, Mod Δ (g M) (g i) s u B → Pf Δ .bot d) :
    Pf Γ .bot (d+5300) := by
  refine Trail.nextNumber (Q:=.bot) (d:=d+4300) A ni (of_decide_eq_true rfl) ?_
  intro m Θ f e s ns step
  have h : AddSeed.Pf Θ (ex (andF (number 0) (prodF (f M).succ s.succ 0))) 3000 :=
    AddSeed.pad ((A.map e).facts.data.mulAt (num e nm) (AddSeed.pad ns (by decide))) (by decide)
  refine Counter.binary (d:=d+1000) h (by rw [DecoderArithmetic.Unpair.prodDepth]; decide) ?_
  intro Ξ j nu mul
  have a := Force.comp e j
  refine Trail.nextNumber (Q:=.bot) (d:=d) (A.map a) nu (of_decide_eq_true rfl) ?_
  intro t Φ g i' B _ ss
  have v := Force.comp a i'
  have w := Force.comp j i'
  have d₀ := DecoderArithmetic.Values.succMap w step
  have d₁ := DecoderArithmetic.Unpair.prodMap i' mul
  exact use v (g s.succ) (g 0) B ⟨AddSeed.pad (num v ni) (by decide),d₀,d₁,ss⟩

theorem locate (A : Base Γ) (nm : AddSeed.Pf Γ (number M) 512)
    (nt : AddSeed.Pf Γ (number t) 512) (tag : AddSeed.Pf Γ (numeralF t k) 24)
    (nz : AddSeed.Pf Γ (number z) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i r w s u B,
      Address Δ k i (g z) (g x) (g y) (g t) r w → Mod Δ (g M) i s u B →
      Pf Δ .bot d) : Pf Γ .bot (d+15200) := by
  refine join (d:=d+11900) A nx ny ?_
  intro Θ e nw pw
  refine join (d:=d+8600) (A.map e) (num e nz) (AddSeed.pad nw (by decide)) ?_
  intro Ξ j nr pr
  have a := Force.comp e j
  refine join (d:=d+5300) (A.map a) (num a nt) (AddSeed.pad nr (by decide)) ?_
  intro Φ l ni pi
  have v := Force.comp a l
  refine factorAt (A.map v) (num v nm) ni ?_
  intro m Δ g i s u B md
  have r := Force.comp v i
  have h := Force.comp l i
  have k₁ := Force.comp j h
  have tg := DecoderArithmetic.Values.carry r tag
  have outer := DecoderArithmetic.Values.carry i pi
  have mid := DecoderArithmetic.Values.carry h pr
  have inner := DecoderArithmetic.Values.carry k₁ pw
  rw [Line.rename_num] at tg
  rw [Line.rename_pair] at outer mid inner
  exact use r (g 0) (g 1) (g 2) s u B
    ⟨tg.enlarge (by decide) le_rfl,outer.enlarge (by decide) (by decide),
      mid.enlarge (by decide) (by decide),inner.enlarge (by decide) (by decide)⟩ md

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableEmit
section




/-! # Emitting the compiled row under the actual comparison guard

Choose its three pair witnesses and evaluate its modulus under the
negation of the requested test. The client supplies just the semantic
decision at the resulting index under the length hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

private theorem numTree (p : Tree Γ t.slots f t.reg α z d) : Pf Γ (number z) 512 := by
  cases p with
  | reg _ n => exact n
  | lit n _ _ => exact n
  | binary n _ _ _ => exact n

theorem Output.writeWide (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d) (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 17000) := by
  intro size
  let T := t.view f (MatrixEval.Table.row j α β γ)
  let N := T.imp .bot
  have i := Force.addContext Γ N
  let cost := max (max d e) (2^230+2^226) + 2^224
  suffices denied : Strong.Pf (N::Γ) .bot (cost + 16100) by
    apply denied.impI.classical.enlarge _ (by unfold cost; omega)
    change depth T ≤ 2^245 at size
    simp only [Strong.K,price,N,depth]
    omega
  refine Strong.pad (locate (d:=cost+601) (a₀.A.map i) (extra N a₀.nfactor)
    (extra N nh) (extra N tag) (extra N (numTree (t:=t) az)) (extra N (numTree (t:=t) aa))
    (extra N (numTree (t:=t) ab)) ?_) (by omega)
  intro r Δ k ext u₀ r' w' s' y B' address md
  have ext' : Force.extend k Γ Δ := Force.comp i ext
  have emit : Issue Δ j (k z) (k a) (k b) (k h) (k l) (k M) (k v) e := by
    intro _ _ _ a' i' u₁ w₁ s₁ y₁ B₁ q m₁ lt
    exact issue (Force.comp ext' a') i' u₁ w₁ s₁ y₁ B₁ q m₁ lt
  have p := (a₀.map ext').atIndexWide hj (az.map ext') (aa.map ext') (ab.map ext')
    fz fa fb (Strong.carry ext' lz) (Strong.carry ext' la) (Strong.carry ext' lb)
    address md emit
  have no := Strong.carry ext (Strong.get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
  change Strong.Pf Δ (rename k ((t.view f (MatrixEval.Table.row j α β γ)).imp .bot)) 0 at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  exact Strong.pad (Strong.ap no (p (by rw [Stage.view,depth_rename] at size ⊢; exact size)))
    (by unfold cost; omega)

theorem Output.write (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) d) (la : Strong.Pf Γ (.mem a R) d)
    (lb : Strong.Pf Γ (.mem b R) d) (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max (max d e) (2^230+2^226) + 2^224 + 17000) :=
  a₀.writeWide hj nh tag (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb
    lz la lb issue

theorem Output.atSum (a₀ : Output Γ t f L R l M c v) (hj : j < 31)
    (nh : Pf Γ (number h) 512) (tag : Pf Γ (numeralF h j) 24)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (np : Pf Γ (number x) 512) (nu : Pf Γ (number y) 512) (nR : Pf Γ (number R) 512)
    (first : Pf Γ (plus z a x) 48) (last : Pf Γ (plus x b y) 48) (lt : Pf Γ (.mem y R) 48)
    (issue : Issue Γ j z a b h l M v e) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ))
      (max e (2^230+2^226) + 2^224 + 17000) := by
  obtain ⟨lz,la,lb⟩ := separateSum a₀.A (numTree (t:=t) az) (numTree (t:=t) aa) np
    (numTree (t:=t) ab) nu nR first last lt
  exact (a₀.write (d:=2^225) hj nh tag az aa ab fz fa fb
    (lz.enlarge (by decide) le_rfl) (la.enlarge (by decide) le_rfl)
    (lb.enlarge (by decide) le_rfl) issue).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableEmit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryMember
section



/-! # Reading and writing semantic unary comparison rows

The tag and three nested pairs use the same address as the logical
substitution test. Equality of addresses identifies the numerical
fields and forces the tag. A tag outside 0 and 1 therefore satisfies
both clauses of the test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Source.Forcing
open CodeInduction
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddress)
open private Line.rename_comp from Hub.ClassCost

variable {n m d j : Nat} {Γ : List (HF.Formula n)}
    {a b i U T D x z h r w z' a' b' : Fin n} {head form : Bool}

theorem toRow (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member head i U T D x) d) :
    Pf Γ (scannedRow head form U T D x z a b) (d+200) := by
  have v : Pf Γ (atIndex head form i U T D x) (d+24) := by
    have s := fit ((memberSize head i U T D x).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := atIndexSize head form i U T D x
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,scannedRowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private def seven (U T D x z a b : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Decoder.four x z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (scannedRow head form U T D x z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (scannedRow head form U T D x z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (seven U T D x z a b) (seven U T D x z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := scannedRowSize head form (0 : Fin 7) 1 2 3 4 5 6
  have l := Order.AtRank.congr C.env (scannedRow head form 0 1 2 3 4 5 6)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [scannedRowMap,scannedRowMap] at l
  exact pad (ap l p) (by omega)

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (scannedRow head form (g U) (g T) (g D) (g x) z a b) d) :
    Pf Γ (atIndex head form i U T D x) (d+14) := by
  let P := index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := atIndexSize head form i U T D x
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem atCase (q : Address Γ j i z a b h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (k : Bool)
    (src : (if k then 1 else 0) = j → Pf Γ (scannedRow head k U T D x z a b) d) :
    Pf Γ (atIndex head k i U T D x) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((scannedRowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [scannedRowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : (if k then 1 else 0) = j
  · have w := carry E (src same)
    rw [scannedRowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have L := Rejection.Gate.Label.ofPair C' (pad Q.label (by decide))
      (pad Q.outer (by decide)) (by omega)
    have o := L.deny (Force.sameContext Θ) same (by split <;> decide) t'.label t'.outer
    let R := scannedRow head k (f (g U)) (f (g T)) (f (g D)) (f (g x)) (f z') (f a') (f b')
    have sz : depth R ≤ 201 := scannedRowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem memberOf (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (scannedRow head form U T D x z a b) d) :
    Pf Γ (member head i U T D x) (max d (2^225)+3300) := by
  have each (k : Bool) : Pf Γ (atIndex head k i U T D x) (max d (2^225)+3214) := by
    refine atCase q C (by split <;> decide) k ?_
    intro e
    have eq : k = form := by cases k <;> cases form <;> first | rfl | contradiction
    exact eq.symm ▸ src
  have sm := fit ((memberSize head i U T D x).trans (by decide))
  exact pad ((each false).andI (each true) sm) (by omega)

theorem ofExtra (q : Address Γ j i z a b h r w) (C : MP.Context Γ U)
    (lo : 2 ≤ j) (hi : j ≤ 4) :
    Pf Γ (member head i U T D x) (2^226) := by
  have each (k : Bool) : Pf Γ (atIndex head k i U T D x) (max 0 (2^225)+3214) := by
    refine atCase q C hi k ?_
    intro h
    split at h <;> omega
  have sm := fit ((memberSize head i U T D x).trans (by decide))
  exact pad ((each false).andI (each true) sm) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompressed
section



/-! # Arithmetic read and write operations for unary comparison rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Rejection.Probe.Logic.Finite (Stage Bit)
open Rejection.Probe.Logic.Special.Alignment (Address)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L : Fin n} {head form : Bool}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

/-- The set of addresses is retained in the proof of the correspondence.
Only the length, modulus multiplier and product occur in the arithmetic code. -/
def Compressed (Γ : List (HF.Formula n)) (head : Bool) (U T D x l M v : Fin n) : Prop :=
  ∃ H, Pf Γ (Strong.law (code head) l H (Source.Forcing.Decoder.four U T D x)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Compressed.map (c : Compressed Γ head U T D x l M v) (e : Force.extend f Γ Δ) :
    Compressed Δ head (f U) (f T) (f D) (f x) (f l) (f M) (f v) := by
  obtain ⟨H,t,b⟩ := c
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw,Source.Forcing.Decoder.four_map] at p
  rw [Stage.map] at q
  exact ⟨f H,p,q⟩

private theorem select (law : Pf Γ (Strong.law (code head) l H (Source.Forcing.Decoder.four U T D x)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i l) (member head i U T D x))) 26 ∧
    Pf Γ ((andF (.mem i l) (member head i U T D x)).imp (.mem i H)) 26 := by
  let σ := Source.Forcing.Decoder.four U T D x
  have small := (codeSize head).trans (show 210 ≤ 1000 by decide)
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row (code head) l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row (code head) l H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testCode] at z
  exact z

theorem Compressed.read (c : Compressed Γ head U T D x l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (scannedRow head form U T D x z a b) (max d 1024+300) := by
  obtain ⟨H,t,g⟩ := c
  have b := Stage.hit g m il
  have b' : Pf Γ (Bit B H i l v) 1000 := b.enlarge (by decide) le_rfl
  have p := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have u := ap (select t i).1 (p.right (of_decide_eq_true rfl))
  have s : depth (andF (.mem i l) (member head i U T D x)) ≤ 4000 := by
    have := memberSize head i U T D x
    rw [depth_and,depth]
    omega
  exact pad (toRow q (u.right (fit s))) (by omega)

theorem Compressed.set (c : Compressed Γ head U T D x l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (member head i U T D x) d) :
    Pf Γ (Div B v) (max d 1024+200) := by
  obtain ⟨H,t,g⟩ := c
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have s : depth (andF (.mem i l) (member head i U T D x)) ≤ 4000 := by
    have := memberSize head i U T D x
    rw [depth_and,depth]
    omega
  have u := ap (select t i).2 (y.andI src (fit s))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

theorem Compressed.write (c : Compressed Γ head U T D x l M v)
    (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (scannedRow head form U T D x z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) :=
  pad (c.set m il (memberOf q C src)) (by omega)

theorem Compressed.extra {op : Nat} (c : Compressed Γ head U T D x l M v)
    (q : Address Γ op i z a b h r w) (lo : 2 ≤ op) (hi : op ≤ 4)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0) :
    Pf Γ (Div B v) (2^226+200) :=
  pad (c.set m il (ofExtra q C lo hi)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompressed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite
section



/-! # Emitting the auxiliary rows of the unary comparison table

A row of kind 2, 3 or 4 is present for any arguments inside the
radius. Pick the numerical label within the proof, then use the
same address calculation and bounded quotient as for kinds 0 and 1.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

variable {R : Fin n} {r' : Nat} {Δ : List (HF.Formula r')} {g : Fin n → Fin r'}

open Row.Unary.Alignment.Finite (Compressed)
open private atZero from Hub.CodeRowLogicSpecialKind
open private Line.rename_and from Hub.ClassCost

theorem chooseLabel (A : Base Γ) (hj : j ≤ 31) (sq : depth Q ≤ 2^245)
    (body : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ h, Pf Δ (number h) 0 → Pf Δ (numeralF h j) 0 →
        Strong.Pf Δ (rename g Q) d) : Strong.Pf Γ Q (d+1500*j+1000) := by
  induction j generalizing n d with
  | zero =>
    refine Strong.pad (atZero (d:=d) A sq ?_) (by omega)
    intro Δ e nz z
    exact body e 0 nz (by rw [numeralF]; exact z)
  | succ j ih =>
    refine Strong.pad (ih (d:=d+1060) A (by omega) sq ?_) (by omega)
    intro r Δ g e h nh tag
    refine Trail.nextNumber (d:=d+60) (A.map e) nh (by rw [depth_rename]; exact sq) ?_
    intro m Θ k w y ny sy
    have u := Values.carry w tag
    rw [Line.rename_num] at u
    have num : Pf Θ (numeralF y (j+1)) 60 := by
      have b : Build Θ (numeralF y (j+1)) AddSeed.K 60 := by
        rw [numeralF]
        apply Build.one (d:=48) (k h)
        rw [Line.rename_and,Line.rename_num]
        exact (DecoderArithmetic.done u).and (DecoderArithmetic.done (pad sy (by decide : 0 ≤ 24)))
      exact b (Values.fit ((literalSizeAll ..).trans (by omega)))
    let T := numeralF y (j+1)
    have l := Force.addContext Θ T
    have m' := Force.comp (Force.comp e w) l
    rw [Line.rename_comp]
    exact Strong.pad ((body (g:=k ∘ g) m' y (extra T ny) (get List.mem_cons_self)).inlineProof
      (num.enlarge (by decide) le_rfl)) (by omega)

variable {U T D N : Fin n} {head : Bool}

theorem Output.extra (a₀ : Output Γ t f L R l M c v) (lo : 2 ≤ j) (hi : j ≤ 4)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lz : Strong.Pf Γ (.mem z R) (2^231+2^225)) (la : Strong.Pf Γ (.mem a R) (2^231+2^225))
    (lb : Strong.Pf Γ (.mem b R) (2^231+2^225))
    (ctx : MP.Context Γ U) (data : Compressed Γ head U T D N l M v) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^231+2^229) := by
  intro size
  refine Strong.pad (chooseLabel (j:=j) (d:=2^231+2^225+2^224+17000) a₀.A (by omega) size ?_)
    (by omega)
  intro r Δ g e h nh tag
  have emit : Issue Δ j (g z) (g a) (g b) h (g l) (g M) (g v) (2^226+200) := by
    intro _ _ _ i _ _ _ _ _ _ address md lt
    have ext := Force.comp e i
    exact (data.map ext).extra address lo hi (ctx.map ext) md lt
  rw [Stage.view,Line.rename_comp]
  have out := (a₀.map e).write (by omega : j < 31) (pad nh (by decide)) (pad tag (by decide))
    (az.map e) (aa.map e) (ab.map e) fz fa fb
    (Strong.carry e lz) (Strong.carry e la) (Strong.carry e lb) emit
  exact Strong.pad (out (by rw [Stage.view,depth_rename] at size ⊢; exact size)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReader
section



/-! # Reading a unary comparison bit in a bounded scan

The index test supplies the length bound and the quotient supplies
divisibility. Both are needed to recover the semantic row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Logic.Special.Counter (Coordinate readBit Known knownLocation location payload divisor)
open Logic.Special.Alignment (Address)
open Row.Unary.Alignment (scannedRow scannedRowSize)
open Row.Unary.Alignment.Finite (Compressed)
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {head form : Bool}

variable {st : Trail.Stage B m}

theorem readEntry (A : Base Γ) (table : Compressed Γ head U T D a l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (scannedRow head form U T D a z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view f (.lt (location j α β γ) (.var 2))
  let R := st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))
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
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := scannedRowSize head form U T D a z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (scannedRow head form U T D a z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReader

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterPacket
section



/-! # One prechosen comparison table for the unary rejection test

The four parameters are bounded by s independently of the later search
limit. At each admissible limit the same witnesses therefore pass all
four bounded existential guards, including after renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MP.Witness.Reach (Base)
open Trail (Stage Fits Small)
open AddSeed (Pf)
open Logic.Special.Counter (Entry)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {c d v x y a r s R l C M : Fin n} {ρ : Fin 17 → Fin n}

def check := (((One.stage.push 14).push 2).push 3).push 4

def table (ρ : Fin 17 → Fin n) (R l C M : Fin n) : Fin 21 → Fin n :=
  Fin.cases M (Fin.cases C (Fin.cases l (Fin.cases R ρ)))

def covers := Logic.Special.Counter.covers

def fails := P.either (Logic.Special.Counter.absent 1)
  (.both (.eq (.var 7) (.lit 31)) (.neg (MatrixEval.Table.row 4 (.var 10) (.var 12) (.lit 0))))

def bound : Nat := 2^237 + 2^236

def Valid (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (R l C M : Fin n) : Prop :=
  let u := table ρ R l C M
  Fits Γ (check.view u covers) bound ∧
  Fits Γ (check.view u (.lt (.var 12) (.var 14))) bound ∧
  Fits Γ (check.view u (.lt (.var 10) (.var 14))) bound ∧
  Fits Γ (check.view u MatrixEval.RejectPath.Unary.extraCheck) bound ∧
  Fits Γ (check.view u MatrixEval.RejectPath.Unary.closeCheck) bound ∧
  Fits Γ (check.view u fails) bound

structure Packet (Γ : List (HF.Formula n)) (s R l C M : Fin n) : Prop where
  index : Pf Γ (number s) 0
  radius : Entry Γ s R
  length : Entry Γ s l
  value : Entry Γ s C
  modulus : Entry Γ s M

theorem Packet.access {L : Fin m} (p : Packet Γ s R l C M)
    (e : Force.extend g Γ Δ) (A : Base Δ)
    (nl : Pf Δ (number L) 0) (H : Pf Δ (.mem (g s) L) 0) :
    Small Δ L (g R) (2^230) ∧ Small Δ L (g l) (2^230) ∧
    Small Δ L (g C) (2^230) ∧ Small Δ L (g M) (2^230) :=
  ⟨p.radius.access e A p.index nl H, p.length.access e A p.index nl H,
    p.value.access e A p.index nl H, p.modulus.access e A p.index nl H⟩

theorem send {L : Fin n} (lim : One.stage.Limit ρ L)
    (bR : Small Γ L R (2^230)) (bl : Small Γ L l (2^230))
    (bC : Small Γ L C (2^230)) (bM : Small Γ L M (2^230))
    (u : Valid Γ ρ R l C M) :
    Fits Γ (One.stage.view ρ MatrixEval.RejectPath.Unary.missing) (2^238) := by
  let p := P.both covers (.both (.lt (.var 12) (.var 14))
    (.both (.lt (.var 10) (.var 14)) (.both MatrixEval.RejectPath.Unary.extraCheck
      (.both MatrixEval.RejectPath.Unary.closeCheck fails))))
  obtain ⟨size,terms,arity,extra,closed,miss⟩ := u
  have e := lim.push R 14
  have a := e.push l 2
  have w := Stage.pick (j:=4) (p:=p) (a.push C 3) bM
    (Stage.both size (Stage.both terms (Stage.both arity
      (Stage.both extra (Stage.both closed miss)))))
  have j := Stage.pick (j:=3) (p:=.ex 4 p) a bC w
  have i := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) e bl j
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) lim bR i).pad (by decide)

theorem Packet.missing {f : Fin 17 → Fin n} (p : Packet Γ s R l C M)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → Base Δ → ∀ L Z l₀ D M₀,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (.mem (g s) L) 0 →
      Valid Δ (One.slots L Z (g (f 12)) l₀ D M₀ (g (f 11)) (g (f 6))
        (g (f 5)) (g (f 4)) (g c) (g d) (g v) (g x) (g y) (g a) (g r))
        (g R) (g l) (g C) (g M)) :
    Missing Γ f c d v x y a r s := by
  intro m Δ g e A L Z l₀ D M₀ b H
  obtain ⟨bR,bl,bC,bM⟩ := p.access e A b.nl H
  have h := ((((Trail.onPath L Z (g (f 12)) l₀ D M₀).push (g (f 11)) 5).push
    (g (f 6)) 6).push (g (f 5)) 7).push (g (f 4)) 8
  have lim := ((((((h.push (g c) 9).push (g d) 10).push (g v) 12).push
    (g x) 13).push (g y) 21).push (g a) 22).push (g r) 23
  exact send lim bR bl bC bM (run e A L Z l₀ D M₀ b H)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterPacket

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpan
section



/-! # The three opening bounds of a unary comparison table

In addition to the requested comparison at index 0+x+y, the scanner
bounds the substitution and arity fields by the very same radius.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open AddSeed (Pf pad)
open Calc (Tree)
open DecoderArithmetic.Values (num carry)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {R z i a x y v d : Fin n}

structure Wide (Γ : List (HF.Formula n)) (R z i a x y v d : Fin n) : Prop where
  span : Span Γ R z i a x y
  nv : Pf Γ (number v) 512
  nd : Pf Γ (number d) 512
  term : Pf Γ (.mem v R) 48
  count : Pf Γ (.mem d R) 48

theorem Wide.map (w : Wide Γ R z i a x y v d) (e : Force.extend g Γ Δ) :
    Wide Δ (g R) (g z) (g i) (g a) (g x) (g y) (g v) (g d) :=
  ⟨w.span.map e, num e w.nv, num e w.nd, carry e w.term, carry e w.count⟩

theorem Wide.tests (w : Wide Γ R z i a x y v d) (A : Base Γ)
    {L Z X l₀ D M₀ j h k u c t r l C M : Fin n} :
    let σ := table (One.slots L Z X l₀ D M₀ j h k u c d v x y t r) R l C M
    Fits Γ (check.view σ covers) bound ∧
    Fits Γ (check.view σ (.lt (.var 12) (.var 14))) bound ∧
    Fits Γ (check.view σ (.lt (.var 10) (.var 14))) bound := by
  let σ := table (One.slots L Z X l₀ D M₀ j h k u c d v x y t r) R l C M
  let T := Tree Γ check.slots σ check.reg
  have v₀ : T (.lit 0) z 0 := .lit w.span.nz (by decide) w.span.zero
  have vx : T (.var 13) x 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ w.span.nx
  have vy : T (.var 21) y 1 := .reg ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩ w.span.ny
  have vv : T (.var 12) v 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩ w.nv
  have vd : T (.var 10) d 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))),rfl,rfl⟩ w.nd
  have vr : T (.var 14) R 0 := .reg ⟨(.there (.there (.there .here))),rfl,rfl⟩ w.span.nr
  have sum := Tree.add w.span.na w.span.last (Tree.add w.span.ni w.span.first v₀ vx) vy
  exact ⟨(Tree.checkLess (t:=check) A sum vr w.span.hit (by decide) (by decide)).pad (by decide),
    (Tree.checkLess (t:=check) A vv vr w.term (by decide) (by decide)).pad (by decide),
    (Tree.checkLess (t:=check) A vd vr w.count (by decide) (by decide)).pad (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpanBuild
section



/-! # A single radius meeting all three guards of the unary checker

Take the successor of a maximum of the sum, substitution and arity. The
maximum is taken before the bounded search chooses its limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span withSpan)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry)
open DecoderArithmetic.Unpair (before)
open SetArithmetic (rename)
open private Line.rename_or from Hub.ClassCost

variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {R z i a x y v d : Fin n}

private theorem fitRadius (A : Base Γ)
    (na : AddSeed.Pf Γ (number a) 0)
    (nv : AddSeed.Pf Γ (number v) 0)
    (nd : AddSeed.Pf Γ (number d) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (.mem (f a) R) 48 →
      AddSeed.Pf Δ (.mem (f v) R) 48 →
      AddSeed.Pf Δ (.mem (f d) R) 48 → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^227) := by
  let xs := [a,v,d]
  have nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0 := by
    intro x h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption
  refine pad (Trail.maximum (d:=e+2^226+2^224) (Q:=.bot) A xs na nums (of_decide_eq_true rfl) ?_)
    (by change e+2^226+2^224+6000*3 ≤ e+2^227;omega)
  intro Δ j M nm bound
  refine pad (Trail.nextNumber (d:=e+3*(2^224+2^223+1000)) (Q:=.bot) (A.map j) nm
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Θ f k R nn succ
  have below : ∀ x ∈ xs, Pf Θ (.mem (f x) R) (2^224+2^223+1000) := by
    intro x hx
    have b := carry k (bound x hx)
    unfold before at b
    rw [Line.rename_or,rename,rename] at b
    have p := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad succ (by decide)) (f x)).2 b
    exact p.enlarge (show AddSeed.K ≤ Strong.K by decide) (by simp only [xs,List.length_cons,List.length_nil]; decide)
  let P := HF.Formula.mem (f a) R
  let V := HF.Formula.mem (f v) R
  let D := HF.Formula.mem (f d) R
  have i := Force.comp (Force.addContext Θ P)
    (Force.comp (Force.addContext (P :: Θ) V) (Force.addContext (V :: P :: Θ) D))
  have h := use (Force.comp (Force.comp j k) i) R (num i nn)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have r := ((h.inlineProof (extra V (extra P (below d (by simp [xs]))))).inlineProof
    (extra P (below v (by simp [xs])))).inlineProof (below a (by simp [xs]))
  exact pad r (by omega)

private theorem beyond (A : Base Γ) (w : Span Γ R z i a x y)
    (nv : AddSeed.Pf Γ (number v) 0)
    (nd : AddSeed.Pf Γ (number d) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r, AddSeed.Pf Δ (number r) 0 →
      Wide Δ r (f z) (f i) (f a) (f x) (f y) (f v) (f d) → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^227 + 512) := by
  have t := Force.addContext Γ (number a)
  have out : Pf (number a :: Γ) .bot (e + 2^227) := by
    refine fitRadius (A.map t) (a:=a) (AddSeed.get List.mem_cons_self) (num t nv) (num t nd) ?_
    intro m Δ f k r nr hit term count
    have j := Force.comp t k
    have u := w.map j
    exact use j r nr ⟨⟨AddSeed.pad nr (by decide),u.nz,u.nx,u.ny,u.ni,u.na,
      u.zero,u.first,u.last,hit⟩,AddSeed.pad (num j nv) (by decide),
      AddSeed.pad (num j nd) (by decide),term,count⟩
  exact pad (out.inlineProof (w.na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

theorem withWide (A : Base Γ)
    (nz : AddSeed.Pf Γ (number z) 512) (ez : AddSeed.Pf Γ (numeralF z 0) 24)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (nv : AddSeed.Pf Γ (number v) 0) (nd : Pf Γ (number d) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r i a, AddSeed.Pf Δ (number r) 0 →
      Wide Δ r (f z) i a (f x) (f y) (f v) (f d) → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^228) := by
  let X := number x
  let Y := number y
  let D := number d
  have j := Force.comp (Force.addContext Γ X)
    (Force.comp (Force.addContext (X :: Γ) Y) (Force.addContext (Y :: X :: Γ) D))
  have out : Pf (D :: Y :: X :: Γ) .bot (e+2^227+512+9000) := by
    refine withSpan (x:=x) (y:=y) (z:=z) (A.map j) (num j nz)
      (AddSeed.extra D (AddSeed.extra Y (AddSeed.extra X ez)))
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self)) ?_
    intro m Δ f k r i a _ w
    have t := Force.comp j k
    refine beyond (A.map t) w (num t nv) (num k (x:=d) (AddSeed.get List.mem_cons_self)) ?_
    intro l Ξ g h R nR b
    exact use (Force.comp t h) R (g i) (g a) nR b
  exact pad (((out.inlineProof (extra Y (extra X nd))).inlineProof (extra X ny)).inlineProof nx)
    (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpanBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBuild
section




/-! # The compressed comparison table for a binder or strengthening

Separate the semantic rows at the chosen length. The arithmetic product
for the resulting subset supplies the data bits. Its successor is the
value stored in the scanner's register. The bound used by the tester
is a maximum of the four numbers actually passed to the scanner.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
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
open Row.Unary.Alignment.Finite (Compressed code codeSize)
open Logic (Paid)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {head : Bool}

theorem withCompressed (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Logic.Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Logic.Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF (code head)) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D x : Fin n)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Compressed Δ head (f U) (f T) (f D) (f x) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let σ := Source.Forcing.Decoder.four U T D x
  let P := Strong.law (code head) l.succ 0 (Fin.succ ∘ σ)
  let Θ := P :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ P
  have small := (codeSize head).trans (show 210 ≤ 1000 by decide)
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
    exact body (Force.comp j e) M v nm nv ⟨g 0,t,s⟩
  exact pad (y.exE (p:=P) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem build (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D x : Fin n) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v c, Packet Δ s (g r) (g l) c M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
      Compressed Δ head (g U) (g T) (g D) (g x) (g l) M v → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  have test : code head ∈ additional := by cases head <;> simp [additional]
  refine withCompressed (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ test) (AddSeed.pad nl (by decide)) T D x sz ?_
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

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec
section



/-! # The graph of free variables after generalisation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

theorem markedMap (f : Fin n → Fin m) : rename f (marked a) = marked (f a) := rfl

theorem shiftValueMap (f : Fin n → Fin m) :
    rename f (shiftValue T τ h i x) = shiftValue (f T) (f τ) (f h) (f i) (f x) := by
  simp only [shiftValue,tagged,Line.rename_and,Line.rename_ex,Line.rename_or,rename,
    Line.rename_num,Line.rename_pair,Line.rename_number,tripleMap]
  rfl

theorem shiftGraphMap (f : Fin n → Fin m) :
    rename f (shiftGraph T τ h N a) = shiftGraph (f T) (f τ) (f h) (f N) (f a) := by
  simp only [shiftGraph,iffF,tagged,Line.rename_and,Line.rename_ex,rename,Line.rename_number,
    Line.rename_num,Line.rename_pair,Order.renameEntry,shiftValueMap]
  rfl

theorem shiftValueDepth (T τ h i x : Fin n) : depth (shiftValue T τ h i x) ≤ 900 := by
  have t := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+2)) 1
  have si : depth (successor 0 i.succ) = 7 := rfl
  have ei : depth (empty i) = 2 := rfl
  simp only [shiftValue,DecoderLookup.orDepth,depth_and,depth_ex,depth,si,ei,DecoderLookup.numberDepth,
    GuardRewrite.Lookup.tripleDepth]
  omega

theorem shiftGraphDepth (T τ h N a : Fin n) : depth (shiftGraph T τ h N a) ≤ 950 := by
  have t := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+2)) 1
  have d := shiftValueDepth T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0
  simp only [shiftGraph,DecoderLookup.iffDepth,depth_and,depth,entryDepth,DecoderLookup.numberDepth]
  omega

open HistoryAgreement.Graph (Ground)

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (assignFields U T τ h N a) = assignFields (f U) (f T) (f τ) (f h) (f N) (f a) := by
  simp only [assignFields,Line.rename_and,rename,markedMap,shiftGraphMap]

theorem assignMap (f : Fin n → Fin m) :
    rename f (assignAt U T τ h N) = assignAt (f U) (f T) (f τ) (f h) (f N) := by
  rw [assignAt,Line.rename_ex,fieldsMap]
  rfl

theorem evalAssign (σ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test assignTest σ i = assignAt (σ 0) (σ 1) (σ 2) (σ 3) i := by
  rw [Strong.test,assignTest,assignMap]
  rfl

theorem assignByInduction (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (ni : Pf Γ (number i) 512)
    (zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {z : Fin m}, Pf Δ (empty z) 24 → Pf Δ (number z) 512 →
        Pf Δ (assignAt (f U) (f T) (f τ) (f h) z) d)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {z j : Fin m}, Pf Δ (successor z j) 24 → Pf Δ (number z) 512 → Pf Δ (number j) 512 →
      Pf Δ (assignAt (f U) (f T) (f τ) (f h) z) 51 →
        Pf Δ (assignAt (f U) (f T) (f τ) (f h) j) d) :
    Pf Γ (assignAt U T τ h i) (d+2000) := by
  let σ := Source.Forcing.Decoder.four U T τ h
  have a : Strong.Cases Γ assignTest σ d :=
    ⟨assignTestDepth.trans (by decide),by
      intro m Δ f e z o nz
      rw [evalAssign]
      exact zero e o nz,by
      intro m Δ f e z j s nz nj ih
      rw [evalAssign] at ih ⊢
      exact step e s nz nj ih⟩
  refine pad (Strong.withDomain (d:=d+648) G.site.region
    (p:=assignAt U T τ h i) ((assignSize _ _ _ _ _).trans (by decide)) ?_) (by omega)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (DecoderArithmetic.Values.closedMap ext paid)
    (y:=f i) (Strong.carry ext ni)
  rw [evalAssign] at u
  rw [assignMap]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignMarked
section



/-! # A marked graph cannot be the ordered pair representing a stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open private AddSeed.scope AddSeed.scopeEnv AddSeed.scopeMem AddSeed.witnesses
  AddSeed.openOrdered AddSeed.partsOf from Hub.CodeAddSeedBase
open AddSeed (Env Pf get pad extra ap raise)
variable {n : Nat} {Γ : List (HF.Formula n)} {z t w x y s b : Fin n}

private theorem clash (E : Env Γ) (zero : Pf Γ (empty z) 24)
    (eq : Pf Γ (.eq z s) 0) (h : Pf Γ (.mem x s) 80) :
    Pf Γ .bot 82 := by
  have a := ap (E.mem (E.refl x) (E.symm eq)) h
  exact ((zero.allE x).mp a).enlarge (of_decide_eq_true rfl) (by decide)

private theorem contradiction (E : Env Γ) (zero : Pf Γ (empty z) 24)
    (mem : Pf Γ (.mem z w) 24) (a : AddSeed.Parts Γ x y w s b) :
    Pf Γ .bot 106 := by
  have c₁ := clash (E.push (.eq z s)) (extra _ zero) (s:=s)
    (get List.mem_cons_self) (extra _ (E.rightMem a.singleton))
  have c₂ := clash (E.push (.eq z b)) (extra _ zero) (s:=b)
    (get List.mem_cons_self) (extra _ (E.rightMem a.both))
  exact AddSeed.orCases (AddSeed.doubletonOut a.outer mem) c₁ c₂
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem noOrdered (E : Env Γ) (m : Pf Γ (marked w) 0)
    (o : Pf Γ (ordered x y w) 24) : Pf Γ .bot 250 := by
  let P := andF (empty (0 : Fin (n+1))) (.mem 0 w.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  let Ξ := AddSeed.scope Δ x.succ y.succ w.succ
  have k := AddSeed.scopeEnv (E.next P) x.succ y.succ w.succ
  have a : AddSeed.Parts Ξ x.succ.succ.succ y.succ.succ.succ w.succ.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have u : Pf Ξ (andF (empty 2) (.mem 2 w.succ.succ.succ)) 0 :=
    get (AddSeed.scopeMem (Γ:=Δ) (p:=P) List.mem_cons_self x.succ y.succ w.succ)
  have t := contradiction k (u.left (of_decide_eq_true rfl))
    (u.right (of_decide_eq_true rfl)) a
  have v : Pf Δ (ordered x.succ y.succ w.succ) 24 := AddSeed.raise P o
  have r := AddSeed.openOrdered (p:=.bot) v t (of_decide_eq_true rfl) (by decide)
  exact m.exE (p:=P) (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem impossible (E : Env Γ) (m : Pf Γ (marked w) 0) :
    Pf Γ ((Lookup.pair w).imp .bot) 348 := by
  let P := Lookup.pair w
  let q := ordered (1 : Fin (n+2)) 0 w.succ.succ
  let Δ := ex q :: (P :: Γ).map (rename Fin.succ)
  let Ξ := q :: Δ.map (rename Fin.succ)
  have u : Pf Ξ (marked w.succ.succ) 0 := AddSeed.raise q (AddSeed.raise (ex q) (extra P m))
  have r := noOrdered (((E.push P).next (ex q)).next q) u
    (x:=1) (y:=0) (get List.mem_cons_self)
  have h : Pf Δ (ex q) 0 := get List.mem_cons_self
  have v := h.exE (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have a : Pf (P :: Γ) P 0 := get List.mem_cons_self
  exact (a.exE (q:=.bot) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)).impI.enlarge
    (of_decide_eq_true rfl) (by decide)

theorem markedNotPair (E : Env Γ) (m : Strong.Pf Γ (marked w) 0) :
    Strong.Pf Γ ((Lookup.pair w).imp .bot) 348 := by
  have p := impossible (E.push (marked w)) (w:=w) (get List.mem_cons_self)
  exact (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof m

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignMarked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignGraph
section



/-! # Reading a graph recording the transferred free variables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

theorem freeTagMap (f : Fin n → Fin m) :
    rename f (tagged 1 a i) = tagged 1 (f a) (f i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

namespace ShiftGraph

def point (T t h N s i a x : Fin n) :=
  iffF (entry s a x) (andF (.mem i N) (shiftValue T t h i x))

theorem pointMap (f : Fin n → Fin m) :
    rename f (point T t h N s i a x) =
      point (f T) (f t) (f h) (f N) (f s) (f i) (f a) (f x) := by
  simp only [point,iffF,Line.rename_and,rename,Order.renameEntry,shiftValueMap]

theorem pointSize (T t h N s i a x : Fin n) :
    depth (point T t h N s i a x) ≤ 920 := by
  have := shiftValueDepth T t h i x
  simp only [point,iffDepth,entryDepth,depth_and,depth]
  omega

theorem atValue (g : Pf Γ (shiftGraph T t h N s) 0) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (x : Fin n) :
    Pf Γ (iffF (entry s a x) (andF (.mem i N) (shiftValue T t h i x))) 600 := by
  change Pf Γ (.all (.imp (number 0) (.all (.imp (tagged 1 0 1)
    (.all (point T.succ.succ.succ t.succ.succ.succ h.succ.succ.succ N.succ.succ.succ
      s.succ.succ.succ 2 1 0)))))) 0 at g
  have a₁ := (g.allE i).enlarge (max_le le_rfl (fit ((shiftGraphDepth ..).trans
    (by decide)))) le_rfl
  have atI : Pf Γ (.all (.imp (tagged 1 0 i.succ)
      (.all (point T.succ.succ t.succ.succ h.succ.succ N.succ.succ s.succ.succ
      i.succ.succ 1 0)))) 513 := by
    rw [rename,Line.rename_number,rename,rename,freeTagMap,rename,pointMap] at a₁
    exact ap a₁ ni
  have atC : Pf Γ (.all (point T.succ t.succ h.succ N.succ s.succ i.succ a.succ 0)) 516 := by
    have c := (atI.allE a).enlarge (max_le le_rfl (fit (by
      have := MP.Tag.tagSize (k:=1) (by decide) 0 i.succ
      have := pointSize T.succ.succ t.succ.succ h.succ.succ N.succ.succ s.succ.succ i.succ.succ 1 0
      simp only [depth]
      omega))) le_rfl
    rw [rename,freeTagMap,rename,pointMap] at c
    exact ap c tag
  have b := (atC.allE x).enlarge (max_le le_rfl (fit (by
    have := pointSize T.succ t.succ h.succ N.succ s.succ i.succ a.succ 0
    rw [depth]; omega))) le_rfl
  rw [pointMap] at b
  exact pad b (by decide)

end ShiftGraph

def alt (T t i x : Fin n) :=
  ex (andF (number 0) (andF (successor 0 i.succ)
    (ex (andF (tagged 1 0 1) (tripleF T.succ.succ 0 t.succ.succ x.succ.succ)))))

theorem shiftCases (p : Pf Γ (shiftValue T t h i x) 0) (sz : depth P ≤ 1500)
    (base : Pf (andF (empty i) (.eq x h) :: Γ) P d)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j c, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (tagged 1 c j) 0 → Pf Δ (tripleF (f T) c (f t) (f x)) 0 →
      Pf Δ (rename f P) d) :
    Pf Γ P (d+400) := by
  let W := alt T t i x
  let Q := andF (tagged 1 (0 : Fin (n+2)) 1)
    (tripleF T.succ.succ 0 t.succ.succ x.succ.succ)
  let R := andF (number (0 : Fin (n+1))) (andF (successor 0 i.succ) (ex Q))
  let H := R :: (W :: Γ).map (rename Fin.succ)
  let S := number (0 : Fin (n+1))
  let U := successor 0 i.succ
  let Ξ := U :: S :: H
  let A := tagged 1 (0 : Fin (n+2)) 1
  let B := tripleF T.succ.succ 0 t.succ.succ x.succ.succ
  have tagSmall : depth A ≤ 150 := tagOneSize ..
  have sq : depth Q ≤ 160 := by
    change depth (andF A B) ≤ 160
    rw [depth_and,show depth B = 30 from rfl]; omega
  have su : depth (andF U (ex Q)) ≤ 170 := by
    rw [depth_and,depth_ex,show depth U = 7 from rfl]; omega
  have sr : depth R ≤ 180 := by
    change depth (andF S (andF U (ex Q))) ≤ 180
    rw [depth_and,show depth S = 19 from rfl]; omega
  have sw : depth W ≤ 190 := by
    change depth (ex R) ≤ 190
    rw [depth_ex]; omega
  have sw' : depth (orF (andF (empty i) (.eq x h)) W) ≤ 800 := by
    exact (shiftTight T t h i x).trans (by decide)
  refine pad (Rejection.Trail.Native.casesAt (R:=W) (d:=d+300) p
    sw' (room (sz.trans (by decide))) (pad base (by omega)) ?_) (by omega)
  let Φ := Q :: Ξ.map (rename Fin.succ)
  have j := Force.comp (Force.addContext Γ W) (bind (W :: Γ) R)
  have k := Force.comp j (Force.comp (Force.addContext H S) (Force.addContext (S::H) U))
  have l := Force.comp (bind Ξ Q) (Force.comp (Force.addContext Φ A) (Force.addContext (A::Φ) B))
  have l₀ := Force.comp k l
  have sz' : price (rename Fin.succ P) + 64 ≤ Strong.K := room (by rw [depth_rename]; omega)
  have u : Pf Ξ S 0 := get (.tail _ List.mem_cons_self)
  have w : Pf Ξ U 0 := get List.mem_cons_self
  have t₁ := step l₀ 1 0 (carry l u) (carry l w)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v : Pf Φ Q 0 := get List.mem_cons_self
  have k₁ : Pf Φ (rename Fin.succ (rename Fin.succ P)) (24+(24+d)) := by
    rw [Line.rename_comp]
    exact (t₁.inlineProof (extra A (v.right (fit (sq.trans (by decide)))))).inlineProof
      (v.left (fit (sq.trans (by decide))))
  have a : Pf H R 0 := get List.mem_cons_self
  have b := a.right (fit (sr.trans (by decide)))
  have c := b.right (fit (su.trans (by decide)))
  have z := (extra U (extra S c)).exE (q:=rename Fin.succ P)
    k₁ (room (by rw [depth_ex]; omega)) sz'
  have o := (z.inlineProof (extra S (b.left (fit (su.trans (by decide)))))).inlineProof
    (a.left (fit (sr.trans (by decide))))
  have v : Pf (W :: Γ) W 0 := get List.mem_cons_self
  exact pad (v.exE (p:=R) (q:=P) o (room (sw.trans (by decide))) (room (sz.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUnique
section




/-! # Uniqueness of the transferred value

The two occurrences of the predecessor and its tagged code can come
from different existential witnesses. Identify both before applying
uniqueness of a variable lookup in the old term table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

private theorem absurdSucc (A : Base Γ) (p : Pf Γ (empty i) 24)
    (u : Pf Γ (successor j i) 0) (size : depth P ≤ 300) :
    Pf Γ P 640 := by
  have n := AddAdvance.selfMember (A.facts.data.basis.env.push (successor j i))
    (a:=j) (b:=i) (AddSeed.get List.mem_cons_self)
  have m := (n.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u
  have e : Pf Γ ((HF.Formula.mem j i).imp .bot) 26 :=
    (p.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  apply (extra (P.imp .bot) (ap e m)).impI.classical.enlarge _ (by decide)
  simp only [price,depth,Strong.K]; omega

theorem atZero (A : Base Γ) (zero : Pf Γ (empty i) 24)
    (p : Pf Γ (shiftValue T t h i x) 0) : Pf Γ (.eq x h) 1040 := by
  refine shiftCases (d:=640) p (of_decide_eq_true rfl) ?_ ?_
  · have a : Pf (andF (empty i) (.eq x h)::Γ) (andF (empty i) (.eq x h)) 0 :=
      get List.mem_cons_self
    exact pad (a.right (of_decide_eq_true rfl)) (by decide)
  intro m Δ f k j c _ u _ _
  exact absurdSucc (A.map k) (carry k zero) u (of_decide_eq_true rfl)

theorem atNext (A : Base Γ) (succ : Pf Γ (successor j i) 0)
    (code : Pf Γ (tagged 1 c j) 0)
    (p : Pf Γ (shiftValue T t h i x) 0) :
    Pf Γ (tripleF T c t x) 520400 := by
  refine shiftCases (d:=520000) p (of_decide_eq_true rfl) ?_ ?_
  · let P := andF (empty i) (.eq x h)
    have a : Pf (P::Γ) P 0 := get List.mem_cons_self
    exact pad (absurdSucc (A.map (Force.addContext Γ P)) (a.left (of_decide_eq_true rfl))
      (extra P succ) (of_decide_eq_true rfl)) (by decide)
  intro m Δ f k j' c' _ u tag r
  have B := A.map k
  have s := Rejection.Flag.samePred B (pad u (by decide)) (pad (carry k succ) (by decide))
  exact moveCode B r (freeCodeSame B tag (MP.Tag.mapTag k code) s)

theorem shiftUnique (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192)
    (p : Pf Γ (shiftValue T t h i x) 0)
    (q : Pf Γ (shiftValue T t h i y) 0) : Pf Γ (.eq x y) (2^234) := by
  refine pad (shiftCases (P:=.eq x y) (d:=2^233) p (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · let Z := andF (empty i) (.eq x h)
    have a : Pf (Z::Γ) Z 0 := get List.mem_cons_self
    have B := A.map (Force.addContext Γ Z)
    have b := atZero B (a.left (of_decide_eq_true rfl)) (extra Z q)
    exact pad (Order.AtRank.trans (by decide) B.eq (a.right (of_decide_eq_true rfl))
      (Order.AtRank.symm (by decide) B.eq b)) (by decide)
  intro m Δ f k j c _ u tag r
  have yval := carry k q
  rw [shiftValueMap] at yval
  have v := atNext (A.map k) u tag yval
  let C := number c
  let Z := tripleF (f T) c (f t) (f y)
  have w := Force.comp k (Force.comp (Force.addContext Δ C) (Force.addContext (C::Δ) Z))
  have l := carry w terms
  rw [Line.rename_comp,SetArithmetic.two_map] at l
  have e := Rejection.Term.variableUnique (A.map w) (G.map w) l (carry w live)
    (a:=c) (get (.tail _ List.mem_cons_self)) (extra Z (extra C tag)) (by decide)
    (extra Z (extra C r)) (x:=f y) (get List.mem_cons_self)
  exact pad ((e.inlineProof (extra C v)).inlineProof (freeCodeNumber tag)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBasic
section


/-! # Looking up a variable at the bottom of a stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)

open MP.Witness.Reach (Base)
open GuardRewrite (Bi)

private theorem atBase (no : Pf Γ ((pair s).imp .bot) 0)
    (w : Pf Γ (reason g x s a) 0) : Pf Γ (entry s a x) 524 := by
  refine casesAt (d:=500) (P:=base x s a) (R:=down g x s a)
    w (by lookupSize) (of_decide_eq_true rfl) ?_ ?_
  · have r : Pf (base x s a :: Γ) (base x s a) 0 := get List.mem_cons_self
    exact pad (r.right (of_decide_eq_true rfl)) (by decide)
  · let D := down g x s a
    have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    refine pad (openDown (d:=256) (P:=entry s a x) t (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i h y l _
    have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i (extra D no)
    have b := ap u (pairIntro l)
    rw [Order.renameEntry]
    exact (extra ((entry (f s) (f a) (f x)).imp .bot) b).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

private theorem atRaw (no : Pf Γ ((pair s).imp .bot) 0)
    (w : Pf Γ (raw s a x) 0) : Pf Γ (entry s a x) 1000 := by
  refine pad (openAt (P:=entry s a x) (d:=800) w (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i g h y
  let R := reason g (f x) (f s) (f a)
  have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i no
  have v := atBase (g:=g) (x:=f x) (a:=f a) (extra R u) (get List.mem_cons_self)
  rw [Order.renameEntry]
  exact pad (v.inlineProof (read h y)) (by decide)

theorem basic (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (no : Pf Γ ((pair s).imp .bot) 0) (a x : Fin n) :
    Bi Γ (raw s a x) (entry s a x) Strong.K (2^228) := by
  let P := raw s a x
  let Q := entry s a x
  apply Bi.ofProofs
  · have l := atRaw (a:=a) (x:=x) (extra P no) (get List.mem_cons_self)
    unfold P at l
    exact l.impI.enlarge (max_le le_rfl (fit (by lookupSize))) (by decide)
  · have t : Pf (Q :: Γ) P 21000 := by
      refine blank (A.map (Force.addContext Γ Q)) (.tail _ paid) s a x ?_
      intro m Δ f i g
      have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i (extra Q no)
      have z : Pf Δ (entry (f s) (f a) (f x)) 0 :=
        carry i (get (p:=Q) List.mem_cons_self)
      exact pad (Fits.left _ ((done u).and (done z)) (by lookupSize)) (by decide)
    unfold P Q at t
    exact t.impI.enlarge (max_le le_rfl (fit (by lookupSize))) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBasic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignConsumer
section




/-! # Every free variable read from a shifted graph has the assigned value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Hub.ClassCost
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open GuardRewrite.Lookup (raw rawDepth originalOnly originalOnlyDepth)

structure Shifted (Γ : List (HF.Formula n)) (U T t h s N : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  paid : Order.closed n adjoinF ∈ Γ
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem t U) 8192
  assigned : Pf Γ (.mem s U) 0
  graph : Pf Γ (shiftGraph T t h N s) 0
  no : Pf Γ ((Lookup.pair s).imp .bot) 0

namespace Shifted

theorem map (a : Shifted Γ U T t h s N) (g : Force.extend f Γ Δ) :
    Shifted Δ (f U) (f T) (f t) (f h) (f s) (f N) := by
  have b := carry g a.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  have v := carry g a.graph
  rw [shiftGraphMap] at v
  exact ⟨a.base.map g, a.ground.map g, DecoderArithmetic.Values.closedMap g a.paid,
    b, carry g a.live, carry g a.assigned, v, carry g a.no⟩

theorem atSlot (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (x : Fin n) :
    Pf Γ (.imp (raw s a x) (andF (.mem i N) (shiftValue T t h i x))) (2^229) ∧
    Pf Γ (.imp (andF (.mem i N) (shiftValue T t h i x)) (raw s a x)) (2^229) := by
  have k := Lookup.basic F.base F.paid F.no a x
  have u := ShiftGraph.atValue F.graph ni tag x
  let P := raw s a x
  let Q := andF (HF.Formula.mem i N) (shiftValue T t h i x)
  have s₁ := fit ((ShiftGraph.pointSize T t h N s i a x).trans (by decide))
  have s₂ : GuardRewrite.rank Strong.K P (entry s a x) ≤ Strong.K := by
    apply max_le le_rfl
    apply fit
    rw [depth,entryDepth,rawDepth]
    decide
  have hh : depth Q ≤ 1000 := by
    have := shiftValueDepth T t h i x
    rw [show Q = andF (.mem i N) (shiftValue T t h i x) from rfl,depth_and,depth]; omega
  unfold Q at hh
  have a₁ := ap (extra P (u.left s₁)) (ap (extra P (k.forward.enlarge s₂ le_rfl))
    (get (d:=0) List.mem_cons_self))
  have a₂ := ap (extra Q (k.backward.enlarge s₂ le_rfl)) (ap (extra Q (u.right s₁))
    (get (d:=0) List.mem_cons_self))
  exact ⟨a₁.impI.enlarge (max_le le_rfl (fit (by rw [depth,rawDepth]; omega))) (by decide),
    a₂.impI.enlarge (max_le le_rfl (fit (by unfold Q; rw [depth,rawDepth]; omega))) (by decide)⟩

theorem sole (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (w : Pf Γ (shiftValue T t h i x) 0) (lx : Pf Γ (.mem x U) 8192) :
    Pf Γ (originalOnly U s a x) (2^235) := by
  let Q := andF (HF.Formula.mem i N) (shiftValue T t h i x)
  have sq : depth Q ≤ 1000 := by
    have := shiftValueDepth T t h i x
    unfold Q; rw [depth_and,depth]; omega
  have eq := ap (F.atSlot ni tag x).2 (lt.andI w (fit (sq.trans (by decide))))
  let R := raw s.succ a.succ 0
  let H := HF.Formula.mem 0 U.succ
  let Δ := R :: H :: Γ.map (rename Fin.succ)
  have j := Force.comp (bind Γ H) (Force.addContext (H::Γ.map (rename Fin.succ)) R)
  have B := F.map j
  have y := ap (B.atSlot (MP.numMap j ni) (MP.Tag.mapTag j tag) 0).1 (get (d:=0) List.mem_cons_self)
  have size := shiftValueDepth T.succ t.succ h.succ i.succ 0
  have yw := y.right (fit (by simp only [depth_and,depth,Function.comp_apply,id_eq]; omega))
  let V := shiftValue T.succ t.succ h.succ i.succ 0
  have C := B.map (Force.addContext Δ V)
  have wx := carry j w
  rw [shiftValueMap] at wx
  have r := shiftUnique C.base C.ground C.terms C.live (h:=h.succ) (i:=i.succ)
    (x:=0) (get List.mem_cons_self) (extra V wx)
  have b : Fits Γ (.all (.imp H (.imp R (.eq 0 x.succ)))) (2^235 - 100) := by
    exact (Fits.all (Fits.imp (Fits.imp (done (r.inlineProof yw))))).pad (by decide)
  exact (((done lx).and ((done eq).and b)).pad (by decide))
    ((originalOnlyDepth U s a x).le.trans (by decide))

theorem read (F : Shifted Γ U T t h s N) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (w : Pf Γ (shiftValue T t h i x) 0) (lx : Pf Γ (.mem x U) 8192)
    (v : Pf Γ (tripleF T a s y) 0) : Pf Γ (.eq y x) (2^236) := by
  let C := number a
  let O := originalOnly U s a x
  have j := Force.comp (Force.addContext Γ C) (Force.addContext (C::Γ) O)
  have g := F.map j
  have r := Rejection.Term.uniqueOutput g.base g.ground g.terms (pad g.assigned (by decide))
    (a:=a) (get (.tail _ List.mem_cons_self)) (extra O (extra C tag)) (by decide)
    (x:=x) (get List.mem_cons_self) (extra O (extra C v))
  have u := F.sole ni tag lt w lx
  exact pad ((r.inlineProof (extra C u)).inlineProof (freeCodeNumber tag)) (by decide)

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignConsumer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftOutput
section




/-! # Existence of each value in the reassigned graph

Index zero gets the new head. A positive index reads the term table
at the actual code for the preceding free variable. The graph may be
arbitrarily long, but every application uses the same two tagged-code
and term-totality deductions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits)
open Rejection.Term (tripleMap)

def output (U T τ h i : Fin n) := ex (andF (.mem 0 U.succ)
  (shiftValue T.succ τ.succ h.succ i.succ 0))

theorem outputSize (U T τ h i : Fin n) : depth (output U T τ h i) ≤ 500 := by
  have hs := shiftTight T.succ τ.succ h.succ i.succ 0
  rw [output,depth_ex,depth_and,depth]
  omega

theorem outputMap (f : Fin n → Fin m) (U T τ h i : Fin n) :
    rename f (output U T τ h i) = output (f U) (f T) (f τ) (f h) (f i) := by
  rw [output,Line.rename_ex,Line.rename_and,rename,shiftValueMap]
  rfl

private theorem supplyValue (x : Fin n) (live : Pf Γ (.mem x U) 8500)
    (v : Pf Γ (shiftValue T τ h i x) 512) : Pf Γ (output U T τ h i) 9000 := by
  have s := outputSize U T τ h i
  refine pad (Deriv.exI (d:=8524) (p:=andF (.mem 0 U.succ) (shiftValue T.succ τ.succ h.succ i.succ 0))
    x ?_ (fit (s.trans (by decide)))) (by decide)
  rw [Line.rename_and,rename,shiftValueMap]
  exact live.andI v (fit (by
    have := shiftTight T τ h i x
    change depth (andF (.mem x U) (shiftValue T τ h i x)) ≤ _
    rw [depth_and,depth]
    omega))

private theorem shiftAtZero (A : Base Γ) (live : Pf Γ (.mem h U) 8192) (z : Pf Γ (empty i) 0) :
    Pf Γ (output U T τ h i) 9000 := by
  refine supplyValue h (pad live (by decide)) ?_
  have a := z.andI (Order.AtRank.refl (by decide) A.eq h) (of_decide_eq_true rfl)
  apply pad _ (show 24+2+13 ≤ 512 by decide)
  exact Fits.left _ (Rejection.Trail.done a) ((shiftTight T τ h i h).trans (by decide))

private theorem shiftAtNext {j : Fin n} (nj : Pf Γ (number j) 0)
    (s : Pf Γ (successor j i) 0) (tag : Pf Γ (tagged 1 a j) 0)
    (v : Pf Γ (tripleF T a τ x) 0) :
    Pf Γ (shiftValue T τ h i x) 512 := by
  have r : Fits Γ (shiftValue T τ h i x) 98 := by
    apply Fits.right (d:=96)
    apply Fits.some (d:=84) j
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_ex]
    refine Fits.and (e:=60) (Rejection.Trail.done nj) (Fits.and (e:=36) (Rejection.Trail.done s) ?_)
    apply Fits.some (d:=24) a
    simp only [Line.rename_and,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair,tripleMap]
    exact Fits.and (Rejection.Trail.done tag) (Rejection.Trail.done v)
  exact pad (r ((shiftTight ..).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftOutput
