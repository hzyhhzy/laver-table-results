import Hub.CodeRowMPTagInjective
import Hub.CodeRowFlagCompare
import Hub.CodeHistoryAgreementPaid
import Hub.CodeDecoderMonotoneRows
import Hub.CodeRowMPContext
import Hub.CodeRowLogicSpecialDiv
import Hub.CodeJointLocalRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectKey
section


/-! # The two child codes and one binary parser judgment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e k op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

structure Key (Γ : List (HF.Formula n)) (U D c b a : Fin n) (k : Nat) : Prop where
  ctx : MP.Context Γ U
  top : Pf Γ (number c) 512
  left : Pf Γ (number b) 512
  right : Pf Γ (number a) 512
  op : k ∈ [5,6,7,8]
  parse : Pf Γ (rename (Decoder.four D c b a) (binaryF k)) 96

theorem Key.map (A : Key Γ U D c b a k) (w : Force.extend f Γ Δ) :
    Key Δ (f U) (f D) (f c) (f b) (f a) k := by
  have h := carry w A.parse
  rw [Line.rename_comp,Decoder.four_map] at h
  exact ⟨A.ctx.map w,MP.numMap w A.top,MP.numMap w A.left,MP.numMap w A.right,A.op,h⟩

theorem Key.fresh (A : Key Γ U D c b a k) :
    Key (Γ.map (rename Fin.succ)) U.succ D.succ c.succ b.succ a.succ k :=
  A.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectKey

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveMap
section


/-! # Substitution through a binary connective of the verifier -/
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Propositional (combine)
open private Line.rename_and Line.rename_or from Hub.ClassCost

theorem combineMap {n m : Nat} (f : Fin n → Fin m) (k : Nat) (p q : HF.Formula n) :
    rename f (combine k p q) = combine k (rename f p) (rename f q) := by
  unfold combine
  split
  · rw [Line.rename_and]
  · rw [Line.rename_or]
  · rfl
  · rw [Line.rename_and]; rfl
  · rfl
end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateChildren
section



/-! # Identifying the children of the matching connective

Two successful binary tests for the same formula supply two nested
pairs each. First identify their payloads by cancelling the outer
pairs. Transport the inner pair to that common payload, then cancel
again to identify both children. The child codes are the only two
arguments that change when transporting the satisfaction formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf K get ap pad)
open MP (sat satMap satDepth Move testPair)
open MP.Tag (mapPair openCode cancel binaryEq)
open MP.Tag.Shell (injective)
open Propositional (combine)
open private Line.rename_and from Hub.ClassCost
open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows
open private MP.parts from Hub.CodeRowMPContext
variable {n op : Nat} {Γ : List (HF.Formula n)} {U D c x y j k s : Fin n}

theorem children (A : Key Γ U D c x y op)
    (r : Pf Γ (rename (Decoder.four D c j k) (binaryF op)) 72) :
    Pf Γ (.eq j x) (2^225) ∧ Pf Γ (.eq k y) (2^225) := by
  have small : op ≤ 28 := by
    have h := A.op
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have both : Pf Γ (andF (.eq j x) (.eq k y)) (2^225-32) := by
    rw [binaryEq] at r
    refine pad (openCode (e:=2^224+5000) (p:=andF (.eq j x) (.eq k y)) small
      r (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f h _ _ _ ov iv
    have t := (A.map h).parse
    rw [binaryEq] at t
    rw [Line.rename_and,rename,rename]
    refine pad (openCode (e:=2^224+4000) (p:=andF (.eq (f j) (f x)) (.eq (f k) (f y)))
      small t (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Δ' g i _ _ _ ou iu
    have B := A.ctx.map (Force.comp h i)
    have eq := (cancel injective B (mapPair i ov) ou).2
    have q := MP.Tag.changeOutput B eq (mapPair i iv)
    obtain ⟨left,right⟩ := cancel injective B q iu
    rw [Line.rename_and,rename,rename]
    exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)
  exact ⟨pad (both.left (of_decide_eq_true rfl)) (by decide),
    pad (both.right (of_decide_eq_true rfl)) (by decide)⟩

theorem satCombineSize (op : Nat) (U D x y s : Fin n) :
    depth (combine op (sat U D x s) (sat U D y s)) ≤ 200 := by
  unfold combine
  split <;> simp only [depth_and,DecoderLookup.orDepth,satDepth,depth] <;> decide

theorem moveChildren (A : Key Γ U D c x y op)
    (l : Pf Γ (.eq j x) (2^225)) (r : Pf Γ (.eq k y) (2^225))
    (h : Pf Γ (combine op (sat U D j s) (sat U D k s)) 24) :
    Pf Γ (combine op (sat U D x s) (sat U D y s)) (2^225+3200) := by
  let left := Q5Bounds.Choice.SetForcing.Atomic.five U D s j k
  let right := Q5Bounds.Choice.SetForcing.Atomic.five U D s x y
  have E := A.ctx.env
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have a : Order.AtRank.Agree K Γ left right (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨idt U,idt U⟩
    · exact ⟨idt D,idt D⟩
    · exact ⟨idt s,idt s⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have size := satCombineSize op (0 : Fin 5) 1 3 4 2
  have q := Order.AtRank.congr E (combine op (sat 0 1 3 2) (sat 0 1 4 2))
    (by unfold K; omega) _ _ a (by decide)
  simp only [combineMap,satMap] at q
  exact pad (ap q h) (by omega)

theorem matched (A : Key Γ U D c x y op) {j k s : Fin n} :
    Move Γ (andF (testPair c j k (rename (Decoder.four D c j k) (binaryF op)))
      (combine op (sat U D j s) (sat U D k s)))
      (combine op (sat U D x s) (sat U D y s)) (2^225+5000) := by
  intro i q
  let u := andF (testPair c j k (rename (Decoder.four D c j k) (binaryF op)))
      (combine op (sat U D j s) (sat U D k s))
  obtain ⟨t,z,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := MP.parts t h
  obtain ⟨_,read,_,_⟩ := MP.parts p h
  have w := A.map (Force.addContext Γ u)
  obtain ⟨l,r⟩ := children w read
  exact pad (Recognize.close i q (moveChildren w l r z)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateChildren

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
section



/-! # The registered decoder at the current verifier row

The book already contains the region and its closure laws. Following
the right spine of its conjunction charges the first refutation once.
This leaves room for the last projection within the graph interface.
All eleven separation tests are present under the row renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and)
open SetArithmetic (rename)
open Strong (Pf get pad extra fit)
open Recognize (site)
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
variable {n m d : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem nextField (h : Pf Γ (andF p q) d) (s : depth (andF p q) ≤ 950) :
    Pf Γ q (max d 5 + 11) ∧ depth q ≤ 950 := by
  rw [depth_and] at s
  refine ⟨?_,by omega⟩
  have k : Deriv (q :: p :: q.imp .bot :: Γ) (q.imp .bot) 0 0 :=
    .hyp (.tail _ (.tail _ List.mem_cons_self))
  have clash := k.mp (Deriv.hyp List.mem_cons_self)
  have b := (extra (q.imp .bot) h).mp clash.impI.impI
  apply b.impI.classical.enlarge
  · simp only [price,depth,Strong.K]
    omega
  · omega

private theorem closedBook {r : Fin 5 → Fin n} (h : Pf Γ (rename r Line.bookF) 0) :
    Pf Γ (rename (fun _ => r 1) Line.closedF) 96 := by
  have b : depth (rename r Line.bookF) ≤ 950 := (depth_rename r _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  obtain ⟨h₁,b₁⟩ := nextField h b
  obtain ⟨h₂,b₂⟩ := nextField h₁ b₁
  obtain ⟨h₃,b₃⟩ := nextField h₂ b₂
  obtain ⟨h₄,b₄⟩ := nextField h₃ b₃
  obtain ⟨h₅,b₅⟩ := nextField h₄ b₄
  have t := h₅.left (fit (b₅.trans (by decide)))
  rw [Line.rename_comp] at t
  exact pad t (by decide)

private theorem regionOfClosed {u : Fin n} (h : Pf Γ (rename (fun _ => u) Line.closedF) 96) :
    Pf Γ (rename (fun _ => u) Line.regionF) 120 := by
  have b : depth (rename (fun _ => u) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at h b
  exact h.left (fit (b.trans (by decide)))

theorem lookupTests (θ : Fin 1 → Fin 17) : Force.extend θ DecoderLookup.inputs seeded := by
  intro p hp
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp hp
  rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0]
  exact .tail _ (lookupClosed u (by rw [lookupSplit];exact List.mem_append_left _ i))

theorem decoderGround : HistoryAgreement.Graph.Ground seeded (site 2) := by
  have h := closedBook (r:=Atomic.five (site 1) (site 2) (site 3) (site 4) (site 5))
    (atRow (rowOf lookupLaws)).valid
  have w : Pf seeded (rename (fun _ => site 2) Line.closedF) 96 := extra _ h
  exact ⟨⟨lookupBase.eq,regionOfClosed w,fun _ => site 2,lookupTests _⟩,
    lookupBase.facts.data.basis.env,w⟩

theorem decoderLine {i : Fin 17} (ni : Pf seeded (number i) 512) (x : Fin 17) :
    Pf seeded (DecoderLookup.iffF (Children.answer site i x)
      (HistoryAgreement.Graph.formulaView (site 2) (site 3) i x)) 150048 :=
  decoderGround.lineEquation ni (site 3) x

open private Line.rename_number from Hub.ClassCost

theorem rootNum : Pf seeded (number 10) 512 := by
  have g := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields
  have h := Recognize.carry g (Row.numeric (rowOf lookupLaws)).2
  rw [Line.rename_number] at h
  exact pad (extra _ h) (by decide)

theorem liveAssignment : Pf seeded (.mem 9 (site 2)) 8192 := by
  have g := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields
  have h : Pf seeded (.mem 9 8) 96 :=
    extra _ (Recognize.carry g (Row.details (rowOf lookupLaws)).assigned)
  have key : Pf seeded (.eq 8 (site 2)) 145 :=
    extra _ (Recognize.carry g (Row.header (rowOf lookupLaws)).1)
  have step := Order.AtRank.mem (by decide) lookupBase.eq
    (Order.AtRank.refl (by decide) lookupBase.eq 9) key
  exact pad (Strong.ap step h) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveKey
section



/-! # Positive binary parser certificates

Insert the concrete payload and tag as the two witnesses of the parser.
No fresh numerical values are chosen. The registered MP separation test
and the region in the decoder ground supply the remaining context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad fit)
open DecoderArithmetic (Build done)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open private Line.rename_and Line.rename_ex Line.rename_num Line.rename_pair
  from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a x y t r : Fin n}

theorem key (A : Base Γ) (G : Ground Γ U) (op : Nat) (hop : op ∈ [5,6,7,8])
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) : Key Γ U D a x y op := by
  have C : MP.Context Γ U :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),
      pad G.site.region (by decide),fun p i => A.closed p (.tail _ i)⟩
  refine ⟨C,na,nx,ny,hop,?_⟩
  rw [MP.Tag.binaryEq]
  have b : Build Γ (MP.Tag.binary op a x y) Strong.K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    refine (done inner).and ?_
    apply Build.one (d:=24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done tag).and (done outer)
  have h : op ≤ 28 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
    omega
  have sm := MP.Tag.tagSize h a.succ 0
  exact pad (b (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveKey

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
section



/-! # The universal tag in a decoder row

The literal nine supplies a member of the first coordinate of the pair.
Thus the child is strictly smaller than its parent. Use the same
literal and pair equation to open the universal branch of the parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged decoder unaryF)
open SetArithmetic (rename three)
open GraphKit (depth depth_ex)
open private Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {t y a : Fin n}

open AddSeed (Pf pad get) in
private theorem smallerTagged {j : Nat} (hj : j+1 ≤ 30) (A : Base Γ)
    (ny : Pf Γ (number y) 512) (tag : Pf Γ (numeralF t (j+1)) 0)
    (pair : Pf Γ (pairF t y a) 48) : Pf Γ (.mem y a) (2^224) := by
  let P := andF (numeralF 0 j) (successor 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have s := Recognize.numeralSize hj t
  rw [numeralF,depth_ex] at s
  have w : Pf Δ P 0 := get List.mem_cons_self
  have e := Values.bind Γ P
  have F := (A.map e).facts
  have h := AddAdvance.selfMember F.data.basis.env
    (pad (w.right (Values.fit (by omega))) (by decide))
  have p := Values.carry e pair
  rw [Line.rename_pair] at p
  have u := MP.Strict.pair F (Values.num e ny) h p
  rw [numeralF] at tag
  exact pad (tag.exE (p:=P) (q:=.mem y a) u (Values.room (by rw [depth_ex]; unfold P; omega))
    (of_decide_eq_true rfl)) (by decide)

open Strong (Pf pad extra)

theorem tagNine (A : Base Γ) (D : Fin n) (_nt : Pf Γ (number t) 512)
    (ny : Pf Γ (number y) 512) (t9 : Pf Γ (numeralF t 9) 0)
    (pair : Pf Γ (pairF t y a) 0) :
    Pf Γ (.mem y a) (2^228) ∧ Pf Γ (rename (three D a y) decoder.all) (2^228) := by
  constructor
  · let N := number y
    let T := numeralF t 9
    let R := pairF t y a
    let i := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) T)
      (Force.addContext (T :: N :: Γ) R))
    have h := smallerTagged (t:=t) (a:=a) (y:=y) (j:=8) (by decide) (A.map i)
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    have u := h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (((u.inlineProof (extra T (extra N pair))).inlineProof (extra N t9)).inlineProof ny)
      (by decide)
  · change Pf Γ (rename (three D a y) (unaryF 9)) _
    rw [MP.Tag.unaryEq]
    have p : Build Γ (tagged 9 a y) Strong.K 36 := by
      apply Build.one (d:=24) t
      rw [Line.rename_and,Line.rename_num,Line.rename_pair]
      exact (done t9).and (done pair)
    exact pad (p (Strong.fit ((MP.Tag.tagSize (by decide) a y).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveBelow
section



/-! # Strict child bounds for every positive parser tag

The pairing function need only dominate each component weakly. The
outer pairing is strict in its second coordinate, because its first
coordinate is a successor. We apply this to the actual payload of the
parser, using its right guard for the intermediate number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open MP.Witness.Reach (Base)

open private Line.rename_and from Hub.ClassCost

variable {n j k : Nat} {Γ : List (HF.Formula n)} {U D a x y t r : Fin n}

open AddSeed (Pf get extra pad) in
private theorem dropPair (A : Base Γ) (hj : j+1 ≤ 30)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t (j+1)) 0) (outer : Pf Γ (pairF t r a) 48)
    (inner : Pf Γ (pairF x y r) 48) :
    Pf Γ (andF (.mem x a) (.mem y a)) (2^226) := by
  let N := number r
  have B := A.map (Force.addContext Γ N)
  have nr : Pf (N :: Γ) (number r) 512 := get List.mem_cons_self
  have lt := Rejection.smallerTagged hj B nr (extra N tag) (extra N outer)
  have p := Commutative.pair B.facts (extra N ny) (extra N inner)
  have l := MP.Strict.weakStrict B.facts nr (extra N na) p.1 lt
  have h := MP.Strict.weakStrict B.facts nr (extra N na) p.2 lt
  have u := l.andI h (of_decide_eq_true rfl)
  exact pad (u.inlineProof (MP.Strict.rightGuard outer)) (by decide)

open Strong (Pf get extra pad)

private theorem bounds (A : Base Γ) (hj : j+1 ≤ 30)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t (j+1)) 24) (outer : Pf Γ (pairF t r a) 24)
    (inner : Pf Γ (pairF x y r) 24) :
    Pf Γ (andF (.mem x a) (.mem y a)) (2^227) := by
  let N := number a
  let M := number y
  let T := numeralF t (j+1)
  let O := pairF t r a
  let I := pairF x y r
  have h := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) M)
    (Force.comp (Force.addContext (M :: N :: Γ) T)
      (Force.comp (Force.addContext (T :: M :: N :: Γ) O)
        (Force.addContext (O :: T :: M :: N :: Γ) I))))
  have u := dropPair (t:=t) (r:=r) (a:=a) (x:=x) (y:=y) (A.map h) hj
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have b := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have b₁ := b.inlineProof (extra O (extra T (extra M (extra N inner))))
  have b₂ := b₁.inlineProof (extra T (extra M (extra N outer)))
  have b₃ := b₂.inlineProof (extra M (extra N tag))
  exact pad ((b₃.inlineProof (extra N ny)).inlineProof na) (by decide)

theorem Key.below (K : Key Γ U D a x y k) :
    Pf Γ (.mem x a) (2^228) ∧ Pf Γ (.mem y a) (2^228) := by
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have p := K.parse
  rw [MP.Tag.binaryEq] at p
  have u : Pf Γ (andF (.mem x a) (.mem y a)) (2^227+96) := by
    refine pad (MP.Tag.openCode (e:=2^227) (by omega) p
      (p:=andF (.mem x a) (.mem y a)) (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f j v s tag outer inner
    have M := (K.map j).ctx
    have A : Base Δ := by
      refine ⟨M.facts,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact M.facts.data.seed
      · exact M.laws z l
    rw [Line.rename_and]
    cases k with
    | zero => omega
    | succ l => exact bounds A (j:=l) (by omega) ((K.map j).top) (K.map j).right tag outer inner
  exact ⟨pad (u.left (of_decide_eq_true rfl)) (by decide),
    pad (u.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveBelow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
section


/-! # Universal generalisation in the decoder equation

The universal branch is the seventh of eight alternatives. Its child
code is fixed before the new argument and stack are quantified. The
live stack guard remains outside the disjunction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf get extra ap pad fit)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (decoder)
open HistoryAgreement.Graph (formulaView formulaViewDepth)

variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {p q : HF.Formula n} {U D a x : Fin n}

def allCase (U D a x : Fin n) : HF.Formula n :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.all))
    (.all (.imp (.mem 0 U.succ.succ)
      (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0)
        (MP.sat U.succ.succ.succ D.succ.succ.succ 2 0))))))

theorem allCaseMap (ρ : Fin n → Fin m) (U D a x : Fin n) :
    rename ρ (allCase U D a x) = allCase (ρ U) (ρ D) (ρ a) (ρ x) := by
  simp only [allCase,Line.rename_ex,Line.rename_and,rename,Line.rename_comp,
    SetArithmetic.three_map,MP.satMap,Order.renameOrdered]
  rfl

theorem allCaseSize (U D a x : Fin n) : depth (allCase U D a x) ≤ 500 := by
  simp only [allCase,depth_and,depth_ex,MP.satDepth,depth_rename,
    DecoderLookup.orderedDepth,depth]
  decide +kernel

private def Branch (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  depth p ≤ 500 → Pf Γ p d

private theorem skip (b : Branch Γ q d) : Branch Γ (orF p q) (d+16) := by
  intro h
  rw [DecoderLookup.orDepth] at h
  apply (extra (p.imp .bot) (b (by omega))).impI.enlarge
  · simp only [price,depth,Strong.K]
    omega
  · omega

private theorem select (b : Pf Γ p d) : Branch Γ (orF p q) (d+16) := by
  intro h
  rw [DecoderLookup.orDepth] at h
  let neg := p.imp .bot
  have r : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap r (extra neg b))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,Strong.K]
    omega
  · omega

private theorem guarded (live : Pf Γ p 8192) (b : Branch Γ q d)
    (h : depth (andF p q) ≤ 500) : Pf Γ (andF p q) (max 8192 d+24) := by
  refine live.andI (b ?_) (fit (h.trans (by decide)))
  rw [depth_and] at h
  omega

theorem universalView (live : Pf Γ (.mem x U) 8192)
    (witness : Pf Γ (allCase U D a x) d) :
    Pf Γ (formulaView U D a x) (max d 8192 + 2000) := by
  refine pad (guarded (d:=d+112) live ?_ (formulaViewDepth U D a x)) (by omega)
  exact skip (skip (skip (skip (skip (skip (select witness))))))

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositive
section




/-! # Introducing the four binary branches of the decoder

The same two children witness the two existential binders in each
branch. Their strict bounds and the parser certificate do not depend
on the assignment. Only the last disjunction choice depends on the tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad fit)
open MP (sat satDepth satMap)
open Propositional (combine combineDepth)
open DecoderArithmetic (Build done)
open HistoryAgreement.Graph (formulaView formulaViewDepth)

open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost
variable {n m op d : Nat} {Γ : List (HF.Formula n)} {U D a x y σ : Fin n}

private def node (op : Nat) (U D a σ x y : Fin n) :=
  andF (andF (.mem x a) (andF (.mem y a) (rename (Decoder.four D a x y) (binaryF op))))
    (combine op (sat U D x σ) (sat U D y σ))

private theorem nodeMap (f : Fin n → Fin m) (op : Nat) (U D a σ x y : Fin n) :
    rename f (node op U D a σ x y) = node op (f U) (f D) (f a) (f σ) (f x) (f y) := by
  simp only [node,Line.rename_and,Line.rename_comp,Decoder.four_map,combineMap,satMap]
  rfl

private def binaryCase (op : Nat) (U D a σ : Fin n) :=
  ex (ex (node op U.succ.succ D.succ.succ a.succ.succ σ.succ.succ 1 0))

private theorem nodeSize (hop : op ≤ 28) (U D a σ x y : Fin n) :
    depth (node op U D a σ x y) ≤ 1000 := by
  have t := MP.Tag.tagSize hop a.succ 0
  have b := combineDepth (p:=sat U D x σ) (q:=sat U D y σ) op
    (by rw [satDepth]; decide) (by rw [satDepth]; decide)
  simp only [node,depth_and,MP.Tag.binaryEq,MP.Tag.binary,depth_ex,MP.Tag.size,depth]
  omega

private theorem introduce (K : Key Γ U D a x y op)
    (s : Pf Γ (combine op (sat U D x σ) (sat U D y σ)) d) :
    Pf Γ (binaryCase op U D a σ) (max d (2^232)+100) := by
  obtain ⟨l,r⟩ := K.below
  have w : Build Γ (binaryCase op U D a σ) Strong.K
      (max (max (2^228) (max (2^228) 96+24)+24) d+24+12+12) := by
    unfold binaryCase
    apply Build.one x
    rw [Line.rename_ex,nodeMap]
    apply Build.one y
    rw [nodeMap]
    exact ((done l).and ((done r).and (done K.parse))).and (done s)
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have b := nodeSize (op:=op) (by omega) U.succ.succ D.succ.succ a.succ.succ σ.succ.succ 1 0
  exact pad (w (fit (by rw [binaryCase,depth_ex,depth_ex];omega))) (by omega)

theorem positive (K : Key Γ U D a x y op) (live : Pf Γ (.mem σ U) 8192)
    (s : Pf Γ (combine op (sat U D x σ) (sat U D y σ)) d) :
    Pf Γ (formulaView U D a σ) (max d (2^232)+1024) := by
  have u := introduce K s
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+48) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.select u))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+64) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.select u)))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+80) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip (Rejection.select u))))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+96) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip
      (Rejection.skip (Rejection.select u)))))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel
section


/-! # Excluding a different parser opcode

A label records the consequence of an outer pair equation that survives
extension of the current context. This allows the decoder to open its
own existential witnesses before comparing their tags. The binary,
unary and constant cases all use the same comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Hub.ClassCost
variable {n m d e k op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

open MP (Move testPair)
open MP.Tag (cancel mapLit mapPair conflict openAtom openTag openCode tagSize unaryEq binaryEq)

structure Label (Γ : List (HF.Formula n)) (U c : Fin n) (op : Nat) : Prop where
  ctx : MP.Context Γ U
  bound : op ≤ 28
  deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ {t b : Fin m} {k : Nat}, k ≠ op → k ≤ 28 →
      Pf Δ (numeralF t k) 24 → Pf Δ (pairF t b (f c)) 24 → Pf Δ .bot (2^224+130000)

theorem Label.map (A : Label Γ U c op) (i : Force.extend f Γ Δ) : Label Δ (f U) (f c) op := by
  refine ⟨A.ctx.map i,A.bound,?_⟩
  intro m Θ g h t s k ne hk num pair
  exact A.deny (Force.comp i h) ne hk num pair

theorem Label.fresh (A : Label Γ U c op) :
    Label (Γ.map (rename Fin.succ)) U.succ c.succ op :=
  A.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

theorem Label.ofPair (A : MP.Context Γ U) (num : Pf Γ (numeralF t op) 48)
    (pair : Pf Γ (pairF t b c) 48) (bound : op ≤ 28) : Label Γ U c op := by
  refine ⟨A,bound,?_⟩
  intro m Δ f h i j k ne hk m' p'
  have eq := (cancel MP.Tag.Shell.injective (A.map h) p' (mapPair h pair)).1
  let P := numeralF (f t) op
  have C := (A.map h).map (Force.addContext Δ P)
  have clash := conflict C ne hk bound (extra P eq) (extra P m') (get List.mem_cons_self)
  exact pad (clash.inlineProof (mapLit h num)) (by decide)

theorem Key.label (A : Key Γ U D c b a op) : Label Γ U c op := by
  have bound : op ≤ 28 := by
    have w := A.op
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    omega
  refine ⟨A.ctx,bound,?_⟩
  intro m Δ f i t s k ne hk num eq
  have r := (A.map i).parse
  rw [binaryEq] at r
  refine pad (openCode (p:=.bot) (e:=2^224+125000) bound r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g j l u n h _
  have B := A.ctx.map (Force.comp i j)
  have v := (cancel MP.Tag.Shell.injective B (mapPair j eq) h).1
  exact pad (conflict B ne hk bound v (mapLit j num) n) (by decide)

theorem Label.single (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op) :
    Move Γ (tagF k c) .bot (2^224+135000) := by
  intro i j
  refine pad (Recognize.close (d:=2^224+134000) i j ?_) (by decide)
  let p := tagF k c
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  refine pad (openAtom (p:=.bot) (e:=2^224+130000) hk t j ?_) (by decide)
  intro m Δ f h l r v e
  exact A.deny (Force.comp (Force.addContext Γ p) h) ne hk v e

theorem Label.atom (A : Label Γ U c op) (hi : 4 ≤ op)
    (r : Pf Γ (rename (two D c) decoder.atomic) 72) : Pf Γ .bot (2^225) := by
  have S := Move.split (A.single 0 (by decide) (by omega))
    (Move.split (A.single 1 (by decide) (by omega))
      (Move.split (A.single 2 (by decide) (by omega)) (A.single 3 (by decide) (by omega))))
  have sz (k : Nat) (hk : k < 4) : depth (tagF k c) ≤ 830 := by
    have h := tagSize (k:=k) (by omega) c.succ 0
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    omega
  change Pf Γ (rename (two D c) (orF (tagF 0 1) (orF (tagF 1 1)
    (orF (tagF 2 1) (tagF 3 1))))) 72 at r
  simp only [Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
    tagged,Line.rename_num,Line.rename_pair] at r
  have h := S (by
    simp only [DecoderLookup.orDepth]
    have h₀ := sz 0 (by decide)
    have h₁ := sz 1 (by decide)
    have h₂ := sz 2 (by decide)
    have h₃ := sz 3 (by decide)
    omega) (of_decide_eq_true rfl)
  exact pad (ap h r) (by decide)

theorem Label.unary (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    (r : Pf Γ (rename (three D c x) (unaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [unaryEq] at r
  refine pad (openTag (p:=.bot) (e:=2^224+130000) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u
  exact A.deny h ne hk v u

theorem Label.binary (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    (r : Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [binaryEq] at r
  refine pad (openCode (p:=.bot) (e:=2^224+130000) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u t _
  exact A.deny h ne hk u t

open private MP.parts from Hub.CodeRowMPContext

theorem Label.atomCase (A : Label Γ U c op) (hi : 4 ≤ op) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  have t := (MP.parts (get (Γ:=andF (rename (two D c) decoder.atomic) z :: Γ) (d:=0) List.mem_cons_self) i).1
  exact (A.map (Force.addContext _ _)).atom (D:=D) hi (pad t (by decide))

theorem Label.oneCase (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z
  obtain ⟨t,_,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  exact (A.map (Force.addContext _ _)).unary (D:=D) (x:=x) k hk ne (pad (MP.parts t h).2.1 (by decide))

theorem Label.pairCase (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z
  obtain ⟨t,_,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := MP.parts t h
  exact (A.map (Force.addContext _ _)).binary (D:=D) (x:=x) (y:=y) k hk ne (MP.parts p h).2.1

theorem atomCase (A : Key Γ U D c b a op) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  have w := A.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  exact A.label.atomCase (D:=D) (by omega)

theorem oneCase (A : Key Γ U D c b a op) {k : Nat} (w : k ∈ [4,9,10]) {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  have h := A.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w h
  exact A.label.oneCase (D:=D) (x:=x) k (by omega) (by omega)

theorem pairCase (A : Key Γ U D c b a op) {k : Nat} (w : k ∈ [5,6,7,8])
    (ne : k ≠ op) {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  exact A.label.pairCase (D:=D) (x:=x) (y:=y) k (by omega) ne

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateSelect
section


/-! # A common bound for the eight alternatives of the formula decoder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth_and)
open Strong (Pf get ap pad extra fit)
open MP (Move)

variable {n d : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem cover (a : Move Γ p q d) (bound : d ≤ 2^225 + 10000) :
    Move Γ p q (2^225+10000) := fun i j => pad (a i j) bound

theorem selectMoves {t α β γ δ ε ζ η θ : HF.Formula n} {da db dc dd de df dg dh : Nat}
    (a : Move Γ α q da) (b : Move Γ β q db)
    (c : Move Γ γ q dc) (l : Move Γ δ q dd)
    (i : Move Γ ε q de) (f : Move Γ ζ q df)
    (j : Move Γ η q dg) (k : Move Γ θ q dh)
    (bound : max da (max db (max dc (max dd (max de (max df (max dg dh)))))) ≤ 2^225+10000) :
    Move Γ (andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))) q
      (2^226) := by
  intro u v
  simp only [max_le_iff] at bound
  obtain ⟨ha,hb,hc,hl,hi,hf,hj,hk⟩ := bound
  have h := Move.split (cover a ha) (Move.split (cover b hb) (Move.split (cover c hc)
    (Move.split (cover l hl) (Move.split (cover i hi) (Move.split (cover f hf)
      (Move.split (cover j hj) (cover k hk)))))))
  rw [depth_and] at u
  have z := h (by omega) v
  let w := andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))
  have y : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have x := y.right (fit (by rw [depth_and]; omega))
  exact pad (Recognize.close (by rw [depth_and]; omega) v (ap (extra w z) x)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateSelect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowGateDecode
section





/-! # Inverting satisfaction at a binary formula

Each binary alternative opens its own two witnesses. For the matching
tag the two child equalities transport the combined formula. Every
other alternative contradicts the tag at this same formula address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open Strong (pad)
open MP (sat satMap Move)
open HistoryAgreement.Graph (formulaView)
open Propositional (combine)

variable {n op k : Nat} {Γ : List (HF.Formula n)} {U D a x y : Fin n}

private theorem binaryMove (v : Key Γ U D a x y op) (σ : Fin n)
    (hk : k ∈ [5,6,7,8]) :
    Move Γ (binaryCase k U D a σ) (combine op (sat U D x σ) (sat U D y σ))
      (2^225+5000+54+54) := by
  unfold binaryCase
  apply Move.eliminate
  apply Move.eliminate
  simp only [combineMap,satMap]
  by_cases eq : k = op
  · subst k
    exact matched v.fresh.fresh (j:=1) (k:=0) (s:=σ.succ.succ)
  · intro i j
    exact pad (pairCase v.fresh.fresh hk eq (x:=1) (y:=0)
      (z:=combine k (sat U.succ.succ D.succ.succ 1 σ.succ.succ)
        (sat U.succ.succ D.succ.succ 0 σ.succ.succ)) i j) (by decide)

theorem decode (v : Key Γ U D a x y op) (σ : Fin n) :
    Move Γ (formulaView U D a σ) (combine op (sat U D x σ) (sat U D y σ))
      (2^226) := by
  unfold formulaView
  exact selectMoves (atomCase v)
    (Move.eliminate (oneCase v.fresh (k:=4) (by decide)))
    (binaryMove v σ (k:=5) (by decide))
    (binaryMove v σ (k:=6) (by decide))
    (binaryMove v σ (k:=7) (by decide))
    (binaryMove v σ (k:=8) (by decide))
    (Move.eliminate (oneCase v.fresh (k:=9) (by decide)))
    (Move.eliminate (oneCase v.fresh (k:=10) (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowGateDecode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
section


/-! # The induction formula for term totality

Fix the table T and live stack σ throughout the numerical induction.
The single Separation test asserts totality at all smaller term indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex)

variable {n m : Nat}

def total (T i σ : Fin n) := ex (tripleF T.succ i.succ σ.succ 0)

theorem totalMap (f : Fin n → Fin m) (T i σ : Fin n) :
    rename f (total T i σ) = total (f T) (f i) (f σ) := rfl

theorem totalSize (T i σ : Fin n) : depth (total T i σ) = 33 := rfl

def predicate : HF.Formula 5 := total 1 0 2

def test := Strong.before predicate

theorem testSize : depth test = 35 := by
  rw [test,Strong.beforeDepth,predicate,totalSize]

def law := RawSeparate.sepF test

theorem lawSize : depth law = 51 := by
  rw [law,DecoderLookup.lawDepth,testSize]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup
section



/-! # The temporary lookup preserves unique live results

Compare the selected triple and the original lookup only under the
membership guard. Both occurrences of that guard are discharged, so
the result applies to every candidate, including in the empty default. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Source.Forcing.Arithmetic.Test.Terms (lookup recursion)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two three)
open DecoderLookup
namespace Lookup
variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {L U s g i x : Fin n}

open private Line.rename_comp Line.rename_and from Hub.ClassCost
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF
  from Hub.ClassCost

def raw (s i x : Fin n) := rename (three s i x) lookup

def originalOnly (U s i x : Fin n) :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF lookup U s i x

def atValue (L U s i x : Fin n) : HF.Formula n :=
  .imp (.mem x U) (iffF (tripleF L i s x) (raw s i x))

def law (L U s i : Fin n) : HF.Formula n :=
  .all (atValue L.succ U.succ s.succ i.succ 0)

def prior (L U s i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (law L.succ U.succ s.succ 0))

theorem renValue (f : Fin n → Fin m) :
    rename f (atValue L U s i x) = atValue (f L) (f U) (f s) (f i) (f x) := by
  have r : rename f (raw s i x) = raw (f s) (f i) (f x) := by
    rw [raw,Line.rename_comp,SetArithmetic.three_map]
    rfl
  rw [atValue,rename,iffF,Line.rename_and,rename,rename,rename,r]
  rfl

theorem renLaw (f : Fin n → Fin m) :
    rename f (law L U s i) = law (f L) (f U) (f s) (f i) := by
  rw [law,rename,renValue]
  rfl

theorem renPrior (f : Fin n → Fin m) :
    rename f (prior L U s i) = prior (f L) (f U) (f s) (f i) := by
  rw [prior,rename,rename,renLaw]
  rfl

theorem rawDepth (s i x : Fin n) : depth (raw s i x) = 188 :=
  (depth_rename ..).trans lookupDepth

theorem tripleDepth (L i s x : Fin n) : depth (tripleF L i s x) = 30 := rfl

theorem pointDepth (L s i x : Fin n) :
    depth (iffF (tripleF L i s x) (raw s i x)) = 192 := by
  simp only [iffDepth,tripleDepth,rawDepth]
  rfl

theorem lawDepth (L U s i : Fin n) : depth (law L U s i) = 194 := by
  simp only [law,atValue,depth,pointDepth]
  rfl

theorem priorDepth (L U s i : Fin n) : depth (prior L U s i) = 196 := by
  simp only [prior,depth,lawDepth]
  rfl

theorem underBinder (a : Deriv Γ (law L U s i) k d) :
    Deriv (lift Γ) (law L.succ U.succ s.succ i.succ) k d := by
  have b := a.subst Fin.succ
  rw [renLaw] at b
  exact b

theorem point (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (x : Fin n) :
    Bi (.mem x U :: Γ) (tripleF L i s x) (raw s i x) k (d+27) := by
  have c : price (law L U s i) ≤ k := by rw [price,lawDepth]; omega
  have v : Deriv Γ (atValue L U s i x) k (d+2) := by
    have t := a.allE x
    rw [renValue] at t
    exact t.enlarge (max_le le_rfl c) le_rfl
  have w : Deriv (.mem x U :: Γ) (atValue L U s i x) k (d+2) :=
    v.weaken fun _ h => .tail _ h
  have b : Deriv (.mem x U :: Γ) (iffF (tripleF L i s x) (raw s i x)) k (d+3) :=
    (w.mp (.hyp List.mem_cons_self)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)
  have r : price (iffF (tripleF L i s x) (raw s i x)) ≤ k := by
    rw [price,pointDepth]; omega
  exact Bi.ofProofs (b.left r) (b.right r)

theorem only (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (onlyF L U s i x) (originalOnly U s i x) k (d+88) := by
  have rival := point (underBinder a) room 0
  have unique := (rival.imp (Bi.refl (.eq 0 x.succ))).guard.all
  have exactly := (point a room x).and (unique.push (.mem x U))
  exact exactly.guardAnd.pad (by omega)

theorem noResult (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) :
    Bi Γ (neg (ex (onlyF L.succ U.succ s.succ i.succ 0)))
      (neg (ex (originalOnly U.succ s.succ i.succ 0))) k (d+115) :=
  (only (underBinder a) room 0).ex.not

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteRead
section


/-! # Rewriting an internal term reading using only guarded lookup

The original and shortened expressions share every child test and
every history entry. A comparison below i is needed once, inside the
universal quantifier defining a history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Source.Forcing.Arithmetic.Test.Terms (lookup recursion)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two three)
open DecoderLookup
namespace Lookup
variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {L U s g i x : Fin n}

open Source.Forcing (SyntaxStep)

abbrev original := recursion lookup (fun _ _ : Unit => False)

theorem step (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (g x : Fin n) :
    Bi Γ (stepF L U s g i x) (original.formula U s g i x) k (d+198) := by
  have base := (only a room x).or ((Bi.refl (empty x)).and (noResult a room))
  let C := rename (two i.succ 0) child
  have fallback := (Bi.refl (neg (ex C))).and base
  have select := (Bi.refl (ex (andF C (entry g.succ 0 x.succ)))).or fallback
  exact ((Bi.refl (.mem x U)).and select).pad (by omega)

theorem equation (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (g : Fin n) :
    Bi Γ (matchesF L U s g i)
      (.all (iffF (entry g.succ i.succ 0) (original.formula U.succ s.succ g.succ i.succ 0)))
      k (d+233) := by
  have b := step (underBinder a) room g.succ 0
  exact ((Bi.refl (entry g.succ i.succ 0)).iff b).all.pad (by omega)

theorem atEarlier (a : Deriv Γ (prior L U s i) k d) (room : 1024 ≤ k) :
    Deriv (.mem 0 i.succ :: lift Γ) (law L.succ U.succ s.succ 0) k (d+3) := by
  have c : price (prior L U s i) ≤ k := by rw [price,priorDepth]; omega
  have b : Deriv (.mem 0 i.succ :: lift Γ)
      (.imp (.mem 0 i.succ) (law L.succ U.succ s.succ 0)) k (d+2) :=
    (a.fresh.enlarge (max_le le_rfl c) le_rfl).weaken fun _ t => .tail _ t
  exact (b.mp (.hyp List.mem_cons_self)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)

theorem history (a : Deriv Γ (prior L U s i) k d) (room : 1024 ≤ k) (g : Fin n) :
    Bi Γ (histF L U s g i) (original.historyF U s g i) k (d+251) :=
  (equation (atEarlier a room) room g.succ).guard.all

theorem read (a : Deriv Γ (law L U s i) k d) (b : Deriv Γ (prior L U s i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) k (d+291) := by
  have y := b.subst Fin.succ
  rw [renPrior] at y
  have h := history y room 0
  have z := step (underBinder a) room 0 x.succ
  exact (h.and z).ex.pad (by omega)

theorem originalOnlyDepth (U s i x : Fin n) : depth (originalOnly U s i x) = 197 := by
  change depth (andF (.mem x U) (andF (raw s i x)
    (.all (.imp (.mem 0 U.succ) (.imp (raw s.succ i.succ 0) (.eq 0 x.succ)))))) = _
  simp only [depth_and,depth,rawDepth]
  rfl

theorem originalStepDepth (U s g i x : Fin n) :
    depth (original.formula U s g i x) = 212 := by
  have z : depth (empty x) = 2 := rfl
  change depth (andF (.mem x U)
    (orF (ex (andF (rename (two i.succ 0) child) (entry g.succ 0 x.succ)))
      (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (originalOnly U s i x)
        (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))) = _
  simp only [depth_and,orDepth,depth_ex,depth_rename,childDepth,entryDepth,
    originalOnlyDepth,z,depth]
  rfl

theorem originalDepth (U s i x : Fin n) : depth (original.satF U s i x) = 224 := by
  simp only [SyntaxStep.satF,SyntaxStep.historyF,depth_ex,depth_and,depth,
    entryDepth,originalStepDepth]
  rfl

theorem readRoom (L U s i x : Fin n) :
    price (.imp (readF L U s i x) (original.satF U s i x)) = 924 := by
  simp only [price,depth,readDepth,originalDepth]
  rfl

/-- Both implications stay at the exact base rank. -/
theorem compare (a : Deriv Γ (law L U s i) k d) (b : Deriv Γ (prior L U s i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Deriv Γ (.imp (readF L U s i x) (original.satF U s i x)) k (d+291) ∧
    Deriv Γ (.imp (original.satF U s i x) (readF L U s i x)) k (d+291) := by
  have h := read a b room x
  have c : rank k (readF L U s i x) (original.satF U s i x) ≤ k := by
    rw [rank,readRoom]
    omega
  exact ⟨h.forward.enlarge c le_rfl,h.backward.enlarge c le_rfl⟩

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteTable
section


/-! # Applying the guarded comparison to a term table row

The selected lookup supplies a single universal formula. Numericity
of the members of i allows that same formula to provide the history
premise, with no induction on an external term. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Source.Forcing.Arithmetic.Test.Terms (lookup recursion)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two three)
open DecoderLookup
namespace Lookup
variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {L U s g i x : Fin n}

def atStack (L U s : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (law L.succ U.succ s.succ 0))

def table (L U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (atStack L.succ U.succ 0))

def lower (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (number 0))

theorem renStack (f : Fin n → Fin m) :
    rename f (atStack L U s) = atStack (f L) (f U) (f s) := by
  rw [atStack,rename,rename,renLaw]
  rfl

theorem stackDepth (L U s : Fin n) : depth (atStack L U s) = 196 := by
  simp only [atStack,depth,numberDepth,lawDepth]
  rfl

theorem tableDepth (L U : Fin n) : depth (table L U) = 198 := by
  simp only [table,depth,stackDepth]
  rfl

theorem live (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (room : 1024 ≤ k) : Deriv Γ (atStack L U s) k (d+3) := by
  have c : price (table L U) ≤ k := by rw [price,tableDepth]; omega
  have f := a.allE s
  rw [rename,renStack] at f
  exact (f.mp h).enlarge (max_le (max_le le_rfl c) le_rfl) (by omega)

theorem atIndex (a : Deriv Γ (atStack L U s) k d) (h : Deriv Γ (number i) k e)
    (room : 1024 ≤ k) : Deriv Γ (law L U s i) k (max d e+3) := by
  have c : price (atStack L U s) ≤ k := by rw [price,stackDepth]; omega
  have f := a.allE i
  rw [rename,renLaw] at f
  exact (f.mp h).enlarge (max_le (max_le le_rfl c) le_rfl) (by omega)

theorem below (a : Deriv Γ (atStack L U s) k d) (h : Deriv Γ (lower i) k e)
    (room : 1024 ≤ k) : Deriv Γ (prior L U s i) k (max d e+10) := by
  let V := HF.Formula.mem 0 i.succ
  have c : price (atStack L U s) ≤ k := by rw [price,stackDepth]; omega
  have r : price (lower i) ≤ k := by simp only [lower,price,depth,numberDepth]; omega
  have u : Deriv (V :: lift Γ) (.imp (number 0) (law L.succ U.succ s.succ 0)) k (d+2) :=
    (a.fresh.enlarge (max_le le_rfl c) le_rfl).weaken fun _ t => .tail _ t
  have v : Deriv (V :: lift Γ) (.imp V (number 0)) k (e+2) :=
    (h.fresh.enlarge (max_le le_rfl r) le_rfl).weaken fun _ t => .tail _ t
  apply (u.mp (v.mp (.hyp List.mem_cons_self))).impI.allI.enlarge
  · simp only [V,price,depth,lawDepth]
    omega
  · omega

theorem fromTable (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (m : Deriv Γ (number i) k d) (b : Deriv Γ (lower i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) k (d+304) := by
  have t := live a h room
  have j := atIndex t m room
  have f := below t b room
  exact (read (j.enlarge le_rfl (by omega : _ ≤ d+13))
    (f.enlarge le_rfl (by omega)) room x).pad (by omega)

theorem row {T : Fin n} (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (m : Deriv Γ (number i) k d) (b : Deriv Γ (lower i) k d)
    (v : Deriv Γ (iffF (tripleF T i s x) (readF L U s i x)) k d)
    (room : 1024 ≤ k) :
    Deriv Γ (iffF (tripleF T i s x) (original.satF U s i x)) k (d+331) := by
  have y := (Bi.refl (tripleF T i s x)).iff (fromTable a h m b room x)
  have r : price (.imp (iffF (tripleF T i s x) (readF L U s i x))
      (iffF (tripleF T i s x) (original.satF U s i x))) ≤ k := by
    simp only [price,depth,iffDepth,tripleDepth,readDepth,originalDepth]
    omega
  exact (y.use v r).enlarge le_rfl (by omega)

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementOriginal
section



/-! # The original term reading on a live assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Hub.ClassCost
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open GuardRewrite.Lookup (original originalOnly)

def originalView (U s i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child)
      (original.satF U.succ s.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (originalOnly U s i x)
      (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))

theorem originalViewDepth (U s i x : Fin n) : depth (originalView U s i x) ≤ 500 := by
  have e : depth (empty x) = 2 := rfl
  simp only [originalView,depth_and,DecoderLookup.orDepth,depth_ex,depth_rename,
    DecoderLookup.childDepth,GuardRewrite.Lookup.originalOnlyDepth,
    GuardRewrite.Lookup.originalDepth,e,depth]
  decide

theorem Ground.belowNumber (a : Ground Γ U) (ni : Pf Γ (number i) 9120) :
    Pf Γ (GuardRewrite.Lookup.lower i) 10000 := by
  have s := a.map (Force.addContext Γ (number i))
  obtain ⟨_,h⟩ := s.site.testInputs
  have t := goodCut s.site.eq s.site.region h (i:=i) (get List.mem_cons_self)
  have y : Pf (number i :: Γ) (GuardRewrite.Lookup.lower i) 9112 :=
    ((t.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)).right
      (of_decide_eq_true rfl)
  exact (ni.cut y).enlarge (of_decide_eq_true rfl) (by decide)

theorem Ground.compatibleReading (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 9120) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) K 10304 :=
  GuardRewrite.Lookup.fromTable (pad table (by decide)) (pad live (by decide))
    (pad ni (by decide)) (a.belowNumber ni) (by decide) x

open private HistoryAgreement.memChild from Hub.CodeRowLogicSpecialDiv

theorem Ground.compatibleStep (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Bi Γ (termView L U s i x) (originalView U s i x) K 11000 := by
  let C := rename (two i.succ 0) DecoderLookup.child
  have e := Strong.bind Γ C
  have y : Pf (C :: lift Γ) C 0 := get List.mem_cons_self
  have b := (a.map e).childNumber (i:=i.succ) (b:=0) (carry e ni)
    (HistoryAgreement.memChild y)
  have t := carry e table
  rw [GuardRewrite.Lookup.table,rename,rename,rename,GuardRewrite.Lookup.renStack] at t
  have z := (a.map e).compatibleReading (L:=L.succ) (s:=s.succ) t (carry e live) b x.succ
  have l := GuardRewrite.Lookup.atIndex
    (GuardRewrite.Lookup.live table live (by decide)) ni (by decide)
  have base := (GuardRewrite.Lookup.only l (by decide) x).or
    ((Bi.refl (empty x)).and (GuardRewrite.Lookup.noResult l (by decide)))
  have rest := (Bi.refl (GuardRewrite.neg (ex C))).and base
  exact ((Bi.refl (.mem x U)).and (z.guardAnd.ex.or rest)).pad (by decide)

/-- Both sides are now free of the lookup table and the temporary graph. -/
theorem Ground.originalEquation (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (original.satF U s i x) (originalView U s i x)) 150049 := by
  have left := a.compatibleReading table live (pad ni (by decide)) x
  have right := a.compatibleStep table live ni x
  have convertBoth := left.iff right
  have h := a.termEquation ni L s x
  have k : price (.imp (iffF (readF L U s i x) (termView L U s i x))
      (iffF (original.satF U s i x) (originalView U s i x))) ≤ K := by
    have t := termViewDepth L U s i x
    have z := originalViewDepth U s i x
    simp only [price,depth,iffDepth,DecoderLookup.readDepth,GuardRewrite.Lookup.originalDepth,K]
    omega
  exact convertBoth.use h k

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementOriginal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap
section



/-! # Specialization and transport of the decoder term book

Expose the three binders on the numerical part of the decoder book.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong
open GuardRewrite (Bi)
open GuardRewrite.Lookup (original originalOnly originalDepth)
open DecoderLookup (iffF iffDepth numberDepth)
open GuardRewrite.Lookup (tripleDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth mapIff)
open MP.Witness.Reach (Base)
open Source.Forcing (SyntaxStep)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
open private Source.Forcing.Arithmetic.Test.Terms.onlyF
  from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {U L T s i x : Fin n}

theorem tableMap (f : Fin n → Fin m) :
    rename f (GuardRewrite.Lookup.table L U) = GuardRewrite.Lookup.table (f L) (f U) := by
  rw [GuardRewrite.Lookup.table,rename,rename,GuardRewrite.Lookup.renStack]
  rfl

theorem tripleMap (f : Fin n → Fin m) :
    rename f (tripleF T i s x) = tripleF (f T) (f i) (f s) (f x) := rfl

private theorem soleMap (f : Fin n → Fin m) :
    rename f (originalOnly U s i x) = originalOnly (f U) (f s) (f i) (f x) := by
  simp only [originalOnly,Source.Forcing.Arithmetic.Test.Terms.onlyF,Line.rename_and,rename,
    Line.rename_comp,SetArithmetic.three_map]
  rfl

private theorem formulaMap (f : Fin n → Fin m) {g : Fin n} :
    rename f (original.formula U s g i x) =
      original.formula (f U) (f s) (f g) (f i) (f x) := by
  change rename f (andF (.mem x U)
    (orF (ex (andF (rename (two i.succ 0) DecoderLookup.child) (entry g.succ 0 x.succ)))
      (andF (.imp (ex (rename (two i.succ 0) DecoderLookup.child)) .bot) (orF (originalOnly U s i x)
      (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))) = _
  simp only [Line.rename_and,Line.rename_or,Line.rename_ex,rename,Line.rename_comp,
    SetArithmetic.two_map,soleMap,Order.renameEntry]
  rfl

theorem originalMap (f : Fin n → Fin m) :
    rename f (original.satF U s i x) = original.satF (f U) (f s) (f i) (f x) := by
  simp only [SyntaxStep.satF,SyntaxStep.historyF,Line.rename_and,Line.rename_ex,rename,
    Order.renameEntry,formulaMap]
  rfl

private def result (U T s i : Fin n) : HF.Formula n :=
  .all (iffF (tripleF T.succ i.succ s.succ 0) (original.satF U.succ s.succ i.succ 0))

private def rows (U T s : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (result U.succ T.succ s.succ 0))

private def book (U T : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (rows U.succ T.succ 0))

private theorem resultMap (f : Fin n → Fin m) :
    rename f (result U T s i) = result (f U) (f T) (f s) (f i) := by
  rw [result,rename,mapIff,tripleMap,originalMap]
  rfl

private theorem rowsMap (f : Fin n → Fin m) :
    rename f (rows U T s) = rows (f U) (f T) (f s) := by
  rw [rows,rename,rename,Line.rename_number,resultMap]
  rfl

private theorem bookMap (f : Fin n → Fin m) :
    rename f (book U T) = book (f U) (f T) := by
  rw [book,rename,rename,rowsMap]
  rfl

theorem extracted (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) 8200 := by
  change Pf Γ (rename (two U T) (book 0 1)) 8192 at h
  rw [bookMap] at h
  have a : Pf Γ (book U T) 8192 := h
  have b : Pf Γ (rows U T s) 8195 := by
    have t := a.allE s
    rw [rename,rowsMap] at t
    exact (t.mp live).enlarge (max_le (max_le le_rfl (fit (by
      simp only [rows,result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]
      decide))) le_rfl) le_rfl
  have c : Pf Γ (result U T s i) 8198 := by
    have t := b.allE i
    rw [rename,Line.rename_number,resultMap] at t
    exact (t.mp ni).enlarge (max_le (max_le le_rfl (fit (by
      simp only [result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]
      decide))) le_rfl) le_rfl
  have t := c.allE x
  rw [mapIff,tripleMap,originalMap] at t
  exact t.enlarge (max_le le_rfl (fit (by
    simp only [depth,iffDepth,tripleDepth,originalDepth]
    decide))) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTermTable
section


/-! # Reading the original term equation at a live row of the decoder book

The assignment and index guards are discharged only once. The auxiliary
lookup table is used to unfold one recursive step, and does not occur in
either side of the resulting equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong
open GuardRewrite (Bi)
open GuardRewrite.Lookup (original originalOnly originalDepth)
open DecoderLookup (iffF iffDepth numberDepth)
open GuardRewrite.Lookup (tripleDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth mapIff)
open MP.Witness.Reach (Base)
open Source.Forcing (SyntaxStep)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  from Hub.ClassCost
open private Source.Forcing.Arithmetic.Test.Terms.onlyF
  from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {U L T s i x : Fin n}

theorem decode (_A : Base Γ) (_G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) (2^229) :=
  pad (extracted h live ni x) (by decide)

theorem equation (_A : Base Γ) (G : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (originalView U s i x)) (2^229) := by
  let a := HF.Formula.mem s U
  have e := Force.addContext Γ a
  have t := (G.map e).originalEquation (extra a table) (s:=s) (get List.mem_cons_self)
    (extra a ni) x
  have c : price (iffF (original.satF U s i x) (originalView U s i x)) ≤ K := by
    apply fit
    rw [iffDepth,originalDepth]
    have q := originalViewDepth U s i x
    omega
  have b := Bi.ofProofs (t.left c) (t.right c)
  have y := (Bi.refl (tripleF T i s x)).iff b
  have w : price (.imp (iffF (tripleF T i s x) (original.satF U s i x))
      (iffF (tripleF T i s x) (originalView U s i x))) ≤ K := by
    apply fit
    simp only [depth,iffDepth,tripleDepth,originalDepth]
    have q := originalViewDepth U s i x
    omega
  exact pad ((y.use (extra a (extracted h live ni x)) w).inlineProof live) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTermTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
section


/-! # Closing a live assignment under a new head

The decoder quantifies over every stack satisfying the ordered pair
law. Closure of the region first gives one such stack. Extensionality
identifies this witness with the stack actually supplied to the decoder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open private scope scopeEnv scopeMem witnesses openOrdered partsOf
  from Hub.CodeAddSeedBase
variable {n : Nat} {Γ : List (HF.Formula n)} {x y u v w z a b : Fin n}

private theorem inclusion (p : Pf Γ (doubleton x y u) 320) (q : Pf Γ (doubleton x y v) 320)
    (w : Fin n) : Pf Γ (.imp (.mem w u) (.mem w v)) 350 := by
  let T := orF (.eq w x) (.eq w y)
  have hit {s : Fin n} (h : Pf Γ (doubleton x y s) 320) :
      Pf Γ (andF (.imp (.mem w s) T) (.imp T (.mem w s))) 322 :=
    (h.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  let P := HF.Formula.mem w u
  have l := extra P ((hit p).left (of_decide_eq_true rfl))
  have r := extra P ((hit q).right (of_decide_eq_true rfl))
  exact (ap r (ap l (get (d:=0) List.mem_cons_self))).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem doubleEq (E : Env Γ) (p : Pf Γ (doubleton x y u) 320)
    (q : Pf Γ (doubleton x y v) 320) : Pf Γ (.eq u v) 384 := by
  have h : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp E.ext
  have p' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ u.succ) 320 := p.subst Fin.succ
  have q' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ v.succ) 320 := q.subst Fin.succ
  have b := (inclusion p' q' 0).andI (inclusion q' p' 0) (of_decide_eq_true rfl)
  exact (((h.allE u).allE v).mp b.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem outerEq (E : Env Γ) (l : Pf Γ (doubleton x y z) 48)
    (r : Pf Γ (doubleton u v w) 48) (i : Pf Γ (.eq x u) 384)
    (j : Pf Γ (.eq y v) 384) : Pf Γ (.eq z w) 704 := by
  have m : Order.AtRank.Agree K Γ (three x y z) (three u v z) 389 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad i (by decide),E.symm i⟩
    · exact ⟨pad j (by decide),E.symm j⟩
    · have t := pad (e:=389) (E.refl z) (by decide)
      exact ⟨t,t⟩
  have move := Order.AtRank.congr E.toEqEnv (doubleton (0 : Fin 3) 1 2)
    (of_decide_eq_true rfl) _ _ m (by decide)
  have l' : Pf Γ (doubleton u v z) 538 := ap move l
  let T := doubleton u v z
  have e := doubleEq (E.push T) (u:=z) (v:=w) (x:=u) (y:=v)
    (get List.mem_cons_self) (extra T (pad r (by decide)))
  exact (l'.cut e).enlarge (of_decide_eq_true rfl) (by decide)

theorem Env.pairDetermined (E : Env Γ) (l : Pf Γ (ordered x y z) 24)
    (r : Pf Γ (ordered x y w) 24) : Pf Γ (.eq z w) 896 := by
  let Δ := scope Γ x y z
  let Θ := scope Δ x.succ.succ y.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv E x y z) x.succ.succ y.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ z.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y z) List.mem_cons_self
      x.succ.succ y.succ.succ w.succ.succ)
  have right : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ w.succ.succ.succ.succ 1 0 :=
    partsOf List.mem_cons_self
  have i := doubleEq k (pad left.singleton (by decide)) (pad right.singleton (by decide))
  have j := doubleEq k (pad left.both (by decide)) (pad right.both (by decide))
  have out := outerEq k left.outer right.outer i j
  have h : Pf Δ (ordered x.succ.succ y.succ.succ w.succ.succ) 24 := raise _ (raise _ r)
  refine openOrdered (d:=800) l ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (d:=704) (p:=.eq z.succ.succ w.succ.succ) h out (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed

namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and)
open SetArithmetic (rename)
open Strong (Pf get pad ap extra fit)
open HistoryAgreement.Graph (Ground within pairClosure)
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {U x h τ v : Fin n}

private theorem chooseStack (G : Ground Γ U) (ux : Pf Γ (.mem x U) 8192)
    (uh : Pf Γ (.mem h U) 0) : Pf Γ (within U h x) 8193 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have t : Pf Γ ((HF.Formula.mem h U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ h.succ 0)))) 146 :=
    (p.allE h).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U h x)) 149 :=
    ((ap t uh).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap k ux

private theorem compareStack (E : AddSeed.Env Γ) (l : Pf Γ (ordered h x v) 24)
    (r : Pf Γ (ordered h x τ) 0) : Pf Γ (.eq v τ) 920 := by
  let L := ordered h x v
  let R := ordered h x τ
  have t := ((E.push L).push R).pairDetermined (x:=h) (y:=x) (z:=v) (w:=τ)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u : Pf (R :: L :: Γ) (.eq v τ) 896 := t.enlarge (by decide) le_rfl
  exact (l.cut ((extra L r).cut u)).enlarge (of_decide_eq_true rfl) (by decide)

theorem liveStack (G : Ground Γ U) (ux : Pf Γ (.mem x U) 8192)
    (uh : Pf Γ (.mem h U) 0) (p : Pf Γ (ordered h x τ) 0) :
    Pf Γ (.mem τ U) 8448 := by
  let A := andF (.mem 0 U.succ) (ordered h.succ x.succ 0)
  let Δ := A :: Γ.map (rename Fin.succ)
  have a : Pf Δ A 0 := get List.mem_cons_self
  have E := G.env.next A
  have e := compareStack E (v:=0) (x:=x.succ) (h:=h.succ) (τ:=τ.succ)
    (a.right (of_decide_eq_true rfl)) (Strong.raise A p)
  have move := Order.AtRank.mem (by decide) E.toEqEnv e
    (Order.AtRank.refl (k:=Strong.K) (by decide) E.toEqEnv U.succ)
  have b := ap move (a.left (of_decide_eq_true rfl))
  exact pad ((chooseStack G ux uh).exE (p:=A) (q:=.mem τ U) b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
