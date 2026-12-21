import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowReportAssemble
import Hub.SubstReject
import Hub.CodeRowFlagCompare
import Hub.CodeRowReportRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeIntro
section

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

open MP.Tag (mapPair mapLit)
open MP.Tag.Shell (injective)
open MP.Tag (cancel openCode conflict)
open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows

variable {z' a' b' : Fin n}

private def vec6 (U T D z a b : Fin n) : Fin 6 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (SetArithmetic.three z a b)))

theorem changeBody (C : MP.Context Γ U) (p : Pf Γ (body k U T D z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (body k U T D z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (vec6 U T D z a b) (vec6 U T D z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := bodySize k (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr C.env (body k 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [bodyMap,bodyMap] at l
  exact pad (ap l p) (by omega)

private theorem introCase (C : MP.Context Γ U) (k' : Bool)
    (label : Pf Γ (numeralF h (if k then 1 else 0)) 24)
    (outer : Pf Γ (pairF h r z) 24) (inner : Pf Γ (pairF x y r) 24)
    (p : Pf Γ (body k U T D y a b) d) :
    Pf Γ (branch k' U T D z a b) (max d (2^225)+4010) := by
  refine branchIntro (d:=max d (2^225)+4000) ?_
  intro m Δ g i x' y' f
  refine pad (openCode (e:=max d (2^225)+3000) (by split <;> decide) f
    ((bodySize ..).trans (by decide)) ?_) (by omega)
  intro l Θ t j h' r' label' outer' inner'
  have e := Force.comp i j
  rw [bodyMap]
  have c := C.map e
  obtain ⟨l,r⟩ := cancel injective c (mapPair e outer) outer'
  by_cases eq : k = k'
  · subst k'
    have u := MP.Tag.changeOutput c r (mapPair e inner)
    have w := (cancel injective c u inner').2
    have h := carry e p
    rw [bodyMap] at h
    exact changeBody c h (pad w (by decide))
      (pad (Order.AtRank.refl (by decide) c.env _) (by decide))
      (pad (Order.AtRank.refl (by decide) c.env _) (by decide))
  · have ne : (if k then 1 else 0) ≠ (if k' then 1 else 0 : Nat) := by
      cases k <;> cases k' <;> first | exact (eq rfl).elim | decide
    have err := MP.Tag.conflict c ne (by split <;> decide) (by split <;> decide)
      l (mapLit e label) label'
    let R := body k' (t (g U)) (t (g T)) (t (g D)) (t y') (t (g a)) (t (g b))
    have sz : depth R ≤ 197 := bodySize ..
    apply (extra (R.imp .bot) err).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem bodyInto (C : MP.Context Γ U)
    (label : Pf Γ (numeralF h (if k then 1 else 0)) 24)
    (outer : Pf Γ (pairF h r z) 24) (inner : Pf Γ (pairF x y r) 24)
    (p : Pf Γ (body k U T D y a b) d) :
    Pf Γ (row false U T D z a b) (max d (2^225)+4100) := by
  have sm := fit ((rowSize false U T D z a b).trans (by decide))
  exact pad ((introCase C false label outer inner p).andI (introCase C true label outer inner p) sm)
    (by omega)

theorem fromBodyRow (label : Pf Γ (numeralF h (if k then 1 else 0)) 0)
    (outer : Pf Γ (pairF h r z) 0) (inner : Pf Γ (pairF x y r) 0)
    (p : Pf Γ (row false U T D z a b) d) :
    Pf Γ (body k U T D y a b) (d+120) := by
  let j := if k then 1 else 0
  have u : DecoderArithmetic.Build Γ (MP.Tag.binary j z x y) Strong.K 72 := by
    apply DecoderArithmetic.Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (DecoderArithmetic.done inner).and (DecoderArithmetic.done
      (Gate.taggedAt (by unfold j;split <;> decide) label outer))
  exact pad (branchUse (k:=k) p (u (fit ((binarySize ..).trans (by decide))))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral
section



/-! # Constant comparisons in the unary scanner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

theorem tagLiteral (A : Base Γ) (w : Nat) (hw : w ≤ 31) (nk : Pf Γ (number k) 0)
    (tag : Strong.Pf Γ (numeralF k w) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.eq (.var 7) (.lit w))) (2^230) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have outer : Flag.Register stage f 7 k :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
  have t : Tree Γ stage.slots f stage.reg (.lit w) k 0 :=
    .lit (pad nk (by decide)) hw tag.arithmetic
  exact Tree.checkVar (t:=stage) (j:=7) A outer (pad nk (by decide)) t (by decide)

theorem zeroLiteral (A : Base Γ) (nv : Pf Γ (number v) 0)
    (z : Strong.Pf Γ (numeralF v 0) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.eq (.var 12) (.lit 0))) (2^230) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have inner : Flag.Register stage f 12 v :=
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩
  have t : Tree Γ stage.slots f stage.reg (.lit 0) v 0 :=
    .lit (pad nv (by decide)) (by decide) z.arithmetic
  exact Tree.checkVar (t:=stage) (j:=12) A inner (pad nv (by decide)) t (by decide)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelect29
section



/-! # Selecting the generalisation line in the syntax scanner

The conclusion header contains a binder with body y. The first
component of the premise is itself a header with formula x. The
comparison does not inspect either of those two formula codes.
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

private def others : P :=
  match selectTest with
  | .either _ rest => rest
  | q => q

theorem select29 (A : Base Γ)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nu : Pf Γ (number u) 0)
    (tag : Strong.Pf Γ (numeralF k 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Strong.Pf Γ (numeralF v 0) 0)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have hd : Tree Γ stage.slots f stage.reg
      (.bin .pair (.var 9) (.bin .pair (.var 22) (.var 21))) h 2 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad header.left (by decide)))
      (.node (pad header.right (by decide)) body.eq
        (.reg ⟨.there (.here),rfl,rfl⟩ (pad body.left (by decide)))
        (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad body.right (by decide))))
  have ch : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 10) (.var 13)) (.var 23)) u 2 :=
    .node (pad nu (by decide)) child.eq
      (.node (pad child.left (by decide)) payload.eq
        (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad payload.left (by decide)))
        (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad payload.right (by decide))))
      (.reg ⟨.here,rfl,rfl⟩ (pad child.right (by decide)))
  have hp := Tree.checkVar (t:=stage) (f:=f) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ (pad nh (by decide)) hd (by decide)
  have cp := Tree.checkVar (t:=stage) (f:=f) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad nu (by decide)) ch (by decide)
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 29))) (2^230) :=
    tagLiteral A 29 (by decide) nk tag
  have vz : Fits Γ (stage.view f (.eq (.var 12) (.lit 0))) (2^230) :=
    zeroLiteral A nv zero
  exact (Stage.left others (Stage.both kt (Stage.both hp (Stage.both cp vz)))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelect29

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWrongStep
section





/-! # Recovering the successor equation on a unary line

The two bound registers can be arbitrarily far below the latest
witness. The same proof handles the arity in the generalisation
branch and the auxiliary field in the strengthening branch.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad get carry ap extra fit)
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open MP.Witness.Reach (Base)
open MatrixEval (P)
open MatrixEval.RejectPath.Unary (shapeTest)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e : Fin n}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}

private theorem transport (A : Base Γ) (u : Pf Γ (.eq x a) (2^225))
    (v : Pf Γ (.eq y b) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (successor a b) (2^226) := by
  have w : Order.AtRank.Agree Strong.K Γ (two x y) (two a b) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad u (by decide),Order.AtRank.symm (by decide) A.eq u⟩
    exact ⟨pad v (by decide),pad (Order.AtRank.symm (by decide) A.eq v) (by decide)⟩
  have q := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ w (by decide)
  exact pad (ap q s) (of_decide_eq_true rfl)

theorem wrongStep {i j : Nat} (A : Base Γ)
    (reg : Flag.Register t f i x) (reg2 : Flag.Register t f j y)
    (no : Pf Γ ((successor x y).imp .bot) 0) :
    Fits Γ ((t.view f (.eq (.var j) (.bin .add (.var i) (.lit 1)))).imp .bot) (2^236) := by
  let C := t.view f (.eq (.var j) (.bin .add (.var i) (.lit 1)))
  intro size
  change depth (C.imp .bot) ≤ _ at size
  rw [depth] at size
  have sm : depth C ≤ 2^245 := by omega
  have e := Force.addContext Γ C
  obtain ⟨z,hz,hy⟩ := reg2
  have v : Flag.Read.Reg t.slots f t.reg i x := reg
  have bad : Pf (C :: Γ) .bot (2^226+1+2^227+2^230) := by
    refine Calc.readTest (s:=t) (f:=f) (a:=.bin .add (.var i) (.lit 1))
      (A.map e) j z hz hy (get List.mem_cons_self) sm le_rfl ?_
    intro l Δ g p a b eq right good
    refine Calc.openSucc (a:=.var i) (A.map (Force.comp e p)) right good ?_
    intro m Θ k q w sw var _
    have ext := Force.comp e (Force.comp p q)
    have ctx := A.map ext
    have r := (v.push g a).push k (k b)
    obtain ⟨r,hr,vr⟩ := r
    have wx := Calc.openRegister ctx i r hr vr var
    have h := transport ctx wx (b:=k (g y)) (carry q eq) sw
    exact ap (carry ext no) h
  apply bad.impI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

private theorem firstWrong {α β γ δ : HF.Formula n}
    (tag : Fits Γ α (2^230)) (bad : Fits Γ (β.imp .bot) (2^236)) :
    Fits Γ ((andF (α.imp (andF β γ)) δ).imp .bot) (2^238) := by
  intro sz
  let C := andF (α.imp (andF β γ)) δ
  have size : price C ≤ Strong.K ∧ price (andF β γ) ≤ Strong.K ∧
      price (C.imp .bot) ≤ Strong.K ∧ depth α ≤ 2^245 ∧ depth (β.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,C,depth,depth_and] at sz ⊢
    omega
  obtain ⟨sc,sp,sr,sa,sb⟩ := size
  have h : Pf (C :: Γ) C 0 := get List.mem_cons_self
  have q := (ap (h.left sc) (extra C (tag sa))).left sp
  exact (ap (extra C (bad sb)) q).impI.enlarge (max_le le_rfl sr) (by decide)

theorem wrong29 (A : Base Γ) (nk : AddSeed.Pf Γ (number k) 0)
    (tag : Pf Γ (numeralF k 29) 0)
    (no : Pf Γ ((successor c d).imp .bot) 0) :
    Fits Γ ((stage.view (slots L Z X l D M i h k u c d v x y a r) shapeTest).imp .bot)
      (2^238) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have src : Flag.Register stage f 9 c := ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩
  have dst : Flag.Register stage f 10 d := ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 29))) (2^230) :=
    tagLiteral A 29 (by decide) nk tag
  exact firstWrong (γ:=stage.view f (.eq (.var 22) (.lit 9)))
    (δ:=stage.view f (.imp (.eq (.var 7) (.lit 30))
      (.eq (.var 22) (.bin .add (.var 9) (.lit 1))))) kt (wrongStep A src dst no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWrongStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySuccessor29
section




/-! # Generalisation has one more free slot in the child

Choose zero as the unused substitution code, and request a scan above
it. The remaining six witnesses fit by projection from the two actual
headers. A failed arity equation would therefore produce a rejection.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Strong (Pf pad get carry)
open SetArithmetic (rename)
open MatrixEval.RejectPath.Unary (selectTest)
open private Line.rename_num from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e p q : Fin n}

theorem checked29 (A : Base Γ) (B : Bounded Γ L X i h k u)
    (data : LineData Γ X p q i h k u)
    (tag : Pf Γ (numeralF k 29) 0)
    (nv : AddSeed.Pf Γ (number v) 0) (zero : Pf Γ (numeralF v 0) 0)
    (sm : AddSeed.Pf Γ (.mem v L) 66000)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e) :
    Limits Γ L c d v x y a r ∧
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  have h₀ := header.below A B.nl (AddSeed.pad data.head (by decide)) B.head
  have h₁ := body.below A B.nl header.right h₀.2
  have h₂ := child.below A B.nl (AddSeed.pad data.payload (by decide)) B.payload
  have h₃ := payload.below A B.nl child.left h₂.1
  exact ⟨⟨smallOf A B.nl header.left h₀.1 (by decide),
            smallOf A B.nl payload.left h₃.1 (by decide),
            smallOf A B.nl (AddSeed.pad nv (by decide)) sm (by decide),
            smallOf A B.nl payload.right h₃.2 (by decide),
            smallOf A B.nl body.right h₁.2 (by decide),
            smallOf A B.nl body.left h₁.1 (by decide),
            smallOf A B.nl child.right h₂.2 (by decide)⟩,
         select29 A data.head data.label data.payload tag nv zero header body child payload⟩

theorem bad29 (A : Base Γ) (B : Bounded Γ L X i h k u)
    (data : LineData Γ X p q i h k u)
    (tag : Pf Γ (numeralF k 29) 0)
    (nv : AddSeed.Pf Γ (number v) 0) (zero : Pf Γ (numeralF v 0) 0)
    (sm : AddSeed.Pf Γ (.mem v L) 0)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e)
    (no : Pf Γ ((successor c d).imp .bot) 0) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) := by
  obtain ⟨lim,sel⟩ := checked29 (Z:=Z) (l:=l) (D:=D) (M:=M)
    A B data tag nv zero (AddSeed.pad sm (by decide)) header body child payload
  exact shapeSmall lim sel (wrong29 A data.label tag no)

theorem successor29 {f : Fin 17 → Fin n} (A : Base Γ)
    (test : Tester MatrixEval.RejectPath.Unary.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Pf Γ (empty v) 0)
    (header : Parts Γ c b (f 6)) (body : Parts Γ a y b)
    (child : Parts Γ e r (f 4)) (payload : Parts Γ d x e) :
    Pf Γ (successor c d) (2^238+8210) := by
  let R := (successor c d).imp .bot
  let j := Force.addContext Γ R
  have no : Pf (R::Γ) R 0 := get List.mem_cons_self
  have denied : Pf (R::Γ) .bot (2^238+4096+4096) := by
    refine test.run (z:=v) j (Strong.extra R nv).arithmetic ?_
    intro m Δ g k L Z l D M B data sm
    let j' := Force.comp j k
    have t := carry j' tag
    rw [Line.rename_num] at t
    have z : Pf Δ (numeralF (g v) 0) 0 := by
      rw [numeralF]
      exact carry j' zero
    exact bad29 (A.map j') B data t (MP.numMap j' nv).arithmetic z sm (header.map j')
      (body.map j') (child.map j') (payload.map j') (carry k no)
  exact denied.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySuccessor29
