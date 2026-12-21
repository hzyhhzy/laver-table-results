import Hub.CodeSiteNumericLessBound
import Hub.CodeSiteNumericEmitInitial
import Hub.CodeSiteNumericPureCases
import Hub.CodeSiteNumericProjectInput
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteNumericEmitPush
import Hub.CodeRowTrailProof
import Hub.CodeSiteTagSchemeGeneralize
import Hub.CodeSiteNumericBinderRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityResolved
section





/-! # Either sign of equality is witnessed by the two term rows -/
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

open private renameId from Hub.CodeSetBlock
open private Least.liveNum from Hub.CodeSiteNumericEmitRules

theorem compareStatus {P : HF.Formula n} (v : Bool) (sm : depth P ≤ 500)
    (a : Bi Γ (sat U D b σ) P K d)
    (sign : Pf Γ (Row.Propositional.signed v (sat U D b σ)) 0) :
    Pf Γ (Row.Propositional.signed v P) (d+4) := by
  have rk : GuardRewrite.rank K (sat U D b σ) P ≤ K := by
    simp only [GuardRewrite.rank,price,K,depth,satDepth];omega
  cases v with
  | true => exact pad (ap (a.forward.enlarge rk le_rfl) sign) (by omega)
  | false =>
    have bad := ap (extra P sign) (ap (extra P (a.backward.enlarge rk le_rfl))
      (get (d:=0) List.mem_cons_self))
    exact bad.impI.enlarge (max_le le_rfl (fit (by rw [depth,depth];omega))) (by omega)

theorem equalAnswered (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (one : Pf Γ (numeralF i 1) 0)
    (status : Bi Γ (sat (s 2) (s 3) b σ) (.eq u v) K (2^236+20000))
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x y u) 5)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' y v) 5) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^237+2^236+100) := by
  refine pad (bySign (d:=2^237+2^236+24) ?_) (by decide)
  intro sgn Δ e sign bit
  have lift : ∀ t ∈ Γ, t ∈ Δ := by
    intro p h
    have q := e p h
    rw [renameId] at q
    exact q
  let R := CanHit (combined Rest.rest) 0 x' y v
  let L := CanHit (combined Rest.rest) 0 x y u
  let P := Row.Propositional.signed sgn (.eq u v)
  let H := CanHit (combined Rest.rest) 1 a y o
  have holds : Pf Δ P (2^236+20000+4) :=
    compareStatus sgn (of_decide_eq_true rfl) (status.weaken lift) sign
  have j := Force.comp (Force.comp (Force.addContext Δ P) (Force.addContext _ L))
    (Force.addContext _ R)
  let f := Force.comp e j
  have got : Pf (R::L::P::Δ) H (2^237+2^236) :=
    eqHit (B.map f) reg add sgn (mapLit f tag) (mapLit f zero)
      (mapPair f pr) (mapPair f mid) (mapPair f args)
      (Row.MP.numMap f na) (Row.MP.numMap f ny) (Row.MP.numMap f no)
      (Row.MP.numMap f nu) (Row.MP.numMap f nv) (mapLit f one) (mapLit j bit)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  have u' := (got.inlineProof (extra L (extra P (right.weaken lift)))).inlineProof
    (extra P (left.weaken lift))
  have sm : depth H ≤ 1140 := (canHitSize (Prefix.sizeGood.trans (by decide))
    (k:=1) (by decide) a y o).trans (by decide)
  have ps : depth P ≤ 801 := Row.Propositional.signedSize sgn (of_decide_eq_true rfl)
  exact (holds.cut u').enlarge (by simp only [K,price,depth];omega) (by decide)

theorem equalResolved (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (row : Pf Γ (entryF 1 H Y a b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (left : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0)
    (right : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w' x' v) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (child' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x' v) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^237+2^236+80000) := by
  let P := signed (combined Rest.rest) (s 2) (s 3) a b σ y o
  let L := HF.Formula.mem y (s 2)
  let Q := P.imp .bot
  let h := Force.comp (Force.addContext Γ L) (Force.addContext _ Q)
  have no' : Pf (Q::L::Γ) .bot (2^237+2^236+70101) := by
    refine pad (Index.Emit.equal (d:=2^237+2^236+101) (B.basis.map h) (fixed.map h)
      (mapLit h tag) (mapLit h zero) (mapPair h pr) (mapPair h mid) (mapPair h args)
      (extra Q (extra L row)) ?_) (by decide)
    intro m Δ f e η p o₁ z₁ h₁ o₂ z₂ h₂ l r val eq
    let g := Force.comp h e
    have va := carry g asn
    have va' := carry g asn'
    have t := carry g child
    have t' := carry g child'
    rw [assignedMap] at va va'
    rw [emissionMap] at t t'
    have status := equalStatus (B.map g) add (carry g live) (carry g lu)
      (mapLit g zw) (mapLit g zw') va va' t t' l r val eq
    have l' := carry g left
    have r' := carry g right
    rw [totalMap] at l' r'
    have ly := carry e (get (Γ:=Q::L::Γ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    have ny' := Row.MP.numMap g ny
    have ans := equalAnswered (B.map g) reg add (mapLit g tag) (mapLit g zero)
      (mapPair g pr) (mapPair g mid) (mapPair g args)
      (Row.MP.numMap g na) ny' (Row.MP.numMap g no) (Row.MP.numMap g nu) (Row.MP.numMap g nv)
      l.one status (useTotal l' ly ny' va) (useTotal r' ly ny' va')
    have bad := carry e (get (Γ:=Q::L::Γ) (p:=Q) (d:=0) List.mem_cons_self)
    unfold Q P at bad
    rw [rename,signedMap] at bad
    exact ap bad ans
  have sm : depth P ≤ 1140 := signedSize (Prefix.sizeGood.trans (by decide)) ..
  have r : Pf (L::Γ) P (2^237+2^236+70120) :=
    no'.impI.classical.enlarge (by simp only [Q,price,K,depth];omega) (by decide)
  exact pad (r.inlineProof (Least.liveNum B.ground ny)) (by decide)

theorem equality (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (row : Pf Γ (entryF 1 H Y a b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zw : Pf Γ (numeralF w 0) 0) (zw' : Pf Γ (numeralF w' 0) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w y) 0)
    (asn' : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w' y) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w'.succ x'.succ 0)) 5200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    (d:=2^237+2^236+90000) sg left (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e u lu nu leftU childU
  have z := carry e right
  rw [resultRename] at z
  refine withChild (H:=f H) (U:=f (s 2)) (T:=f (s 4)) (D:=f (s 3))
    (d:=2^237+2^236+80000) sg z (by rw [depth_rename];omega) ?_
  intro n' Θ g h v _ nv rightV childV
  let p := Force.comp e h
  have row' := carry p row
  have l₁ := carry p asn
  have l₂ := carry p asn'
  have t := carry h leftU
  have c := carry h childU
  rw [entryMap] at row'
  rw [assignedMap] at l₁ l₂
  rw [totalMap] at t
  rw [emissionMap] at c
  rw [signedMap,signedMap]
  have ans := equalResolved (B.map p) reg add (fixed.map p)
    (mapLit p tag) (mapLit p zero) (mapPair p pr) (mapPair p mid) (mapPair p args)
    row' (carry p live) (Row.MP.numMap p na) (Row.MP.numMap p ny) (Row.MP.numMap p no)
    (mapLit p zw) (mapLit p zw') l₁ l₂ (carry h lu) (Row.MP.numMap h nu) nv t rightV c childV
  exact ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityResolved

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarEqual
section




/-! # Reading both terms of the comparison at the same displacement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Hub.ClassCost
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

open Strong (K extra)
variable {a b c : Fin n}

/-- The term row may use a different numeral witness from the formula. -/
theorem termLiteral (B : Row.MP.Witness.Reach.Base Γ) {k : Nat} (hk : k ≤ 31)
    (u : Pf Γ (numeralF w k) 0) (v : Pf Γ (numeralF z k) 0)
    (row : Pf Γ (entryF 0 S N w x) 0) : Pf Γ (entryF 0 S N z x) (2^230) := by
  have eq := Policy.sameLit B hk u v
  have refl (p : Fin n) := Order.AtRank.refl (k:=K) (by decide) B.eq p
  have a : Order.AtRank.Agree K Γ (four S N w x) (four S N z x) 70005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨pad (refl S) (by decide),pad (refl S) (by decide)⟩
    · exact ⟨pad (refl N) (by decide),pad (refl N) (by decide)⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) B.eq eq⟩
    exact ⟨pad (refl x) (by decide),pad (refl x) (by decide)⟩
  have sm := entrySize (k:=0) (by decide) (0 : Fin 4) 1 2 3
  have p := Order.AtRank.congr B.eq (entryF 0 0 1 2 3) (by unfold K;omega) _ _ a (by decide)
  rw [entryMap,entryMap] at p
  exact pad (Strong.ap p row) (by omega)

theorem GrammarSite.equalityCase (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 0) (.var 17)
      (.seen 0 (.var 15) (.lit 0) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (equal (.var 17) (.var 18))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy P z a ep ez ea
  cases en; cases em; cases ep with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeFormula sg site.book.basis site.dom site.law nn ez.numeric ea.numeric ?_) (by decide)
  intro m Δ f j b σ r o live row nN nz zero na _ nr no assigned
  have q := site.map j
  have l := carry j hx
  have u := carry j hy
  rw [entryMap] at l u
  cases ew.map j with | lit _ _ e₁ =>
  cases ev.map j with | lit _ _ e₂ =>
  have px := termLiteral q.book.basis (by decide) (raise0 e₁) zero l
  have py := termLiteral q.book.basis (by decide) (raise0 e₂) zero u
  let L := entryF 0 (f S) (f (η 15)) (f z) (f (η 17))
  let R := entryF 0 (f S) (f (η 15)) (f z) (f (η 18))
  let i := Force.comp (Force.addContext Δ L) (Force.addContext _ R)
  let t := q.map i
  have nx := raise0 (DecoderArithmetic.Values.num j xn)
  have ny := raise0 (DecoderArithmetic.Values.num j yn)
  have left := childTerm sg t.book.ground t.law (extra R (extra L nN)) (extra R (extra L nz))
    (extra R (extra L nx)) (extra R (extra L nr)) (get (.tail _ List.mem_cons_self))
    (extra R (extra L live)) (extra R (extra L assigned))
  have right := childTerm sg t.book.ground t.law (extra R (extra L nN)) (extra R (extra L nz))
    (extra R (extra L ny)) (extra R (extra L nr)) (get List.mem_cons_self)
    (extra R (extra L live)) (extra R (extra L assigned))
  cases ea.map (Force.comp j i) with | pair tag links _ root =>
  cases tag with | lit _ _ three =>
  cases links with | pair lab args _ mid =>
  cases lab with | lit _ _ base =>
  cases args with | pair a₁ a₂ _ pr =>
  cases a₁; cases a₂
  have out := equality t.book t.reg t.add t.fixed (raise0 three) (raise0 base)
    (raise0 root) (raise0 mid) (raise0 pr) (extra R (extra L row)) (extra R (extra L live))
    (extra R (extra L na)) (extra R (extra L nr)) (extra R (extra L no))
    (extra R (extra L zero)) (extra R (extra L zero))
    (extra R (extra L assigned)) (extra R (extra L assigned)) left right
  exact pad ((out.inlineProof (extra L py)).inlineProof px) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarEqual

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitLess
section




/-! # A strict comparison on the stack with one dummy head

The zero used for the dummy head need not be the representative inside
the code. Rewrite just the stack pairing before instantiating the law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {a b u w x x' y z z' o W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem ltOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (code : LessCode Γ x x' a)
    (zero : Pf Γ (numeralF z 0) 0) (push : Pf Γ (pairF z y b) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (holds : Pf Γ (Row.Propositional.signed v (.mem u w)) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x b u) 3436) (right : Pf Γ (entryF 0 W x' b w) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (133644+2^237+2^229) := by
  obtain ⟨z',i,two,three',ten,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,
    zero',one,t2,t3,t10,h13,h12,h11,h10,h9,h8,h7,h6,h5,h4,h3,h2,h1⟩ := code
  let ρ : Fin 24 → Fin n := fun j => match j.val with
    | 0 => b | 1 => a | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5
    | 6 => p6 | 7 => p7 | 8 => p8 | 9 => p9 | 10 => p10 | 11 => p11
    | 12 => p12 | 13 => p13 | 14 => ten | 15 => three' | 16 => two
    | 17 => i | 18 => z' | 19 => o | 20 => y | 21 => x' | 22 => x | _ => W
  let P := pairF z' y b
  have input : Policy.Input .lt (P::Γ) ρ := by
    change Policy.assumptions (P::Γ) ρ 19 Rest.ltBody
    simp only [Rest.ltBody,Rest.orderTree,List.cons_append,List.nil_append,Rest.guard,
      List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨extra P zero',extra P one,extra P t2,extra P t3,extra P t10,
      extra P h13,extra P h12,extra P h11,extra P h10,extra P h9,extra P h8,extra P h7,
      extra P h6,extra P h5,extra P h4,extra P h3,extra P h2,extra P h1,
      get List.mem_cons_self,trivial⟩
  have rel : Pf Γ (Rest.Kind.lt.relation o u w i) 130044 :=
    comparisonBit book v (P:=.mem u w) (of_decide_eq_true rfl) one bit holds
  have out : Pf Γ (rename ρ Policy.lt.result) 133644 := by
    change Pf Γ (rename ρ (Rest.Kind.lt.two 23 22 21 0 19 17)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .lt rel left right
  have hit := input.hit (book.map (Force.addContext Γ P)) reg.union add (W:=W) rfl
    (extra P na).arithmetic (extra P ny).arithmetic (extra P no).arithmetic
    (extra P fw) (extra P ok) (extra P out)
  exact hit.inlineProof (changePairTag book.basis (by decide : 0 ≤ 31) zero zero' push)

theorem ltHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (v : Bool) (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y b) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (holds : Pf Γ (Row.Propositional.signed v (.mem u w)) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x b u) 0)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' b w) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (2^237+2^229+140000) := by
    refine pad (withBothTerms (d:=133644+2^237+2^229+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by decide)
    intro m Δ f h W fw ok lt rt
    have e := Force.comp j h
    have holds' : Pf Δ (Row.Propositional.signed v (.mem (f u) (f w))) 0 := by
      cases v <;> exact carry e holds
    have out := ltOnTable (book.map e) reg add v (code.map e) (mapLit e zero)
      (mapPair e push) (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e bit) holds' fw ok lt rt
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitLess

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderTail
section


/-! # Preserving a variable answer under a stack extension

The child's table provides the old index and its value. One row for
the successor index suffices, regardless of the new head.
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open private tailBody from Hub.CodeSitePositiveProofTail

theorem tailHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (plus i o j) 0)
    (old : Pf Γ (pairF z i x) 0) (new : Pf Γ (pairF z j y) 0)
    (stack : Pf Γ (pairF h a b) 0)
    (ny : Pf Γ (number y) 0) (nb : Pf Γ (number b) 0) (nu : Pf Γ (number u) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 x a u) d) :
    Pf Γ (CanHit (combined Rest.rest) 0 y b u) (d+2^237+300) := by
  let L := (CanHit (combined Rest.rest) 0 y b u).imp .bot
  let r := Force.addContext Γ L
  have fail : Pf (L::Γ) .bot (d+(36+2^237+1)+200) := by
    refine withHit (d:=36+2^237+1) (by decide : 0 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have J := Force.comp r e
    let ρ : Fin 11 → Fin m := Fin.cases (f u) (Fin.cases (f b) (Fin.cases (f a) (Fin.cases (f h)
      (Fin.cases (f x) (Fin.cases (f y) (Fin.cases (f j) (Fin.cases (f i) (three (f o) (f z) W))))))))
    have input : Policy.Input .tail Δ ρ := by
      change Policy.assumptions Δ ρ 6 tailBody
      simp only [tailBody,Policy.assumptions,Line.rename_num,Line.rename_pair,Line.rename_plus]
      have step' := carry J step
      rw [Line.rename_plus] at step'
      have hz := mapLit J zero
      have ho := mapLit J one
      have cn := mapPair J new
      have co := mapPair J old
      have st := mapPair J stack
      exact ⟨hz,ho,step',cn,co,st,trivial⟩
    have answer : Pf Δ (rename ρ Policy.tail.result) 36 := by
      change Pf Δ (rename ρ (entryF 0 10 4 2 0)) 36
      rw [entryMap]
      exact row
    have out := input.hit (B.map J) reg.union add (W:=W) rfl (Row.MP.numMap J ny).arithmetic
      (Row.MP.numMap J nb).arithmetic (Row.MP.numMap J nu).arithmetic fw ok answer
    have deny := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) y b u
  apply fail.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderTail

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignShift
section





/-! # Shift the arithmetic stack without extending the object environment

A dummy binder adds one to the displacement of every old variable. Its
new tag is made from the very zero used by the previous tag. This lets
the same tail rule work for every possible value of the new head.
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open private Row.Unary.Alignment.pair from Hub.CodeRowUnaryLookupBase
open private Row.MP.parts from Hub.CodeRowMPContext
open private nextSum from Hub.CodeSiteNumericEmitRules
open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Term (tripleMap)

theorem withNumPair (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (sq : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (pairF x.succ y.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+4200) := by
  exact pad (takeBoth (Row.Unary.Alignment.pair A nx ny)
    (by rw [depth_ex,depth_and,Row.MP.Tag.size,AddAdvance.numDepth];decide) sq go) (by omega)

theorem withTailAnswer (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (nj : Pf Γ (number j) 0) (nt : Pf Γ (number t) 0) (step : Pf Γ (successor j t) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0) (nu : Pf Γ (number u) 24)
    (old : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, Pf Δ (tagged 0 l (f t)) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 l (f b) (f u)) (2^237+1000) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  let L := number u
  let M := plus j o t
  let r := Force.comp (Force.addContext Γ L) (Force.addContext (L::Γ) M)
  suffices v : Pf (M::L::Γ) Q (d+10000) from
    pad ((v.inlineProof (extra L (plusOne B.basis one nj step))).inlineProof nu) (by omega)
  refine pad (takeBoth (d:=d+9000) (extra M (extra L old))
    ((Row.MP.Tag.tagSize (by decide) ..).trans (by decide)) sq ?_) (by omega)
  intro Δ e zero src
  have J := Force.comp r e
  have nz := zero
  rw [numeralF] at nz
  have num := DecoderArithmetic.Commutative.emptyNumber (i:=0)
    (B.map J).basis.facts.data.basis.env nz.arithmetic
  refine pad (withNumPair (d:=d+200) (B.map J).basis (num.enlarge (by decide) (by decide))
    (pad (Row.MP.numMap J nt) (by decide)) (by rwa [depth_rename]) ?_) (by omega)
  intro Θ k nl pr
  let i := Force.comp J k
  let v := Force.comp e k
  have sum := carry v (get (Γ:=M::L::Γ) (p:=M) (d:=0) List.mem_cons_self)
  unfold M at sum
  rw [Line.rename_plus] at sum
  have tag := Row.Rejection.Gate.taggedAt (by decide) (mapLit k zero) pr
  have ans := carry i hit
  rw [canHitMap] at ans
  have res := tailHit (B.map i) reg add (mapLit k zero) (mapLit i one) sum (mapPair k src)
    pr (mapPair i stack) nl (Row.MP.numMap i nb)
    (Row.MP.numMap (a:=u) v (get (.tail _ List.mem_cons_self))) ans
  let P := tagged 0 0 t.succ.succ
  have out := go (Force.comp i (Force.addContext Θ P)) 0 (get List.mem_cons_self)
    (pad (extra P res) (by decide))
  rw [Line.rename_comp]
  exact pad (out.inlineProof tag) (by omega)

private theorem moveSample (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor w r) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) T σ w a i u x y j) 0) :
    Pf Γ (assignedAt (combined Rest.rest) T σ r b i) (2^237+30000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  obtain ⟨nu,q,_,sz⟩ := Row.MP.parts row ((assignRowSize sg ..).trans (by decide))
  obtain ⟨nj,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨sum,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨tx,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨value,q,_,sz⟩ := Row.MP.parts q sz
  obtain ⟨ty,hit,_⟩ := Row.MP.parts q sz
  let L := number j
  let e := Force.addContext Γ L
  suffices result : Pf (L::Γ) (assignedAt (combined Rest.rest) T σ r b i) (2^237+29000)
    from pad (result.inlineProof nj) (by decide)
  refine pad (withSuccAt (d:=2^237+28000) (B.map e).basis (u:=j) (get List.mem_cons_self)
    ((assignedAtSize sg ..).trans (by decide)) ?_) (by decide)
  intro Δ f nt inc
  rw [assignedAtMap]
  let ef := Force.comp e f
  have q := carry ef hit
  rw [canHitMap] at q
  have su := carry ef sum
  rw [Line.rename_plus] at su
  have upd := nextSum (B.map ef).basis (pad su (by decide)) (r':=r.succ) (carry ef step) inc
  refine pad (withTailAnswer (d:=2^237+1600) (B.map ef) reg add (mapLit ef one)
    (Row.MP.numMap (a:=j) f (get List.mem_cons_self)) nt inc (mapPair ef stack)
    (Row.MP.numMap ef nb) (Row.MP.numMap ef nu) (Row.MP.Tag.mapTag ef ty) q
    ((assignedAtSize sg ..).trans (by decide)) ?_) (by decide)
  intro m Θ g p l tag answer
  rw [assignedAtMap]
  have sum' := carry p upd
  rw [Line.rename_plus] at sum'
  have value' := carry (Force.comp ef p) value
  rw [tripleMap] at value'
  have tag' := Row.MP.Tag.mapTag (Force.comp ef p) tx
  exact pad (assignedAtIntro (d:=2^237+1000) sg
    (pad (Row.MP.numMap (Force.comp ef p) nu) (by decide)) (pad (Row.MP.numMap p nt) (by decide))
    (pad sum' (by decide)) (pad tag' (by decide))
    (pad value' (by decide)) (pad tag (by decide)) answer) (by decide)

theorem assignedShift (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor w r) 0)
    (stack : Pf Γ (pairF h a b) 0) (nb : Pf Γ (number b) 0)
    (old : Pf Γ (Assigned (combined Rest.rest) T σ N w a) 0) :
    Pf Γ (Assigned (combined Rest.rest) T σ N r b) (2^237+31000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  let L := HF.Formula.mem 0 N.succ
  let e := Strong.bind Γ L
  have q := carry e old
  rw [assignedMap] at q
  have v : Pf (L::Γ.map (rename Fin.succ))
      (assignedAt (combined Rest.rest) T.succ σ.succ r.succ b.succ 0) (2^237+30400) := by
    refine sample (d:=2^237+30000) sg q (i:=0) (get List.mem_cons_self)
      ((assignedAtSize sg ..).trans (by decide)) ?_
    intro m Δ f j u x y t src
    rw [assignedAtMap]
    let i := Force.comp e j
    have st := mapPair i stack
    have next := Row.MP.numMap i nb
    exact moveSample (B.map i) reg add (mapLit i one) (w:=f w.succ) (carry i step)
      st next src
  have result : Fits Γ (Assigned (combined Rest.rest) T σ N r b) (2^237+30406) :=
    (done v).imp.all
  exact result.pad (by decide) ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignShift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignLiteral
section



/-! # Matching separate evaluations of the zero and one literals -/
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open SetArithmetic (two)

theorem succOfLit (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (one : Pf Γ (numeralF o 1) 0) : Pf Γ (successor z o) 80000 := by
  rw [numeralF,numeralF] at one
  rw [numeralF] at zero
  refine pad (Row.Unary.Alignment.takeBoth (d:=78000) one
    (of_decide_eq_true rfl) (by rw [AddAdvance.succDepth];decide) ?_) (by decide)
  intro Δ e start next
  have E := (A.map e).facts.data.basis.env
  have eq := E.emptyEq (x:=0) (y:=z.succ) start.arithmetic (carry e zero).arithmetic
  have ag : AddAdvance.Agree Δ (two 0 o.succ) (two z.succ o.succ) 2000 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨AddSeed.pad eq (by decide),AddSeed.pad (E.symm eq) (by decide)⟩
    exact ⟨AddSeed.pad (E.refl _) (by decide),AddSeed.pad (E.refl _) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact (AddSeed.ap h (next.arithmetic (e:=0))).enlarge (by decide) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignLiteral

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBindCode
section


/-! # The two bounded quantifier codes with independent numeral witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a b u w x x' y z z' o i i' r t W A : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {every v : Bool}
attribute [local irreducible] combined Rest.rest

/-- The less-than subtree has its own numeral witnesses. The outer
zeroes, the variable index and the quantifier label can also be chosen
independently when reading a grammar instance. -/
def BindCode (Γ : List (HF.Formula n)) (every : Bool) (x y a : Fin n) :=
  ∃ t z k z' i r l p q b,
    Pf Γ (numeralF t (if every then 9 else 10)) 0 ∧
    Pf Γ (numeralF z 0) 0 ∧
    Pf Γ (numeralF k (if every then 7 else 5)) 0 ∧
    Pf Γ (numeralF z' 0) 0 ∧
    Pf Γ (numeralF i 1) 0 ∧
    Pf Γ (pairF z' i r) 0 ∧
    LessCode Γ r x l ∧
    Pf Γ (pairF l y p) 0 ∧
    Pf Γ (pairF k p q) 0 ∧
    Pf Γ (pairF z q b) 0 ∧
    Pf Γ (pairF t b a) 0

theorem BindCode.map (code : BindCode Γ every x y a) (h : Force.extend g Γ Δ) :
    BindCode Δ every (g x) (g y) (g a) := by
  obtain ⟨t,z,k,z',i,r,l,p,q,b,tag,zero,op,zero',one,vr,less,args,body,sort,root⟩ := code
  exact ⟨g t,g z,g k,g z',g i,g r,g l,g p,g q,g b,mapLit h tag,mapLit h zero,mapLit h op,
    mapLit h zero',mapLit h one,mapPair h vr,less.map h,mapPair h args,mapPair h body,
    mapPair h sort,mapPair h root⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBindCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericParseComparison
section





/-! # Reading the two comparison trees

The same numeral can occur several times in an evaluated expression.
Align its occurrences by literal functionality before passing the
pairing equations to the finite table construction.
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open private renameId from Hub.CodeSetBlock
open MatrixEval (E ltCode)
open Row.Rejection.Probe.Calc (shiftPair)
variable {η : Nat → Fin n} {α β : E}

private theorem sixBudget (d : Nat) :
    let c := 70000+2^220
    c+(c+(c+(c+(c+(c+d))))) ≤ d+2^225 := by
  dsimp only
  simp only [← Nat.add_assoc]
  rw [Nat.add_comm _ d]
  exact Nat.add_le_add_left (by decide) _

theorem withLessCode (A : Base Γ) (src : Index.Eval Γ η (ltCode α β) v)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      ∀ x y, Index.Eval Γ η α x → Index.Eval Γ η β y → LessCode Δ x y v → Pf Δ Q d) :
    Pf Γ Q (d+2^225) := by
  cases src with | @pair _ _ ten u _ a10 eu _ p13 =>
  cases eu with | @pair _ _ z t _ a0 et _ p12 =>
  cases et with | @pair _ _ three f _ a3 ef _ p11 =>
  cases ef with | @pair _ _ z1 r _ b0 er _ p10 =>
  cases er with | @pair _ _ q y _ eq ey _ p9 =>
  cases eq with | @pair _ _ two p _ a2 ep _ p8 =>
  cases ep with | @pair _ _ t1 l _ b2 el _ p7 =>
  cases el with | @pair _ _ x k _ ex ek _ p6 =>
  cases ek with | @pair _ _ j z2 _ ej c0 _ p5 =>
  cases ej with | @pair _ _ t2 i _ c2 ei _ p4 =>
  cases ei with | @pair _ _ o w _ a1 ew _ p3 =>
  cases ew with | @pair _ _ h z3 _ eh d0 _ p2 =>
  cases eh with | @pair _ _ z4 z5 _ e0 f0 _ p1 =>
  cases a10 with | lit _ _ a10 =>
  cases a0 with | lit _ _ a0 =>
  cases a3 with | lit _ _ a3 =>
  cases b0 with | lit _ _ b0 =>
  cases a2 with | lit _ _ a2 =>
  cases b2 with | lit _ _ b2 =>
  cases c0 with | lit _ _ c0 =>
  cases c2 with | lit _ _ c2 =>
  cases a1 with | lit _ _ a1 =>
  cases d0 with | lit _ _ d0 =>
  cases e0 with | lit _ _ e0 =>
  cases f0 with | lit _ _ f0 =>
  have e (x : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq x
  have zEq {x : Fin n} (p : AddSeed.Pf Γ (numeralF x 0) 0) :=
    Policy.sameLit A (by decide) (raise0 p) (raise0 a0)
  have tEq {x : Fin n} (p : AddSeed.Pf Γ (numeralF x 2) 0) :=
    Policy.sameLit A (by decide) (raise0 p) (raise0 a2)
  have a := shiftPair A (raise0 p1) (zEq e0) (zEq f0)
  have b := shiftPair A (raise0 p2) (e h) (zEq d0)
  have c := shiftPair A (raise0 p4) (tEq c2) (e i)
  have d₀ := shiftPair A (raise0 p5) (e j) (zEq c0)
  have g := shiftPair A (raise0 p7) (tEq b2) (e l)
  have m₀ := shiftPair A (raise0 p10) (zEq b0) (e r)
  let L := [pairF z r f, pairF two l p, pairF j z k, pairF two i j, pairF h z w, pairF z z h]
  have ext : ∀ p ∈ Γ, p ∈ L ++ Γ := fun _ p => List.mem_append_right L p
  have keep : Force.extend id Γ (L ++ Γ) := by
    intro p hp
    rw [renameId]
    exact ext p hp
  have answer := go keep x y ex ey
    ⟨z,o,two,three,ten,h,w,i,j,k,l,p,q,r,f,t,u,
      (raise0 a0).weaken ext,
      (raise0 a1).weaken ext,
      (raise0 a2).weaken ext,
      (raise0 a3).weaken ext,
      (raise0 a10).weaken ext,
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      (raise0 p3).weaken ext,
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self)),
      (raise0 p6).weaken ext,
      get (.tail _ List.mem_cons_self),
      (raise0 p8).weaken ext,
      (raise0 p9).weaken ext,
      get List.mem_cons_self,
      (raise0 p11).weaken ext,
      (raise0 p12).weaken ext,
      (raise0 p13).weaken ext⟩
  let P := pairF z z h
  let R := pairF h z w
  let S := pairF two i j
  let T := pairF j z k
  let V := pairF two l p
  have a₁ := answer.inlineProof (extra V (extra T (extra S (extra R (extra P m₀)))))
  have a₂ := a₁.inlineProof (extra T (extra S (extra R (extra P g))))
  have a₃ := a₂.inlineProof (extra S (extra R (extra P d₀)))
  have a₄ := a₃.inlineProof (extra R (extra P c))
  exact pad ((a₄.inlineProof (extra P b)).inlineProof a) (sixBudget d)

def boundTree (every : Bool) (x y : E) : E :=
  MatrixEval.quant (if every then 9 else 10)
    (MatrixEval.op (if every then 7 else 5) (ltCode (MatrixEval.bvar (.lit 1)) x) y)

theorem withBindCode (A : Base Γ) (every : Bool)
    (src : Index.Eval Γ η (boundTree every α β) v)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      ∀ x y, Index.Eval Γ η α x → Index.Eval Γ η β y → BindCode Δ every x y v → Pf Δ Q d) :
    Pf Γ Q (d+2^225) := by
  cases src with | @pair _ _ t b _ tag eb _ e₅ =>
  cases eb with | @pair _ _ z q _ zero eq _ e₄ =>
  cases eq with | @pair _ _ k p _ gate ep _ e₃ =>
  cases ep with | @pair _ _ l y _ el ey _ e₂ =>
  cases tag with | lit _ _ tag =>
  cases zero with | lit _ _ zero =>
  cases gate with | lit _ _ gate =>
  refine withLessCode A el ?_
  intro Δ j r x er ex code
  cases er with | @pair _ _ z' o _ base one _ e₁ =>
  cases base with | lit _ _ base =>
  cases one with | lit _ _ one =>
  exact go j x y ex ey ⟨t,z,k,z',o,r,l,p,q,b,
    mapLit j (raise0 tag),mapLit j (raise0 zero),mapLit j (raise0 gate),
    mapLit j (raise0 base),mapLit j (raise0 one),mapPair j (raise0 e₁),code,
    mapPair j (raise0 e₂),mapPair j (raise0 e₃),mapPair j (raise0 e₄),mapPair j (raise0 e₅)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericParseComparison

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarLess
section








/-! # The less-than clause

Use one new stack for both children. They certify their answers at
displacement one and the order guard compares those same answers.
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
attribute [local irreducible] combined Rest.rest CanHit Assigned total signed emission output
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open private renameId from Hub.CodeSetBlock
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open Strong (fit)
variable {x' l S : Fin n}
private theorem dischargeInputs {P H L R : HF.Formula n}
    (holds : Pf Γ P (2^238+2^235+4)) (left : Pf Γ L 5) (right : Pf Γ R 5)
    (got : Pf (R::L::P::Γ) H (2^237+2^236))
    (sm : depth H ≤ 1140) (ps : depth P ≤ 801) :
    Pf Γ H (2^238+2^235+24) := by
  have answer := (got.inlineProof (extra L (extra P right))).inlineProof (extra P left)
  exact (holds.cut answer).enlarge (by simp only [K,price,depth];omega) (by decide)

theorem lessAnswered (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0) (push : Pf Γ (pairF z y l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (status : Bi Γ (sat (s 2) (s 3) b σ) (.mem u v) K (2^238+2^235))
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x l u) 5)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' l v) 5) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+100) := by
  refine pad (bySign (d:=2^238+2^235+24) ?_) (by decide)
  intro sgn Δ e sign bit
  have lift : ∀ t ∈ Γ, t ∈ Δ := by
    intro p h
    have q := e p h
    rw [renameId] at q
    exact q
  let R := CanHit (combined Rest.rest) 0 x' l v
  let L := CanHit (combined Rest.rest) 0 x l u
  let P := Row.Propositional.signed sgn (.mem u v)
  let H := CanHit (combined Rest.rest) 1 a y o
  have holds : Pf Δ P (2^238+2^235+4) :=
    compareStatus sgn (of_decide_eq_true rfl) (status.weaken lift) sign
  have j := Force.comp (Force.comp (Force.addContext Δ P) (Force.addContext _ L))
    (Force.addContext _ R)
  have f : Force.extend id Γ (R::L::P::Δ) := Force.comp e j
  have cc := code.map f
  have lt : Pf (R::L::P::Δ) L 0 := get (.tail _ List.mem_cons_self)
  have rt : Pf (R::L::P::Δ) R 0 := get List.mem_cons_self
  have sig : Pf (R::L::P::Δ) P 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have got : Pf (R::L::P::Δ) H (2^237+2^236) :=
    ltHit (u:=u) (w:=v) (x:=x) (x':=x') (a:=a) (y:=y) (b:=l) (z:=z) (o:=o)
      (B.map f) reg add sgn cc (mapLit f zero) (mapPair f push)
      (Row.MP.numMap f na) (Row.MP.numMap f ny) (Row.MP.numMap f no)
      (mapLit j bit) sig lt rt
  have sm : depth H ≤ 1140 := (canHitSize (Prefix.sizeGood.trans (by decide))
    (k:=1) (by decide) a y o).trans (by decide)
  have ps : depth P ≤ 801 := Row.Propositional.signedSize sgn (of_decide_eq_true rfl)
  exact dischargeInputs holds (left.weaken lift) (right.weaken lift) got sm ps

private theorem lessResolved (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y l) 0) (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nl : Pf Γ (number l) 0) (ll : Pf Γ (.mem l (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w l) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (t : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0)
    (t' : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x' v) 0)
    (c : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (c' : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x' v) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+80000) := by
  have res := lessAt B add paid fixed fees live nN nu nv one one c c' code zero row
  have hitL := useTotal t ll nl asn
  have hitR := useTotal t' ll nl asn
  have ans := lessAnswered B reg add code zero push na ny no res hitL hitR
  exact pad ans (by decide)

theorem lessValues (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y l) 0) (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nl : Pf Γ (number l) 0) (ll : Pf Γ (.mem l (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w l) 0)
    (left : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200)
    (right : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x'.succ 0)) 5200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^235+100000) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    (d:=2^238+2^235+90000) sg left (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e u lu nu leftU childU
  have z := carry e right
  rw [resultRename] at z
  refine withChild (H:=f H) (U:=f (s 2)) (T:=f (s 4)) (D:=f (s 3))
    (d:=2^238+2^235+80000) sg z (by rw [depth_rename];omega) ?_
  intro n' Θ g h v _ nv rightV childV
  let p := Force.comp e h
  have row' := carry p row
  have l₁ := carry p asn
  have t := carry h leftU
  have c := carry h childU
  rw [entryMap] at row'
  rw [assignedMap] at l₁
  rw [totalMap] at t
  rw [emissionMap] at c
  rw [signedMap,signedMap]
  have ans := lessResolved (B.map p) reg add paid (fixed.map p) fees (code.map p)
    (mapLit p zero) (mapPair p push) (mapLit p one) row' (carry p live)
    (Row.MP.numMap p nN) (Row.MP.numMap p na) (Row.MP.numMap p ny) (Row.MP.numMap p no)
    (Row.MP.numMap p nl) (carry p ll) l₁ (Row.MP.numMap h nu) nv t rightV c childV
  exact ans

private theorem dischargeStack {P Q : HF.Formula n} (sizeP : depth P ≤ 1180)
    (sizeQ : depth Q ≤ 1140) (given : Pf Γ P (2^237+112000))
    (body : Pf (P::Γ) Q (513 + (2^238+2^235+100000))) :
    Pf Γ Q (2^238+2^235+200000) :=
  (given.cut body).enlarge (by simp only [price,K,depth]; omega) (by decide)

theorem GrammarSite.lessRow (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (one : Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (nz : Pf Γ (number z) 0) (nw : Pf Γ (number w) 0)
    (nx : Pf Γ (number x) 0) (nx' : Pf Γ (number x') 0)
    (left : Pf Γ (entryF 0 S N w x) 0) (right : Pf Γ (entryF 0 S N w x') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238+2^236) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have small := signedSize sg (s 2) (s 3) a b σ y o
  refine pad (withNumPair (d:=2^238+2^235+200000) site.book.basis
    (pad nz (by decide)) (pad ny (by decide)) (small.trans (by decide)) ?_) (by decide)
  intro Δ e nl push
  rw [signedMap]
  have q := site.map e
  let R := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let V := HF.Formula.mem 0 (s 2).succ
  let Z := successor z.succ w.succ
  let i := Force.addContext Δ Z
  have old := carry e asn
  rw [assignedMap] at old
  have shifted : Pf Δ R (2^237+112000) := by
    have a₁ := assignedShift (q.book.map i) site.reg site.add (extra Z (mapLit e one))
      (w:=z.succ) (r:=w.succ) (get List.mem_cons_self) (extra Z push) (extra Z nl) (extra Z old)
    exact pad (a₁.inlineProof (succOfLit q.book.basis (mapLit e zero) (mapLit e one))) (by decide)
  let J := Force.comp (Force.addContext Δ R) (Force.addContext _ V)
  let h := Force.comp e J
  let p := site.map h
  have lrow := carry h left
  have rrow := carry h right
  have main := carry h row
  rw [entryMap] at lrow rrow main
  have lσ := carry h live
  have n₀ := Row.MP.numMap h nN
  have n₁ := Row.MP.numMap h nw
  have nr := Row.MP.numMap J nl
  have cert : Pf (V::R::Δ) R 0 := get (.tail _ List.mem_cons_self)
  have fst := childTerm sg p.book.ground p.law n₀ n₁ (Row.MP.numMap h nx) nr lrow lσ cert
  have snd := childTerm sg p.book.ground p.law n₀ n₁ (Row.MP.numMap h nx') nr rrow lσ cert
  have nA := Row.MP.numMap h na
  have nY := Row.MP.numMap h ny
  have nO := Row.MP.numMap h no
  have pp := mapPair J push
  have t := lessValues p.book p.reg p.add p.paid p.fixed fees (code.map h) (mapLit h zero)
    pp (mapLit h one) main lσ n₀ nA nY nO nr (get List.mem_cons_self) cert fst snd
  have val := t.inlineProof (extra R (Least.liveNum q.book.ground nl))
  have sR : depth R ≤ 1180 := assignedSize sg ..
  have sQ := signedSize sg (s 2).succ (s 3).succ a.succ b.succ σ.succ y.succ o.succ
  exact dischargeStack sR sQ shifted val

open MatrixEval (ltCode)
open Index.Grammar (TreeRule)

theorem GrammarSite.lessCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 1) (.var 17)
      (.seen 0 (.var 15) (.lit 1) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (ltCode (.var 17) (.var 18))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy P z a ep ez ea
  cases en; cases em; cases ep with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases ew with | lit _ wn one =>
  cases ev with | lit _ _ one' =>
  have adj := termLiteral site.book.basis (by decide) (raise0 one') (raise0 one) hy
  let R := entryF 0 S (η 15) w (η 18)
  let j := Force.addContext Γ R
  have t := site.map j
  have sg := combinedSize (Rest.small.trans (by decide))
  suffices h : Pf (R::Γ) (entryF 1 S (η 15) z a) (Work+30000) from
    pad (h.inlineProof adj) (by decide)
  refine writeFormula sg t.book.basis t.dom t.law (DecoderArithmetic.Values.num j nn)
    (ez.map j).numeric (ea.map j).numeric ?_
  intro m Δ f i b σ r o live row nN nz zero na _ nr no assigned
  let e := Force.comp j i
  refine pad (withLessCode (site.book.map e).basis (ea.map e) (d:=2^238+2^236) ?_) (by decide)
  intro Θ p x y xx yy src
  cases xx; cases yy
  have g := Force.comp e p
  have l := carry g hx
  have rr := carry (Force.comp i p) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
  unfold R at rr
  rw [entryMap] at l rr
  have mrow := carry p row
  have asn := carry p assigned
  rw [entryMap] at mrow
  rw [assignedMap] at asn
  have live' := carry p live
  have nN' := Row.MP.numMap p nN
  have na' := Row.MP.numMap p na
  have nr' := Row.MP.numMap p nr
  have no' := Row.MP.numMap p no
  have nz' := Row.MP.numMap p nz
  have zero' := mapLit p zero
  exact (site.map g).lessRow fees src zero' (mapLit g (raise0 one)) mrow
    live' nN' na' nr' no' nz'
    (Row.MP.numMap g (raise0 wn)) (Row.MP.numMap g (raise0 xn))
    (Row.MP.numMap g (raise0 yn)) l rr asn

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarLess

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignTwo
section






/-! # Evaluating a quantifier bound under two dummy binders

The numerical assignment gets two zero heads while the object environment
stays fixed. Open the bound's term clause once. Its totality and emission
clauses then refer to the very same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapPair mapLit)
open Row.MP (numMap)
open private Least.liveNum from Hub.CodeSiteNumericEmitRules
open private Line.rename_comp from Hub.ClassCost
variable {n d e : Nat} {Γ : List (HF.Formula n)} {P Q : HF.Formula n}
  {a b c t x z T A H S N σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem cutBound (v : Pf Γ P e) (h : Pf (P::Γ) Q d)
    (sp : depth P ≤ 2000) (sq : depth Q ≤ 2000) : Pf Γ Q (max d e+3) :=
  (v.cut h).enlarge (max_le (max_le le_rfl (Strong.fit (by rw [depth];omega))) le_rfl)
    (by omega)

/-- The two successor steps use the literal one obtained from the
bound term's displacement. Both shifts keep the assignment on σ. -/
theorem assignedTwo (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (nc : Pf Γ (number c) 0) (nb : Pf Γ (number b) 0)
    (first : Pf Γ (pairF z a c) 0) (second : Pf Γ (pairF z c b) 0)
    (old : Pf Γ (Assigned (combined Rest.rest) T σ N z a) 0) :
    Pf Γ (Assigned (combined Rest.rest) T σ N t b) (2^237+32000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have sz := Row.Rejection.Probe.literalSizeAll t 2
  rw [numeralF] at two sz
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^237+31006) two (sz.trans (by decide))
    ((assignedSize sg ..).trans (by decide)) ?_) (by decide)
  intro Δ i one next
  rw [assignedMap]
  have va := carry i old
  rw [assignedMap] at va
  let P := successor z.succ 0
  let C := Assigned (combined Rest.rest) T.succ σ.succ N.succ 0 c.succ
  let j := Force.addContext Δ P
  have step := succOfLit (B.map i).basis (mapLit i zero) one
  have vc : Pf Δ C (2^237+31003) := by
    have h : Pf (P::Δ) C (2^237+31000) :=
      assignedShift ((B.map i).map j) reg add (extra P one) (get List.mem_cons_self)
        (extra P (mapPair i first)) (extra P (numMap i nc)) (extra P va)
    exact cutBound step h (by rw [AddAdvance.succDepth];decide)
      ((assignedSize sg ..).trans (by decide))
  have h := assignedShift ((B.map i).map (Force.addContext Δ C)) reg add
    (extra C one) (extra C next) (extra C (mapPair i second))
    (extra C (numMap i nb)) (T:=T.succ) (σ:=σ.succ) (N:=N.succ) (get List.mem_cons_self)
  exact cutBound vc h ((assignedSize sg ..).trans (by decide))
    ((assignedSize sg ..).trans (by decide))

private theorem GrammarSite.boundAtStack (site : GrammarSite Γ G s Λ A H S)
    (nN : Pf Γ (number N) 0) (nt : Pf Γ (number t) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (grammar : Pf Γ (entryF 0 S N t x) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N t b) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (.mem u (f (s 2))) 0 → Pf Δ (number u) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 (f x) (f b) u) 0 →
      Pf Δ (emission (f H) (f (s 2)) (f (s 4)) (f (s 3)) (f σ) (f N) (f t) (f x) u) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+10600) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have child := childTerm sg site.book.ground site.law nN nt nx nb grammar live valid
  refine pad (withChild (d:=d+600) (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    sg child sq ?_) (by omega)
  intro m Δ f i u lu nu tot emit
  have va := carry i valid
  rw [assignedMap] at va
  let L := HF.Formula.mem (f b) (f (s 2))
  have lb := Least.liveNum (site.book.map i).ground (numMap i nb)
  have ans := useTotal (a:=f b) (extra L tot) (get List.mem_cons_self)
    (extra L (numMap i nb)) (extra L va)
  let C := CanHit (combined Rest.rest) 0 (f x) (f b) u
  have out := go (Force.comp i (Force.addContext Δ C)) u (extra C lu) (extra C nu)
    (get List.mem_cons_self) (extra C emit)
  exact pad (out.inlineProof (ans.inlineProof lb)) (by omega)

attribute [local irreducible] Assigned emission CanHit entryF pairF

private theorem withPairAt (B : Tag.Supplied Γ G s Λ)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Pf Δ (number c) 0 → Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+4200) := by
  refine withNumPair (x:=z) (y:=a) (Q:=Q) (d:=d) B.basis
    (pad nz (by decide)) (pad na (by decide)) sq ?_
  intro Δ i nc first
  exact go i 0 nc first

private theorem withTwoPairs (B : Tag.Supplied Γ G s Λ)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+8400) := by
  refine pad (withPairAt (d:=d+4200) B nz na sq ?_) (by omega)
  intro m Δ f i c nc first
  refine withPairAt (d:=d) (Q:=rename f Q) (B.map i) (numMap i nz) nc
    (by rw [depth_rename]; exact sq) ?_
  intro l Θ g j b nb second
  rw [Line.rename_comp]
  exact go (Force.comp i j) (g c) b (numMap j nc) nb (mapPair j first) second

private theorem GrammarSite.withAssignedTwo (site : GrammarSite Γ G s Λ A H S)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (Assigned (combined Rest.rest) (f (s 4)) (f σ) (f N) (f t) b) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^237+32000)+8403) := by
  refine pad (withTwoPairs (d:=max d (2^237+32000)+3) site.book nz na sq ?_) (by omega)
  intro m Δ f e c b nc nb first second
  have va := carry e assigned
  rw [assignedMap] at va
  have v := assignedTwo (site.book.map e) site.reg site.add (mapLit e zero) (mapLit e two)
    nc nb first second va
  let C := Assigned (combined Rest.rest) (f (s 4)) (f σ) (f N) (f t) b
  have h := go (Force.comp e (Force.addContext Δ C)) c b
    (extra C nc) (extra C nb) (extra C first) (extra C second) (get List.mem_cons_self)
  have sg := combinedSize (Rest.small.trans (by decide))
  exact cutBound v h ((assignedSize sg ..).trans (by decide)) (by
    rw [depth_rename]
    exact sq)

/-- Choose both dummy stacks and a common bound value, ready for the
bounded-quantifier guard and the answer table. -/
theorem GrammarSite.withBoundTerm (site : GrammarSite Γ G s Λ A H S)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (nt : Pf Γ (number t) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (grammar : Pf Γ (entryF 0 S N t x) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b u, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (.mem u (f (s 2))) 0 → Pf Δ (number u) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 (f x) b u) 0 →
      Pf Δ (emission (f H) (f (s 2)) (f (s 4)) (f (s 3)) (f σ) (f N) (f t) (f x) u) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^237+31000)+22000) := by
  refine pad (site.withAssignedTwo (d:=d+10600) nz na zero two assigned sq ?_) (by omega)
  intro m Δ f i c b nc nb first second va
  have child := carry i grammar
  rw [entryMap] at child
  refine (site.map i).boundAtStack (d:=d) (numMap i nN) (numMap i nt) (numMap i nx)
    nb child (carry i live) va (by rwa [depth_rename]) ?_
  intro l Θ g j u lu nu hit emit
  rw [Line.rename_comp]
  exact go (Force.comp i j) (g c) (g b) u (numMap j nc) (numMap j nb)
    (mapPair j first) (mapPair j second) lu nu hit emit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignTwo

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderChildren
section




/-! # Answering a bounded formula on the pushed stack

The sign is fixed before opening a child. A single witness gives one
entry. If every index gives that sign, use internal prefix induction to
put all the entries in one finite table, including at bound zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Strong (Pf pad carry get K ap fit extra)
open Row.Rejection.Trail (Fits done)
open SetArithmetic (rename)
open private Line.rename_number Line.rename_and from Hub.ClassCost
open Row.MP (sat numMap)
open Row.MP.Tag (mapPair mapLit)
open Prefix (packet)

namespace Truth
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G : HF.Formula 1} {H N z y A S i a b p r u σ τ : Fin n}
    {value : Bool}
attribute [local irreducible] combined Rest.rest
local notation "sign" => Row.Propositional.signed

structure BodyRow (Γ : List (HF.Formula n)) (S H N z y p b : Fin n) (value : Bool) : Prop where
  nN : Pf Γ (number N) 0
  nz : Pf Γ (number z) 0
  zero : Pf Γ (numeralF z 0) 0
  ny : Pf Γ (number y) 0
  np : Pf Γ (number p) 0
  nb : Pf Γ (number b) 0
  label : Pf Γ (numeralF b (truthTag value)) 0
  source : Pf Γ (entryF 1 S N z y) 0
  target : Pf Γ (entryF 1 H z y p) 0

theorem BodyRow.map {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (h : BodyRow Γ S H N z y p b value) (e : Force.extend f Γ Δ) :
    BodyRow Δ (f S) (f H) (f N) (f z) (f y) (f p) (f b) value :=
  ⟨numMap e h.nN,numMap e h.nz,mapLit e h.zero,numMap e h.ny,numMap e h.np,
    numMap e h.nb,mapLit e h.label,by simpa only [entryMap] using carry e h.source,
    by simpa only [entryMap] using carry e h.target⟩

variable (site : GrammarSite Γ G s Λ A H S) (body : BodyRow Γ S H N z y p b value)
include site body

theorem BodyRow.answer (nr : Pf Γ (number r) 0) (live : Pf Γ (.mem τ (s 2)) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) τ N z r) d)
    (status : Pf Γ (sign value (sat (s 2) (s 3) p τ)) j) :
    Pf Γ (CanHit (combined Rest.rest) 1 y r b) (max d j + 8300) := by
  let P := Assigned (combined Rest.rest) (s 4) τ N z r
  have e := Force.addContext Γ P
  have g := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  have t := childSigns (termSize g) (site.book.ground.map e) (extra P site.law)
    (extra P body.nN) (extra P body.nz) (extra P body.zero) (extra P body.ny)
    (extra P body.np) (extra P nr) (extra P body.nb) (extra P body.source)
    (extra P body.target) (extra P live) (get List.mem_cons_self)
  have sm := signedSize g (s 2) (s 3) y p τ r b
  have h : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y p τ r b) (max d 8202+1) := by
    have a := assignedSize g (s 4) τ N z r
    apply (asn.cut t).enlarge _ (by omega)
    simp only [price,K,depth,id_eq]; omega
  have ok := fit (sm.trans (by decide))
  have bit := body.label
  cases value
  · exact pad (ap (ap (h.right ok) status) bit) (by omega)
  · exact pad (ap (ap (h.left ok) status) bit) (by omega)

/-- Only the body of the formula sees the new live assignment. Its
numerical code r stays unchanged when the live pair is constructed. -/
theorem BodyRow.atHead (live : Pf Γ (.mem σ (s 2)) 0) (ni : Pf Γ (number i) 0)
    (nr : Pf Γ (number r) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ, Pf Δ (.mem (f i) (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered (f i) (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) (f r)) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j) :
    Pf Γ (CanHit (combined Rest.rest) 1 y r b) (max d j + 20000) := by
  let P := HF.Formula.mem i (s 2)
  have e := Force.addContext Γ P
  have l : Pf Γ P 513 := Row.Rejection.Term.inRegion site.book.ground (pad ni (by decide))
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) y r b
  suffices v : Pf (P::Γ) (CanHit (combined Rest.rest) 1 y r b)
      (max (max d j + 8300) 10000 + 128) from pad (v.inlineProof l) (by omega)
  have li : Pf (P::Γ) P 0 := get List.mem_cons_self
  refine Tag.Scheme.withLivePair (d:=max d j + 8300) (site.book.ground.map e)
    li (extra P live) (sm.trans (by decide)) ?_
  intro m Δ f k τ lτ ord
  have K := Force.comp e k
  obtain ⟨asn,st⟩ := step K τ (carry k li) lτ ord
  rw [canHitMap]
  exact BodyRow.answer (site.map K) (body.map K) (numMap K nr) lτ asn st

/-- The two all-children cases of a bounded quantifier. The prefix
induction chooses one table after the sign has been fixed. -/
theorem BodyRow.every (live : Pf Γ (.mem σ (s 2)) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nu : Pf Γ (number u) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r τ, Pf Δ (number i) 0 → Pf Δ (.mem i (f u)) 0 →
        Pf Δ (number r) 0 → Pf Δ (pairF i (f a) r) 0 →
        Pf Δ (.mem i (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered i (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) r) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j) :
    Pf Γ (packet true y a u b) (max (max d j + 20000) (2^235)+20000) := by
  refine Prefix.withHits (d:=max d j + 20000) site.book site.reg.union site.reg.prefixes
    (AddSeed.pad na (by decide)) (pad nu (by decide)) ?_
  intro m Δ f k i r ni hi nr pr
  refine BodyRow.atHead (d:=d) (j:=j) (site.map k) (body.map k) (carry k live)
    (raise0 ni) (raise0 nr) ?_
  intro o Θ g l τ li lτ ord
  exact step (Force.comp k l) (g i) (g r) τ (numMap l (raise0 ni)) (carry l (raise0 hi))
    (numMap l (raise0 nr)) (mapPair l (raise0 pr)) li lτ ord

variable {Q : HF.Formula n} {e : Nat}

/-- One selected index settles a true existential or a false universal.
Open its table and supply the existential child law in the same scope. -/
theorem BodyRow.one (live : Pf Γ (.mem σ (s 2)) 0) (ni : Pf Γ (number i) 0)
    (nr : Pf Γ (number r) 0)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ, Pf Δ (.mem (f i) (f (s 2))) 0 → Pf Δ (.mem τ (f (s 2))) 0 →
        Pf Δ (ordered (f i) (f σ) τ) 0 →
        Pf Δ (Assigned (combined Rest.rest) (f (s 4)) τ (f N) (f z) (f r)) d ∧
        Pf Δ (sign value (sat (f (s 2)) (f (s 3)) (f p) τ)) j)
    (hi : Pf Γ (.mem i u) 0) (pair : Pf Γ (pairF i a r) 0) (sq : depth Q ≤ 4000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (Rest.children false W (f y) (f a) (f u) (f b)) 72 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max d j + 21000) e + 300) := by
  have hit := BodyRow.atHead site body live ni nr step
  refine Prefix.unpack (e:=e) (Prefix.canChild pair hit) sq ?_
  intro m Δ f k W ft ok row
  suffices out : Fits Δ (Rest.children false W (f y) (f a) (f u) (f b)) 72 from
    go k W ft ok (out ((Rest.childrenSize ..).trans (by decide)))
  simp only [Rest.children, Bool.false_eq_true, ↓reduceIte]
  refine Fits.some (d:=60) (f i) ?_
  rw [Line.rename_and,Line.rename_number,Line.rename_and,rename,Rest.childMap]
  change Pf Δ (Rest.child W (f y) (f a) (f i) (f b)) 0 at row
  exact ((done (numMap k ni)).and ((done (carry k hi)).and (done row))).pad (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderChildren

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBind
section





/-! # Adjoining a bounded quantifier using the bound table and the signed child table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a b u w x x' y z z' o i i' r t W A : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {every v : Bool}
attribute [local irreducible] combined Rest.rest

open private signBit explode from Hub.CodeSiteNumericEmptyBase

/-- Retain the active child rule as given. The other implication
follows from the opposite sign of the parent bit. -/
theorem binderSigns (book : Tag.Supplied Γ G s Λ) (every v : Bool)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0)
    (kids : Pf Γ (Rest.children (every == v) W x' y u (if v then i else z)) 72) :
    Pf Γ (Rest.signs every W x' y o z i u) 130100 := by
  let E := HF.Formula.eq o i
  have s := signBit book.basis book.ground v bit one
  have sm := (Rest.signsSize every W x' y o z i u).trans (show 209 ≤ 2^245 by decide)
  cases v with
  | false =>
    have k : Pf Γ (Rest.children (!every) W x' y u z) 72 := by cases every <;> exact kids
    have bad := ap (extra E (show Pf Γ (E.imp .bot) 130000 from s))
      (get (d:=0) List.mem_cons_self)
    have no := explode (P:=Rest.children every W x' y u i) bad
    exact pad (no.imp.and (done (extra (E.imp .bot) k)).imp sm) (by decide)
  | true =>
    have k : Pf Γ (Rest.children every W x' y u i) 72 := by cases every <;> exact kids
    have bad := ap (get (p:=E.imp .bot) (d:=0) List.mem_cons_self)
      (extra (E.imp .bot) (show Pf Γ E 130000 from s))
    have no := explode (P:=Rest.children (!every) W x' y u z) bad
    exact pad ((done (extra E k)).imp.and no.imp sm) (by decide)

theorem binderResult (every : Bool) (stack₁ : Pf Γ (pairF z y r) 0)
    (stack₂ : Pf Γ (pairF z r t) 0) (bound : Pf Γ (entryF 0 W x t u) 3436)
    (signs : Pf Γ (Rest.signs every W x' y o z i u) 160000) :
    Pf Γ (Rest.bindResult every W x x' y o z i) 160108 := by
  have all : Fits Γ (Rest.bindResult every W x x' y o z i) 160108 := by
    unfold Rest.bindResult
    apply Fits.some r
    rw [Line.rename_ex]
    apply Fits.some t
    rw [Line.rename_ex,Line.rename_ex]
    apply Fits.some u
    simp only [Line.rename_and,Line.rename_pair,entryMap,Rest.signsMap]
    exact (done stack₁).and ((done stack₂).and ((done bound).and (done signs)))
  exact all ((Rest.bindSize ..).trans (by decide))

/-- Lift all the signed implications together under inclusion. -/
theorem mergeBinder (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (every : Bool) (stack₁ : Pf Γ (pairF z y r) 0) (stack₂ : Pf Γ (pairF z r t) 0)
    (term : Pf Γ (CanHit (combined Rest.rest) 0 x t u) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (signs : Pf Γ (Rest.signs every W x' y o z i u) 130100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Pf Δ (finite V) 0 → Pf Δ (accepts (combined Rest.rest) V) 0 →
        Pf Δ (Rest.bindResult every V (f x) (f x') (f y) (f o) (f z) (f i)) 160108 →
        Pf Δ .bot d) :
    Pf Γ .bot (max (24+2^225) d + 1200) := by
  refine pad (withHit (d:=max (24+2^225) d+1000) (by decide : 0 ≤ 1) term ?_) (by omega)
  intro m Δ f j T ft vk row
  have fW := carry j fw
  have vW := carry j ok
  rw [renameFinite] at fW
  rw [renameAccepts] at vW
  refine withMerge (d:=24) (e:=d) (Q:=.bot) (book.map j) reg.union ft
    (pad fW (by decide)) vk (pad vW (by decide)) (of_decide_eq_true rfl) ?_
  intro l Ξ g h V union fin valid
  have e := Force.comp j h
  have row' := carry h row
  have signs' := carry e signs
  rw [entryMap] at row'
  rw [Rest.signsMap] at signs'
  simp only [Function.comp_apply] at signs'
  have small := Rest.signsSize every (g (f W)) (g (f x')) (g (f y)) (g (f o)) (g (f z))
    (g (f i)) (g (f u))
  have lifted := (Change.signs every).move union.right signs'
    (small.trans (by decide)) ((Rest.signsSize ..).trans (by decide))
  exact go e V fin valid (binderResult every (mapPair e stack₁) (mapPair e stack₂)
    (union.left.liftEntry (by decide : 0 ≤ 1) row') (pad lifted (by omega)))

open private Rest.Quantifier.dropSlot from Hub.CodeSiteNumericBinderRows

/-- The existential does not use slot 19 of the universal layout. Keeping
the outer label in that slot as well lets both cases share the subtree. -/
def BindGuards (Γ : List (HF.Formula n)) (every : Bool) (ρ : Fin 30 → Fin n) :=
  Policy.assumptions Γ ρ 25 <| Rest.guard
    ([.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 (if every then 7 else 5),
      .lit 19 (if every then 9 else 10), .lit 18 10, .pair 24 23 17] ++
    Rest.orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair (if every then 19 else 18) 1 0]) .bot

private theorem someInput (ρ : Fin 30 → Fin n) (h : BindGuards Γ false ρ) :
    Policy.Input .some Γ (Rest.Quantifier.dropSlot ρ) := by
  change Policy.assumptions Γ (Rest.Quantifier.dropSlot ρ) 24 Rest.someBody
  simp only [BindGuards,Rest.someBody,Rest.orderTree,List.cons_append,List.nil_append,
    Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair] at h ⊢
  obtain ⟨zero,one,two,three',op,_,rest⟩ := h
  exact ⟨zero,one,two,three',op,rest⟩

private theorem allInput (ρ : Fin 30 → Fin n) (h : BindGuards Γ true ρ) :
    Policy.Input .all Γ ρ := by
  change Policy.assumptions Γ ρ 25 Rest.allBody
  simp only [BindGuards,Rest.allBody,Rest.orderTree,List.cons_append,List.nil_append,
    Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair] at h ⊢
  exact h

theorem BindGuards.hit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (ρ : Fin 30 → Fin n) (h : BindGuards Γ every ρ)
    (na : Pf Γ (number (ρ 0)) 0) (ny : Pf Γ (number (ρ 26)) 0) (no : Pf Γ (number (ρ 25)) 0)
    (fw : Pf Γ (finite (ρ 29)) 0) (ok : Pf Γ (accepts (combined Rest.rest) (ρ 29)) 0)
    (result : Pf Γ (Rest.bindResult every (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23)) 160109) :
    Pf Γ (CanHit (combined Rest.rest) 1 (ρ 0) (ρ 26) (ρ 25)) (160109+2^237) := by
  cases every
  · have out : Pf Γ (rename (Rest.Quantifier.dropSlot ρ) Policy.some.result) 160109 := by
      change Pf Γ (rename (Rest.Quantifier.dropSlot ρ) (Rest.bindResult false 28 27 26 25 24 23 22)) _
      rw [Rest.bindMap]
      exact result
    exact (someInput ρ h).hit book reg.union add (W:=ρ 29) rfl na.arithmetic
      ny.arithmetic no.arithmetic fw ok out
  · have input := allInput ρ h
    have out : Pf Γ (rename ρ Policy.all.result) 160109 := by
      change Pf Γ (rename ρ (Rest.bindResult true 29 28 27 26 25 24 23)) _
      rw [Rest.bindMap]
      exact result
    exact input.hit book reg.union add (W:=ρ 29) rfl na.arithmetic
      ny.arithmetic no.arithmetic fw ok out

/-- Choose the representatives used inside the order test. The variable
code and the conclusion each depend on both zero and one. -/
private theorem alignLabels (book : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (zero' : Pf Γ (numeralF z' 0) 0) (one' : Pf Γ (numeralF i' 1) 0)
    (out : Pf Γ (Rest.bindResult every W x x' y o z i) 160108) :
    Pf Γ (Rest.bindResult every W x x' y o z' i') 160109 := by
  let ρ (j k : Fin n) : Fin 7 → Fin n :=
    Fin.cases W (Fin.cases x (Fin.cases x' (Fin.cases y (three o j k))))
  have ez := Policy.sameLit book.basis (by decide : 0 ≤ 31) zero zero'
  have ei := Policy.sameLit book.basis (by decide : 1 ≤ 31) one one'
  have same (a : Fin n) : Pf Γ (.eq a a) 70005 ∧ Pf Γ (.eq a a) 70005 := by
    have r := Order.AtRank.refl (k:=K) (by decide) book.basis.eq a
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have rel : Order.AtRank.Agree K Γ (ρ z i) (ρ z' i') 70005 := by
    refine Fin.cases (same W) (Fin.cases (same x) (Fin.cases (same x')
      (Fin.cases (same y) (Fin.cases (same o) (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))))))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) book.basis.eq ez⟩
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) book.basis.eq ei⟩
  have sz := Rest.bindSize every (0 : Fin 7) 1 2 3 4 5 6
  have step := Order.AtRank.congr book.basis.eq (Rest.bindResult every 0 1 2 3 4 5 6)
    (by unfold K; omega) _ _ rel (by decide)
  rw [Rest.bindMap,Rest.bindMap] at step
  exact pad (ap step out) (by omega)

private theorem alignVariable (book : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (zero' : Pf Γ (numeralF z' 0) 0) (one' : Pf Γ (numeralF i' 1) 0)
    (var : Pf Γ (pairF z i r) 0) : Pf Γ (pairF z' i' r) (2^229) := by
  have ez := Policy.sameLit book.basis (by decide : 0 ≤ 31) zero zero'
  have ei := Policy.sameLit book.basis (by decide : 1 ≤ 31) one one'
  have rel : Order.AtRank.Agree K Γ (three z i r) (three z' i' r) 70005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) book.basis.eq ez⟩
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) book.basis.eq ei⟩
    · have h := Order.AtRank.refl (k:=K) (by decide) book.basis.eq r
      exact ⟨pad h (by decide),pad h (by decide)⟩
  have step := Order.AtRank.congr book.basis.eq (pairF 0 1 2)
    (by rw [Row.MP.Tag.size]; decide) _ _ rel (by decide)
  rw [Line.rename_pair,Line.rename_pair,Row.MP.Tag.size] at step
  exact pad (ap step var) (by decide)

private theorem bindOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (code : BindCode Γ every x x' a)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (out : Pf Γ (Rest.bindResult every W x x' y o z i) 160108) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^232) := by
  obtain ⟨tag,z₀,op,z₁,i₁,r,l,p,q,b,htag,hz₀,hop,hz₁,hi₁,vr,less,args,body,sort,root⟩ := code
  obtain ⟨z',i',two,three',ten,p16,p15,p14,p13,p12,p11,p10,p9,p8,p7,p6,p5,
    zero',one',t2,t3,t10,h16,h15,h14,h13,h12,h11,h10,h9,h8,h7,h6,h5,h4⟩ := less
  let ρ : Fin 30 → Fin n := fun j => match j.val with
    | 0 => a | 1 => b | 2 => q | 3 => p | 4 => l | 5 => p5 | 6 => p6
    | 7 => p7 | 8 => p8 | 9 => p9 | 10 => p10 | 11 => p11 | 12 => p12
    | 13 => p13 | 14 => p14 | 15 => p15 | 16 => p16 | 17 => r
    | 18 => ten | 19 => tag | 20 => op | 21 => three' | 22 => two
    | 23 => i' | 24 => z' | 25 => o | 26 => y | 27 => x' | 28 => x | _ => W
  let P := pairF (ρ (if every then 19 else 18)) b a
  let Q := pairF z' q b
  let R := pairF z' i' r
  have first : Pf Γ P (2^229) := by
    cases every
    · exact changePairTag book.basis (by decide : 10 ≤ 31) htag t10 root
    · exact pad root (by decide)
  have second := changePairTag book.basis (by decide : 0 ≤ 31) hz₀ zero' sort
  have third := alignVariable book hz₁ hi₁ zero' one' vr
  have result := alignLabels book zero one zero' one' out
  let Δ := P::Q::R::Γ
  have j := Force.comp (Force.addContext Γ R)
    (Force.comp (Force.addContext _ Q) (Force.addContext _ P))
  have wk {H : HF.Formula n} {d : Nat} (h : Pf Γ H d) : Pf Δ H d :=
    extra P (extra Q (extra R h))
  have input : BindGuards Δ every ρ := by
    have mid : Pf Γ (numeralF op (if every then (7 : Fin 11) else 5).val) 0 := by
      cases every <;> exact hop
    have top : Pf Γ (numeralF tag (if every then (9 : Fin 11) else 10).val) 0 := by
      cases every <;> exact htag
    simp only [BindGuards,Rest.orderTree,List.cons_append,List.nil_append,
      Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨wk zero',wk one',wk t2,wk t3,wk mid,wk top,wk t10,
      get (p:=R) (.tail _ (.tail _ List.mem_cons_self)),
      wk h16,wk h15,wk h14,wk h13,wk h12,wk h11,wk h10,wk h9,wk h8,wk h7,wk h6,wk h5,wk h4,
      wk args,wk body,get (p:=Q) (.tail _ List.mem_cons_self),get (p:=P) List.mem_cons_self,trivial⟩
  have hit := BindGuards.hit (book.map j) reg add ρ input (wk na) (wk ny) (wk no)
    (wk fw) (wk ok) (wk result)
  exact pad (((hit.inlineProof (extra Q (extra R first))).inlineProof (extra R second)).inlineProof
    third) (by decide)

/-- For existential truth and universal falsity, the supplied children
rule gives a single witness. In the other cases it covers every index
below the same bound u. Both shapes use one accepted finite table. -/
theorem binderHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (every v : Bool) (code : BindCode Γ every x x' a)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (stack₁ : Pf Γ (pairF z y r) 0) (stack₂ : Pf Γ (pairF z r t) 0)
    (term : Pf Γ (CanHit (combined Rest.rest) 0 x t u) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (kids : Pf Γ (Rest.children (every == v) W x' y u (if v then i else z)) 72) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have signs := binderSigns (z:=z) book every v bit one kids
  have bad : Pf (L::Γ) .bot (2^237+2^232+1300) := by
    refine pad (mergeBinder (d:=2^237+2^232+1) (book.map j) reg every
      (extra L stack₁) (extra L stack₂) (extra L term)
      (extra L fw) (extra L ok) (extra L signs) ?_) (by decide)
    intro m Δ f h V fin valid out
    have e := Force.comp j h
    have hit := bindOnTable (book.map e) reg add (code.map e)
      (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e zero) (mapLit e one) fin valid out
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny hit
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBind
