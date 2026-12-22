import Hub.CodeRowLogicVacuous
import Hub.CodeRowUnaryLookupBase
import Hub.CodeRowDecoderWitness
import Hub.CodeRowUnarySubstReadEntry
import Hub.TermVector
import Hub.CodeRowUnaryLookupTag
import Hub.CodeRowShiftValue
import Hub.CodeRowBinderAlignPush
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstVariable
section




/-! # Using a substitution slot on a future stack

Opening the stored assignment first selects a vector entry. Its
certificate then accepts the actual term for the variable and any
future stack agreeing on all free variables, in particular the
current right stack itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry fit ap)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap freeSelf)
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open private Line.rename_number Line.rename_ex Line.rename_pair Line.rename_num
  Line.rename_comp Line.rename_and from Hub.ClassCost
open private MP.parts from Hub.CodeRowMPContext
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
  {i a U T N v z s t y w : Fin n}

theorem settledAt (p : Pf Γ (settled U T N v s t) d)
    (ni : Pf Γ (number i) 512) (lt : Pf Γ (.mem i N) e)
    (nw : Pf Γ (number w) 512) (entry : Pf Γ (getF v i w) k) :
    Pf Γ (supply U T s t i w) (max (max d e) (max k 512)+10) := by
  have sz := settledSize U T N v s t
  have p' := (p.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,rename] at p'
  have q := ap (ap p' ni) lt
  simp only [settled,depth] at sz
  have q' := (q.allE w).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_number,rename,getMap,supplyMap] at q'
  exact pad (ap (ap q' nw) entry) (by omega)

theorem supplyAt (p : Pf Γ (supply U T s t i w) d)
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged 1 a i) 0)
    (ly : Pf Γ (.mem y U) 8192) (agree : Pf Γ (free T t y) e) :
    Pf Γ (same T s y a w) (max (max d e) 8192+10) := by
  have sz := supplySize U T s t i w
  have p' := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair] at p'
  have q := ap (ap p' na) tag
  simp only [supply,depth] at sz
  have q' := (q.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,freeMap,sameMap] at q'
  exact pad (ap (ap q' ly) agree) (by omega)

open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase)
open Row.Rejection.Probe.Logic.Refl (terms)

theorem replacement {f : Fin 17 → Fin n} (scope : Force.extend f Rejection.seeded Γ)
    (ni : Pf Γ (number i) 512) (lt : Pf Γ (.mem i N) (2^231))
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged 1 a i) 0)
    (nw : Pf Γ (number w) 512) (entry : Pf Γ (getF v i w) 0) :
    Pf Γ (compare false (f (site 2)) (f (site 4)) (f (site 3)) N v z a w)
      (2^231 + 140) := by
  refine pad (compareIntro (d:=2^231 + 120) ?_) (by decide)
  intro m Δ g j s t eqs
  have a₀ := MP.parts eqs ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  have ctx : Force.extend (g ∘ f) Rejection.seeded Δ := Force.comp scope j
  have live := pad a₂.1 (show 72 ≤ 8192 by decide)
  have agree := freeSelf (lookupBase.map ctx) (decoderGround.map ctx) (terms ctx) live
  have v₀ := carry j entry
  rw [getMap] at v₀
  have picked := settledAt a₀.1 (MP.numMap j ni) (carry j lt) (MP.numMap j nw) v₀
  change Pf Δ (same (g (f (site 4))) s t (g a) (g w)) _
  exact pad (supplyAt picked (MP.numMap j na) (MP.Tag.mapTag j tag) live agree) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstVariable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReplace
section



/-! # Substitution of a free variable at an arbitrary binder depth

Register 16 gives the index and register 19 a candidate term. Reading
field 2 gives evidence that the vector maps the former to the latter.
The assignment comparison then supplies the term equation at this
very depth, with no syntactic induction on the term.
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
open Trail.Stage.Clause (free)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (replacement getMap)
variable {i y : Fin n}

private theorem Book.replaceHit (q : Book Γ t f ρ N V L R)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 2)
    (val : Tree Γ t.slots f t.reg (.var 19) y 3)
    (lt : Pf Γ (.mem i N) (2^231)) (picked : Pf Γ (getF V i y) 0) :
    Fits Γ (t.view f (Stage.Clause.hit 0 (free (.var 16)) (.var 19))) (2^232) := by
  intro size
  refine pad (atVariable (t:=t) (j:=1) (d:=2^231+2^224+2^220+15000)
    q.base (by decide) arg size ?_) (by decide)
  intro u Δ g e x nx tag vx
  have p := q.map e
  have h := carry e picked
  rw [getMap] at h
  have ok := replacement (z:=g z) p.scope
    ((arg.map e).numeric.enlarge (by decide) le_rfl) (carry e lt)
    (nx.enlarge (by decide) (by decide)) tag ((val.map e).numeric.enlarge (by decide) le_rfl) h
  have w := p.hit (j:=0) (by decide) (pos.map e) vx (val.map e)
    ⟨trivial,show (16:Nat) ≠ 11 by decide⟩ (show (19:Nat) ≠ 11 by decide) ok
  rw [Stage.view,Line.rename_comp]
  exact pad (w (by rw [Stage.view,depth_rename] at size ⊢;exact size)) (by decide)

theorem Book.replace (q : Book Γ t f ρ N V L R)
    (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (count : Tree Γ t.slots f t.reg (.var 10) N 3)
    (vec : Register t f 12 V) (arg : Register t f 16 i) (val : Register t f 19 y)
    (nv : AddSeed.Pf Γ (number V) 512) (ni : AddSeed.Pf Γ (number i) 512)
    (ny : AddSeed.Pf Γ (number y) 512) :
    Fits Γ (t.view f Stage.Clause.replace) remainingPrice := by
  let H := t.view f (.lt (.var 16) (.var 10))
  let e := Force.addContext Γ H
  let rest := P.imp (row 2 (.var 12) (.var 16) (.var 19))
    (Stage.Clause.hit 0 (free (.var 16)) (.var 19))
  refine Fits.pad (skipPremise (t:=t) (f:=f) (.eq (.var 7) (.lit 31))
    (q:=.imp (.lt (.var 16) (.var 10)) rest) (d:=2^232+30100) ?_) (by decide)
  change Fits Γ (H.imp (t.view f rest)) _
  intro size
  have hs := size
  rw [depth] at hs
  have tree : Tree Γ t.slots f t.reg (.var 16) i 3 := .reg arg ni
  have low := Tree.readLess (t:=t) (f:=f) (q.base.map e) (tree.map e) (count.map e)
    (get List.mem_cons_self) (by change depth H ≤ _; omega)
  have use : Fits (H::Γ) (t.view f rest) (max (2^232) (2^232+30000)+6) := by
    refine (q.map e).premise (j:=2) (d:=2^232) (by decide)
      (Coordinate.reg vec (by decide)) (Coordinate.reg arg (by decide))
      (Coordinate.reg val (by decide)) (AddSeed.extra H nv)
      (AddSeed.extra H ni) (AddSeed.extra H ny) ?_
    intro Θ j slot
    have k := Force.comp e j
    exact (q.map k).replaceHit (pos.map k) (.reg arg (DecoderArithmetic.Values.num k ni))
      (.reg val (DecoderArithmetic.Values.num k ny)) (carry j low) slot
  exact pad (use.imp size) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReplace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstWire
section



/-! # Locating the replacement vector and the arity in the open scan -/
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

theorem replaceRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.replace remainingPrice := by
  intro n Γ f formula c d v i₀ j₀ z' R l C M w u L Z l₀ D M₀ r bounds _ _ small _
    σ m Δ g e z a b x y k hz ha _ _ hy _
  let ρ := Stage.args6 (g ∘ σ) z a b x y k
  have image := u.map e
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) bounds small
  obtain ⟨_,_,range⟩ := image.range
  have book : Book Δ check.six ρ (g ∘ f) (g d) (g v) (g L) (g R) :=
    ⟨image.scope,image.paid,.reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ range.span.nr,
      g l,g M,g C,g w,(out.1.map e).six z a b x y k,image.data⟩
  exact book.replace (z:=z) (i:=a) (y:=y)
    (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ hz.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))))))))),rfl,rfl⟩ range.nd)
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))))))),rfl,rfl⟩
    ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ ⟨.there (.here),rfl,rfl⟩ range.nv ha.num.arithmetic hy.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstWire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPair
section


/-! # Codes of the two nested pairs used by the auxiliary scan

The outer tag is 1 for a vector cell and 2 for an application.
The body obtains the very inner pair equation used by the scanner.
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

open MatrixEval.Coding (pair)
open Source.Forcing.Arithmetic.Test (tagged pairF)
variable {x y : Fin n}

theorem Book.withCode (q : Book Γ t f ρ N V L R)
    (tag : j ≤ 2) (l : Tree Γ t.slots f t.reg α a 1)
    (r : Tree Γ t.slots f t.reg β b 1)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ c h, Pf Δ (number c) 512 → Pf Δ (number h) 512 →
      Pf Δ (tagged j c h) 0 → Pf Δ (pairF (g a) (g b) h) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (pair (.lit j) (pair α β)) c 3 →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+14000) := by
  intro size
  let neg := (t.view f p).imp .bot
  let i := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+13900) := by
    refine pad (Logic.Special.Counter.join (d:=d+10100) (q.base.map i)
      (l.map i).numeric (r.map i).numeric ?_) (by omega)
    intro Θ e nh pr
    let w := Force.comp i e
    let arg : Tree Θ t.slots (Fin.succ ∘ f) t.reg (pair α β) 0 2 :=
      .node (AddSeed.pad nh (by decide)) (AddSeed.pad pr (by decide)) (l.map w) (r.map w)
    refine pad (atVariableTag (t:=t) (d:=d+10) (Q:=.bot) (q.base.map w) tag arg
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e' c nc label tr
    have m := Force.comp e e'
    have t₀ := carry m (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg Stage.view at t₀
    rw [rename,rename,Line.rename_comp] at t₀
    have pr' : Pf Θ (pairF a.succ b.succ 0) 0 := pr.enlarge (by decide) le_rfl
    have pr'' := MP.Tag.mapPair e' pr'
    have step := Force.comp i m
    have v := body (g:=g ∘ Fin.succ) step c (g 0) (nc.enlarge (by decide) (by decide))
      (MP.numMap e' (nh.enlarge (by decide) (by decide))) label
      pr'' tr
    exact pad (ap t₀ (v (by rw [Stage.view,depth_rename] at size ⊢;exact size))) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

theorem Book.withNext (q : Book Γ t f ρ N V L R)
    (arg : Tree Γ t.slots f t.reg (.var 18) x 1)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ i, Pf Δ (successor (g x) i) 0 →
      Tree Δ t.slots (g ∘ f) t.reg succExpr i 3 → Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+40000) := by
  intro size
  refine atNextIndex (t:=t) q.base arg size ?_
  intro u Δ g e i hi tr
  rw [Stage.view,Line.rename_comp]
  exact body e i hi (tr.raise (by decide)) (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafBase
section




/-! # Stable replacement terms

Stability asks only for agreement on the free variables. A variable uses
this agreement directly. To compare two applications we project both
evaluation records to their argument, retaining their actual outputs.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Probe.Logic.Special.Alignment
  (free freeMap freeSize same sameMap sameSize sameIntro sameUse Application)
open Rejection.Probe.Logic.Refl (terms)

theorem stableAt (p : Pf Γ (stable U T a) d) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (h : Pf Γ (free T s t) e) :
    Pf Γ (same T s t a a) (max (max d e) 8192 + 10) := by
  have sz := stableSize U T a
  have p' := (p.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,rename] at p'
  have q := ap p' ls
  simp only [stable,depth] at sz
  have q' := (q.allE t).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,freeMap,sameMap] at q'
  exact pad (ap (ap q' lt) h) (by omega)

theorem stableIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t, Pf Δ (.mem s (g U)) 0 → Pf Δ (.mem t (g U)) 0 →
    Pf Δ (free (g T) s t) 0 → Pf Δ (same (g T) s t (g a) (g a)) d) :
    Pf Γ (stable U T a) (d+14) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := HF.Formula.mem 0 U.succ.succ
  let R := free T.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have u := body e 1 0 (extra R (Strong.raise Q (get List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := freeSize T.succ.succ 1 0
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,sameSize,Strong.K]
  omega

theorem free (_scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (ni : Pf Γ (number i) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c i) 0) :
    Pf Γ (stable (f (site 2)) (f (site 4)) c) (2^235) := by
  refine pad (stableIntro (d:=530) ?_) (by decide)
  intro m Δ g j s t _ _ h
  have w := (h.allE (g i)).enlarge (max_le le_rfl (fit
    ((freeSize (g (f (site 4))) s t).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,Rejection.Probe.Logic.Special.Alignment.variableMap] at w
  have ni' := MP.numMap j ni
  have nc' := MP.numMap j nc
  have tag' := MP.Tag.mapTag j tag
  have u := ap w ni'
  have v := (u.allE (g c)).enlarge (max_le le_rfl (fit
    ((Rejection.Probe.Logic.Special.Alignment.varSize 1 (by decide) _ _ _ _).trans
      (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap] at v
  exact pad (ap (ap v nc') tag') (by decide)

theorem app (scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nc : Pf Γ (number c) 512) (np : Pf Γ (number p) 512)
    (tag : Pf Γ (tagged 2 c p) 0) (pr : Pf Γ (pairF a z p) 0)
    (zero : Pf Γ (empty z) 0) (ha : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0) :
    Pf Γ (stable (f (site 2)) (f (site 4)) c) (2^235) := by
  have tree : Application Γ c a := ⟨p,z,nc,na,np,tag,zero,pr⟩
  refine pad (stableIntro (d:=2^233) ?_) (by decide)
  intro m Δ g j s t ls lt h
  have a₀ := carry j ha
  rw [stableMap] at a₀
  have child := stableAt a₀ (pad ls (by decide)) (pad lt (by decide)) h
  refine pad (sameIntro (d:=2^232+10) ?_) (by decide)
  intro m' Θ g' j' u v lu rv
  have e := Force.comp j j'
  have ctx := Force.comp scope e
  have tr := carry j' child
  rw [sameMap] at tr
  have ls' : Pf Θ (.mem (g' s) ((g' ∘ g ∘ f) (site 2))) 8192 := pad (carry j' ls) (show 0 ≤ 8192 by decide)
  have lt' : Pf Θ (.mem (g' t) ((g' ∘ g ∘ f) (site 2))) 8192 := pad (carry j' lt) (show 0 ≤ 8192 by decide)
  have left := (tree.map e).out (lookupBase.map ctx) (decoderGround.map ctx)
    (terms ctx) ls' lu
  have right := (tree.map e).out (lookupBase.map ctx) (decoderGround.map ctx)
    (terms ctx) lt' rv
  exact pad (sameUse tr left right) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafGraph
section




/-! # Reading a finite certificate for substitution-vector lookup

The graph certifies every pair (vector, index) it contains against one
common output y. The entry in the successor clause therefore gives a
lookup in the tail with the very same graph and output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Hub.CodeRowMPContext
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Prepared (shiftSlots telescope)

def history (g y : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (number 0) (.imp (entry g.succ.succ 1 0)
    (whyF g.succ.succ 1 0 y.succ.succ)))))

def stop (i a y : Fin n) := andF (empty i) (.eq a y)
def prev (g i b : Fin n) := ex (andF (number 0)
  (andF (successor 0 i.succ) (entry g.succ b.succ 0)))
def path (g y i a b : Fin n) := orF (stop i a y) (prev g i b)

theorem historyMap (f : Fin n → Fin m) :
    rename f (history g y) = history (f g) (f y) := by
  simp only [history,rename,Line.rename_number,Order.renameEntry,whyMap]
  rfl

theorem pathMap (f : Fin n → Fin m) :
    rename f (path g y i a b) = path (f g) (f y) (f i) (f a) (f b) := by
  simp only [path,prev,stop,Line.rename_or,Line.rename_ex,Line.rename_number,
    Line.rename_and,Order.renameEntry,rename]
  rfl

theorem historySize (g y : Fin n) : depth (history g y) ≤ 174 := by
  have := whySize g.succ.succ 1 0 y.succ.succ
  simp only [history,depth,DecoderLookup.entryDepth,DecoderLookup.numberDepth]
  omega

theorem pathSize (g y i a b : Fin n) : depth (path g y i a b) ≤ 80 := by
  simp only [path,prev,stop,depth_and,depth_ex,DecoderLookup.entryDepth,
    DecoderLookup.numberDepth,DecoderLookup.orDepth,depth]
  exact of_decide_eq_true rfl

theorem getWrite (h : Pf Γ (history g y) d) (w : Pf Γ (entry g c i) e) :
    Pf Γ (getF c i y) (max e d+36) := by
  change Pf Γ (ex (andF (entry 0 c.succ i.succ) (history 0 y.succ))) _
  have sz : depth (ex (andF (entry 0 c.succ i.succ) (history 0 y.succ))) ≤ 178 := getSize c i y
  apply Fits.some g _ (sz.trans (by decide))
  rw [Line.rename_and,Order.renameEntry,historyMap]
  exact (done w).and (done h)

theorem getOpen (h : Pf Γ (getF c i y) e) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ g, Pf Δ (history g (f y)) 0 → Pf Δ (entry g (f c) (f i)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (e+d+100) := by
  exact Alignment.takeBoth (q:=history 0 y.succ) (p:=entry 0 c.succ i.succ) h
    ((getSize c i y).trans (by decide)) sm (fun e u v => body e 0 v u)

theorem whyAt (h : Pf Γ (history g y) d)
    (nc : Pf Γ (number c) 512) (ni : Pf Γ (number i) 512)
    (w : Pf Γ (entry g c i) e) : Pf Γ (whyF g c i y) (max (max d e) 512+10) := by
  have sz := historySize g y
  have p' := (h.allE c).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number] at p'
  have q := ap p' nc
  simp only [history,depth] at sz
  have q' := (q.allE i).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_number,rename,Order.renameEntry,whyMap] at q'
  exact pad (ap (ap q' ni) w) (by omega)

theorem openWhy (h : Pf Γ (whyF g c i y) e) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a b, Pf Δ (number a) 24 → Pf Δ (number b) 48 →
      Pf Δ (MP.Tag.binary 1 (f c) a b) 72 → Pf Δ (path (f g) (f y) (f i) a b) 72 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max e (d+96)+3) := by
  let u := shiftSlots n 2
  let Z := andF (number 1) (andF (number 0)
    (andF (MP.Tag.binary 1 (u c) 1 0) (path (u g) (u y) (u i) 1 0)))
  let Θ := Z :: Γ.map (rename u)
  have r : Force.extend u Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have v : Pf Θ Z 0 := get List.mem_cons_self
  have k : Pf Γ (telescope n 2 Z) e := h
  have sz : depth (telescope n 2 Z) ≤ 167 := whySize g c i y
  have sd : depth Z ≤ 2000 := by rw [Prepared.telescopeDepth] at sz; omega
  have z₀ := MP.parts v sd
  have z₁ := MP.parts z₀.2.1 z₀.2.2.2
  have z₂ := MP.parts z₁.2.1 z₁.2.2.2
  exact Prepared.openBlock k (body r 1 0 z₀.1 z₁.1 z₂.1 z₂.2.1)
    (room (sz.trans (by decide))) (room (sm.trans (by decide)))

theorem openPrev (h : Pf Γ (prev g i b) 0) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ j, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (entry (f g) (f b) j) 0 → Pf Δ (rename f Q) d) : Pf Γ Q (d+200) := by
  refine pad (Alignment.takeBoth (d:=d+60) h (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ w n₀ q
  let L := successor 0 i.succ
  let R := entry g.succ b.succ 0
  have b := body (Force.comp w (Force.comp (Force.addContext Δ L)
    (Force.addContext (L :: Δ) R))) 0 (extra _ (extra _ n₀))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r : price (andF L R) ≤ Strong.K := of_decide_eq_true rfl
  exact pad ((b.inlineProof (extra L (q.right r))).inlineProof (q.left r)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafRetain
section



/-! # Weakening the graph of a vector lookup by one entry

At index zero the certificate is independent of the graph. At a successor,
retain the predecessor entry with exactly the same tail and index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Hub.CodeRowMPContext
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem binaryIntro (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0) :
    Pf Γ (MP.Tag.binary 1 c a b) 72 := by
  have sz : depth (MP.Tag.binary 1 c a b) ≤ 2^245 := by
    have v := taggedSize (j:=1) (by decide) c.succ 0
    rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]
    omega
  refine pad (Fits.some (d:=24) p ?_ sz) (by decide)
  rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair]
  exact (done pr).and (done tag)

theorem whyIntro (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (code : Pf Γ (MP.Tag.binary 1 c a b) 72) (h : Pf Γ (path g y i a b) d) :
    Pf Γ (whyF g c i y) (max d 512+128) := by
  let R := andF (number (1 : Fin (n+2))) (andF (number 0)
     (andF (MP.Tag.binary 1 c.succ.succ 1 0) (path g.succ.succ y.succ.succ i.succ.succ 1 0)))
  have sz : depth (ex (ex R)) ≤ 167 := whySize g c i y
  change Pf Γ (ex (ex R)) _
  refine pad (Fits.some (a:=ex R) (d:=max d 512+100) a ?_ (sz.trans (by decide))) (by omega)
  rw [Line.rename_ex]
  refine Fits.pad (Fits.some (d:=max 512 (max 512 (max 72 d+24)+24)+24) b ?_) (by omega)
  unfold R
  rw [Line.rename_comp,Line.rename_and,Line.rename_number,Line.rename_and,
    Line.rename_number,Line.rename_and,pathMap,MP.Tag.binary,Line.rename_ex,Line.rename_and,
    Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  exact (done na).and ((done nb).and ((done code).and (done h)))

theorem prevMap (f : Fin n → Fin m) :
    rename f (prev g i b) = prev (f g) (f i) (f b) := by
  simp only [prev,Line.rename_ex,Line.rename_number,Line.rename_and,Order.renameEntry]
  rfl

theorem prevIntro (nx : Pf Γ (number x) 512) (s : Pf Γ (successor x i) 0)
    (ent : Pf Γ (entry g b x) 122) : Pf Γ (prev g i b) 548 := by
  have sz : depth (prev g i b) ≤ 2^245 := by
    have su : depth (successor 0 i.succ) = 7 := rfl
    rw [prev,depth_ex,depth_and,depth_and,DecoderLookup.numberDepth,su,DecoderLookup.entryDepth]
    decide
  apply Fits.some x _ sz
  rw [Line.rename_and,Line.rename_number,Line.rename_and,Order.renameEntry]
  exact (done nx).and ((done s).and (done ent))

private theorem keepPrev (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (prev g i b) 0) :
    Pf Γ (prev v i b) 748 := by
  refine openPrev (d:=548) h (of_decide_eq_true rfl) ?_
  intro m Δ l e j nj sj old
  have kk := carry e k
  rw [insertMap] at kk
  rw [prevMap]
  exact prevIntro (pad nj (by decide)) sj (retain kk (pad old (by decide)))

private theorem keepPath (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (path g y i a b) 72) :
    Pf Γ (path v y i a b) 900 := by
  let D := path g y i a b
  have sz := (pathSize v y i a b).trans (by decide : 80 ≤ 2^245)
  refine pad ((casesAt (Γ:=D :: Γ) (P:=stop i a y) (R:=prev g i b) (Q:=path v y i a b)
    (d:=800) (get List.mem_cons_self) ((pathSize ..).trans (by decide))
    (room ((pathSize ..).trans (by decide))) ?_ ?_).inlineProof h) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) sz) (by decide)
  · have u := keepPrev (i:=i) (b:=b) (extra _ (extra D k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) sz) (by decide)

theorem keep (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (whyF g c i y) d) :
    Pf Γ (whyF v c i y) (max d 1200 + 3) := by
  refine pad (openWhy (d:=1028) h ((whySize ..).trans (by decide)) ?_) (by omega)
  intro m Δ l e x z nx nz reader q
  have kk := carry e k
  rw [insertMap] at kk
  rw [whyMap]
  exact whyIntro (pad nx (by decide)) (pad nz (by decide)) reader (keepPath kk q)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafRetain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafExtend
section


/-! # Appending a justified pair to a vector lookup history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Hub.CodeRowMPContext
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem historyIntro (g y : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m},
      Force.extend l Γ Δ → ∀ c i, Pf Δ (number c) 0 → Pf Δ (number i) 0 →
      Pf Δ (entry (l g) c i) 0 → Pf Δ (whyF (l g) c i (l y)) d) :
    Pf Γ (history g y) (d+14) := by
  let P := number (0 : Fin (n+1))
  let Q := number (0 : Fin (n+2))
  let R := entry g.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have nc := Strong.raise Q (p:=P) (Γ:=H) (get (d:=0) List.mem_cons_self)
  unfold P at nc
  rw [Line.rename_number] at nc
  have u := body j 1 0 (extra R nc)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done u).imp.imp.all.imp.all ((historySize g y).trans (by decide))

theorem emptyHistory (y : Fin n) (h : Pf Γ (empty z) 0) :
    Pf Γ (history z y) 3000 := by
  refine pad (historyIntro (d:=1000) z y ?_) (by decide)
  intro m Δ l e b t _ _ w
  refine pad (Lookup.openEntry (P:=whyF (l z) b t (l y)) (d:=60) w
    ((whySize ..).trans (by decide)) ?_) (by decide)
  intro j Θ u j' q _ k
  have v : Pf Θ (empty (u (l z))) 0 := carry (Force.comp e j') h
  have r : Pf Θ ((HF.Formula.mem q (u (l z))).imp .bot) 2 :=
    (v.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  rw [whyMap]
  let B := whyF (u (l z)) (u b) (u t) (u (l y))
  have c := (extra (B.imp .bot) (ap r k)).impI.classical
  apply c.enlarge _ (by decide)
  have sz : depth B ≤ 167 := whySize (u (l z)) (u b) (u t) (u (l y))
  simp only [price,Strong.K,depth,max_le_iff]
  omega

private theorem byEquality (E : AddSeed.Env Γ) (same : Pf Γ (andF (.eq s c) (.eq t i)) 0)
    (h : Pf Γ (whyF g c i y) 3000) : Pf Γ (whyF g s t y) 6000 := by
  have l := same.left (of_decide_eq_true rfl)
  have r := same.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have refl (i : Fin n) : Pf Γ (.eq i i) 29 :=
    pad (Order.AtRank.refl (by decide) q i) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (four g c i y) (four g s t y) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl g,refl g⟩
    · exact ⟨Order.AtRank.symm (by decide) q l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) q r,pad r (by decide)⟩
    · exact ⟨refl y,refl y⟩
  have sz := whySize (0 : Fin 4) 1 2 3
  have u := Order.AtRank.congr q (whyF 0 1 2 3) (by unfold Strong.K; omega) _ _ m (by decide)
  rw [whyMap,whyMap] at u
  exact pad (ap u h) (by omega)

private theorem select (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered c i p) 0) (cert : Pf Γ (history g y) 3000)
    (w : Pf Γ (whyF v c i y) 3000) (ns : Pf Γ (number s) 0)
    (nt : Pf Γ (number t) 0) (z : Pf Γ (entry v s t) 0) :
    Pf Γ (whyF v s t y) 20000 := by
  let W := entry g s t
  let R := andF (.eq s c) (.eq t i)
  let D := orF W R
  have sz : depth D ≤ 30 := by
    simp only [D,W,R,DecoderLookup.orDepth,depth_and,depth,DecoderLookup.entryDepth]
    decide
  have sp : price (DecoderLookup.iffF (entry v s t) D) ≤ Strong.K := by
    refine fit ?_
    rw [DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega
  have f : Pf Γ D 9025 := ap ((Lookup.row E k o s t).left sp) z
  refine pad ((casesAt (Γ:=D::Γ) (P:=W) (R:=R) (Q:=whyF v s t y)
    (d:=6100) (get List.mem_cons_self) (sz.trans (by decide))
    (room ((whySize ..).trans (by decide))) ?_ ?_).inlineProof f) (by decide)
  · have u := whyAt (extra W (extra D cert)) (pad (extra W (extra D ns)) (by decide))
      (pad (extra W (extra D nt)) (by decide)) (get (d:=0) List.mem_cons_self)
    exact pad (keep (extra W (extra D k)) u) (by decide)
  · exact pad (byEquality ((E.push D).push R) (get List.mem_cons_self)
      (extra R (extra D w))) (by decide)

theorem adjoin (E : AddSeed.Env Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (u : Pf Γ (history g y) 3000) (r : Pf Γ (whyF g c i y) 2000) :
    Pf Γ (getF c i y) 40000 := by
  refine extendGraph (P:=getF c i y) (d:=30000) paid E g c i
    ((getSize ..).trans (by decide)) ?_
  intro m Δ l j p v o k
  have z := carry j r
  rw [whyMap] at z
  have b := pad (keep k z) (show max 2000 1200+3 ≤ 3000 by decide)
  have h : Pf Δ (history v (l y)) 20014 := by
    apply historyIntro
    intro m' Θ l' e s t ns nt ent
    have kk := carry e k
    rw [insertMap] at kk
    have oo := carry e o
    rw [Order.renameOrdered] at oo
    have bb := carry e b
    rw [whyMap] at bb
    have uu := carry (Force.comp j e) u
    rw [historyMap] at uu
    exact select (envMap E (Force.comp j e)) kk oo uu bb ns nt ent
  rw [getMap]
  exact pad (getWrite h (newest (envMap E j).toEqEnv k o)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafExtend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsShift
section





/-! # Producing a shifted assignment at the precise length of a vector

The length of a nonempty vector is already known. Instantiate the
assignment induction directly at that length to keep the quantitative
cost of the vector step close to the cost of its induction step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

open Alignment (assignAt assignTest assignByInduction beginAssignment splitAssignment markedNotPair)
open private Alignment.extendAssignment from Hub.CodeRowShiftValue

private theorem shiftExact (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 8192) (head : Pf Γ (.mem h (f (site 2))) 0)
    (ni : Pf Γ (number i) 512) :
    Pf Γ (assignAt (f (site 2)) (f (site 4)) t h i) (2^237+2000) := by
  have A := lookupBase.map scope
  have G := decoderGround.map scope
  refine assignByInduction (d:=2^237) G (paid.tests assignTest (.tail _ List.mem_cons_self)) ni ?_ ?_
  · intro m Δ g e z o nz
    exact pad (beginAssignment (G.map e) (closedMap e paid.adjoin) o nz
      (g (f (site 4))) (g t) (g h)) (by decide)
  intro m Δ g e z j next nz _ ih
  exact Alignment.extendAssignment (A.map e) (G.map e)
    ((paid.map e).tests _ List.mem_cons_self) (closedMap e paid.adjoin)
    (terms (Force.comp scope e)) (carry e live) (pad (carry e head) (by decide)) next nz ih

theorem atShift (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 8192) (head : Pf Γ (.mem h (f (site 2))) 0)
    (nx : Pf Γ (number x) 512) (succ : Pf Γ (successor x i) 0)
    (small : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s,
      Shifted Δ (g (f (site 2))) (g (f (site 4))) (g t) (g h) s (g i) →
      Pf Δ (rename g Q) d) :
    Pf Γ Q (max (2^237+2000) d + 4000) := by
  let X := number x
  let Y := successor x i
  let I := number i
  have r := AddAdvance.isSuccNumber ((((decoderGround.map scope).env).push X).push Y)
    (x:=x) (a:=i) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have ni := ((r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra X succ)).inlineProof nx
  let k := Force.addContext Γ I
  have out := shiftExact (Force.comp scope k) (paid.map k) (extra I live) (extra I head)
    (i:=i) (get List.mem_cons_self)
  have src := out.inlineProof ni
  refine pad (splitAssignment (d:=348+d) (P:=Q) src small ?_) (by omega)
  intro m Δ g e s us mark graph
  let R := (Lookup.pair s).imp .bot
  let j := Force.comp e (Force.addContext Δ R)
  let ctx := Force.comp scope j
  have F : Shifted (R::Δ) (g (f (site 2))) (g (f (site 4))) (g t) (g h) s (g i) :=
    ⟨lookupBase.map ctx,decoderGround.map ctx,closedMap j paid.adjoin,terms ctx,
      carry j live,extra R us,extra R graph,get List.mem_cons_self⟩
  exact (body j s F).inlineProof (markedNotPair (lookupBase.map (Force.comp scope e)).facts.data.basis.env mark)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsShift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsIntro
section


/-! # Introducing the three universal obligations of a substitution vector -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

open Rejection.Probe.Logic.Special.Alignment (freeSize)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost

theorem supplyIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ r y, Pf Δ (number r) 0 → Pf Δ (tagged 1 r (g i)) 0 →
    Pf Δ (.mem y (g U)) 0 → Pf Δ (Rejection.Probe.Logic.Special.Alignment.free (g T) (g t) y) 0 →
    Pf Δ (same (g T) (g s) y r (g w)) d) :
    Pf Γ (supply U T s t i w) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 1 (0 : Fin (n+1)) i.succ
  let R := HF.Formula.mem 0 U.succ.succ
  let S := Rejection.Probe.Logic.Special.Alignment.free T.succ.succ t.succ.succ 0
  let H := P :: Γ.map (rename Fin.succ)
  let M := R :: (Q :: H).map (rename Fin.succ)
  let j := Force.comp (bind (Q::H) R) (Force.addContext M S)
  let e := Force.comp (Force.comp (bind Γ P) (Force.addContext H Q)) j
  have code := MP.Tag.mapTag j (k:=1) (c:=0) (x:=i.succ) (get (d:=0) List.mem_cons_self)
  have r := MP.numMap j (a:=0) (get (d:=0) (.tail _ List.mem_cons_self))
  have u := body e 1 0 r code (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := freeSize T.succ.succ t.succ.succ 0
  have ss := taggedSize (j:=1) (by decide) 0 i.succ
  apply u.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,Function.comp_apply,id_eq,P,Q,R,S,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem settledIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i w, Pf Δ (number i) 0 → Pf Δ (.mem i (g N)) 0 →
    Pf Δ (number w) 0 → Pf Δ (getF (g v) i w) 0 →
    Pf Δ (supply (g U) (g T) (g s) (g t) i w) d) :
    Pf Γ (settled U T N v s t) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := HF.Formula.mem 0 N.succ
  let R := number (0 : Fin (n+2))
  let S := getF v.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let M := R :: (Q :: H).map (rename Fin.succ)
  let j := Force.comp (bind (Q::H) R) (Force.addContext M S)
  let e := Force.comp (Force.comp (bind Γ P) (Force.addContext H Q)) j
  have low : Pf (Q::H) Q 0 := get List.mem_cons_self
  have r := MP.numMap j (a:=0) (get (d:=0) (.tail _ List.mem_cons_self))
  have u := body e 1 0 r (carry j low) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := supplySize U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0
  have ss := getSize v.succ.succ 1 0
  apply u.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,Function.comp_apply,id_eq,P,Q,R,S,depth,max_le_iff,DecoderLookup.numberDepth,Strong.K]
  omega

theorem validIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ t, Pf Δ (.mem t (g U)) 0 →
    Pf Δ (assign (g U) (g T) (g N) (g v) t) d) :
    Pf Γ (valid U T N v) (d+6) := by
  let P := HF.Formula.mem 0 U.succ
  have u := body (bind Γ P) 0 (get List.mem_cons_self)
  have sz := assignSize U.succ T.succ N.succ v.succ 0
  apply u.impI.allI.enlarge _ le_rfl
  simp only [price,P,depth,max_le_iff,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeaf
section



/-! # Lookup and empty substitution-vector clauses of the finite scan

For the zero index start with the empty graph. At a successor, open the
evidence for the previous lookup and adjoin a single new justified pair.
The empty vector admits every live stack as its own witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Hub.CodeRowMPContext
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem first (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (_nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0) (zero : Pf Γ (empty z) 0) :
    Pf Γ (getF c z a) (2^235) := by
  let E := (lookupBase.map scope).facts.data.basis.env
  have r : Pf Γ (.eq a a) 2 := Order.AtRank.refl (by decide) E.toEqEnv a
  have branch : Pf Γ (path z a z a b) 39 :=
    Fits.left _ ((done zero).and (done r)) ((pathSize z a z a b).trans (by decide))
  have q := whyIntro na nb (binaryIntro tag pr) branch
  exact pad (adjoin E paid.adjoin (emptyHistory a zero) (pad q (by decide))) (by decide)

theorem tail (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nx : Pf Γ (number x) 512)
    (_nc : Pf Γ (number c) 512) (tag : Pf Γ (tagged 1 c p) 0)
    (pr : Pf Γ (pairF a b p) 0) (succ : Pf Γ (successor x i) 0) (h : Pf Γ (getF b x y) 0) :
    Pf Γ (getF c i y) (2^235) := by
  refine pad (getOpen (d:=40000) h ((getSize c i y).trans (by decide)) ?_) (by decide)
  intro m Δ l e g u w
  have step : Pf Δ (successor (l x) (l i)) 0 := carry e succ
  have h := prevIntro (MP.numMap e nx) step (pad w (by decide))
  have branch : Pf Δ (path g (l y) (l i) (l a) (l b)) 550 :=
    Fits.right _ (done h) ((pathSize g (l y) (l i) (l a) (l b)).trans (by decide))
  have code := binaryIntro (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr)
  have q := whyIntro (MP.numMap e na) (MP.numMap e nb) code branch
  rw [getMap]
  exact adjoin (lookupBase.map (Force.comp scope e)).facts.data.basis.env
    (paid.map e).adjoin (pad u (by decide)) (pad q (by decide))

private theorem settledNil (U T t : Fin n) (zero : Pf Γ (empty z) 0) :
    Pf Γ (settled U T z z t t) 100 := by
  refine pad (settledIntro (d:=60) ?_) (by decide)
  intro m Δ l e i w _ h _ _
  have z₀ : Pf Δ (empty (l z)) 0 := carry e zero
  have r : Pf Δ ((HF.Formula.mem i (l z)).imp .bot) 2 :=
    (z₀.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  let B := supply (l U) (l T) (l t) (l t) i w
  have sz : depth B ≤ 166 := supplySize (l U) (l T) (l t) (l t) i w
  apply (extra (B.imp .bot) (ap r h)).impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

theorem nil (_scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (zero : Pf Γ (empty z) 0) : Pf Γ (valid (f (site 2)) (f (site 4)) z z) (2^235) := by
  refine pad (validIntro (d:=136) ?_) (by decide)
  intro m Δ l e t h
  have v := settledNil (l (f (site 2))) (l (f (site 4))) t
    (z:=l z) (carry e zero)
  apply Fits.some t _ ((assignSize (l (f (site 2))) (l (f (site 4))) (l z) (l z) t).trans (by decide))
  rw [Line.rename_and,settledMap,rename]
  exact (done v).and (done h)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeaf

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstInit
section




/-! # Four substitution-table checks

The head and empty-vector checks need no previous row. Application
reads stability of the argument in row 3 of this very table.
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

open Row.Unary.Subst
open Aux (aE bE xE yE zE)
variable {x y : Fin n}

theorem Scan.firstRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.first) (2^236) := by
  refine Fits.pad (w.book.withCode (j:=1) (a:=a) (b:=b) (α:=aE) (β:=bE)
    (p:=Aux.first) (d:=2^235+2^226+10) (by decide)
    (.reg w.ra w.na) (.reg w.rb w.nb) ?_) (by decide)
  intro u Δ g e c h nc _ tag pr tree
  have q := w.map e
  refine q.book.guard (d:=2^235+2^226+8) tree
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩ ?_
  intro Θ j lt fc
  have p := q.map j
  have ta : Tree Θ t.slots (g ∘ f) t.reg (.var 16) (g a) 3 := .reg p.ra p.na
  have bound := Tree.firstLess (t:=t) p.book.base (tree.map j) ta p.book.radius.numeric lt
  have h₀ := Leaf.first p.book.scope p.book.paid
    (p.na.enlarge (by decide) le_rfl) (p.nb.enlarge (by decide) le_rfl)
    (MP.numMap j nc) (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) p.zero
  exact (p.book.write (j:=2) (by decide) fc p.empty
    ⟨ta,bound,show 16 ≠ (11:Nat) by decide⟩ h₀).pad (by decide)

theorem Scan.freeRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.free) (2^236) := by
  refine Fits.pad (skipPremise (t:=t) (f:=f) (q:=guardAt freeExpr (row 3 zE freeExpr zE))
    (d:=2^235+2^227) (.lt aE (.var 9)) ?_) (by decide)
  intro size
  refine pad (atVariable (t:=t) (f:=f) (j:=1) (α:=aE) (i:=a) (d:=2^235+2^226+10)
    w.book.base (by decide) (.reg w.ra w.na) size ?_) (by decide)
  intro u Δ g e c nc tag tree
  have q := w.map e
  have out : Fits Δ (t.view (g ∘ f) (guardAt freeExpr (row 3 zE freeExpr zE)))
      (2^235+2^226+10) := by
    refine q.book.guard (d:=2^235+2^226+8) tree ⟨trivial,show 16 ≠ (11:Nat) by decide⟩ ?_
    intro Θ j _ fc
    have p := q.map j
    have h := Leaf.free p.book.scope p.book.paid
      (p.na.enlarge (by decide) le_rfl) (MP.numMap j (nc.enlarge (by decide) (by decide)))
      (MP.Tag.mapTag j tag)
    exact (p.book.write (j:=3) (by decide) p.empty fc p.empty h).pad (by decide)
  rw [Stage.view,Line.rename_comp]
  exact out (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem Scan.appRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.app) (2^236) := by
  refine Fits.pad (w.book.premise (j:=3) (p:=guardAt appExpr (row 3 zE appExpr zE)) (d:=2^235+2^227) (by decide)
    (Coordinate.lit (j:=0) w.literal (by decide)) (Coordinate.reg w.ra (by decide))
    (Coordinate.lit (j:=0) w.literal (by decide)) w.nz w.na w.nz ?_) (by decide)
  intro Θ i stableA
  change Pf Θ (stable (ρ (site 2)) (ρ (site 4)) a) 0 at stableA
  have p := w.map i
  refine Fits.pad (p.book.withCode (j:=2) (α:=aE) (β:=zE) (a:=a) (b:=z)
    (p:=guardAt appExpr (row 3 zE appExpr zE)) (d:=2^235+2^226+10) (by decide)
    (.reg p.ra p.na) (.lit (j:=0) p.nz (by decide) p.zeroLit.arithmetic) ?_)
    (by decide)
  intro u Δ g e c h nc nh tag pr tree
  have q := p.map e
  refine q.book.guard (d:=2^235+2^226+8) tree
    ⟨trivial,show 16 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro Ξ j _ fc
  have r := q.map j
  have st := carry (Force.comp e j) stableA
  rw [stableMap] at st
  have h₀ := Leaf.app r.book.scope r.book.paid
    (r.na.enlarge (by decide) le_rfl) (MP.numMap j nc) (MP.numMap j nh)
    (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) r.zero st
  exact (r.book.write (j:=3) (by decide) r.empty fc r.empty h₀).pad (by decide)

theorem Scan.nilRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.nil) (2^236) := by
  have h := Leaf.nil w.book.scope w.book.paid w.zero
  exact (skipPremise (.lt zE (.var 14))
    (w.book.write (j:=4) (by decide) w.empty w.empty w.empty h)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstInit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLastGuard
section


/-! # Guards on the two vector extension rows

The lookup and validity tests use the same pair and the same successor.
Their guards are introduced in different orders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate)
open Recognize (site)
open Source.Forcing.Arithmetic.Test (tagged pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (valid stable validMap stableMap getMap)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {N V L R z a b x y i c : Fin n} {p : P}

private theorem safeCell : avoids 11 consExpr := by
  change True ∧ (16 ≠ (11:Nat) ∧ 17 ≠ (11:Nat))
  decide

private theorem safeSuccessor : avoids 11 succExpr := by
  change (18 ≠ (11:Nat)) ∧ True
  decide

def tailResult := guardAt consExpr (guardAt succExpr
  (guardAt Aux.yE (row 2 consExpr succExpr Aux.yE)))

def moreResult := guardAt succExpr (guardAt consExpr (row 4 succExpr consExpr Aux.zE))

theorem Scan.tailResult (w : Scan Γ t f ρ N V L R z a b x y)
    (cell : Tree Γ t.slots f t.reg consExpr c 3)
    (next : Tree Γ t.slots f t.reg succExpr i 3)
    (ok : Pf Γ (getF c i y) (2^235)) :
    Fits Γ (t.view f tailResult) (2^235+2^224+40006) := by
  refine w.book.guard (d:=2^235+2^224+40004) cell safeCell ?_
  intro Δ e _ fc
  refine (w.map e).book.guard (d:=2^235+2^224+40002) (next.map e) safeSuccessor ?_
  intro Θ j _ fi
  have u := w.map (Force.comp e j)
  refine u.book.guard (d:=2^235+2^224+40000) (z:=y) (.reg u.ry u.ny) (show (19:Nat) ≠ 11 by decide) ?_
  intro Ξ l _ fy
  have k := Force.comp (Force.comp e j) l
  have pr := carry k ok
  rw [getMap] at pr
  exact (w.map k).book.write (j:=2) (by decide) ((fc.map j).map l) (fi.map l) fy pr

theorem Scan.moreResult (w : Scan Γ t f ρ N V L R z a b x y)
    (cell : Tree Γ t.slots f t.reg consExpr c 3)
    (next : Tree Γ t.slots f t.reg succExpr i 3)
    (ok : Pf Γ (valid (ρ (site 2)) (ρ (site 4)) i c) (2^237+2^235)) :
    Fits Γ (t.view f moreResult) (2^237+2^235+2^224+40004) := by
  refine w.book.guard (d:=2^237+2^235+2^224+40002) next safeSuccessor ?_
  intro Δ e _ fi
  refine (w.map e).book.guard (d:=2^237+2^235+2^224+40000) (cell.map e) safeCell ?_
  intro Θ j _ fc
  have k := Force.comp e j
  have u := w.map k
  have pr := carry k ok
  rw [validMap] at pr
  exact u.book.write (j:=4) (by decide) (fi.map j) fc u.empty pr

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLastGuard

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsSupply
section


/-! # Reading either end of a shifted vector

At zero the actual output is the chosen head. At a successor the shift
passes the actual output to the older assignment at the predecessor code.
Both facts are useful after the caller extends its stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

open Alignment (shiftValue)
variable {l : Fin n}

private theorem headOutput (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (zero : Pf Γ (empty i) 0) (code : Pf Γ (tagged 1 r i) 0)
    (left : Pf Γ (tripleF T r s u) 0) :
    Pf Γ (.eq u h) (2^237+1040) := by
  let R := shiftValue T q h i u
  have out := F.output paid head (pad ni (by decide)) code (pad lt (by decide)) left
  have v := Alignment.atZero (F.base.map (Force.addContext Γ R)) (pad (extra R zero) (by decide))
    (T:=T) (t:=q) (h:=h) (x:=u) (get List.mem_cons_self)
  exact v.inlineProof out

private theorem tailOutput (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (succ : Pf Γ (successor j i) 0)
    (code : Pf Γ (tagged 1 r i) 0) (prev : Pf Γ (tagged 1 l j) 0)
    (left : Pf Γ (tripleF T r s u) 0) :
    Pf Γ (tripleF T l q u) (2^237+520400) := by
  let R := shiftValue T q h i u
  have out := F.output paid head (pad ni (by decide)) code (pad lt (by decide)) left
  have v := Alignment.atNext (F.base.map (Force.addContext Γ R)) (extra R succ)
    (extra R prev) (T:=T) (t:=q) (h:=h) (x:=u) (get List.mem_cons_self)
  exact v.inlineProof out

theorem firstSupply (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (live : Pf Γ (.mem t U) 0)
    (term : Pf Γ (tripleF T a t h) 0)
    (keep : Pf Γ (stable U T a) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (zero : Pf Γ (empty i) 0) (label : Pf Γ (.eq a w) 0) :
    Pf Γ (supply U T s t i w) (2^237+600000) := by
  refine pad (supplyIntro (d:=2^237+550012) ?_) (by decide)
  intro m Δ g e r y _ code ly agree
  have a₀ := carry e keep
  rw [stableMap] at a₀
  have same := stableAt a₀ (pad (carry e live) (by decide)) (pad ly (by decide)) agree
  refine sameIntro (d:=2^237+550000) ?_
  intro u Θ p j left right source dest
  let ex := Force.comp e j
  have Y := F.map ex
  have cc := MP.Tag.mapTag j code
  have start := headOutput (r:=p r) (u:=left) Y (closedMap ex paid) (carry ex head)
    (MP.numMap ex ni) (carry ex lt) (carry ex zero) cc source
  have eq := Order.AtRank.symm (by decide) Y.base.eq (x:=p (g a)) (y:=p (g w)) (carry ex label)
  have acted := Alignment.moveCode Y.base dest (pad eq (by decide))
  have R := carry j same
  rw [sameMap] at R
  have val := carry ex term
  rw [tripleMap] at val
  have v := sameUse R val acted
  exact pad (Order.AtRank.trans (by decide) Y.base.eq start v) (by decide)

theorem tailSupply (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (nj : Pf Γ (number j) 0) (succ : Pf Γ (successor j i) 0)
    (old : Pf Γ (supply U T q t j w) 12000) :
    Pf Γ (supply U T s t i w) (2^237+600000) := by
  refine pad (Alignment.withTagOne (d:=2^237+550028) F.base (pad nj (by decide))
    ((supplySize ..).trans (by decide)) ?_) (by decide)
  intro u Θ f k l nl prev
  rw [supplyMap]
  refine supplyIntro (d:=2^237+550012) ?_
  intro m Δ g e r y _ code ly agree
  let d := Force.comp k e
  have older := carry d old
  rw [supplyMap] at older
  have same := supplyAt older (pad (MP.numMap e nl) (by decide)) (MP.Tag.mapTag e prev)
    (pad ly (by decide)) agree
  refine sameIntro (d:=2^237+550000) ?_
  intro v Λ p b left right source dest
  let ex := Force.comp d b
  have Y := F.map ex
  have cc := MP.Tag.mapTag b code
  have pp := MP.Tag.mapTag (Force.comp e b) prev
  have start := tailOutput (r:=p r) (l:=p (g l)) (u:=left) (j:=p (g (f j))) Y (closedMap ex paid) (carry ex head)
    (MP.numMap ex ni) (carry ex lt) (carry ex succ)
    cc pp source
  have R := carry b same
  rw [sameMap] at R
  exact pad (sameUse R start dest) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafCases
section



/-! # Inversion of a vector lookup at a cons cell

The two decoded labels use the same pair of operands by injectivity of
arithmetic pairing. The successor branch reuses the graph which justified
the original entry. No induction over the external length is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Hub.CodeRowMPContext
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open MP.Tag (openCode openTag cancel mapPair mapTag)
open private MP.Tag.changeOutput from Hub.CodeDecoderMonotoneRows
open MP.Tag.Shell (injective)

private theorem readCons (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (reader : Pf Γ (MP.Tag.binary 1 c x z) 72) :
    Pf Γ (andF (.eq x a) (.eq z b)) (2^225) := by
  refine pad (openCode (e:=2^224+5000) (p:=andF (.eq x a) (.eq z b))
    (by decide) reader (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ l h j v _ ov iv
  rw [Line.rename_and,rename,rename]
  refine pad (openTag (e:=2^224+4000) (p:=andF (.eq (l x) (l a)) (.eq (l z) (l b)))
    (by decide) (mapTag h tag) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' l' h' _ _ ou
  have e := Force.comp h h'
  have B := C.map e
  have j := (cancel injective B (mapPair h' ov) ou).2
  have q := MP.Tag.changeOutput B j (mapPair h' iv)
  have pp := mapPair e pr
  obtain ⟨left,right⟩ := cancel injective B q pp
  rw [Line.rename_and,rename,rename]
  exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)

private theorem fixPath (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (reader : Pf Γ (MP.Tag.binary 1 c x z) 72) (r : Pf Γ (path g y i x z) 72) :
    Pf Γ (path g y i a b) (2^226) := by
  have u := readCons C tag pr reader
  have left := u.left (of_decide_eq_true rfl)
  have right := u.right (of_decide_eq_true rfl)
  have k (i : Fin n) : Pf Γ (.eq i i) (2^225+29) :=
    pad (Order.AtRank.refl (by decide) C.env i) (by decide)
  have h : Order.AtRank.Agree Strong.K Γ (Fin.cases g (four y i x z))
      (Fin.cases g (four y i a b)) (2^225+29) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨k g,k g⟩
    · exact ⟨k y,k y⟩
    · exact ⟨k i,k i⟩
    · exact ⟨pad left (by decide),Order.AtRank.symm (by decide) C.env left⟩
    · exact ⟨pad right (by decide),Order.AtRank.symm (by decide) C.env right⟩
  have sz := pathSize (0 : Fin 5) 1 2 3 4
  have u := Order.AtRank.congr C.env (path 0 1 2 3 4)
    (by unfold Strong.K; omega) _ _ h (by decide)
  rw [pathMap,pathMap] at u
  exact pad (ap u r) (by omega)

private theorem viewCons (C : MP.Context Γ U)
    (nc : Pf Γ (number c) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (h : Pf Γ (history g y) 0) (entry : Pf Γ (entry g c i) 0) :
    Pf Γ (path g y i a b) (2^227) := by
  refine pad (openWhy (d:=2^226) (whyAt h nc ni entry)
    ((pathSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ l j x z _ _ reader v
  rw [pathMap]
  exact fixPath (C.map j) (mapTag j tag) (mapPair j pr) reader v

theorem cases (C : MP.Context Γ U) (nc : Pf Γ (number c) 512)
    (ni : Pf Γ (number i) 512) (tag : Pf Γ (tagged 1 c p) 0)
    (pr : Pf Γ (pairF a b p) 0) (h : Pf Γ (getF c i y) 0) (sm : depth Q ≤ 2000)
    (first : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (empty (f i)) 0 → Pf Δ (.eq (f a) (f y)) 0 → Pf Δ (rename f Q) d)
    (tail : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (getF (f b) j (f y)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^230) := by
  refine pad (getOpen (d:=d+2^229) h sm ?_) (by omega)
  intro m Δ l e g u ent
  let v := path g (l y) (l i) (l a) (l b)
  let head := stop (l i) (l a) (l y)
  let rest := prev g (l i) (l b)
  have k := viewCons (C.map e) (MP.numMap e nc) (MP.numMap e ni)
    (mapTag e tag) (mapPair e pr) u ent
  have sm' : depth (rename l Q) ≤ 2000 := by rwa [depth_rename]
  have j := Force.comp e (Force.addContext Δ v)
  refine pad ((casesAt (Γ:=v :: Δ) (P:=head) (R:=rest) (Q:=rename l Q)
    (d:=d+500) (get List.mem_cons_self) ((pathSize ..).trans (by decide))
    (room (sm'.trans (by decide))) ?_ ?_).inlineProof k) (by omega)
  · let L := empty (l i)
    let R := HF.Formula.eq (l a) (l y)
    let Θ := head :: v :: Δ
    have r : Pf Θ head 0 := get List.mem_cons_self
    have t := first (Force.comp j (Force.comp (Force.addContext _ head)
      (Force.comp (Force.addContext Θ L) (Force.addContext (L :: Θ) R))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have sz : price head ≤ Strong.K := of_decide_eq_true rfl
    exact pad ((t.inlineProof (extra L (r.right sz))).inlineProof (r.left sz)) (by omega)
  · have t := Force.comp j (Force.addContext _ rest)
    refine pad (openPrev (d:=d+200) (g:=g) (i:=l i) (b:=l b)
      (get List.mem_cons_self) sm' ?_) (by omega)
    intro m' Δ' l' j' k hk sk old
    have w := carry j' (extra rest (extra v u))
    rw [historyMap] at w
    have next := getWrite w old
    rw [Line.rename_comp]
    let R := getF (l' (l b)) k (l' (l y))
    have ans := tail (Force.comp t (Force.comp j' (Force.addContext Δ' R)))
      k (extra R hk) (extra R sk) (get List.mem_cons_self)
    exact pad (ans.inlineProof next) (by omega)
end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsRow
section





/-! # Extending the vector at a chosen value of its head

Each slot request is split by the actual vector decoder. Zero is
justified by the new term's stability, and a successor is justified by
the old assignment at a strictly smaller slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

theorem atVector (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (live : Pf Γ (.mem t U) 0)
    (term : Pf Γ (tripleF T a t h) 0)
    (keep : Pf Γ (stable U T a) 0) (old : Pf Γ (settled U T x b q t) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (settled U T N c s t) (2^237+2^230+610000) := by
  refine pad (settledIntro (d:=2^237+600000+2^230) ?_) (by decide)
  intro m Δ g e i w ni lt nw src
  have X := F.map e
  refine cases (Lookup.context X.base X.ground) (MP.numMap e nc) (pad ni (by decide))
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) src ((supplySize ..).trans (by decide)) ?_ ?_
  · intro u Θ k l zero label
    rw [supplyMap]
    let j := Force.comp e l
    have s₀ := carry j keep
    rw [stableMap] at s₀
    have he := carry j term
    rw [tripleMap] at he
    exact firstSupply (F.map j) (closedMap j paid) (carry j head) (carry j live)
      (a:=k (g a)) (t:=k (g t)) he s₀ (MP.numMap l ni) (carry l lt) zero label
  intro u Θ k l r nr step entry
  rw [supplyMap]
  let j := Force.comp e l
  have Y := F.map j
  have low := Alignment.belowPred Y.ground (MP.numMap j nx)
    (w:=k (g N)) (carry j succ) (i:=k i) (carry l lt) step
  have tail := carry j old
  rw [settledMap] at tail
  have older := settledAt tail (pad nr (by decide)) low (pad (MP.numMap l nw) (by decide)) entry
  exact tailSupply Y (closedMap j paid) (carry j head) (MP.numMap l ni) (carry l lt) nr step
    (pad older (by decide))

theorem atHead (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0) (head : Pf Γ (.mem h (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (settled (f (site 2)) (f (site 4)) x b q t) 0)
    (prior : Pf Γ (.mem q (f (site 2))) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+630000) := by
  refine pad (atShift (d:=2^237+2^230+610036) scope paid (pad prior (by decide))
    head nx succ ((assignSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ g e s F
  have a₀ := carry e keep
  have a₁ := carry e old
  rw [stableMap] at a₀
  rw [settledMap] at a₁
  have he := carry e term
  rw [tripleMap] at he
  have row := atVector F ((paid.map e).tests _ List.mem_cons_self) (carry e head)
    (t:=g t) (carry e live) (a:=g a) he a₀ a₁ (MP.numMap e nx)
    (MP.numMap e nc) (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) (carry e succ)
  rw [assignMap]
  apply Fits.some s _ ((assignSize ..).trans (by decide))
  rw [Line.rename_and,settledMap,rename]
  exact ((done row).and (done F.assigned)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstCons
section


/-! # Validity of a nonempty substitution vector

At an arbitrary target stack, evaluate the head term and obtain a live
assignment for the tail. Use those two witnesses to build an assignment
for the entire vector. Neither the length nor its coordinates need to
be standard numerals.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

open Rejection.Term (totality outputLive)
open Alignment (takeBoth)

private theorem atOldAssignment (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0) (head : Pf Γ (.mem h (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+631000) := by
  have src := validAt old live
  refine pad (takeBoth (d:=2^237+2^230+630000)
    (p:=settled (f (site 2)).succ (f (site 4)).succ x.succ b.succ 0 t.succ)
    (q:=.mem 0 (f (site 2)).succ) src ((assignSize (f (site 2)) (f (site 4)) x b t).trans (by decide))
    ((assignSize ..).trans (by decide)) ?_) (by decide)
  intro Δ j row prior
  have k := carry j keep
  have v := carry j term
  rw [tripleMap] at v
  rw [stableMap] at k
  rw [assignMap]
  exact atHead (f:=Fin.succ ∘ f) (Force.comp scope j) (paid.map j) (t:=t.succ)
    (carry j live) (h:=h.succ) (carry j head) (a:=a.succ) v k
    (q:=0) row prior (MP.numMap j nx) (MP.numMap j nc)
    (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) (N:=N.succ) (carry j succ)

private theorem atTerm (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+640000) := by
  let H := HF.Formula.mem h (f (site 2))
  let j := Force.addContext Γ H
  have out := outputLive (terms scope) (pad live (by decide)) na term
  have u := atOldAssignment (f:=id ∘ f) (Force.comp scope j) (paid.map j) (extra H live) (h:=h)
    (get List.mem_cons_self) (extra H term) (extra H keep) (extra H old) (extra H nx)
    (extra H nc) (extra H tag) (extra H pr) (extra H succ)
  exact pad (u.inlineProof out) (by decide)

private theorem atTarget (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^234) := by
  have src := totality (lookupBase.map scope) (decoderGround.map scope)
    (paid.tests _ List.mem_cons_self) (terms scope) (pad live (by decide)) na
  let R := tripleF (f (site 4)).succ a.succ t.succ 0
  let Q := assign (f (site 2)) (f (site 4)) N c t
  let j := bind Γ R
  have body : Pf (R :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) (2^237+2^230+640000) := by
    have u := carry j keep
    have z := carry j old
    rw [stableMap] at u
    rw [validMap] at z
    unfold Q
    rw [assignMap]
    exact atTerm (f:=Fin.succ ∘ f) (Force.comp scope j) (paid.map j) (t:=t.succ)
      (carry j live) (a:=a.succ) (h:=0) (get List.mem_cons_self) u z
      (MP.numMap j na) (MP.numMap j nx) (MP.numMap j nc)
      (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) (N:=N.succ) (carry j succ)
  exact pad (src.exE (p:=R) (q:=Q) body (of_decide_eq_true rfl)
    (room ((assignSize (f (site 2)) (f (site 4)) N c t).trans (by decide)))) (by decide)

theorem more (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (_nb : Pf Γ (number b) 512)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x i) 0)
    (stableA : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (validB : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0) :
    Pf Γ (valid (f (site 2)) (f (site 4)) i c) (2^237+2^235) := by
  refine pad (validIntro (d:=2^237+2^234) ?_) (by decide)
  intro m Δ g e t live
  have u := carry e stableA
  have z := carry e validB
  rw [stableMap] at u
  rw [validMap] at z
  exact atTarget (f:=g ∘ f) (Force.comp scope e) (paid.map e) live u z
    (MP.numMap e na) (MP.numMap e nx) (MP.numMap e nc)
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) (N:=g i) (carry e succ)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstCons
