import Hub.CodeRowLogicVacuous
import Hub.CodeSiteTagSchemeGeneralize
import Hub.CodeRowBinderAlignVariables
import Hub.CodeRowBinderAlignPush
import Hub.CodeSitePositiveNumeric
import Hub.CodeRowLogicReflQuant
import Hub.CodeRowUnaryLookupTag
import Hub.CodeSiteTagReport
import Hub.CodeRowLogicReflCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates
section


/-! # Reading both stacks of a simultaneous substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Row.Rejection Rejection.Probe Rejection.Probe.Logic.Special
open Rejection.Probe.Logic.Special.Alignment (bound atBound payload Application same sameMap sameIntro sameUse
  Atomic paired linkage)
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

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {N V h w j' i' : Fin n}

open GuardRewrite (Bi)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (aligned (g U) (g T) (g N) (g V) (g z) s t) 0)
    (child : Pf Γ (compare true U T D N V z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [compareMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (compareUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (compare true U T D N V z i i') d)
    (child₂ : Pf Γ (compare true U T D N V z j j') d) :
    Pf Γ (compare true U T D N V z a b) (max d (2^232)+2400) := by
  refine compareIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have k := paired hop (below e u child₁) (below e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q k) (by omega)

theorem stepNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (compare true U T D N V z i j) d) :
    Pf Γ (compare true U T D N V z a b) (max d (2^232)+2400) := by
  refine compareIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (below e u child).not) (by omega)

theorem stepApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b j)
    (child : Pf Γ (compare false U T D N V z i j) d) :
    Pf Γ (compare false U T D N V z a b) (max d (2^232) + 50) := by
  refine compareIntro (d:=max d (2^232)+40) ?_
  intro m Δ g e s t h
  have c := carry e child
  rw [compareMap] at c
  have w : Pf Δ (same (g T) s t (g i) (g j)) (max d 0+10) := compareUse c h
  refine pad (sameIntro (d:=max d (2^232)+20) ?_) (by omega)
  intro m' Θ g' e' u v pu pv
  obtain ⟨ls,lt,_⟩ := partsOf h
  have ee := Force.comp e e'
  have ht := carry ee terms
  rw [Line.rename_comp,SetArithmetic.two_map] at ht
  have tr := carry e' w
  rw [sameMap] at tr
  have lu := (left.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' ls) (by decide)) pu
  have rv := (right.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' lt) (by decide)) pv
  exact pad (sameUse tr lu rv) (by omega)

variable {ρ : Fin 6 → Fin n} {op : Nat}

theorem stepAtom (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two (ρ 2) (ρ 4)) Line.termsF) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (first : Pf Γ (compare false (ρ 2) (ρ 4) (ρ 3) N V z i i') d)
    (second : Pf Γ (compare false (ρ 2) (ρ 4) (ρ 3) N V z j j') d) :
    Pf Γ (compare true (ρ 2) (ρ 4) (ρ 3) N V z a b) (max d (2^232)+13500) := by
  refine compareIntro (d:=max d (2^232)+13490) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := carry e first
  have q := carry e second
  rw [compareMap] at p q
  have P := DecoderArithmetic.Values.closedMap e paid
  have tm := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tm
  have L := left.map e
  have R := right.map e
  have ls := pad l (show 48 ≤ 8192 by decide)
  have lt := pad r (show 72 ≤ 8192 by decide)
  obtain ⟨v,w⟩ := Alignment.convert (A.map e) (G.map e) P tm ls lt L.left R.left (compareUse p u)
  obtain ⟨v',w'⟩ := Alignment.convert (A.map e) (G.map e) P tm ls lt L.right R.right (compareUse q u)
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    ls lt hk L R v w v' w') (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableCompose
section


/-! # Composing two exact codes in a single comparison write -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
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
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

def codePrice := 2^232+200000
def writePrice := 2^232+2^224+2^221

/-- The generator can be used twice. Both codes refer to registers of the
same scan, and the second computation retains the first decomposition. -/
theorem Live.byCodes (run : Live Γ t f ρ μ z) (flag : Bool)
    (l : Generate Γ t f α 3 d) (r : Generate Γ t f β 3 e)
    (hd : d ≤ 100000) (he : e ≤ 100000) (ha : avoids 11 α) (hb : avoids 11 β)
    (semantic : ∀ {w : Nat} {Θ : List (HF.Formula w)} {g : Fin n → Fin w},
      Force.extend g Γ Θ → ∀ a b, Exact Θ t (g ∘ f) α a 3 → Exact Θ t (g ∘ f) β b 3 →
        Pf Θ ((μ.lift g).cell (g ∘ ρ) flag (g z) a b) codePrice) :
    Fits Γ (t.view f (Stage.Clause.hit (if flag then 1 else 0) α β)) writePrice := by
  intro sz
  let cost := max codePrice (2^231)+2^224+2^220+12000
  refine pad (Generate.atValue (d:=cost+e+20) l run.base sz ?_) (by
    unfold cost codePrice writePrice; omega)
  intro w Θ g i a va
  have second : Generate Θ t (g ∘ f) β 3 e := by
    intro _ _ _ _ j
    exact r (Force.comp i j)
  refine Generate.atValue (d:=cost) second (run.base.map i) (by rw [depth_rename]; exact sz) ?_
  intro w' Ξ h j b vb
  have k := Force.comp i j
  have eq := semantic k (h a) b (va.map j) vb
  have wr := (run.map k).hit (form:=flag) (va.map j).tree vb.tree ha hb eq
  rw [Line.rename_comp,Stage.view,Line.rename_comp]
  exact wr (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Generate.neg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (pair (.lit 4) (.var j)) 3 10300 :=
  Generate.node (Generate.lit (by decide)) (Generate.reg v)

theorem Generate.app (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (Stage.Clause.app (.var j)) 3 11600 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v) (Generate.lit (by decide)))

theorem Generate.rel (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (w : Tree Γ t.slots f t.reg (.var k) y 3) :
    Generate Γ t f (Stage.Clause.rel (.var j) (.var k)) 3 14900 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v)
    (Generate.node (Generate.reg w) (Generate.lit (by decide))))

theorem Generate.eq (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (w : Tree Γ t.slots f t.reg (.var k) y 3) :
    Generate Γ t f (Stage.Clause.eq (.var j) (.var k)) 3 12100 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v) (Generate.reg w))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableCompose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableNeg
section




/-! # Writing negation in the comparison table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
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
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

theorem promote {p : HF.Formula n} (a : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  a.enlarge (by decide) le_rfl

theorem Exact.asNeg (h : Exact Γ t f (pair (.lit 4) (.var j)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) i 3) :
    ∃ r, Pf Γ (VonNeumannArithmetic.number r) 512 ∧ Pf Γ (numeralF r 4) 0 ∧ Pf Γ (pairF r i a) 0 := by
  cases h with
  | node n eq l r =>
    rw [r.regEq v] at eq
    have nr := l.number
    cases l with
    | lit _ _ lit => exact ⟨_,nr,promote lit,promote eq⟩

theorem Live.negStep (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3)
    (u : Exact Γ t f (pair (.lit 4) (.var 16)) a 3)
    (v : Exact Γ t f (pair (.lit 4) (.var 18)) b 3)
    (prem : Pf Γ (μ.cell ρ true z x y) 0) :
    Pf Γ (μ.cell ρ true z a b) codePrice := by
  obtain ⟨_,ni,tag,eq⟩ := u.asNeg l
  obtain ⟨_,nj,tag',eq'⟩ := v.asNeg r
  have nx := (Exact.reg (t:=t) l).number
  have ny := (Exact.reg (t:=t) r).number
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepNeg (N:=N) (V:=V) run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' prem) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedNeg (head:=head) run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' prem) (by decide)
  | inst erase insert w s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepNeg run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' (Alignment.entryRow prem)
    exact pad (Alignment.Directory.noTag data (contextAt run.scope)
      (k:=4) (by decide) (by decide) tag eq proof) (by decide)

theorem Live.negation (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3) :
    Fits Γ (t.view f Stage.Clause.negation) remainingPrice := by
  let target := Stage.Clause.hit 1 (pair (.lit 4) (.var 16)) (pair (.lit 4) (.var 18))
  refine (run.premise (p:=target) (d:=writePrice) true (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ w child
  refine (run.keep w).byCodes true (Generate.neg (t:=t) (l.map w))
    (Generate.neg (t:=t) (r.map w)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide⟩ ⟨trivial,show 18 ≠ (11:Nat) by decide⟩ ?_
  intro _ _ _ i a b u v
  have p := carry i child
  rw [Mode.cellMap] at p
  exact ((run.keep w).map i).negStep ((l.map w).map i) ((r.map w).map i) u v p

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableNeg

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowShiftAtom
section



/-! # Lifting both term comparisons to atomic agreement -/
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

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)

variable {j k : Nat} {u v w y : Fin n}

open Rejection.Probe.Logic.Special.Alignment (Atomic)
variable {op : Nat} {ρ : Fin 6 → Fin n} {p q h w : Fin n}

theorem pairedAtomic (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i p) (right : Atomic Γ op b q w)
    (first : Pf Γ (pairedTerms head (ρ 2) (ρ 4) (ρ 3) N z i q) d)
    (second : Pf Γ (pairedTerms head (ρ 2) (ρ 4) (ρ 3) N z p w) d) :
    Pf Γ (matching head true (ρ 2) (ρ 4) (ρ 3) N z a b) (max d (2^232)+9100) := by
  refine matchingIntro (d:=max d (2^232)+9090) ?_
  intro m Δ g e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have p₀ := carry e first
  have p₁ := carry e second
  rw [pairedTermsMap] at p₀ p₁
  obtain ⟨v,r₀⟩ := pairedUse p₀ c
  obtain ⟨v',r₁⟩ := pairedUse p₁ c
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    (pad l (by decide)) (pad r (by decide)) hk (left.map e) (right.map e) v r₀ v' r₁) (by omega)

theorem scannedAtomic (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i p) (right : Atomic Γ op b q w)
    (first : Pf Γ (scannedBoth head (ρ 2) (ρ 4) (ρ 3) N z i q) d)
    (second : Pf Γ (scannedBoth head (ρ 2) (ρ 4) (ρ 3) N z p w) d) :
    Pf Γ (scanned head true (ρ 2) (ρ 4) (ρ 3) N z a b) (max d (2^232)+9100) := by
  cases head
  · exact pairedAtomic (head:=false) A G B hk right left first second
  exact pairedAtomic (head:=true) A G B hk left right first second

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowShiftAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowTableAtom
section




/-! # Atomic comparisons use the two child term rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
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
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

theorem Exact.asRelation (h : Exact Γ t f (Stage.Clause.rel (.var j) (.var k)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (s : Tree Γ t.slots f t.reg (.var k) y 3) : Alignment.Atomic Γ 2 a x y := by
  refine ⟨h.number,(Exact.reg (t:=t) v).number,(Exact.reg (t:=t) s).number,?_⟩
  cases h with
  | node _ eq l r =>
    cases l with
    | lit _ _ tag =>
      cases r with
      | node _ eq' i p =>
        rw [i.regEq v] at eq'
        cases p with
        | node _ eq'' b o =>
          rw [b.regEq s] at eq''
          cases o with
          | lit _ _ zero =>
            refine ⟨_,_,_,promote tag,promote eq,promote eq',?_⟩
            rw [if_pos rfl]
            exact ⟨_,promote zero,promote eq''⟩

theorem Exact.asEquality (h : Exact Γ t f (Stage.Clause.eq (.var j) (.var k)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (s : Tree Γ t.slots f t.reg (.var k) y 3) : Alignment.Atomic Γ 3 a x y := by
  refine ⟨h.number,(Exact.reg (t:=t) v).number,(Exact.reg (t:=t) s).number,?_⟩
  cases h with
  | node _ eq l r =>
    cases l with
    | lit _ _ tag =>
      cases r with
      | node _ eq' i p =>
        rw [i.regEq v,p.regEq s] at eq'
        exact ⟨_,_,_,promote tag,promote eq,promote eq',by rw [if_neg (by decide)]⟩

theorem Live.atomStep (run : Live Γ t f ρ μ z) (hj : j = 2 ∨ j = 3)
    (l : Alignment.Atomic Γ j a x y) (r : Alignment.Atomic Γ j b v w)
    (first : Pf Γ (μ.cell ρ false z x v) 0)
    (second : Pf Γ (μ.cell ρ false z y w) 0) :
    Pf Γ (μ.cell ρ true z a b) codePrice := by
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepAtom (N:=N) (V:=V) run.base run.ground
      run.frame (run.paid.tests _ List.mem_cons_self) (Refl.terms run.scope) hj l r first second) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedAtomic (head:=head) run.base run.ground
      run.frame hj l r first second) (by decide)
  | inst erase insert w s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepAtom run.base run.ground run.frame
      (run.paid.tests _ List.mem_cons_self) (Refl.terms run.scope) hj l r
      (Alignment.entryRow first) (Alignment.entryRow second)
    obtain ⟨_,_,_,tag,eq,_⟩ := l.code
    exact pad (Alignment.Directory.noTag data (contextAt run.scope)
      (k:=j) (by omega) (by omega) tag eq proof) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowTableAtom

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanCode
section



/-! # The two variable codes inside the equality and membership tests

Use a single exact parse for both the scanner address and the satisfaction
law. The terminating zero occurs only in the membership code. Both
variable codes start with the tag for a bound index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E bvar)
open MatrixEval.RejectPath.TheoryCode (eqAt memAt)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Probe.Logic.Special.Counter (Exact Generate promote)
open Probe.Logic.Special.Alignment (Atomic)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (tagged)
variable {n m j k h : Nat} {Γ : List (HF.Formula n)}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {a i l : Fin n}

def test (rel : Bool) (j k : Nat) : E :=
  if rel then memAt (.var j) (.var k) else eqAt (.var j) (.var k)

theorem safe (rel : Bool) (hj : j ≠ 11) (hk : k ≠ 11) : avoids 11 (test rel j k) := by
  cases rel
  · exact ⟨trivial,⟨trivial,hj⟩,trivial,hk⟩
  · exact ⟨trivial,⟨trivial,hj⟩,⟨trivial,hk⟩,trivial⟩

private theorem variableTree (x : Tree Γ st.slots ρ st.reg (.var j) i 3) :
    Generate Γ st ρ (bvar (.var j)) (h+1) 4300 :=
  Generate.node (Generate.lit (by decide)) (Generate.reg x)

theorem tree (rel : Bool) (x : Tree Γ st.slots ρ st.reg (.var j) i 3)
    (y : Tree Γ st.slots ρ st.reg (.var k) l 3) :
    Generate Γ st ρ (test rel j k) 4 (if rel then 23500 else 20700) := by
  cases rel
  · exact Generate.node (Generate.lit (by decide)) (Generate.node
      (variableTree (h:=1) (st:=st) x) (variableTree (h:=1) (st:=st) y))
  · exact Generate.node (Generate.lit (by decide)) (Generate.node
      (variableTree (h:=1) (st:=st) x)
      (Generate.node (variableTree (h:=0) (st:=st) y) (Generate.lit (by decide))))

private theorem tag (p : Exact Γ st ρ (bvar (.var j)) a (h+1))
    (x : Tree Γ st.slots ρ st.reg (.var j) i 3) :
    Pf Γ (tagged 0 a i) 36 := by
  cases p with
  | node _ eq l r =>
    rw [r.regEq x] at eq
    cases l with
    | lit _ _ lab => exact Gate.taggedAt (by decide) (promote lab) (promote eq)

theorem parse (rel : Bool) (p : Exact Γ st ρ (test rel j k) a 4)
    (x : Tree Γ st.slots ρ st.reg (.var j) i 3)
    (y : Tree Γ st.slots ρ st.reg (.var k) l 3) :
    ∃ u v, Atomic Γ (if rel then 2 else 3) a u v ∧
      Pf Γ (tagged 0 u i) 36 ∧ Pf Γ (tagged 0 v l) 36 := by
  have na := p.number
  cases rel
  · change Exact Γ st ρ (.bin .pair (.lit 3)
      (.bin .pair (bvar (.var j)) (bvar (.var k)))) a 4 at p
    cases p with
    | node _ outer lab r =>
      cases lab with
      | lit _ _ op =>
        cases r with
        | node _ inner u v =>
          exact ⟨_,_,⟨na,u.number,v.number,_,_,_,promote op,promote outer,promote inner,
            by rw [if_neg (by decide)]⟩,tag u x,tag v y⟩
  · change Exact Γ st ρ (.bin .pair (.lit 2)
      (.bin .pair (bvar (.var j)) (.bin .pair (bvar (.var k)) (.lit 0)))) a 4 at p
    cases p with
    | node _ outer lab r =>
      cases lab with
      | lit _ _ op =>
        cases r with
        | node _ inner u s =>
          cases s with
          | node _ tail v o =>
            cases o with
            | lit _ _ zero =>
              refine ⟨_,_,⟨na,u.number,v.number,_,_,_,promote op,promote outer,promote inner,?_⟩,
                tag u x,tag v y⟩
              rw [if_pos rfl]
              exact ⟨_,promote zero,promote tail⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanCode

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawRead
section




/-! # Variable values agree on either of the schema scanner's allowed intervals

For a retained index the two variables may have different code slots.
Uniqueness of the variable code allows the near-index proof to be
transported to the actual right code. The far interval already quantifies
over both codes.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf K get pad ap carry fit)
open Source.Forcing.Arithmetic.Test (tagged)
open Probe.Logic.Special.Alignment (atBound same sameMap sameSize)
open MP.Witness.Reach (Base)
variable {n : Nat} {Γ : List (HF.Formula n)} {r s t T h u v i j a b : Fin n} {k : Bool}

private theorem near (A : Base Γ) (code : Pf Γ (.eq b a) 501000)
    (h : Pf Γ (same T s t a a) 95) :
    Pf Γ (same T s t a b) 502000 := by
  have agreement : Order.AtRank.Agree Strong.K Γ (atSlot a) (atSlot b) 501005 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) A.eq code,pad code (by decide)⟩
    intro z
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have trans := Order.AtRank.congr A.eq (same T.succ s.succ t.succ a.succ 0)
    (by rw [sameSize];decide) _ _ agreement (by decide)
  rw [sameMap,sameMap,sameSize] at trans
  exact pad (ap trans h) (by decide)

private theorem readAtSlot (A : Base Γ) (p : Pf Γ (halves k T s t r u v) 64)
    (slot : Slot Γ k r u v i j) (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (tb : Pf Γ (tagged 0 b j) 0) :
    Pf Γ (same T s t a b) 502000 := by
  have sz := fit ((halvesSize k T s t r u v).trans (by decide))
  rcases slot with ⟨low,e⟩ | ⟨high,h⟩
  · have c := Unary.Lookup.boundCodeSame A tb (pad ta (by decide)) e
    exact near A c (atBound (p.left sz) low na ta)
  · exact pad (pairRead (farRead (p.right sz) ni high h) na nb ta tb) (by decide)

theorem Slot.read (slot : Slot Γ k r u v i j) (A : Base Γ)
    (p : Pf Γ (halves k T s t r u v) 64)
    (ni : Pf Γ (number i) 512)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged 0 a i) 36) (tb : Pf Γ (tagged 0 b j) 36) :
    Pf Γ (same T s t a b) (512+502000) := by
  let Δ := [number i, number a, number b, tagged 0 a i, tagged 0 b j] ++ Γ
  have u' : Force.extend id Γ Δ :=
    fun _ h => List.mem_append_right _ (Force.sameContext Γ _ h)
  have run := readAtSlot (T:=T) (s:=s) (t:=t) (a:=a) (b:=b) (A.map u')
    (p.weaken (fun _ h => List.mem_append_right _ h)) (slot.map u')
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  apply run.supplyAll le_rfl
  intro y hy
  simp only [Δ,List.cons_append,List.nil_append,List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | h
  · exact ni
  · exact na
  · exact nb
  · exact pad ta (by decide)
  · exact pad tb (by decide)
  · exact get h

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLaw
section





/-! # Equality and membership under the two permitted changes of stack

The diagram reads the two atoms on their actual stacks. For each
argument, agreement of all observed results plus term totality gives
both directions of transport for that result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf pad carry)
open Source.Forcing.Arithmetic.Test (tagged)
open Probe.Logic.Special.Alignment (Atomic convert transferMeaning linkage meaningSize same payload)
open GuardRewrite (Bi)
variable {n : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {k : Bool} {op : Nat} {z d1 d2 d3 i i' j j' x y x' y' a b : Fin n}

private theorem equalOutputs {s t : Fin n} (u : Supplied Γ G S Λ) (paid : Term.law ∈ Λ)
    (ls : Pf Γ (.mem s (S 2)) 8192) (lt : Pf Γ (.mem t (S 2)) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a x y) (right : Atomic Γ op b x' y')
    (p : Pf Γ (same (S 4) s t x x') (512+502000))
    (q : Pf Γ (same (S 4) s t y y') (512+502000)) :
    Pf Γ (payload true (S 2) (S 4) (S 3) s t a b) (2^232+25000) := by
  have registered := u.laws _ paid
  have terms := pad u.terms (show 72 ≤ 8192 by decide)
  obtain ⟨l,l'⟩ := convert (T:=S 4) u.basis u.ground registered terms ls lt left.left right.left p
  obtain ⟨r,r'⟩ := convert (T:=S 4) u.basis u.ground registered terms ls lt left.right right.right q
  have both := Bi.ofProofs (transferMeaning op l r) (transferMeaning op l' r')
  have hl := atomicReading u.basis u.ground u ls hk left
  have hr := atomicReading u.basis u.ground u lt hk right
  have linked := linkage ((meaningSize ..).trans (by decide))
    ((meaningSize ..).trans (by decide)) hl hr both
  exact pad linked (by decide)

attribute [local irreducible] payload same body agrees halves window tagged

theorem stepAtom (u : Supplied Γ G S Λ) (paid : Term.law ∈ Λ)
    (z1 : Pf Γ (successor z d1) 0) (z2 : Pf Γ (successor d1 d2) 0)
    (z3 : Pf Γ (successor d2 d3) 0)
    (first : Slot Γ k d1 d2 d3 i i') (second : Slot Γ k d1 d2 d3 j j')
    (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a x y) (right : Atomic Γ op b x' y')
    (tx : Pf Γ (tagged 0 x i) 36) (ty : Pf Γ (tagged 0 y j) 36)
    (tx' : Pf Γ (tagged 0 x' i') 36) (ty' : Pf Γ (tagged 0 y' j') 36) :
    Pf Γ (body k (S 2) (S 4) (S 3) z a b) (2^233) := by
  refine pad (bodyIntro (d:=2^232+25000) ?_) (by decide)
  intro m Δ f e s t h
  have data := u.map e
  obtain ⟨ls,lt,window⟩ := unpack h
  have ls' := pad ls (show 24 ≤ 8192 by decide)
  have lt' := pad lt (show 48 ≤ 8192 by decide)
  have halves := windowRead (i:=f d1) (j:=f d2) (h:=f d3) window (carry e z1) (carry e z2) (carry e z3)
  have L := left.map e
  have R := right.map e
  have p := (first.map e).read data.basis halves (MP.numMap e ni)
    L.left R.left (MP.Tag.mapTag e tx) (MP.Tag.mapTag e tx')
  have q := (second.map e).read data.basis halves (MP.numMap e nj)
    L.right R.right (MP.Tag.mapTag e ty) (MP.Tag.mapTag e ty')
  exact equalOutputs (S:=f ∘ S) data paid ls' lt' hk L R p q

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanWrite
section



/-! # Issuing equality and membership in the common schema table

The two calls of the expression generator can extend the context. Keep
both interval certificates and the paired write address in that same
context when passing the two literal parses to the semantic test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Probe.Logic.Special.Counter (Exact Generate)
open Strong (Pf pad carry)
open GraphKit (depth_rename)
open private Line.rename_comp from Hub.ClassCost
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v x y i h w t z d1 d2 d3 x₁ x₂ y₁ y₂ : Fin n} {k : Bool}

theorem write (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : Term.law ∈ Λ) (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3)
    (one : Pf Γ (successor y d1) 0) (two : Pf Γ (successor d1 d2) 0)
    (three : Pf Γ (successor d2 d3) 0)
    (first : Slot Γ k d1 d2 d3 x₁ y₁) (second : Slot Γ k d1 d2 d3 x₂ y₂)
    (rel : Bool) :
    Fits Γ (st.view ρ (writeBody (if k then 1 else 0) (test rel 17 19) (test rel 18 20)))
      (2^238) := by
  intro sz
  have left : Generate Γ st ρ (test rel 17 19) 4 (if rel then 23500 else 20700) := tree rel (st:=st) a₁ a₂
  refine pad (Generate.atValue (d:=2^237+24000) left run.book.basis sz ?_)
    (by split <;> decide)
  intro o Θ g j a ha
  have right : Generate Θ st (g ∘ ρ) (test rel 18 20) 4 (if rel then 23500 else 20700) := tree rel (st:=st) (b₁.map j) (b₂.map j)
  refine pad (Generate.atValue (d:=2^237) right (run.book.basis.map j)
    (by rw [depth_rename];exact sz) ?_) (by split <;> decide)
  intro b Ξ f u q hq
  let e := Force.comp j u
  have s := run.map e
  obtain ⟨_,_,vl,ta,tb⟩ := parse rel (ha.map u) (a₁.map e) (a₂.map e)
  obtain ⟨_,_,vr,tc,td⟩ := parse rel hq (b₁.map e) (b₂.map e)
  have agreement := stepAtom (k:=k) (op:=if rel then 2 else 3)
    (d1:=f (g d1)) (d2:=f (g d2)) (d3:=f (g d3)) (z:=f (g y)) s.book paid (carry e one) (carry e two) (carry e three)
    (first.map e) (second.map e)
    ((a₁.map e).numeric.enlarge (by decide) le_rfl)
    ((a₂.map e).numeric.enlarge (by decide) le_rfl)
    (by split <;> simp) vl vr ta tb tc td
  have out := s.transfer (p.map e) (pos.map e) (dep.map e)
    ((ha.map u).tree.raise (by decide)) (hq.tree.raise (by decide))
    (safe rel (by decide) (by decide)) (safe rel (by decide) (by decide)) agreement
  rw [Line.rename_comp]
  exact mapped (g:=f ∘ g) (out.pad (by decide)) sz

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanBounds
section

/-! # One set of successor witnesses for both slot checks

Generate d+1, d+2 and d+3 once. The two expression trees recover their
designated endpoints, whichever of the two external shifts is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Offset
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open MP.Witness.Reach (Base)
open DecoderArithmetic.Values (num succMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {goal : MatrixEval.P} {y d₁ d₂ d₃ : Fin n} {k : Bool}

private theorem withEnd {a j : Nat} {x : Fin n} {α : E}
    (A : Base Γ) (h : Tree Γ st.slots ρ st.reg α x a)
    (e : Steps Γ x y j) (ny : AddSeed.Pf Γ (number y) 512) (hj : j ≤ 3)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (MatrixEval.Table.plus α (.lit j)) (g y) (a+1) →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+20000) := by
  intro sz
  refine withTree (st:=st) (d:=d) A h e ny hj sz ?_
  intro o Θ g i t
  exact mapped (go i t) sz

private theorem withBounds (A : Base Γ) (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (n₁ : AddSeed.Pf Γ (number d₁) 512) (n₂ : AddSeed.Pf Γ (number d₂) 512)
    (n₃ : AddSeed.Pf Γ (number d₃) 512)
    (s₁ : AddSeed.Pf Γ (successor y d₁) 0) (s₂ : AddSeed.Pf Γ (successor d₁ d₂) 0)
    (s₃ : AddSeed.Pf Γ (successor d₂ d₃) 0) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (near k) (if k then g d₂ else g d₁) 5 →
      Tree Θ st.slots (g ∘ ρ) st.reg farEnd (g d₃) 4 →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+60000) := by
  have z := Steps.zero dep.numeric
  have l : Steps Γ y (if k then d₁ else y) (if k then 1 else 0) := by
    cases k
    · exact z
    · exact z.next s₁
  have n : AddSeed.Pf Γ (number (if k then d₁ else y)) 512 := by
    cases k
    · exact dep.numeric
    · exact n₁
  have r : Steps Γ (if k then d₁ else y) (if k then d₂ else d₁) 1 := by
    cases k
    · exact z.next s₁
    · exact (Steps.zero n₁).next s₂
  have n' : AddSeed.Pf Γ (number (if k then d₂ else d₁)) 512 := by
    cases k
    · exact n₁
    · exact n₂
  refine withEnd (d:=d+40000) A dep l n (by split <;> decide) ?_
  intro o Θ g i t
  refine withEnd (d:=d+20000) (A.map i) t (r.map i) (num i n') (by decide) ?_
  intro b Ξ f u v
  let e := Force.comp i u
  refine withEnd (d:=d) (A.map e) (dep.map e)
    ((((z.next s₁).next s₂).next s₃).map e) (num e n₃) (by decide) ?_
  intro b' Ξ' f' u' w
  refine go (Force.comp e u') ?_ w
  cases k <;> exact v.map u'

theorem withThree (A : Base Γ) (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (ny : AddSeed.Pf Γ (number y) 0) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ d₁ d₂ d₃, Strong.Pf Θ (successor (g y) d₁) 0 →
      Strong.Pf Θ (successor d₁ d₂) 0 → Strong.Pf Θ (successor d₂ d₃) 0 →
      Tree Θ st.slots (g ∘ ρ) st.reg (near k) (if k then d₂ else d₁) 5 →
      Tree Θ st.slots (g ∘ ρ) st.reg farEnd d₃ 4 →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+63000) := by
  refine successorAt (d:=d+62000) A ny ?_
  intro o₁ Θ₁ g₁ i d₁ n₁ s₁
  refine successorAt (d:=d+61000) (A.map i) n₁ ?_
  intro o₂ Θ₂ g₂ j d₂ n₂ s₂
  let ij := Force.comp i j
  refine successorAt (d:=d+60000) (A.map ij) n₂ ?_
  intro o₃ Θ₃ g₃ h d₃ n₃ s₃
  let e := Force.comp ij h
  let jh := Force.comp j h
  have s := succMap jh s₁
  have t := succMap h s₂
  refine withBounds (d:=d) (A.map e) (dep.map e) (AddSeed.pad (num jh n₁) (by decide))
    (AddSeed.pad (num h n₂) (by decide)) (AddSeed.pad n₃ (by decide)) s t s₃ k ?_
  intro o Θ g u left right
  exact go (Force.comp e u) _ _ _ ((succMap u s).enlarge (by decide) le_rfl)
    ((succMap u t).enlarge (by decide) le_rfl) ((succMap u s₃).enlarge (by decide) le_rfl) left right

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Offset
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsBranch
section


/-! # The two intervals in the variable test

The second interval's upper bound is unnecessary. To recover its
lower bound, assume i<d+3 and replay the bounded comparison with the
tree for d+3 in the context giving the negative hypothesis.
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open DecoderArithmetic.Values (num succMap)
open MatrixEval.RejectPath
variable {x₁ y₁ x₂ y₂ d₁ d₂ d₃ : Fin n}

namespace Offset
theorem readShift {a b : Nat} (A : Base Γ)
    (l : Tree Γ st.slots ρ st.reg (.var a) x 3)
    (r : Tree Γ st.slots ρ st.reg (.var b) y 3)
    (h : Pf Γ (st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
      (.lit (if k then 1 else 0))))) 0)
    (s : depth (st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
      (.lit (if k then 1 else 0))))) ≤ 2^245) :
    Pf Γ (shift k x y) (2^234) := by
  cases k
  · let N := (HF.Formula.eq x y).imp .bot
    let i := Force.addContext Γ N
    have bad : Pf (N::Γ) .bot (2^233+30000) := by
      refine pad (withTree (Q:=.bot) (d:=2^233+50) (st:=st) (A.map i) (l.map i)
        (.zero (l.map i).numeric) (l.map i).numeric (by decide) (of_decide_eq_true rfl) ?_) (by decide)
      intro o Θ g e z
      let t := Force.comp i e
      have hv := carry t h
      rw [Stage.view,Line.rename_comp] at hv
      have eq := readEqual (st:=st) (A.map t) (r.map t) z hv
        (by rw [Stage.view,depth_rename] at s ⊢; exact s)
      have no : Pf Θ ((HF.Formula.eq (g x) (g y)).imp .bot) 0 := carry e (get List.mem_cons_self)
      exact pad (ap no (Order.AtRank.symm (by decide) (A.map t).eq eq)) (by decide)
    exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  · let N := (successor x y).imp .bot
    let i := Force.addContext Γ N
    let P := number x
    let j := Force.addContext (N::Γ) P
    let t := Force.comp i j
    have v : Pf (P::N::Γ) .bot (2^233+26000) := by
      refine Trail.nextNumber (Q:=.bot) (d:=2^233+25000) (A.map t)
        (x:=x) (AddSeed.get List.mem_cons_self) (of_decide_eq_true rfl) ?_
      intro o Θ g e z nz step
      let q := Force.comp t e
      refine pad (withTree (Q:=.bot) (d:=2^233+5000) (st:=st) (A.map q) (l.map q)
        (.next (.zero (l.map q).numeric) step) (AddSeed.pad nz (by decide)) (by decide)
        (of_decide_eq_true rfl) ?_) (by decide)
      intro k Ξ v u tree
      let w := Force.comp q u
      have hv := carry w h
      rw [Stage.view,Line.rename_comp] at hv
      have eq := readEqual (st:=st) (A.map w) (r.map w) tree hv
        (by rw [Stage.view,depth_rename] at s ⊢; exact s)
      have ans := moveNext (A.map w) ((succMap u step).enlarge (by decide) le_rfl) eq
      have no : Pf Ξ ((successor (v (g x)) (v (g y))).imp .bot) 0 :=
        carry (Force.comp e u) (get (p:=N) (.tail _ List.mem_cons_self))
      exact pad (ap no ans) (by decide)
    have bad := v.inlineProof ((l.map i).numeric.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem branch (v : Pf Γ (orF P Q) 0)
    (sm : depth (orF P Q) ≤ 2^245) (sq : depth (st.view ρ goal) ≤ 2^245)
    (l : Pf (P::Γ) (st.view ρ goal) d)
    (r : Pf (Q::Γ) (st.view ρ goal) d) : Pf Γ (st.view ρ goal) (d+24) := by
  let R := st.view ρ goal
  let N := R.imp .bot
  have u : Pf (N :: Γ) N 0 := get List.mem_cons_self
  have a : Pf (P :: N :: Γ) R d := l.weaken (by
    intro z g
    rcases List.mem_cons.mp g with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have no := (ap (extra P u) a).impI
  have out := (extra N v).mp no
  have bad := u.mp ((r.impI.weaken (Θ:=N::Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · change depth ((P.imp .bot).imp Q) ≤ _ at sm
    simp only [N,R,price,depth,Strong.K] at sm ⊢
    omega
  omega

private theorem room (s : depth P ≤ 2^245) : price P ≤ Strong.K := by
  unfold price Strong.K
  omega

theorem readSlot {a b : Nat} (A : Base Γ)
    (v : Tree Γ st.slots ρ st.reg (.var a) x 3)
    (w : Tree Γ st.slots ρ st.reg (.var b) y 3)
    (lt : Tree Γ st.slots ρ st.reg (near k) (if k then d₂ else d₁) 5)
    (gt : Tree Γ st.slots ρ st.reg farEnd d₃ 4)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Slot Δ k d₁ d₂ d₃ x y → Fits Δ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0))
      (.var 16) (.var a) (.var b)) goal)) (d+2^235) := by
  let V := st.view ρ (.lt (.var a) (near k))
  let W := st.view ρ (.eq (.var b) (.var a))
  let E := st.view ρ (.lt (.var a) farEnd)
  let D := st.view ρ (.eq (.var b) (MatrixEval.Table.plus (.var a)
    (.lit (if k then 1 else 0))))
  let B := st.view ρ (.lt (.var a) (MatrixEval.Table.plus farEnd (.var 15)))
  let P := andF V W
  let Q := andF (E.imp .bot) (andF B D)
  let F := orF P Q
  change Fits Γ (F.imp (st.view ρ goal)) _
  intro s
  have cap : price (F.imp (st.view ρ goal)) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth] at s
  have sq : depth (st.view ρ goal) ≤ 2^245 := by omega
  have sf : depth (orF P Q) ≤ 2^245 := by change depth F ≤ _; omega
  have avail := Force.addContext Γ F
  have sizes := sf
  change depth ((P.imp .bot).imp Q) ≤ _ at sizes
  simp only [depth] at sizes
  have sp : depth P ≤ 2^245 := by omega
  have sr : depth Q ≤ 2^245 := by omega
  have res : Pf (F::Γ) (st.view ρ goal) (d+2^234+2^232) := by
    refine pad (branch (d:=d+2^234+2^231) (get List.mem_cons_self) sf sq ?_ ?_) (by omega)
    · let i := Force.comp avail (Force.addContext _ P)
      change depth (andF V W) ≤ _ at sp
      have cost := room sp
      rw [depth_and] at sp
      have h : Pf (P::F::Γ) (andF V W) 0 := get List.mem_cons_self
      let j := Force.addContext (P::F::Γ) V
      let e := Force.comp i j
      have inner := Tree.readLessLong (t:=st) (A.map e)
        ((v.map e).raise (by decide)) (lt.map e) (get List.mem_cons_self)
        (by change depth V ≤ _;omega)
      have root := inner.inlineProof (h.left cost)
      let q := Force.comp i (Force.addContext (P::F::Γ) W)
      have same := readEqual (st:=st) (A.map q) (w.map q)
        ((v.map q).raise (by decide)) (get List.mem_cons_self)
        (by change depth W ≤ _;omega)
      have eq := same.inlineProof (h.right cost)
      let X := HF.Formula.mem x (if k then d₂ else d₁)
      let u := Force.comp i (Force.comp (Force.addContext _ X)
        (Force.addContext _ (.eq y x)))
      have r := go u (.inl ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩) sq
      exact pad ((r.inlineProof (extra X eq)).inlineProof root) (by omega)
    · let i := Force.comp avail (Force.addContext _ Q)
      change depth (andF (E.imp .bot) (andF B D)) ≤ _ at sr
      have cost := room sr
      rw [depth_and,depth_and] at sr
      have h : Pf (Q::F::Γ) (andF (E.imp .bot) (andF B D)) 0 := get List.mem_cons_self
      let X := HF.Formula.mem x d₃
      let e := Force.comp i (Force.addContext _ X)
      have no : Pf (Q::F::Γ) (X.imp .bot) (2^230+5) := by
        have checked := Tree.checkLess (t:=st) (A.map e) (v.map e) (gt.map e)
          (AddSeed.get List.mem_cons_self) (by decide) (by decide)
          (by change depth E ≤ _;rw [depth] at sr;omega)
        exact (ap (extra X (h.left cost)) checked).impI.enlarge (of_decide_eq_true rfl) (by decide)
      have small : depth (andF B D) ≤ 2^245 := by rw [depth_and];omega
      have eq := (h.right cost).right (room small)
      let q := Force.comp i (Force.addContext _ D)
      have same := readShift (k:=k) (st:=st) (A.map q) (v.map q) (w.map q)
        (get List.mem_cons_self) (by change depth D ≤ _;omega)
      let H := X.imp .bot
      let u := Force.comp i (Force.comp (Force.addContext _ H) (Force.addContext _ (shift k x y)))
      have r := go u (.inr ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩) sq
      exact pad ((r.inlineProof (extra H (same.inlineProof eq))).inlineProof no) (by omega)
  exact res.impI.enlarge (max_le le_rfl cap) (by omega)

end Offset

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsBranch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlots
section



/-! # Sharing the interval endpoints between successive slot tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval.RejectPath
open Trail (Fits Stage)
open Probe.Calc (Tree)
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v y x₁ x₂ y₁ y₂ : Fin n} {goal : MatrixEval.P}

theorem openSlots (run : Placed Γ G Λ S st ρ L r R l M c v)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3) (ny : AddSeed.Pf Γ (number y) 0)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ d₁ d₂ d₃, Strong.Pf Θ (successor (g y) d₁) 0 →
      Strong.Pf Θ (successor d₁ d₂) 0 → Strong.Pf Θ (successor d₂ d₃) 0 →
      Slot Θ k d₁ d₂ d₃ (g x₁) (g y₁) → Slot Θ k d₁ d₂ d₃ (g x₂) (g y₂) →
      Fits Θ (st.view (g ∘ ρ) goal) (2^239)) :
    Fits Γ (st.view ρ (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0)) (.var 16)
      (.var 17) (.var 18)) (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0))
        (.var 16) (.var 19) (.var 20)) goal))) (2^241) := by
  refine (Offset.withThree (d:=2^239+2^235+2^235) run.book.basis dep ny k ?_).pad (by decide)
  intro o Θ g i d₁ d₂ d₃ s₁ s₂ s₃ left right
  have A := run.book.basis.map i
  refine Offset.readSlot (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (k:=k)
    (d:=2^239+2^235) A (a₁.map i) (b₁.map i) left right ?_
  intro Δ j first
  refine Offset.readSlot (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (k:=k)
    (d:=2^239) (A.map j) ((a₂.map i).map j) ((b₂.map i).map j) (left.map j) (right.map j) ?_
  intro Ξ u second
  let e := Force.comp j u
  have eg := Force.comp i e
  exact go (g:=g) eg d₁ d₂ d₃ (Strong.carry e s₁) (Strong.carry e s₂)
    (Strong.carry e s₃) (first.map u) second

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlots

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScan
section



/-! # The two atomic rules of the schema scanner

Both rules use the same pair of slot assumptions. The depth stamp is
also chosen just once. The write guards separately ensure that the
particular codes issued to the row fit within the table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open AtomScan (test)
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v x y x₁ x₂ y₁ y₂ : Fin n}

private def atomicRows (k : Bool) : MatrixEval.P :=
  .both (writeBody (if k then 1 else 0) (test false 17 19) (test false 18 20))
    (writeBody (if k then 1 else 0) (test true 17 19) (test true 18 20))

private theorem atomsAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : Term.law ∈ Λ) (ny : AddSeed.Pf Γ (number y) 0)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool) :
    Fits Γ (st.view ρ (atomsTest (if k then 1 else 0))) (2^241) := by
  refine openSlots (goal:=atomicRows k) run dep ny a₁ b₁ a₂ b₂ k ?_
  intro o Θ g j d1 d2 d3 one two three first second
  refine (withStamp (d:=2^238+24) (run.book.basis.map j) k
    (pos.map j).numeric (dep.map j).numeric ?_).pad (by decide)
  intro b Ξ f u i h w t z p
  let e := Force.comp j u
  have write := AtomScan.write (d1:=f d1) (d2:=f d2) (d3:=f d3) (run.map e) paid p (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (a₂.map e) (b₂.map e) (Strong.carry u one)
    (Strong.carry u two) (Strong.carry u three) (first.map u) (second.map u)
  exact Stage.both (write false) (write true)

theorem atoms (paid : Term.law ∈ Λ) : Branch G Λ atomsTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw nz np
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact atomsAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) (x₂:=z) (y₂:=p) j paid ny.num.arithmetic
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic)
    (.reg ⟨.there .here,rfl,rfl⟩ nz.num.arithmetic)
    (.reg ⟨.here,rfl,rfl⟩ np.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScan

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBinary
section


/-! # Reading a paired depth and building the two implication codes -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

def key (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (.var 16) : E)

theorem Stamp.known (p : Stamp Γ k x y i h w t z)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Known Γ st.slots ρ st.reg (key k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (p.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg r₁) (Known.reg r₂) (p.inner.enlarge (by decide) (by decide)))
    (p.outer.enlarge (by decide) (by decide))) (by decide)

theorem Stamp.input (p : Stamp Γ k x y i h w t z)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Input Γ st ρ (key k) t := by
  refine ⟨AddSeed.pad p.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨(p.map e).known (r₁.map g) (r₂.map g),?_⟩
  intro b Ξ k j q
  exact ((p.map e).map j).known (((r₁.map g).map k).push q (by decide))
    (((r₂.map g).map k).push q (by decide))

private theorem Placed.prem (a : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (l₁ : Tree Γ st.slots ρ st.reg (.var j) u 3) {j' : Nat}
    (l₂ : Tree Γ st.slots ρ st.reg (.var j') b 3)
    (fl : j ≠ 11) (fr : j' ≠ 11)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (body k (S 2) (S 4) (S 3) y u b) 120 → Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (testBody (if k then 1 else 0) (.var 16) (.var j) (.var j')) goal))
      (max d (2^232+25000)+6) := by
  cases pos with | reg rp _ =>
    cases dep with | reg rd _ =>
      refine a.premise false (p.input rp rd) (Input.reg l₁ fl) (Input.reg l₂ fr) ?_
      intro Δ e child
      let q := p.map e
      exact go e (fromBodyRow (k:=k) (q.bit.enlarge (by decide) le_rfl)
        (q.outer.enlarge (by decide) le_rfl) (q.inner.enlarge (by decide) le_rfl) child)

structure Arrow (Γ : List (HF.Formula n)) (x y a : Fin n) : Prop where
  dst : AddSeed.Pf Γ (number a) 0
  parts : ∃ bar p, AddSeed.Pf Γ (number bar) 0 ∧ AddSeed.Pf Γ (numeralF bar 7) 0 ∧
    AddSeed.Pf Γ (number p) 0 ∧ AddSeed.Pf Γ (pairF x y p) 0 ∧ AddSeed.Pf Γ (pairF bar p a) 0

theorem Arrow.map (q : Arrow Γ x y a) (i : Force.extend g Γ Θ) :
    Arrow Θ (g x) (g y) (g a) := by
  obtain ⟨bar,p,h,b,t,w,v⟩ := q.parts
  have l := DecoderArithmetic.Values.carry i b
  have u := DecoderArithmetic.Values.carry i w
  have c := DecoderArithmetic.Values.carry i v
  rw [Line.rename_num] at l
  rw [Line.rename_pair] at u c
  exact ⟨num i q.dst,g bar,g p,num i h,l,num i t,u,c⟩

theorem Arrow.tree (q : Arrow Γ x y a) (left : Tree Γ st.slots ρ st.reg α x 3)
    (right : Tree Γ st.slots ρ st.reg β y 3) :
    Tree Γ st.slots ρ st.reg (op 7 α β) a 16 := by
  obtain ⟨bar,p,h,b,t,w,v⟩ := q.parts
  exact .node (AddSeed.pad q.dst (by decide)) (AddSeed.pad v (by decide))
    (litTree h b (by decide))
    (.node (AddSeed.pad t (by decide)) (AddSeed.pad w (by decide))
      (left.raise (by decide)) (right.raise (by decide)))

theorem arrowAt (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      Arrow Θ (g x) (g y) z → Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400+3400+50000) := by
  refine labelAt (goal:=goal) (st:=st) (ρ:=ρ) (d:=d+3400+3400) (j:=7) A (by decide) ?_
  intro o Θ g a h nh tag
  refine pairAt (goal:=goal) (st:=st) (ρ:=g ∘ ρ) (d:=d+3400) (A.map a) (num a nx) (num a ny) ?_
  intro s Ξ f b p np inner
  refine pairAt (goal:=goal) (st:=st) (ρ:=f ∘ g ∘ ρ) (d:=d) (A.map (Force.comp a b)) (AddSeed.pad (num b nh) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro u Ω j c z nz outer
  have l := Force.comp b c
  have t := DecoderArithmetic.Values.carry l tag
  have v := DecoderArithmetic.Values.carry c inner
  rw [Line.rename_num] at t
  rw [Line.rename_pair] at v
  have nh' := num l nh
  have np' := num c np
  have final := go (Force.comp a l) z ⟨nz,_,_,nh',t,np',v,outer⟩
  exact final

variable {x₁ x₂ y₁ y₂ : Fin n}

private def emitImp (k : Bool) := writeBody (if k then 1 else 0)
  (op 7 (.var 17 : E) (.var 19)) (op 7 (.var 18 : E) (.var 20))

private theorem Placed.arrows (run : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3)
    (left : Pf Γ (body k (S 2) (S 4) (S 3) y x₁ y₁) 120)
    (right : Pf Γ (body k (S 2) (S 4) (S 3) y x₂ y₂) 120)
    (l₁ : Arrow Γ x₁ x₂ a) (l₂ : Arrow Γ y₁ y₂ b) :
    Fits Γ (st.view ρ (emitImp k)) (2^238) := by
  obtain ⟨_,_,_,lab,_,ll,lr⟩ := l₁.parts
  obtain ⟨_,_,_,tag,_,rl,rr⟩ := l₂.parts
  have g := stepBinary (op:=7) (by decide) run.book.basis run.book.ground
    (l₁.dst.enlarge (by decide) (by decide)) (a₁.numeric.enlarge (by decide) le_rfl)
    (a₂.numeric.enlarge (by decide) le_rfl) (lab.enlarge (by decide) le_rfl)
    (lr.enlarge (by decide) le_rfl) (ll.enlarge (by decide) le_rfl)
    (l₂.dst.enlarge (by decide) (by decide)) (b₁.numeric.enlarge (by decide) le_rfl)
    (b₂.numeric.enlarge (by decide) le_rfl) (tag.enlarge (by decide) le_rfl)
    (rr.enlarge (by decide) le_rfl) (rl.enlarge (by decide) le_rfl) left right
  exact (run.transfer p pos dep (l₁.tree (st:=st) a₁ a₂) (l₂.tree (st:=st) b₁ b₂)
    ⟨trivial,show (17:Nat) ≠ 11 by decide,show (19:Nat) ≠ 11 by decide⟩
    ⟨trivial,show (18:Nat) ≠ 11 by decide,show (20:Nat) ≠ 11 by decide⟩ g).pad (by decide)

private theorem Placed.doBinary (run : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) :
    Fits Γ (st.view ρ (binaryTest (if k then 1 else 0))) (2^240) := by
  let nxt := testBody (if k then 1 else 0) (.var 16) (.var 19) (.var 20)
  refine (run.prem (d:=2^239+8) (goal:=.imp nxt (emitImp k)) p pos dep a₁ b₁
    (by decide) (by decide) ?_).pad (by decide)
  intro Ξ e left
  refine ((run.map e).prem (d:=2^239) (goal:=emitImp k) (p.map e) (pos.map e) (dep.map e)
    (a₂.map e) (b₂.map e) (by decide) (by decide) ?_).pad (by decide)
  intro Ω j right
  let i := Force.comp e j
  have A := run.book.basis.map i
  refine (arrowAt (d:=2^238+56800) A (num i a₁.numeric) (num i a₂.numeric) ?_).pad (by decide)
  intro o Θ g r₁ a l₁
  let l := Force.comp i r₁
  refine arrowAt (d:=2^238) (run.book.basis.map l) (num l b₁.numeric) (num l b₂.numeric) ?_
  intro o' Θ' g' r₂ b l₂
  let h := Force.comp r₁ r₂
  let k := Force.comp i h
  have v := carry (Force.comp j h) left
  have w := carry h right
  rw [bodyMap] at v w
  exact (run.map k).arrows (p.map k) (pos.map k) (dep.map k)
    (a₁.map k) (b₁.map k) (a₂.map k) (b₂.map k) v w (l₁.map r₂) l₂

private theorem binaryAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool) :
    Fits Γ (st.view ρ (binaryTest (if k then 1 else 0))) (2^241) := by
  refine (withStamp (d:=2^240) run.book.basis k pos.numeric dep.numeric ?_).pad (by decide)
  intro o Θ g e i h w t z stamp
  exact (run.map e).doBinary stamp (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (a₂.map e) (b₂.map e)

theorem binary : Branch G Λ binaryTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw nz np
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact binaryAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) (x₂:=z) (y₂:=p) j
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic)
    (.reg ⟨.there .here,rfl,rfl⟩ nz.num.arithmetic)
    (.reg ⟨.here,rfl,rfl⟩ np.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShift
section



/-! # Keeping the exact charge for a register increment under two pairs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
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
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private sameNext from Hub.CodeRowLogicReflCode

private def shiftExtend {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.tightNext (a : Known Γ s f ρ α x d) (p : Pf Γ (successor x y) 24) :
    Known Γ s f ρ (.bin .add α (.lit 1)) y (d+1465+2^227+10) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g y)).imp .bot
  have bad : Pf (N :: Δ) .bot (d+1465+2^227) := by
    refine Calc.openSucc (a:=α) (s:=u) (f:=v) (ρ:=τ) (z:=w)
      (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' step L sl
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (shiftExtend (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have P : Pf Θ (successor (l (g x)) (l (g y))) 24 := carry i p
    have E := sameNext (A.map ext) step P X
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact ap no E
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

def nextKey (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (MatrixEval.Table.plus (.var 16) (.lit 1)) : E)

theorem Stamp.nextKnown (p : Stamp Γ k x u i h w t z) (step : AddSeed.Pf Γ (successor y u) 0)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Known Γ st.slots ρ st.reg (nextKey k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (p.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg r₁) (Known.tightNext (Known.reg r₂) (step.enlarge (by decide) (by decide))) (p.inner.enlarge (by decide) (by decide)))
    (p.outer.enlarge (by decide) (by decide))) (by decide)

theorem Stamp.nextInput (p : Stamp Γ k x u i h w t z) (step : AddSeed.Pf Γ (successor y u) 0)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Input Γ st ρ (nextKey k) t := by
  refine ⟨AddSeed.pad p.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨(p.map e).nextKnown (DecoderArithmetic.Values.succMap e step) (r₁.map g) (r₂.map g),?_⟩
  intro b Ξ k j q
  exact ((p.map e).map j).nextKnown (DecoderArithmetic.Values.succMap j (DecoderArithmetic.Values.succMap e step)) (((r₁.map g).map k).push q (by decide))
    (((r₂.map g).map k).push q (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantOutput
section


/-! # From a quantified premise to its two universally closed codes -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

open MatrixEval.RejectPath.TheoryCode (allAt)
open DecoderArithmetic.Values (succMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {x₁ y₁ x₂ y₂ i' h' w' t' z' : Fin n}

def emitAll (k : Bool) := writeBody (if k then 1 else 0) (allAt (.var 17 : E)) (allAt (.var 18 : E))

private theorem Placed.quantOutput (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) u x₁ y₁) 120)
    (nj : AddSeed.Pf Γ (number h') 0) (tag : AddSeed.Pf Γ (numeralF h' 9) 0)
    (na : AddSeed.Pf Γ (number x₂) 0) (first : AddSeed.Pf Γ (pairF h' x₁ x₂) 0)
    (nb : AddSeed.Pf Γ (number y₂) 0) (second : AddSeed.Pf Γ (pairF h' y₁ y₂) 0) :
    Fits Γ (st.view ρ (emitAll k)) (2^238) := by
  have g := stepQuant run.book paid
    (nu.enlarge (by decide) le_rfl) (step.enlarge (by decide) le_rfl)
    (na.enlarge (by decide) (by decide)) (nj.enlarge (by decide) (by decide))
    (a₁.numeric.enlarge (by decide) le_rfl) (tag.enlarge (by decide) le_rfl)
    (first.enlarge (by decide) le_rfl) (nb.enlarge (by decide) (by decide))
    (b₁.numeric.enlarge (by decide) le_rfl) (second.enlarge (by decide) le_rfl) child
  have left : Tree Γ st.slots ρ st.reg (allAt (.var 17 : E)) x₂ 16 :=
    .node (AddSeed.pad na (by decide)) (AddSeed.pad first (by decide))
      (litTree nj tag (by decide)) (a₁.raise (by decide))
  have right : Tree Γ st.slots ρ st.reg (allAt (.var 18 : E)) y₂ 16 :=
    .node (AddSeed.pad nb (by decide)) (AddSeed.pad second (by decide))
      (litTree nj tag (by decide)) (b₁.raise (by decide))
  exact (run.transfer p pos dep left right
    ⟨trivial,show (17:Nat) ≠ 11 by decide⟩ ⟨trivial,show (18:Nat) ≠ 11 by decide⟩ g).pad (by decide)

theorem Placed.quantPieces (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) u x₁ y₁) 120) :
    Fits Γ (st.view ρ (emitAll k)) (2^239) := by
  refine (labelAt (d:=2^238+6800) run.book.basis (j:=9) (by decide) ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ j nj tag
  refine pairAt (d:=2^238+3400) (run.book.basis.map e₁) (AddSeed.pad nj (by decide))
    (num e₁ a₁.numeric) ?_
  intro o₂ Θ₂ g₂ e₂ a na first
  let q := Force.comp e₁ e₂
  refine pairAt (d:=2^238) (run.book.basis.map q) (AddSeed.pad (num e₂ nj) (by decide))
    (num q b₁.numeric) ?_
  intro o₃ Θ₃ g₃ e₃ b nb second
  let a₂ := Force.comp e₂ e₃
  let m := Force.comp e₁ a₂
  have lab := DecoderArithmetic.Values.carry a₂ tag
  have lft := DecoderArithmetic.Values.carry e₃ first
  have c := carry m child
  rw [Line.rename_num] at lab
  rw [Line.rename_pair] at lft
  rw [bodyMap] at c
  exact (run.map m).quantOutput paid (p.map m) (pos.map m) (dep.map m)
    (a₁.map m) (b₁.map m) (num m nu) (succMap m step) c (num a₂ nj) lab (num e₃ na) lft nb second

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantOutput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuant
section


/-! # The quantified schema scanner clause -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

open MatrixEval.RejectPath.TheoryCode (allAt)
open DecoderArithmetic.Values (succMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {x₁ y₁ x₂ y₂ i' h' w' t' z' : Fin n}

private theorem Placed.quantPrem (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (next : Stamp Γ k x u i' h' w' t' z')
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0) :
    Fits Γ (st.view ρ (quantTest (if k then 1 else 0))) (2^240) := by
  have read : Input Γ st ρ (nextKey k) t' := by
    cases pos with | reg rp _ =>
      cases dep with | reg rd _ =>
        exact next.nextInput step rp rd
  refine (run.premise (d:=2^239) (goal:=emitAll k) false read (Input.reg a₁ (by decide))
    (Input.reg b₁ (by decide)) ?_).pad (by decide)
  intro Δ e child
  let q := next.map e
  have h := fromBodyRow (k:=k) (q.bit.enlarge (by decide) le_rfl)
    (q.outer.enlarge (by decide) le_rfl) (q.inner.enlarge (by decide) le_rfl) child
  exact (run.map e).quantPieces paid (p.map e) (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (num e nu) (succMap e step) h

private theorem quantAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (ny : AddSeed.Pf Γ (number y) 0) (k : Bool) :
    Fits Γ (st.view ρ (quantTest (if k then 1 else 0))) (2^241) := by
  refine (successorAt (d:=2^240+220400) run.book.basis ny ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ u nu step
  refine withStamp (d:=2^240+110200) (run.book.basis.map e₁) k
    (num e₁ pos.numeric) (num e₁ dep.numeric) ?_
  intro o₂ Θ₂ g₂ e₂ i h w t z stamp
  let q := Force.comp e₁ e₂
  refine withStamp (d:=2^240) (run.book.basis.map q) k
    (num q pos.numeric) (AddSeed.pad (num e₂ nu) (by decide)) ?_
  intro o₃ Θ₃ g₃ e₃ i' h' w' t' z' next
  let s := Force.comp e₂ e₃
  let j := Force.comp e₁ s
  have n := num s nu
  have a := succMap s step
  exact (run.map j).quantPrem paid (stamp.map e₃) next (pos.map j) (dep.map j)
    (a₁.map j) (b₁.map j) n a

theorem quant (paid : adjoinF ∈ Λ) : Branch G Λ quantTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw _ _
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact quantAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) j paid
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic) ny.num.arithmetic k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuant

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRemaining
section








/-! # All seven checks of the internal schema verifier -/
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

variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

open Search.Reflection.Operation.Forward.Joint (adjoinF)

/-- Every body is supplied by the register file. Only the surrounding
syntax of each axiom and the two filtering predicates are fixed. -/
theorem allRules (available : Available G Λ) (paid : adjoinF ∈ Λ)
    (term : Term.law ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ)
    (coll : RawSeparate.sepF Coll.H ∈ Λ) : Rules G Λ :=
  ⟨base,atoms term,binary,quant paid,separationClause paid sep,
    collectionClause available paid coll,close⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRemaining
