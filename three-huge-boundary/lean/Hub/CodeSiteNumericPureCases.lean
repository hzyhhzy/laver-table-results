import Hub.CodeSiteNumericEmptyBase
import Hub.CodeRowFlagLow
import Hub.CodeSiteNumericPurePush
import Hub.CodeSiteTagReport
import Hub.CodeSiteNumericEmitPush
import Hub.CodeSiteNumericProject
import Hub.CodeSiteNumericEmitRequests
import Hub.CodeSiteNumericEmitRules
import Hub.CodeSiteRankOmegaRules

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureCases
section



/-! # Meaning of a computed equality and membership test -/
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

open Row.Rejection.Probe.Logic.Special.Alignment (Atomic)

private theorem membership (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k)
    (np : Pf Γ (number p) 0) (t2 : Pf Γ (numeralF t 2) 0)
    (pr : Pf Γ (pairF t u p) 0) (inner : Pf Γ (pairF x y u) 0)
    (l : Value Γ (s 2) η (MatrixEval.bvar (ρ i)) x)
    (r : Value Γ (s 2) η (.bin .pair (MatrixEval.bvar (ρ j)) (.lit 0)) y) :
    Bi Γ (sat (s 2) (s 3) p τ) (.mem (μ i) (μ j)) K (max (2^235) d+1100900) := by
  refine recoverMeaning (d:=max (2^235) d+1100000)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ e k
  refine pad ((r.map e).openBinary (d:=max (2^235) d+1100025) ?_) (by omega)
  intro m Δ g f w z right nil last
  let h := Force.comp e f
  have atom : Atomic Δ 2 (g p) (g x) w := ⟨pad (Row.MP.numMap h np) (by decide),
    (l.map h).num.enlarge (by decide) (by decide),right.num.enlarge (by decide) (by decide),
    g t,g u,g y,mapLit h t2,mapPair h pr,mapPair h inner,⟨z,nil.val,last⟩⟩
  apply k f
  rw [satMap,rename]
  exact Aligned.atom (a.map h) (B.map h) (carry h live) i j (.inl rfl) atom (l.map h) right

theorem Aligned.eq (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.eq i j))
      (rel (.eq i j) (s 2) μ) (max (2^235) d+1100900) := by
  constructor
  intro m Δ f e b v _
  rw [rel,rename]
  refine recoverMeaning (d:=max (2^235) d+1100000)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ h k
  let l := Force.comp e h
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 3) (β:=.bin .pair (MatrixEval.bvar (ρ i))
    (MatrixEval.bvar (ρ j))) (d:=max (2^235) d+1100421) (v.map h) ?_) (by omega)
  intro o Ω g r t u lab sub outer
  refine sub.openBinary (d:=max (2^235) d+1100025) ?_
  intro o' Ξ g' r' x y left right inner
  let h' := Force.comp r r'
  let v' := Force.comp l h'
  apply k h'
  rw [satMap,rename]
  have atom : Atomic Ξ 3 (g' (g b)) x y :=
    ⟨(v.map (Force.comp h h')).num.enlarge (by decide) (by decide),
      left.num.enlarge (by decide) (by decide),right.num.enlarge (by decide) (by decide),
      g' t,g' u,y,(lab.map r').val,mapPair r' outer,inner,rfl⟩
  exact Aligned.atom (a.map v') (B.map v') (carry v' live) i j (.inr rfl) atom left right

theorem Aligned.mem (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.mem i j))
      (rel (.mem i j) (s 2) μ) (max (2^235) d+1101800) := by
  constructor
  intro m Δ f e b v _
  rw [rel,rename]
  refine recoverMeaning (d:=max (2^235) d+1100900)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ h k
  let l := Force.comp e h
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (MatrixEval.bvar (ρ i))
    (.bin .pair (MatrixEval.bvar (ρ j)) (.lit 0))) (d:=max (2^235) d+1101321) (v.map h) ?_) (by omega)
  intro o Ω g r t u lab sub outer
  refine sub.openBinary (d:=max (2^235) d+1100925) ?_
  intro o' Ξ g' r' x y left right inner
  let h' := Force.comp r r'
  let v' := Force.comp l h'
  apply k h'
  rw [satMap,rename]
  exact membership (a.map v') (B.map v') (carry v' live) i j
    ((v.map (Force.comp h h')).num.enlarge (by decide) le_rfl)
    (t:=g' t) (u:=g' u) (lab.map r').val (mapPair r' outer) inner left right

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAll
section




/-! # A universal formula changes both the assignment and the open index expressions -/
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

open private renameId from Hub.CodeSetBlock

theorem pureAll (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (q : HF.Formula (k+1)) (ρ : Fin k → E) (μ : Fin k → Fin n)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x σ, Pf Δ (.mem x (f (s 2))) 0 → Pf Δ (ordered x (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η)
          (MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift ρ) q)
          (rel q (f (s 2)) (Fin.cases x (f ∘ μ))) d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.all q))
      (rel (.all q) (s 2) μ) (max (2^233) d+11000) := by
  constructor
  intro m Δ f e b v size
  rw [rel,depth,depth] at size
  let P := rel q (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))
  have sz : depth P ≤ 1000 := by unfold P;omega
  have sq : depth (rel (.all q) (s 2) μ) ≤ 1000 := by rw [rel,depth,depth];exact size
  refine recoverMeaning (d:=max (2^233) d+10100)
    (by rw [satDepth];decide) (by rw [depth_rename];exact sq) ?_
  intro Θ a r
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 9)
    (β:=MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift ρ) q)
    (d:=max (2^233) d+10125) (v.map a) ?_) (by omega)
  intro l Ξ g j t z tag tail pr
  let h := Force.comp e (Force.comp a j)
  apply r j
  rw [satMap,Tag.renameRel,Tag.renameRel,rel]
  let u : Fin (k+1) → Fin (l+1) := Fin.cases 0 (Fin.succ ∘ (g ∘ f) ∘ μ)
  have su : depth (rel q (g (f (s 2))).succ u) ≤ 1000 := by
    rw [Tag.depthRel q _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))]
    exact sz
  have prf := Tag.atAll (d:=d) (t:=t) (a:=g b) (x:=z)
    (p:=rel q (g (f (s 2))).succ u) (B.map h) (carry h live)
    ((v.map (Force.comp a j)).num.enlarge (by decide) le_rfl)
    (tag.num.enlarge (by decide) le_rfl) (tail.num.enlarge (by decide) le_rfl)
    tag.val pr (su.trans (by decide))
  refine (prf ?_).pad (by omega)
  intro Ω i arg ord live'
  let w := Force.comp h i
  have y := child w 1 0 arg ord live'
  have ss : depth (rel q (g (f (s 2))).succ.succ
      (Fin.cases 1 ((Fin.succ ∘ Fin.succ ∘ g ∘ f) ∘ μ))) ≤ 1000 := by
    rw [Tag.depthRel q _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))]
    exact sz
  have got := y.read (Force.sameContext Ω) (tail.map i) ss
  rw [renameId] at got
  rw [Tag.renameRel]
  have eq : Fin.succ ∘ u = Fin.cases 1 ((Fin.succ ∘ Fin.succ ∘ g ∘ f) ∘ μ) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  rw [eq]
  exact got

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPure
section


/-! # Reading the emitted program for any open pure set formula -/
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

private theorem pureAt (q : HF.Formula k)
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (a : Aligned Γ (s 2) (s 4) τ η ρ μ d) (lo : 2^234 ≤ d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ q)
      (rel q (s 2) μ) (max (2^235) d+1102000 + depth (rel q (s 2) μ)*50000) := by
  induction q generalizing n d with
  | bot =>
    exact (Meaning.bottom B.basis B.ground live).raise (by omega)
  | eq i j => exact (Aligned.eq a B live i j).raise (by omega)
  | mem i j => exact (Aligned.mem a B live i j).raise (by omega)
  | imp p q l r =>
    have left := l B live a lo
    have right := r B live a lo
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,rel]
    exact (Meaning.arrow B.basis B.ground live left right).raise (by rw [depth];omega)
  | all p h =>
    let t := depth (rel p (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ)))
    refine (pureAll (η:=η) (d:=max (2^235) (d+20000)+1102000+t*50000)
      B live p ρ μ ?_).raise ?_
    · intro m Δ f e x σ arg ord fresh
      have u := h (B.map e) fresh
        (Aligned.pushAt (a.map e) (B.map e) add (carry e live) arg ord fresh lo)
        (by omega)
      rw [Tag.depthRel p _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))] at u
      exact u
    · unfold t
      rw [rel,depth,depth]
      omega

theorem readPure (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (q : HF.Formula k)
    (a : Aligned Γ (s 2) (s 4) τ η ρ μ (2^234+40000)) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ q)
      (rel q (s 2) μ) (2^236) := by
  constructor
  intro m Δ f e b v h
  exact ((pureAt q B add live a (by decide)).read e v h).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPure

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBody
section





/-! # Successor elimination under a fresh existential binder -/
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

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}

theorem shiftTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (one : Pf Γ (numeralF o 1) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^235+2^226) := by
  have step := Row.Rejection.Probe.Calc.readSucc B.basis sum (pad one (by decide))
  let P := successor r r'
  have h := pushTracks (B.map (Force.addContext Γ P)) add (extra P live) (extra P arg)
    (extra P ord) (extra P fresh) (extra P tr) (r':=r') (get List.mem_cons_self)
  exact pad (h.inlineProof step) (by decide)

theorem meaningAnd (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (l : Meaning Γ (s 2) (s 3) τ η α P d) (r : Meaning Γ (s 2) (s 3) τ η β Q e) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.conj α β)
      (andF P Q) (max (2^233) (max d e) + 4000) := by
  have bot := Meaning.bottom (D:=s 3) (η:=η) B.basis B.ground live
  have app {α β P Q d e} (a : Meaning Γ (s 2) (s 3) τ η α P d)
      (b : Meaning Γ (s 2) (s 3) τ η β Q e) := Meaning.arrow B.basis B.ground live a b
  exact (app (app l (app r bot)) bot).raise (by omega)

def succBody := MatrixEval.RejectRoot.Numeric.Emit.conj (.var 18)
  (MatrixEval.RejectRoot.Numeric.Emit.pure (two (.lit 0)
    (MatrixEval.Table.plus (.var 20) (.lit 1))) (successor 0 1))

theorem successorBody (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Meaning Γ (s 2) (s 3) τ' η succBody (andF (.eq a u)
      (rel (successor 0 1) (s 2) (two a y))) (2^236+4000) := by
  have h := headValue B add live arg ord fresh a₀.nw a₀.zero
  have t := shiftTracks B add live arg ord fresh tr a₀.one a₀.sum
  have l := slotAnswer (η:=η) (k:=18) B child fresh a₀.nr a₀.nw a₀.child a₀.nh a₀.key a₀.row t h
  exact meaningAnd B fresh l (readPure B add fresh (successor 0 1)
    (alignedChild (η:=η) B add live arg ord fresh a₀.target v))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBody

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericMeaningAll
section



/-! # Universal closure of an emitted expression in any extended assignment -/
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

open private renameId from Hub.CodeSetBlock
open private Line.rename_comp from Hub.ClassCost

theorem meaningAll (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (q : HF.Formula (n+1))
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x σ, Pf Δ (.mem x (f (s 2))) 0 → Pf Δ (ordered x (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) α (rename (Fin.cases x f) q) d) :
    Meaning Γ (s 2) (s 3) τ η (.bin .pair (.lit 9) α)
      (.all (.imp (.mem 0 (s 2).succ) q)) (max (2^233) d+11000) := by
  constructor
  intro m Δ f e b v size
  refine recoverMeaning (d:=max (2^233) d+10100)
    (by rw [satDepth];decide) (by rw [depth_rename];exact size) ?_
  rw [depth,depth] at size
  intro Θ a r
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 9) (β:=α)
    (d:=max (2^233) d+10125) (v.map a) ?_) (by omega)
  intro l Ξ g j t z tag tail pr
  let h := Force.comp e (Force.comp a j)
  apply r j
  rw [satMap,Line.rename_comp,rename,rename,rename]
  let u : Fin (n+1) → Fin (l+1) := Fin.cases 0 (Fin.succ ∘ (g ∘ f))
  have su : depth (rename u q) ≤ 1024 := by rw [depth_rename];omega
  have prf := Tag.atAll (d:=d) (t:=t) (a:=g b) (x:=z)
    (p:=rename u q) (B.map h) (carry h live)
    ((v.map (Force.comp a j)).num.enlarge (by decide) le_rfl)
    (tag.num.enlarge (by decide) le_rfl) (tail.num.enlarge (by decide) le_rfl)
    tag.val pr su
  refine (prf ?_).pad (by omega)
  intro Ω i arg ord live'
  let w := Force.comp h i
  have y := child w 1 0 arg ord live'
  have got := y.read (Force.sameContext Ω) (tail.map i) (by rw [depth_rename];omega)
  rw [renameId] at got
  rw [Line.rename_comp]
  have eq : Fin.succ ∘ u = Fin.cases 1 (Fin.succ ∘ Fin.succ ∘ g ∘ f) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  rw [eq]
  exact got

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericMeaningAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics
section




/-! # Decoding the existential in a successor row -/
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

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}

theorem meaningSome (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (q : HF.Formula (n+1))
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x σ, Pf Δ (.mem x (f (s 2))) 0 → Pf Δ (ordered x (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) α (rename (Fin.cases x f) q) d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.ex α)
      (Least.refuteAll (s 2) q) (max (2^233) d+14000) := by
  have b := Meaning.bottom (D:=s 3) (η:=η) B.basis B.ground live
  refine (Meaning.arrow B.basis B.ground live
    (meaningAll (d:=max (2^233) d+2000) (α:=MatrixEval.RejectRoot.Numeric.Emit.neg α)
      B live (q.imp .bot) ?_) b).raise (by omega)
  intro m Δ f e x σ l o a
  have C := B.map e
  exact (Meaning.arrow C.basis C.ground a (child e x σ l o a)
    (Meaning.bottom C.basis C.ground a)).raise (by omega)

def succTest (U u y : Fin n) : HF.Formula (n+1) :=
  andF (.eq 0 u.succ) (rel (successor 0 1) U.succ (two 0 y.succ))

open private renameId from Hub.CodeSetBlock

theorem successorMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Meaning Γ (s 2) (s 3) τ η Index.Emit.succCode
      (Least.refuteAll (s 2) (succTest (s 2) u y)) (2^236+18000) := by
  refine meaningSome (η:=η) (α:=succBody) (d:=2^236+4000) B live (succTest (s 2) u y) ?_
  intro m Δ f e a σ' arg ord fresh
  have t := carry e tr
  have c := carry e child
  have j := carry e v
  rw [tracksMap] at t
  rw [emissionMap] at c
  rw [valueMap] at j
  rw [succTest,Line.rename_and,Tag.renameRel,SetArithmetic.two_map]
  exact successorBody (B.map e) add (carry e live) arg ord fresh t c j (a₀.map e)

theorem successorLaw (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (suc : Pf Γ (successor u v) 0)
    (ly : Pf Γ (.mem y (s 2)) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ z y) 0)
    (a₀ : Index.Emit.SuccFields Γ (s 2) H η r x z p r' z' o h' p') :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z v) (2^236+20000) := by
  have sm : depth (Least.refuteAll (s 2) (succTest (s 2) u y)) ≤ 1000 := of_decide_eq_true rfl
  have sem := (successorMeaning B add live tr child val a₀).read (Force.sameContext Γ) a₀.out sm
  rw [renameId] at sem
  have link := satCong (D:=s 3) (U:=s 2) (σ:=τ) B.basis (pad a₀.eq (by decide))
  have m := Tag.bridge link.symm sem (by rw [satDepth];decide)
    (by rw [satDepth];decide) (sm.trans (by decide))
  have k := Tag.bridge m (withHead B lu ly suc)
    (by rw [satDepth];decide) (sm.trans (by decide)) (by rw [depth];decide)
  have j := Tag.bridge k (eqValue (v:=v) B live (pad val (by decide)))
    (by rw [satDepth];decide) (by rw [depth];decide) (by rw [valueSize];decide)
  exact pad (Tag.fromBi j (by rw [satDepth];decide) (by rw [valueSize];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccEmission
section



/-! # Specializing the successor semantic theorem at every emitted row -/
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

theorem succAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y i o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h y p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z v) (2^237) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z v
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^236+2^232) := by
    refine pad (Index.Emit.succ (d:=2^236+2^231) (B.basis.map e) (fixed.map e)
      (extra P c.zero) (extra P c.one) (extra P c.two)
      (extra P c.first) (extra P c.second) (extra P c.code)
      (extra P rz) (extra P row) ?_) (by decide)
    intro m Δ g ext η r' z' o' h' p' fields
    have f := Force.comp e ext
    refine pad (withVariable (d:=2^236+20001) (B.map f) paid (carry f lt) (Row.MP.numMap f nz)
      (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Ξ j i₁ Y ly val
    have i₂ := Force.comp f i₁
    have t := carry i₂ tr
    have q := carry i₂ child
    rw [tracksMap] at t
    rw [emissionMap] at q
    have ok := successorLaw (B.map i₂) add (carry i₂ lt) t q (carry i₂ lu)
      (carry i₂ step) ly val (fields.map i₁)
    have no := carry (Force.comp ext i₁) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no ok
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem succEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y i o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+256) := by
  apply makeEmission
  intro m Δ f e τ r z p h lt _ nz _ _ rz row tr
  have h₀ := carry e child
  rw [emissionMap] at h₀
  exact succAgreement (B.map e) add paid (fixed.map e) (c.map e)
    h₀ (carry e lu) (carry e step) lt nz rz row tr

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccEmission

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit
section


/-! # Accessing the table and signed answers of an immediate child -/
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

open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap)
open Source.Forcing.Decoder (four four_map)
variable {e : Nat} {T S A : Fin n} {R : HF.Formula 5}

theorem withHit (hk : k ≤ 1) (hit : Pf Γ (CanHit (combined Rest.rest) k x y z) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ W, Pf Δ (finite W) 24 → Pf Δ (accepts (combined Rest.rest) W) 24 →
      Pf Δ (entryF k W (g x) (g y) (g z)) 36 → Pf Δ .bot d) :
    Pf Γ .bot (e+d+200) := by
  have sg := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  refine pad (takeBoth (d:=d+100) (Q:=.bot) hit
    ((canHitSize sg hk ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i f r
  refine pad (takeBoth (d:=d) (Q:=.bot) f ((canSize sg ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j member ok
  have sm : price (andF (finite (0 : Fin (n+2))) (accepts (combined Rest.rest) 0)) ≤ K := by
    have s : depth (finite (0 : Fin (n+2))) ≤ 100 := of_decide_eq_true rfl
    apply fit
    rw [depth_and,accepts,depth_rename]
    omega
  apply go (Force.comp i j) 0 (ok.left sm) (ok.right sm)
  have t := carry j r
  rw [indexMap] at t
  refine Fits.some (d:=24) 1 ?_ ((entrySize hk ..).trans (by decide))
  rw [Line.rename_and,indexMap,rename]
  exact (done member).and (done t)

theorem childSigns (sr : depth R ≤ 3000)
    (gr : Ground Γ U)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) R) A S (four H U T D)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (grammar : Pf Γ (entryF 1 S N z x) 0) (emission : Pf Γ (entryF 1 H z x b) 0)
    (ls : Pf Γ (.mem σ U) 0) (a : Pf Γ (Assigned (combined Rest.rest) T σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) U D x b σ y o) 8200 := by
  have sg := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  have sm := signedSize sg U D x b σ y o
  refine withEntry (d:=5200) (k:=1) (by decide) grammar (sm.trans (by decide)) ?_
  intro m Δ f i w p r v _ hit addr
  have e := carry i emission
  rw [entryMap] at e
  refine withEntry (d:=2200) (k:=1) (by decide) e
    (by rw [depth_rename];exact sm.trans (by decide)) ?_
  intro l Ξ h u t k a' b' _ hit' addr'
  have step := Force.comp i u
  have c := carry step law
  rw [Strong.renameLaw,four_map] at c
  have x' := carry step a
  rw [assignedMap] at x'
  rw [Line.rename_comp,signedMap]
  exact answers sg sr (gr.map step) c (carry step nN).arithmetic (carry step nz).arithmetic
    (Row.MP.Tag.mapLit step zero).arithmetic (carry step nx).arithmetic (carry step nb).arithmetic
    (carry step ny).arithmetic (carry step no).arithmetic ⟨h w,h p,h r,h v,addr.map u,carry u hit⟩
    ⟨t,k,a',b',addr',hit'⟩ (carry step ls) x'

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHitBase
section


/-! # Two term answers in a common finite table -/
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
open private Line.rename_plus Line.rename_prod Line.rename_ex Line.rename_and
  from Hub.ClassCost
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {b u v w x y o W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem withBothTerms (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 y w v) k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (entryF 0 W (f x) (f w) (f u)) 3436 →
      Pf Δ (entryF 0 W (f y) (f w) (f v)) 3436 → Pf Δ .bot d) :
    Pf Γ .bot (e+(k+(max (24+2^225) d+1000)+200)+200) := by
  refine withHit (d:=k+(max (24+2^225) d+1000)+200) (by decide : 0 ≤ 1) left ?_
  intro m Δ f h A fa va l
  have p := carry h right
  rw [canHitMap] at p
  refine withHit (d:=max (24+2^225) d+1000) (by decide : 0 ≤ 1) p ?_
  intro n' Θ g b B fb vb r
  have fA := carry b fa
  have vA := carry b va
  rw [renameFinite] at fA
  rw [renameAccepts] at vA
  have b' := Force.comp h b
  refine withMerge (d:=24) (e:=d) (Q:=.bot) (book.map b')
    reg.union fA fb vA vb (of_decide_eq_true rfl) ?_
  intro z Ξ t₁ t₂ W merge fw ok
  have lt := carry (Force.comp b t₂) l
  have rt := carry t₂ r
  rw [entryMap] at lt rt
  exact go (Force.comp b' t₂) W fw ok (merge.left.liftEntry (by decide : 0 ≤ 1) lt)
    (merge.right.liftEntry (by decide : 0 ≤ 1) rt)

theorem relationMap (kind : Rest.Kind) (g : Fin n → Fin m) :
    rename g (kind.relation b u v o) = kind.relation (g b) (g u) (g v) (g o) := by
  cases kind <;> simp only [Rest.Kind.relation,Line.rename_plus,Line.rename_prod,
    Row.Propositional.law,Line.rename_and,rename]

private theorem secondTermMap (kind : Rest.Kind) (g : Fin n → Fin m) :
    rename g (kind.second W y w b u o) = kind.second (g W) (g y) (g w) (g b) (g u) (g o) := by
  simp only [Rest.Kind.second,Line.rename_ex,Line.rename_and,entryMap,relationMap]
  rfl

theorem twoResult (kind : Rest.Kind) (rel : Pf Γ (kind.relation b u v o) d)
    (left : Pf Γ (entryF 0 W x w u) 3436) (right : Pf Γ (entryF 0 W y w v) 3436) :
    Pf Γ (kind.two W x y w b o) (d+3600) := by
  have h : Fits Γ (kind.second W y w b u o) (d+3500) := by
    unfold Rest.Kind.second
    refine Fits.pad (Fits.some (d:=max 3436 d+24) v ?_) (by omega)
    rw [Line.rename_and,entryMap,relationMap]
    exact (done right).and (done rel)
  apply Fits.pad (d:=max 3436 (d+3500)+24+12) _ (by omega)
    ((kind.twoSize ..).trans (by decide))
  unfold Rest.Kind.two
  apply Fits.some u
  rw [Line.rename_and,entryMap,secondTermMap]
  exact (done left).and h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHitBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleBase
section



/-! # Addition and multiplication codes in the numerical scan -/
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

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Hub.RootLink
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}

structure DoubleCode (Γ : List (HF.Formula n)) (mul : Bool) (x y l z o t a b c : Fin n) : Prop where
  zero : Pf Γ (numeralF z 0) 0
  op : Pf Γ (numeralF o (Index.Emit.doubleTag mul)) 0
  two : Pf Γ (numeralF t 2) 0
  first : Pf Γ (pairF y z a) 0
  second : Pf Γ (pairF x a b) 0
  third : Pf Γ (pairF o b c) 0
  code : Pf Γ (pairF t c l) 0

theorem DoubleCode.map (h : DoubleCode Γ mul x y l z o t a b c) (i : Force.extend g Γ Δ) :
    DoubleCode Δ mul (g x) (g y) (g l) (g z) (g o) (g t) (g a) (g b) (g c) :=
  ⟨mapLit i h.zero,mapLit i h.op,mapLit i h.two,mapPair i h.first,
   mapPair i h.second,mapPair i h.third,mapPair i h.code⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccTotal
section



/-! # Extending any numerical stack answer to its successor -/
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

open private nextBody from Hub.CodeSitePositiveProofTail

private theorem nextHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nw : Pf Γ (number w) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (fw : Pf Γ (finite W) 24) (ok : Pf Γ (accepts (combined Rest.rest) W) 24)
    (child : Pf Γ (entryF 0 W x w u) 36) :
    Pf Γ (CanHit (combined Rest.rest) 0 y w v) (8136+2^237) := by
  let ρ : Fin 10 → Fin n := Fin.cases v (Fin.cases w (Fin.cases y (Fin.cases b
    (Fin.cases a (Fin.cases x (Fin.cases t (three o z W)))))))
  have input : Policy.Input .next Γ ρ := by
    change Policy.assumptions Γ ρ 6 nextBody
    simp only [nextBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨c.zero,c.one,c.two,c.first,c.second,c.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.next.result) 8136 := by
    change Pf Γ (rename ρ (nextResult 9 5 1 0 7)) _
    rw [nextResultMap]
    change Pf Γ (nextResult W x w v o) _
    refine Fits.some (d:=8124) u ?_ ((nextResultSize ..).trans (by decide))
    rw [Line.rename_and,entryMap,Line.rename_plus]
    exact (done child).and (done (plusOne B.basis c.one nu step))
  exact input.hit B reg.union add (W:=W) rfl ny.arithmetic nw.arithmetic nv.arithmetic
    fw ok out

theorem succHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nw : Pf Γ (number w) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 x w u) d) :
    Pf Γ (CanHit (combined Rest.rest) 0 y w v) (d+2^237+9000) := by
  let L := (CanHit (combined Rest.rest) 0 y w v).imp .bot
  let i := Force.addContext Γ L
  have fail : Pf (L::Γ) .bot (d+(8136+2^237+1)+200) := by
    refine withHit (d:=8136+2^237+1) (by decide : 0 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have j := Force.comp i e
    have out := nextHit (B.map j) reg add (c.map j) (Row.MP.numMap j ny)
      (Row.MP.numMap j nw) (Row.MP.numMap j nu) (Row.MP.numMap j nv) (carry j step)
      fw ok row
    have deny := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) y w v
  apply fail.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

theorem useTotal (h : Pf Γ (total (combined Rest.rest) U T σ N w x u) 0)
    (la : Pf Γ (.mem a U) 0) (na : Pf Γ (number a) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) T σ N w a) 0) :
    Pf Γ (CanHit (combined Rest.rest) 0 x a u) 5 := by
  have sm := totalSize (Prefix.sizeGood.trans (by decide)) U T σ N w x u
  have a := (h.allE a).enlarge (max_le le_rfl (Strong.fit (sm.trans (by decide)))) le_rfl
  rw [rename,rename,rename,Line.rename_number,rename,assignedMap,canHitMap] at a
  exact ap (ap (ap a la) na) valid

theorem succTotal (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (child : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w y v) (2^237+10000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have child' := carry e child
  rw [totalMap] at child'
  have curr : Pf (A::Z::Δ) Z 0 := get (.tail _ List.mem_cons_self)
  have value := useTotal (a:=0) child' (get (.tail _ (.tail _ List.mem_cons_self))) curr
    (get List.mem_cons_self)
  have h := succHit (B.map e) reg add (c.map e) (Row.MP.numMap e ny) curr
    (Row.MP.numMap e nu) (Row.MP.numMap e nv) (carry e step) value
  exact pad ((done h).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N w y v).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit
section




/-! # Addition and multiplication on every eligible numerical assignment

The child answers can have different witnessing tables. After merging
the tables, the same arithmetic graph justifies the parent at each
assignment. The addition law uses one witness for both occurrences
of the numeral two, so first identify the two code labels.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open Row.MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair from Hub.ClassCost
open private Rest.Arithmetic.addSlots Rest.Arithmetic.mulSlots
  from Hub.CodeSiteNumericTailRead
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c u v w t x y z o l r W N σ : Fin n} {mul : Bool}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)} {Q : HF.Formula n}
attribute [local irreducible] combined Rest.rest

theorem withDoubleAt (A : Base Γ) (mul : Bool)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (sz : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (Arithmetic.op mul u.succ v.succ 0) 0 →
      Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  have h : Pf Γ (ex (andF (number 0) (Arithmetic.op mul u.succ v.succ 0))) 3000 := by
    cases mul
    · exact (A.facts.data.sum nu.arithmetic nv.arithmetic).enlarge (by decide) (by decide)
    · exact (A.facts.data.mulAt nu.arithmetic nv.arithmetic).enlarge (by decide) (by decide)
  have sm := Arithmetic.opSmall mul u.succ v.succ 0
  exact pad (Row.Unary.Alignment.takeBoth h
    (by rw [depth_ex,depth_and,AddAdvance.numDepth];omega) sz go) (by omega)

/-- A literal in the first coordinate can use any witness of its numeral. -/
theorem changePairTag (A : Base Γ) (bound : k ≤ 31)
    (u : Pf Γ (numeralF a k) 0) (v : Pf Γ (numeralF b k) 0)
    (pr : Pf Γ (pairF a y z) 0) : Pf Γ (pairF b y z) (2^229) := by
  have same := Policy.sameLit A bound u v
  have eq : Order.AtRank.Agree K Γ (three a y z) (three b y z) (70000+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad same (by decide),Order.AtRank.symm (by decide) A.eq same⟩
    · have h := Order.AtRank.refl (k:=K) (by decide) A.eq y
      exact ⟨pad h (by decide),pad h (by decide)⟩
    have h := Order.AtRank.refl (k:=K) (by decide) A.eq z
    exact ⟨pad h (by decide),pad h (by decide)⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Row.MP.Tag.size];decide) _ _ eq (by decide)
  rw [Line.rename_pair,Line.rename_pair,Row.MP.Tag.size] at h
  exact pad (ap h pr) (by decide)

private theorem addOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ false x y l z o t a b c)
    (third : Pf Γ (pairF t b c) 0)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op false u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (3600+2^237) := by
  let ρ := Rest.Arithmetic.addSlots W x y r w z t a b c l
  have input : Policy.Input .add Γ ρ := by
    change Policy.assumptions Γ ρ 6 Rest.addBody
    simp only [Rest.addBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨code.zero,code.two,code.first,code.second,third,code.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.add.result) 3600 := by
    change Pf Γ (rename ρ (Rest.Kind.add.two 10 9 8 7 6 5)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .add (o:=z) (b:=w) (u:=u) (v:=v) step left right
  exact input.hit B reg.union add (W:=W) rfl nl.arithmetic nr.arithmetic nw.arithmetic fw ok out

private theorem mulOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ true x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op true u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (3600+2^237) := by
  let ρ := Rest.Arithmetic.mulSlots W x y r w z t o a b c l
  have input : Policy.Input .mul Γ ρ := by
    change Policy.assumptions Γ ρ 7 Rest.mulBody
    simp only [Rest.mulBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨code.zero,code.two,code.op,code.first,code.second,code.third,code.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.mul.result) 3600 := by
    change Pf Γ (rename ρ (Rest.Kind.mul.two 11 10 9 8 7 6)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .mul (o:=z) (b:=w) (u:=u) (v:=v) step left right
  exact input.hit B reg.union add (W:=W) rfl nl.arithmetic nr.arithmetic nw.arithmetic fw ok out

private theorem doubleOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (2^237+3603) := by
  cases mul
  · let P := pairF t b c
    have i := Force.addContext Γ P
    have h := addOnTable (B.map i) reg add (code.map i) (get List.mem_cons_self)
      (extra P nl) (extra P nr) (extra P nw) (extra P step) (extra P fw) (extra P ok)
      (extra P left) (extra P right)
    have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) l r w
    have tag := changePairTag B.basis (by decide : 2 ≤ 31) code.op code.two code.third
    apply (tag.cut h).enlarge _ (by decide)
    simp only [price,depth,Row.MP.Tag.size,K,id_eq]
    omega
  · exact pad (mulOnTable B reg add code nl nr nw step fw ok left right) (by decide)

theorem doubleHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x r u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 y r v) k) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (e+k+2^237+6000) := by
  let L := (CanHit (combined Rest.rest) 0 l r w).imp .bot
  let i := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (e+k+2^237+5100) := by
    refine pad (withBothTerms (d:=2^237+3604) (B.map i) reg
      (extra L left) (extra L right) ?_) (by omega)
    intro m Δ f j W fw ok lt rt
    have h := Force.comp i j
    have eq := carry h step
    rw [Arithmetic.opMap] at eq
    have out := doubleOnTable (B.map h) reg add (code.map h)
      (Row.MP.numMap h nl) (Row.MP.numMap h nr) (Row.MP.numMap h nw) eq fw ok lt rt
    have deny := carry j (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) l r w
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth]
  omega

theorem doubleTotal (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (_nu : Pf Γ (number u) 0) (_nv : Pf Γ (number v) 0)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (left : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r x u) 0)
    (right : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r y v) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r l w) (2^237+10000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ r.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have h := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have tl := carry h left
  have tr := carry h right
  have eq := carry h step
  rw [totalMap] at tl tr
  rw [Arithmetic.opMap] at eq
  have live : Pf (A::Z::Δ) L 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have num : Pf (A::Z::Δ) Z 0 := get (.tail _ List.mem_cons_self)
  have valid : Pf (A::Z::Δ) A 0 := get List.mem_cons_self
  have ans := doubleHit (B.map h) reg add (code.map h) (Row.MP.numMap h nl) num
    (Row.MP.numMap h nw) eq (useTotal tl live num valid) (useTotal tr live num valid)
  exact pad ((done ans).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N r l w).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSucc
section





/-! # Semantic closure of the numerical scan under successor -/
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

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Hub.ClassCost
variable {Q : HF.Formula n}

open private Least.liveNum from Hub.CodeSiteNumericEmitRules

theorem resultRename {good : HF.Formula 1} (f : Fin n → Fin m) :
    rename f (Least.someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) =
    Least.someIn (f U) (output good (f H).succ (f U).succ (f T).succ (f D).succ
      (f σ).succ (f N).succ (f w).succ (f x).succ 0) := by
  simp only [Least.someIn,Line.rename_ex,Line.rename_and,rename,outputMap]
  rfl

attribute [local irreducible] output emission total Least.someIn

theorem succOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y z o t a b) (ny : Pf Γ (number y) 0)
    (child : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ y.succ 0)) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm : depth (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ y.succ 0)) ≤ 2000 := by
    rw [someDepth (s 2)]
    exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3) (d:=2^237+12000) sg child sm ?_) (by decide)
  intro m Δ g e u lu nu totalU emitU
  refine pad (withSuccAt (d:=2^237+11000) (B.map e).basis nu (by rwa [depth_rename]) ?_) (by decide)
  intro Θ f nv step
  have i := Force.comp e f
  have C := B.map i
  have tt := carry f totalU
  have ee := carry f emitU
  rw [totalMap] at tt
  rw [emissionMap] at ee
  have totalV := succTotal C reg add (c.map i) (Row.MP.numMap i ny) (Row.MP.numMap f nu) nv step tt
  have emitV := succEmission C add paid (fixed.map i) (c.map i) ee (carry f lu) step
  rw [resultRename,resultRename]
  exact pad (makeOutput sg (Least.liveNum C.ground nv) nv totalV emitV) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSucc

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGatePair
section


/-! # Ordered pairs and graph entries relativized to a live region

At an existential binder we prove that its ordinary matrix already
implies the extra guard. The matrix itself only needs to commute
with restriction in the presence of that guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open Row.Rejection.Trail.Native (casesAt)
namespace Arithmetic
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {x y z w U R i j a b : Fin n} {A B : HF.Formula (n+1)}

theorem restrictEx (sa : depth A ≤ 1000) (sb : depth B ≤ 1000)
    (hit : Pf (A :: Γ.map (rename Fin.succ)) (.mem 0 U.succ) d)
    (h : Bi (.mem 0 U.succ :: Γ.map (rename Fin.succ)) A B K e) :
    Bi Γ (ex A) (Least.refuteAll U B) K (max d e+40) := by
  let L := HF.Formula.mem 0 U.succ
  let T := Γ.map (rename Fin.succ)
  let N := A.imp .bot
  have t : Bi T N (L.imp N) K (d+10) := by
    apply Bi.ofProofs
    · exact (get (Γ:=L::N::T) (d:=0) (p:=N) (.tail _ List.mem_cons_self)).impI.impI.enlarge
        (by simp only [price,K,N,L,depth];omega) (by omega)
    · have v := get (Γ:=A::(L.imp N)::T) (d:=0) (p:=L.imp N) (.tail _ List.mem_cons_self)
      have l : Pf (A::(L.imp N)::T) L d := hit.weaken (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact List.mem_cons_self
        exact .tail _ (.tail _ hr))
      have f := ap (ap v l) (get (d:=0) List.mem_cons_self)
      exact f.impI.impI.enlarge (by simp only [price,K,N,L,depth];omega) (by omega)
  have u := Gate.chain (by simp only [N,depth];omega) (by simp only [N,L,depth];omega)
    (by simp only [GuardRewrite.neg,depth];omega) t h.not.guard
  exact u.all.not.pad (by omega)

theorem lower (b : Ground Γ U) (p : Pf Γ (.mem x U) d) (k : Pf Γ (.mem y x) e) :
    Pf Γ (.mem y U) (d+e+150) := by
  let L := HF.Formula.mem x U
  have t := Row.Unary.Lookup.lower (b.map (Force.addContext Γ L)) (b:=x)
    (get List.mem_cons_self) (extra L k)
  exact pad (t.inlineProof p) (by omega)

private theorem orMember (b : Ground Γ U) (l : Pf Γ (.mem x U) d)
    (k : Pf Γ (.mem y U) d) (a : Pf Γ (orF (.eq w x) (.eq w y)) 0) :
    Pf Γ (.mem w U) (d+50) := by
  have move {v : Fin n} (t : Pf Γ (.mem v U) d) :
      Pf (.eq w v :: Γ) (.mem w U) (d+26) := by
    have E := b.site.eq.push (.eq w v)
    have eq := Order.AtRank.symm (k:=K) (by decide) E (get (d:=0) List.mem_cons_self)
    exact pad (ap (Order.AtRank.mem (by decide) E eq
      (Order.AtRank.refl (by decide) E U)) (extra _ t)) (by omega)
  exact casesAt a (of_decide_eq_true rfl) (of_decide_eq_true rfl) (move l) (move k)

private def relPair (U x y z : Fin n) := rel (doubleton x y z) U id

theorem pair (b : Ground Γ U) (l : Pf Γ (.mem x U) 24)
    (k : Pf Γ (.mem y U) 24) (m : Pf Γ (.mem z U) 24) :
    Bi Γ (doubleton x y z) (relPair U x y z) K 300 := by
  let P := HF.Formula.mem 0 z.succ
  let Q := orF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  let G := HF.Formula.mem 0 U.succ
  let W := andF (P.imp Q) (Q.imp P)
  let R := HF.Formula.all (G.imp W)
  let D := HF.Formula.all W
  apply Bi.ofProofs
  · have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have u : Pf ((D :: Γ).map (rename Fin.succ)) W 2 :=
      t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    exact (extra G u).impI.allI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Λ := (R :: Γ).map (rename Fin.succ)
    have t : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have u : Pf Λ (G.imp W) 2 := t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have i (A : HF.Formula (n+1)) : Force.extend Fin.succ Γ (A :: Λ) :=
      fun _ hv => .tail _ (.tail _ (List.mem_map_of_mem hv))
    have p := lower (x:=z.succ) (y:=0) (e:=0)
      (b.map (i P)) (carry (i P) m) (get List.mem_cons_self)
    have q := orMember (x:=x.succ) (y:=y.succ) (w:=0) (b.map (i Q)) (carry (i Q) l)
      (carry (i Q) k) (get List.mem_cons_self)
    have a := ap ((ap (extra P u) p).left (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have c := ap ((ap (extra Q u) q).right (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have a' : Pf Λ (P.imp Q) 210 := a.impI.enlarge (of_decide_eq_true rfl) (by decide)
    have c' : Pf Λ (Q.imp P) 210 := c.impI.enlarge (of_decide_eq_true rfl) (by decide)
    have w := a'.andI c' (of_decide_eq_true rfl)
    exact w.allI.impI.enlarge (of_decide_eq_true rfl) (by decide)

private def parts (x y z s t : Fin n) :=
  andF (doubleton x x s) (andF (doubleton x y t) (doubleton s t z))

private def partsAt (U x y z s t : Fin n) :=
  andF (relPair U x x s) (andF (relPair U x y t) (relPair U s t z))

private theorem bothMem (b : Ground Γ U) (mz : Pf Γ (.mem z U) 24)
    (q : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x U) 330 ∧ Pf Γ (.mem y U) 330 := by
  let L := doubleton x y z
  have j := Force.addContext Γ L
  have v : AddSeed.Pf (L::Γ) L 48 := AddSeed.get List.mem_cons_self
  have h := b.env.push L
  have a := (h.leftMem (x:=x) (y:=y) (z:=z) v).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have c := (h.rightMem (x:=x) (y:=y) (z:=z) v).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact ⟨pad ((lower (b.map j) (extra L mz) a).inlineProof q) (by decide),
    pad ((lower (b.map j) (extra L mz) c).inlineProof q) (by decide)⟩

theorem orderedRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 24)
    (my : Pf Γ (.mem y U) 24) (mz : Pf Γ (.mem z U) 24) :
    Bi Γ (ordered x y z) (rel (ordered x y z) U id) K 500 := by
  let P := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let Q := partsAt U.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 U.succ.succ
  let H := L::Γ.map (rename Fin.succ)
  have l := Strong.bind Γ L
  have endMem {Δ : List (HF.Formula (n+2))} (e : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ)
      (v : Pf Δ P 0) :
      Pf Δ (.mem 1 U.succ.succ) 330 ∧ Pf Δ M 330 :=
    bothMem (b.map e) (carry e mz)
      ((v.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl))
  refine Bi.pad (restrictEx (A:=ex P) (B:=Least.refuteAll U.succ Q)
    (d:=378) (e:=390) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · have e := Force.comp (Strong.bind Γ (ex P))
      (Strong.bind (ex P :: Γ.map (rename Fin.succ)) P)
    have m : Pf (ex P :: Γ.map (rename Fin.succ)) (ex P) 0 := get List.mem_cons_self
    exact m.exE (q:=L) (endMem e (get List.mem_cons_self)).1
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · refine Bi.pad (restrictEx (A:=P) (B:=Q) (d:=330) (e:=338)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_) (by decide)
    · exact (endMem (Force.comp l (Strong.bind H P)) (get List.mem_cons_self)).2
    · let j := Strong.bind H M
      let e := Force.comp l j
      have s : Pf (M::H.map (rename Fin.succ)) (.mem 1 U.succ.succ) 24 :=
        get (.tail _ List.mem_cons_self)
      have t : Pf (M::H.map (rename Fin.succ)) M 24 := get List.mem_cons_self
      have c := b.map e
      exact (pair c (carry e mx) (carry e mx) s).and
        ((pair c (carry e mx) (carry e my) t).and (pair c s t (carry e mz)))

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGatePair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional
section


/-! # Relative functionality of the two graphs used in arithmetic -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
open Row.Rejection.Trail.Native (casesAt)
namespace Arithmetic
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m} {x y z w U R i j a b : Fin n} {A B : HF.Formula (n+1)}

open Row.MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair.LeftProof (sameAdd sameMul)
variable {mul : Bool}

private theorem agree (A : Base Γ) (l : Pf Γ (op mul x y a) 0)
    (r : Pf Γ (op mul x y b) 0) : Pf Γ (.eq a b) 23000 := by
  cases mul
  · exact (sameAdd A.facts.data A.facts.compare (x:=x) (y:=y) l.arithmetic r.arithmetic).enlarge
      (by decide) (by decide)
  · exact (sameMul A.facts.data A.facts.compare (x:=x) (y:=y) l.arithmetic r.arithmetic).enlarge
      (by decide) (by decide)

theorem unique (A : Base Γ) (h : Table Γ mul x U R)
    (l : Pf Γ (entry R i a) 0) (r : Pf Γ (entry R i b) 0) :
    Pf Γ (.eq a b) 44000 := by
  have atY (c : Fin n) : price ((entry R i c).imp (op mul x i c)) ≤ K := by
    have s := opSmall mul x i c
    rw [price,depth,AddSeed.entryDepth];unfold K;omega
  let L := op mul x i a
  let M := op mul x i b
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ M)
  have eq := agree (mul:=mul) (x:=x) (y:=i) (a:=a) (b:=b) (A.map e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((eq.inlineProof (extra L ((applies h i b).use r (atY b)))).inlineProof
    ((applies h i a).use l (atY a))) (by decide)

theorem functionalTable (A : Base Γ) (h : Table Γ mul x U R) :
    Pf Γ (functional R) 45000 := by
  let T := ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let L := entry R.succ.succ.succ 2 1
  let J := entry R.succ.succ.succ 2 0
  have fresh {m} (Γ : List (HF.Formula m)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  have e := Force.comp (fresh Γ) (Force.comp (fresh _) (Force.comp (fresh _)
    (Force.comp (Force.addContext T L) (Force.addContext _ J))))
  have z := unique (i:=2) (a:=1) (b:=0) (A.map e) (h.map e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact z.impI.impI.allI.allI.allI.enlarge
    (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega) (by decide)

theorem relBinder (P : HF.Formula (n+1)) (U : Fin n) :
    rel (.all P) U id = .all (.imp (.mem 0 U.succ) (rel P U.succ id)) := by
  rw [rel]
  have eq : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ id) = id := by
    funext i
    exact Fin.cases rfl (fun i => rfl) i
  rw [eq]

theorem relExists (P : HF.Formula (n+1)) (U : Fin n) :
    rel (ex P) U id = Least.refuteAll U (rel P U.succ id) := by
  change rel (.imp (.all (.imp P .bot)) .bot) U id = _
  rw [rel,relBinder]
  rfl

theorem relSize (P : HF.Formula n) (U : Fin n) : depth (rel P U id) ≤ depth P * 2 := by
  induction P with
  | bot | eq | mem => simp only [rel,depth];omega
  | imp a b i j => rw [rel,depth,depth];have u := i U;have v := j U;omega
  | all a i => simp only [relBinder,depth];have u := i U.succ;omega

theorem entryRead (h : Ground Γ U) (lR : Pf Γ (.mem R U) d)
    (lx : Pf Γ (.mem x U) 24) (ly : Pf Γ (.mem y U) 24) :
    Bi Γ (entry R x y) (rel (entry R x y) U id) K (d+600) := by
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 R.succ
  let A := andF (ordered x.succ y.succ 0) M
  let B := andF (rel (ordered x.succ y.succ 0) U.succ id) M
  rw [entry,relExists]
  have sm : depth (ordered x.succ y.succ 0) = 19 := rfl
  have sz := relSize (ordered x.succ y.succ 0) U.succ
  have sa : depth A ≤ 1000 := by simp only [A,depth_and,sm,M,depth];omega
  have sb : depth B ≤ 1000 := by simp only [B,depth_and,M,depth];omega
  refine Bi.pad (restrictEx (A:=A) (B:=B) (U:=U) (d:=d+24+150) (e:=519)
    sa sb ?_ ?_) (by omega)
  · have v : Pf (A::Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
    have e := Strong.bind Γ A
    exact lower (x:=R.succ) (y:=0) (h.map e) (carry e lR) (v.right (fit (sa.trans (by decide))))
  · let e := Strong.bind Γ L
    exact (orderedRead (x:=x.succ) (y:=y.succ) (z:=0) (h.map e)
      (carry e lx) (carry e ly) (get List.mem_cons_self)).and (Bi.refl M)

private theorem entryUnique (A : Base Γ) (G : Ground Γ U) (p : Table Γ mul x U R)
    (v : Pf Γ (.mem i U) 24) (w : Pf Γ (.mem a U) 24) (u : Pf Γ (.mem b U) 24) :
    Pf Γ (rel ((entry R i a).imp ((entry R i b).imp (.eq a b))) U id) 44005 := by
  let L := entry R i a
  let J := entry R i b
  have i' := Force.comp (Force.addContext Γ L) (Force.addContext _ J)
  have z := unique (i:=i) (a:=a) (b:=b) (A.map i') (p.map i')
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h' : Pf Γ (L.imp (J.imp (.eq a b))) 44004 :=
    z.impI.impI.enlarge (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega) le_rfl
  let F := rel L U id
  let H := rel J U id
  have sf : depth F ≤ 48 := (relSize L U).trans (by simp only [L,AddSeed.entryDepth];decide)
  have sh : depth H ≤ 48 := (relSize J U).trans (by simp only [J,AddSeed.entryDepth];decide)
  have r : Bi Γ (L.imp (J.imp (.eq a b))) (F.imp (H.imp (.eq a b))) K 9614 :=
    (entryRead G p.live v w).imp ((entryRead G p.live v u).imp (Bi.refl (.eq a b)))
  exact r.use h' (by simp only [price,L,J,depth,AddSeed.entryDepth];unfold K;omega)

theorem relativeFunctional (A : Base Γ) (b : Ground Γ U)
    (h : Table Γ mul x U R) : Pf Γ (rel (functional R) U id) 65000 := by
  let X := HF.Formula.mem 0 U.succ
  let Y := HF.Formula.mem 0 U.succ.succ
  let Z := HF.Formula.mem 0 U.succ.succ.succ
  let V := X :: Γ.map (rename Fin.succ)
  let W := Y :: V.map (rename Fin.succ)
  let T := Z :: W.map (rename Fin.succ)
  let i := Strong.bind Γ X
  let j := Strong.bind V Y
  let k := Strong.bind W Z
  let e := Force.comp i (Force.comp j k)
  let G := b.map e
  let p := h.map e
  have v : Pf T (.mem 2 U.succ.succ.succ) 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have w : Pf T (.mem 1 U.succ.succ.succ) 24 := get (.tail _ List.mem_cons_self)
  have u : Pf T Z 24 := get List.mem_cons_self
  let P := (entry R.succ.succ.succ 2 1).imp ((entry R.succ.succ.succ 2 0).imp (.eq 1 0))
  let Q := rel P U.succ.succ.succ id
  have qs : depth Q ≤ 60 := (relSize P U.succ.succ.succ).trans
    (by simp only [P,depth,AddSeed.entryDepth];decide)
  have t : Pf T Q 44005 := entryUnique (A.map e) G p v w u
  rw [functional,relBinder,relBinder,relBinder]
  exact t.impI.allI.impI.allI.impI.allI.enlarge
    (by simp only [price,X,Y,Z,depth];unfold K;omega) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNaturalBase
section


/-! # Empty and successor tests on live objects -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y w U : Fin n}

open private guarded from Hub.CodeSiteRankOmegaRules
open private actual from Hub.CodeSiteNumericEmptyBase

theorem emptyRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 0) :
    Bi Γ (empty x) (rel (empty x) U id) K 200 := by
  apply Bi.ofProofs
  · have t := guarded (Γ:=empty x :: Γ) (p:=(HF.Formula.mem 0 x.succ).imp .bot)
      U (of_decide_eq_true rfl) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (empty x) U id
    let P := HF.Formula.mem 0 x.succ
    let Δ := (R :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ (P :: Δ) :=
      fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
    have r : Pf (R::Γ) R 0 := get List.mem_cons_self
    have h : Pf Δ ((HF.Formula.mem 0 U.succ).imp (P.imp .bot)) 2 :=
      r.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have p : Pf (P::Δ) P 0 := get List.mem_cons_self
    have l := lower (x:=x.succ) (y:=0) (b.map i) (carry i mx) p
    exact (ap (ap (extra P h) l) p).impI.allI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem successorRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 0)
    (my : Pf Γ (.mem y U) 0) :
    Bi Γ (successor x y) (rel (successor x y) U id) K 250 := by
  apply Bi.ofProofs
  · have t := guarded (Γ:=successor x y :: Γ)
      (p:=Superhuge.both (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))
      U (of_decide_eq_true rfl) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (successor x y) U id
    have t := actual (b.map (Force.addContext Γ R)) (extra R mx) (extra R my)
      (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNaturalBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNatural
section



/-! # The number predicate in a live region

A live inductive set contains its witnesses for zero and successor, so
transitivity puts them in the region. The same argument applies to the
input of the successor clause. This lets us use the ambient number test
on every set that is inductive in the region. The converse uses the
region's own copy of omega.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y w U : Fin n}
open AddAdvance (induct)
open Iteration (zeroMem stepMem starts closed existsNext)

private theorem startsRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (starts w) (firstIn U w) K 260 := by
  let P := zeroMem w.succ 0
  let G := HF.Formula.mem 0 U.succ
  let Q := andF (rel (empty 0) U.succ id) (.mem 0 w.succ)
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have j := Strong.bind Γ G
  have l := lower (x:=w.succ) (y:=0) (b.map i) (carry i mw)
    (h.right (of_decide_eq_true rfl))
  have r := emptyRead (x:=0) (b.map j) (get List.mem_cons_self)
  exact (restrictEx (A:=P) (B:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    l (r.and (Bi.refl (.mem 0 w.succ)))).pad (by decide)

private theorem nextRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0)
    (mx : Pf Γ (.mem x U) 0) :
    Bi Γ (existsNext w x) (stepIn U w x) K 310 := by
  let P := stepMem w.succ x.succ 0
  let G := HF.Formula.mem 0 U.succ
  let Q := andF (rel (successor x.succ 0) U.succ id) (.mem 0 w.succ)
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have j := Strong.bind Γ G
  have l := lower (x:=w.succ) (y:=0) (b.map i) (carry i mw)
    (h.right (of_decide_eq_true rfl))
  have r := successorRead (x:=x.succ) (y:=0) (b.map j) (carry j mx)
    (get List.mem_cons_self)
  exact (restrictEx (A:=P) (B:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    l (r.and (Bi.refl (.mem 0 w.succ)))).pad (by decide)

private theorem closedRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (closed w) (inside U ((HF.Formula.mem 0 w.succ).imp (stepIn U.succ w.succ 0)))
      K 340 := by
  let M := HF.Formula.mem 0 w.succ
  let G := HF.Formula.mem 0 U.succ
  let A := M.imp (existsNext w.succ 0)
  let Δ := Γ.map (rename Fin.succ)
  have insert : Bi Δ A (G.imp A) K 160 := by
    apply Bi.ofProofs
    · exact (get (Γ:=G::A::Δ) (p:=A) (d:=0) (.tail _ List.mem_cons_self)).impI.impI.enlarge
        (of_decide_eq_true rfl) (by decide)
    · let i := Strong.bind Γ M
      have l := lower (x:=w.succ) (y:=0) (e:=0) (b.map i) (carry i mw) (get List.mem_cons_self)
      have h : Pf (M::(G.imp A)::Δ) (G.imp A) 0 := get (.tail _ List.mem_cons_self)
      have g : Pf (M::(G.imp A)::Δ) G 150 := l.weaken (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact List.mem_cons_self
        exact .tail _ (.tail _ hv))
      exact (ap (ap h g) (get (d:=0) List.mem_cons_self)).impI.impI.enlarge
        (of_decide_eq_true rfl) (by decide)
  have i := Strong.bind Γ G
  have r := nextRead (w:=w.succ) (x:=0) (b.map i) (carry i mw) (get List.mem_cons_self)
  have c := Gate.chain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    insert ((Bi.refl M).imp r).guard
  exact c.all.pad (by decide)

theorem inductRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (induct w) (inductIn U w) K 360 :=
  ((startsRead b mw).and (closedRead b mw)).pad (by decide)

theorem numberIn (b : Ground Γ U) (nx : Pf Γ (number x) 0) :
    Pf Γ (rel (number x) U id) 1100 := by
  let G := HF.Formula.mem 0 U.succ
  let Δ := G :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ G
  have h := inductRead (w:=0) (b.map i) (get List.mem_cons_self)
  have v : Pf Δ ((induct 0).imp (.mem x.succ 0)) 2 :=
    extra G (nx.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  have t := (h.imp (Bi.refl (.mem x.succ 0))).use v (of_decide_eq_true rfl)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem numberRead (b : Ground Γ U) (x : Fin n) :
    Bi Γ (number x) (rel (number x) U id) K 2100 := by
  apply Bi.ofProofs
  · have t := numberIn (x:=x) (b.map (Force.addContext Γ (number x))) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (number x) U id
    have t := numberFromInside (w:=x) (b.map (Force.addContext Γ R)) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNatural
