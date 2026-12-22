import Hub.CodeSiteRankPowerComparison
import Hub.CodeRecognizePacket
import Hub.CodeSiteBuildRows
import Hub.CodeSiteRankUnionProjectionRow
import Hub.CodeHeadSpace
import Hub.ForcingGraphFirstFrame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairReverse
section



/-! # Reading the forced disjunction into the literal pair

At any refinement denying membership, every further refinement
forcing the first equality would activate the first row. This gives
the forced negation needed to use the disjunction. The second
equality now activates the second row at the denying condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryEq)
open Force
open Decide
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {t x y a b z u : Fin n}

namespace PairRows

private theorem noLeft (A : Foundation.Data Γ w) (eqs : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245 + 4)) (no : Pf Γ (notMem w t u z) 512) :
    Pf Γ (notEq w t u x) (Decide.H+1000) := by
  apply pad (belowI (σ:=two u x) (a:=.eq 0 1) (b:=.bot) (d:=Decide.H+950)
    (by decide) ?_) (by decide)
  intro m Δ f i p vp pt ux
  rw [SetArithmetic.two_map] at ux
  have B := A.map i
  have left := ((rows.map i).both (eqs.map i) (w.map f) p).1
  have pa := B.lowerEq (carryValid i vt) vp pt (carryEq i xa)
  have ua := ap (ap (ap (B.here.trans p (f u) (f x) (f a)) vp) ux) pa
  have uz := assignChild B vp (pad left (by decide)) ua
  exact pad (denyMem vp pt (carryNotMem i no) uz) (by decide)

theorem backward (A : Foundation.Data Γ w) (eqs : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245)) (yb : Pf Γ (eqAt w t y b) (2^245))
    (h : Pf Γ (tr w t (three u x y) (orF (.eq 0 1) (.eq 0 2))) 512) :
    Pf Γ (memAt w t u z) (2^247) := by
  apply pad (regular (σ:=two u z) (d:=Decide.H+2100) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qt no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f u) (f z)) 512 := no
  have B := A.map i
  have ca := B.lowerEq (carryValid i vt) vq qt (carryEq i xa)
  have cb := B.lowerEq (carryValid i vt) vq qt (carryEq i yb)
  have a' := noLeft B (eqs.map i) (rows.map i) vq (pad ca (by decide)) n
  have g := carryTr i h
  rw [SetArithmetic.three_map] at g
  have uy := Force.mp (σ:=three (f u) (f x) (f y)) (a:=N (.eq 0 1)) (b:=.eq 0 2)
    (e:=Decide.H+1000) (by decide) g (pad vq (by decide)) (pad qt (by decide)) a'
  have ub := ap (ap (ap (B.here.trans q (f u) (f y) (f b)) vq) uy) cb
  have right := ((rows.map i).both (eqs.map i) (w.map f) q).2
  have uz := assignChild B vq (pad right (by decide)) ub
  exact pad (denyMem vq (self B.order (pad vq (by decide))) n uz) (by decide)

end PairRows
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairReverse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairIntro
section



/-! # Quantifiers in the pairing axiom of the listed universe

Introduce names x and y successively. The guard for y may be supplied
at a stronger condition than the guard for x. Lower the latter to that
condition before asking for the pair. To contradict a denial at p, use
a concrete name z obtained at any q below p. Specialize the denial to z
at p, feed membership at q, then feed the pair law at q itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open Prepared.Tag (closedAt)
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

open private atomicAt targetMap from Hub.CodeSiteBuildRows
open private lower basis from Hub.CodeSiteBuildRows

def PairClaim : HF.Formula 4 :=
  .all (.imp (.mem 0 4) (Order.Compose.iffF (.mem 0 1) (orF (.eq 0 3) (.eq 0 2))))

def PairExists (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    ∀ p x y, Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (memAt (targetSite α) p x U) (2^245) →
    Pf Γ (memAt (targetSite α) p y U) (2^245) →
    Pf Γ (tr (targetSite α) p (Fin.cases y (two x U)) (Core.inside 2 PairClaim)) (2^249)

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt

theorem usePair {e j : Nat} {q : Fin n}
    (A : Foundation.Data Γ w)
    (no : Pf Γ (tr w p (Fin.cases y (two x U)) (.all (.imp (.mem 0 3) (.imp PairClaim .bot)))) 512)
    (v : Pf Γ (Force.valid w q) 512) (link : Pf Γ (Force.edge w q p) h)
    (name : Pf Γ (named w z) d) (mem : Pf Γ (memAt w q z U) e)
    (law : Pf Γ (tr w q (Fin.cases z (Fin.cases y (two x U))) PairClaim) j) :
    Pf Γ .bot (max (max d e) (max (max h j) T) + 16) := by
  let r := max (max d e) (max (max h j) T)
  have lo : 512 ≤ r := by unfold r T; omega
  have all := Force.allE (of_decide_eq_true rfl) no name
  have m : Pf Γ (tr w q (Fin.cases z (Fin.cases y (two x U))) (.mem 0 3)) r := by
    rw [atomicAt]
    exact pad mem (by unfold r; omega)
  have test := Force.mp (of_decide_eq_true rfl) all (pad v lo)
    (pad link (by unfold r; omega)) m
  have self := Force.self A.order (pad v (by decide))
  have done := Force.mp (of_decide_eq_true rfl) test
    (pad v (by omega : 512 ≤ r + 1)) (pad self (by unfold r; omega))
    (pad law (by unfold r; omega))
  rw [botAt] at done
  exact pad done (by unfold r; omega)

private theorem assignment {a b : Nat} (U : Fin 1 → Fin n) (x : Fin n) (y : Fin a)
    (f : Fin n → Fin m) (g : Fin m → Fin a) (k : Fin a → Fin b) :
    k ∘ Fin.cases y (g ∘ (f ∘ Fin.cases x U)) =
      Fin.cases (k y) (two (k (g (f x))) (k (g (f (U 0))))) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

theorem pairingOf (h : PairExists Ω) : Short Ω (closedAt (PureZFCore.sentence .pairing)) := by
  intro n Γ α e U W M u
  rw [←Common.pairAt]
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 2) (Core.inside 2 PairClaim)))))) (2^250)
  refine pad (Decide.forallI (d:=2^249+26) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^249+16) (of_decide_eq_true rfl) ?_
  intro l Λ g j p vp _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap] at vp ⊢
  refine Decide.forallI (d:=2^249+10) (of_decide_eq_true rfl) ?_
  intro b Θ v a y _
  refine Decide.belowI (d:=2^249) (of_decide_eq_true rfl) ?_
  intro c Ξ k t q vq qp hy
  rw [atomicAt,targetMap,targetMap] at hy
  rw [targetMap,targetMap] at vq qp ⊢
  have step := comp a t
  have ext := comp (comp (comp (comp e i) j) a) t
  have z := (((u.map i).map j).map a).map t
  have old := lower (basis ext) (carryValid step vp) vq qp (carryMem step hx)
  rw [assignment]
  exact h ext z q _ _ vq (pad old (by decide)) (pad hy (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairIntro

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
section




/-! # One pair name and both directions of its membership law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Hub.ClassCost

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Order.Compose (iffF)
open private atomicAt from Hub.CodeSiteBuildRows
namespace PairRows

private theorem casesAt (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ (orF (.eq 0 3) (.eq 0 2)) =
    tr w p (three (σ 0) (σ 3) (σ 2)) (orF (.eq 0 1) (.eq 0 2)) := rfl

attribute [local irreducible] Force.tr memAt eqAt

private theorem point (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (σ : Fin 5 → Fin n) (rows : PairRows Γ a b (σ 1)) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p (σ 3) a) (T+4)) (yb : Pf Γ (eqAt w p (σ 2) b) (T+4)) :
    Pf Γ (tr w p σ (iffF (.mem 0 1) (orF (.eq 0 3) (.eq 0 2)))) (2^247+9110) := by
  unfold iffF
  refine Decide.both (σ:=σ)
    (a:=(HF.Formula.mem 0 1).imp (orF (.eq 0 3) (.eq 0 2)))
    (b:=(orF (.eq 0 3) (.eq 0 2)).imp (.mem 0 1)) (d:=2^247+10) A.order vp (by decide) (by decide) ?_ ?_
  · refine belowI (d:=2^247) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [atomicAt] at h
    rw [casesAt]
    have D := A.map i
    have l := D.lowerEq (carryValid i vp) vt tp (carryEq i xa)
    have r := D.lowerEq (carryValid i vp) vt tp (carryEq i yb)
    exact forward D (E.map i) (rows.map i) vt (pad l (by decide)) (pad r (by decide)) h
  · refine belowI (d:=2^247) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [casesAt] at h
    rw [atomicAt]
    have D := A.map i
    have l := D.lowerEq (carryValid i vp) vt tp (carryEq i xa)
    have r := D.lowerEq (carryValid i vp) vt tp (carryEq i yb)
    exact backward D (E.map i) (rows.map i) vt (pad l (by decide)) (pad r (by decide)) h

private theorem guarded (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) 512) (yb : Pf Γ (eqAt w p y b) 512) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (Fin.cases y (two x U))) PairClaim) (2^247+9126) := by
  unfold PairClaim
  refine Decide.forallI (d:=2^247+9120) (by decide) ?_
  intro m Δ f i u _
  refine belowI (d:=2^247+9110) (by decide) ?_
  intro l Ξ g j t vt tp _
  have D := (A.map i).map j
  have v := carryValid j (carryValid i vp)
  have l := D.lowerEq v vt tp (carryEq j (carryEq i xa))
  have r := D.lowerEq v vt tp (carryEq j (carryEq i yb))
  exact point D ((E.map i).map j) _ ((rows.map i).map j) vt l r

theorem law (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) (2^245)) (yb : Pf Γ (eqAt w p y b) (2^245)) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (Fin.cases y (two x U))) PairClaim) (2^248) := by
  have i := Force.addContext Γ (eqAt w p x a)
  have j := Force.addContext (eqAt w p x a :: Γ) (eqAt w p y b)
  have ans := guarded (x:=x) (y:=y) ((A.map i).map j) ((E.map i).map j)
    ((rows.map i).map j) (carryValid j (carryValid i vp))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) U
  exact pad ((ans.inlineProof (Order.extra _ yb)).inlineProof xa) (by decide)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionPair
section



/-! # Empty-tag Kuratowski names at the actual head condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered


variable {x s z : Fin n}

abbrev doubleAt (w : Site n) (p x y z : Fin n) :=
  tr p w.carrier w.order (three x y z) (doubleton 0 1 2)

/-- The pointwise content of the ground pair proof has no quantifier.
Its restricted and unrestricted translations coincide definitionally.
Here the outer binder accepts every name. -/
theorem doubleFromRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (r : PairRows Γ x y z) :
    Pf Γ (doubleAt w p x y z) (2^248) := by
  unfold doubleAt doubleton
  refine pad (d:=2^247+9110+4) ?_ (by decide)
  apply introEvery (by decide +kernel)
  intro m Δ f j u
  let v : Fin 5 → Fin m := Fin.cases u (Fin.cases (f z) (three (f y) (f x) u))
  have q := carryValid j vp
  have a := A.map j
  have result := PairRows.point (a:=f x) (b:=f y) a (E.map j) v (r.map j) q
    (pad (ap (a.here.refl _ _) q) (by decide)) (pad (ap (a.here.refl _ _) q) (by decide))
  exact result

theorem indexDouble {k : Nat} (σ : Fin k → Fin n) (x u v : Fin k) :
    tr p w.carrier w.order σ (doubleton x u v) =
      doubleAt w p (σ x) (σ u) (σ v) := by
  rw [show doubleton x u v = rename (three x u v) (doubleton 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

private def core : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem pairFromRows (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (vp : Pf Γ (Force.valid w p) 512)
    (one : PairRows Γ x x s) (both : PairRows Γ x y t) (outer : PairRows Γ s t z) :
    Pf Γ (pairAt w p x y z) (2^248+6200) := by
  let vec : Fin 5 → Fin n := Fin.cases t (Fin.cases s (three x y z))
  have h₁ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 2 1)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp one
  have h₂ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 3 0)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp both
  have h₃ : Pf Γ (tr p w.carrier w.order vec (doubleton 1 0 4)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp outer
  have tail := forceBoth (P:=doubleton (2:Fin 5) 3 0) (S:=doubleton 1 0 4)
    A O vp (.inl (.every .arrow)) (.every .arrow) (by decide +kernel) h₂ h₃
  have v := forceBoth (P:=doubleton (2:Fin 5) 2 1)
    (S:=andF (doubleton 2 3 0) (doubleton 1 0 4)) A O vp
    (.inl (.every .arrow)) .arrow (by decide +kernel) h₁ tail
  have a := forceEx (φ:=core) (σ:=Fin.cases s (three x y z)) (i:=t)
    O vp .arrow (by decide +kernel) v
  change Pf Γ (tr p w.carrier w.order (three x y z) (ex (ex core))) _
  have b := forceEx (φ:=ex core) (σ:=three x y z) (i:=s)
    O vp .arrow (by decide +kernel) a
  exact pad b (by decide)

/-- The legal-move formula ignores the pair-code slot. The actual code
can therefore be supplied after the move has been established. -/
theorem changePair (z : Fin n) {i : Fin n}
    (law : Pf Γ (moveAt w p i a y b κ X U B T t) d) :
    Pf Γ (moveAt w p i a y z κ X U B T t) d := by
  let skip : Fin 10 → Fin 10 := fun j => if j = 3 then 2 else j
  let v : Fin n → Fin 10 → Fin n := fun l => Fin.cases i (arguments a y l κ X U B T t)
  have h : v b ∘ skip = v z ∘ skip := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))
  have same (l : Fin n) : tr p w.carrier w.order (v l) allowed =
      tr p w.carrier w.order (v l ∘ skip) allowed := by
    rw [←reindex]
    rfl
  change Pf Γ (tr p w.carrier w.order (v z) allowed) d
  rw [same z,←h,←same b]
  exact law

theorem carryMove {i : Fin n} (j : Force.extend f Γ Δ)
    (law : Pf Γ (moveAt w p i a y b κ X U B T t) d) :
    Pf Δ (moveAt (w.map f) (f p) (f i) (f a) (f y) (f b)
      (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  have h : f ∘ (Fin.cases i (arguments a y b κ X U B T t)) =
      Fin.cases (f i) (arguments (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t)) := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))
  have u := carryAt j law
  rw [h] at u
  exact u

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionBounded
section



/-! # An in-range legal move gives a DC entry, with a uniform bound on the pair names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.Equation (Unions openOne joinIntro)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  from Hub.ForcingHierarchyTable
open DecoderArithmetic.Values (closedMap)
open Normal (withProduct ProductBound)
open Decide.Graph (carryPair)
variable {ε S D L M W : Fin n} {k : Nat}

open private productAt from Hub.CodeHeadSpace
open Atoms.EqLogic (memAt)
variable {x i : Fin n} {h : Nat}

/-- Use the same empty tag on both rows. -/
private theorem withDouble (pair : Order.pairLaw n ∈ Γ)
    (blank : Pf Γ (empty ε) 0) (layer : Layer Γ ε S D)
    (ix : Pf Γ (.mem x S) k) (iy : Pf Γ (.mem y S) k) (sm : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Pf Δ (.mem z (f D)) (k+1024) →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 228 d+144) := by
  refine pad (openOne (e:=max 228 d+96) (Order.makePairs pair x ε)
    (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Θ j l
  refine pad (openOne (e:=max 4 d+48) (Order.makePairs (carryPair j pair) y.succ ε.succ)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans sm) ?_) (by omega)
  intro Ξ u r
  have ju := comp j u
  refine openOne (e:=d) (Atoms.Equation.makeSet (carryPair ju pair) 1 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact sm) ?_
  intro Φ v o
  have all := comp ju v
  have l' : Pf Φ (op x.succ.succ.succ ε.succ.succ.succ 2) 0 := carry (comp u v) l
  have r' : Pf Φ (op y.succ.succ.succ ε.succ.succ.succ 1) 0 := carry v r
  rw [Line.rename_comp,Line.rename_comp]
  have m := layer all _ _ 2 1 0 (carry all ix) (carry all iy) l' r' o
  exact go all 0 ⟨ε.succ.succ.succ,2,1,carry all blank,l',r',pad o (by decide)⟩ m

theorem Carrier.withPair (space : Carrier Γ w ε S H) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (.mem x S) k) (iy : Pf Γ (.mem y S) k) (sm : depth Q ≤ 256)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (pairAt (w.map f) (f p) (f x) (f y) b) (2^248+6200) →
      (∀ {j} {Λ : List (HF.Formula j)} {g : Fin m → Fin j}, Force.extend g Δ Λ →
        ∀ c r, Pf Λ (doubleton (g (f p)) (g (f p)) c) 0 →
          Pf Λ (op (g b) c r) 0 → Pf Λ (.mem r (g (f H))) (k+3200)) →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 228 d + 432) := by
  obtain ⟨D,M,T,l,u,pt,tags⟩ := space.levels
  refine pad (withDouble (d:=max 228 d+288) pair space.blank l ix ix sm ?_) (by omega)
  intro m Δ f j s one sl
  refine pad (withDouble (d:=max 228 d+144) (carryPair j pair)
    (carry j space.blank) (Layer.map l j) (carry j ix) (carry j iy)
    ((depth_rename ..).le.trans sm) ?_) (by omega)
  intro m' Λ g z t both tl
  have jz := comp j z
  refine withDouble (d:=d) (carryPair jz pair) (carry jz space.blank)
    (Layer.map u jz) (carry z sl) tl (by rw [depth_rename,depth_rename]; exact sm) ?_
  intro m'' Θ q w' b outer bm
  have a := comp jz w'
  rw [Line.rename_comp,Line.rename_comp]
  have proof := pairFromRows (A.map a) (O.map a) (E.map a) (carryValid a vp)
    (one.map (comp z w')) (both.map w') outer
  refine go a b proof ?_
  intro j' Ψ g' h c r tag ord
  have all := comp a h
  have v := carryValid all vp
  have t := Hierarchy.FirstHead.doubleMem (A:=g' (q (g (f w.carrier))))
    (B:=g' (q (g (f T)))) (E.map all) (carry all pt) (pad tag (by decide)) v v
  exact pad (productAt (ProductBound.map tags all) (carry h bm) t ord) (by omega)

/-- No pair name or row evidence is required from the caller. -/
theorem Carrier.produce (space : Carrier Γ w ε S H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (.mem a S) k) (iy : Pf Γ (.mem y S) k)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i a y b κ X U B T t) e) :
    Pf Γ (Link w p R a y) (max (max d e) (max k (2^248))+13000) := by
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three R a y)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (space.withPair (d:=max (max d e) (max k (2^248))+12000)
    A O E pair vp ix iy (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f j b' o room
  have l := insert (mapTable table j) (A.map j) (O.map j) (carryPair j pair)
    (carryValid j vp) (Foundation.carryMem j idx) o (changePair b' (carryMove j law)) room
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  exact pad l (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionBounded

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionGround
section


/-! # Reserve the transition bound from the sequence space and the value name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.Equation (Unions openOne joinIntro)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  from Hub.ForcingHierarchyTable
open DecoderArithmetic.Values (closedMap)
open Normal (withProduct ProductBound)
open Decide.Graph (carryPair)
variable {ε S D L M W : Fin n} {k : Nat}

open Atoms.Equation (bounded join allBounded domainDepth boundsDepth)
open Atoms.EqLogic (memAt)
variable {I i : Fin n} {h : Nat}

/-- I is a single ground bound on normalized histories. The other
argument X is the value *name*. We use a ground bound on all active
children of X so their representatives may be chosen later. -/
structure Ground (Γ : List (HF.Formula n)) (w : Site n) (I X H : Fin n) : Prop where
  data : ∃ D M S ε, Pf Γ (bounded w D X) 24 ∧ Pf Γ (doubleton I D M) 48 ∧
    Pf Γ (join M S) 0 ∧ Carrier Γ w ε S H

theorem Ground.map (u : Ground Γ w I X H) (j : Force.extend f Γ Δ) :
    Ground Δ (w.map f) (f I) (f X) (f H) := by
  obtain ⟨D,M,S,ε,x,r,t,c⟩ := u.data
  exact ⟨f D,f M,f S,f ε,carry j x,carry j r,carry j t,c.map j⟩

theorem withGround (w : Site n) (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Ground Δ (w.map f) (f I) (f X) H → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+960) := by
  let l := max 626 d
  refine pad (openOne (e:=l+912) (allBounded E pair un w X X)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Δ j both
  have bd := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  refine pad (openOne (q:=.bot) (e:=l+864) (Atoms.Equation.makeSet (carryPair j pair) I.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Θ k mix
  have jk := comp j k
  refine pad (openOne (q:=.bot) (e:=l+816) ((un.map jk).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Λ a union
  have f := comp jk a
  have e : Pf Λ (ex (empty 0)) 512 := carry f zero
  refine pad (openOne (q:=.bot) (e:=l+768) e (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Ξ u blank
  have v := comp f u
  refine pad (withCarrier (d:=d) (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ))
    1 (E.map v) (carryPair v pair) (un.map v) (closedMap v pwr) blank ?_) (by unfold l; omega)
  intro m Φ g z H carrier
  have k₁ := comp u z
  have k₂ := comp a k₁
  exact go (comp v z) H ⟨g 3,g 2,g 1,g 0,carry (comp k k₂) bd,
    pad (carry k₂ mix) (by decide),carry k₁ union,carrier⟩

theorem Ground.produce (u : Ground Γ w I X H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (aI : Pf Γ (.mem a I) 513)
    (act : Pf Γ (Atoms.EqLogic.active w p y X) h)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i a y b κ X U B T t) e) :
    Pf Γ (Link w p R a y) (max (max d e) (max h (2^248))+14000) := by
  obtain ⟨D,M,S,ε,bd,mix,un,c⟩ := u.data
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=y)
    (Order.extra (Atoms.EqLogic.active w p y X) bd) (get List.mem_cons_self)).inlineProof act
  have x := joinIntro un (E.leftMem mix) aI
  have y' := joinIntro un (E.rightMem mix) yD
  exact pad (c.produce (k:=h+600) table A O E pair vp
    (pad x (by omega)) (pad y' (by omega)) idx law) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionTransport
section



/-! # Returning a transition on the history supplied by the DC caller -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open GraphKit (depth)
open Force (Pf Site get pad ap carryValid)
open Atoms.EqLogic (memAt eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
namespace Dependent.Transition
variable {n d e h k : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {κ X U B T t R H p b a y s I i : Fin n}

/-- The normalized history is used only to write the row of the bounded
relation. The returned edge has the caller's original argument. -/
theorem Ground.transport (u : Ground Γ w I X H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (aI : Pf Γ (.mem a I) 513)
    (act : Pf Γ (Atoms.EqLogic.active w p y X) h)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i s y b κ X U B T t) e)
    (eq : Pf Γ (eqAt w p s a) k) :
    Pf Γ (Link w p R s y) (max (max d e) (max h (max (k+Force.T+1) (2^248)))+20000) := by
  let l := k+Force.T+1
  have big : Force.T+1 ≤ l := by unfold l; omega
  have sa : Pf Γ (eqAt w p s a) l := pad eq (by unfold l; omega)
  have as' : Pf Γ (eqAt w p a s) l := by
    have j := Force.addContext Γ (eqAt w p s a)
    have r : Pf (eqAt w p s a :: Γ) (eqAt w p a s) Force.T :=
      (A.map j).symmetry (carryValid j vp) (get List.mem_cons_self)
    exact pad (r.inlineProof eq) (by unfold l; omega)
  have refl (x : Fin n) : Pf Γ (eqAt w p x x) l :=
    pad (ap (A.here.refl p x) vp) (by unfold Force.T at *; omega)
  have arg : EqualAt Γ w p (arguments s y b κ X U B T t) (arguments a y b κ X U B T t) l :=
    ⟨Fin.cases sa (fun j => refl (arguments s y b κ X U B T t j.succ)),
      Fin.cases as' (fun j => refl (arguments s y b κ X U B T t j.succ))⟩
  have sz : depth allowed ≤ 140 := by decide +kernel
  let D := max (max d e) (max h (max l (2^248)))
  have hl : l ≤ D := le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have hd : d ≤ D := le_trans (le_max_left ..) (le_max_left ..)
  have he : e ≤ D := le_trans (le_max_right ..) (le_max_left ..)
  have hh : h ≤ D := le_trans (le_max_left ..) (le_max_right ..)
  have hm : 2^248 ≤ D := le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
  have move : Pf Γ (moveAt w p i a y b κ X U B T t) (D+5181) :=
    pad (ap ((arg.fresh A vp i big).transfer A vp big sz) law) (by omega)
  have found := u.produce table A O E pair vp aI act idx move
  have back : EqualAt Γ w p (three R a y) (three R s y) l :=
    ⟨Fin.cases (refl R) (Fin.cases as' (Fin.cases (refl y) (fun j => j.elim0))),
      Fin.cases (refl R) (Fin.cases sa (Fin.cases (refl y) (fun j => j.elim0)))⟩
  have sl : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  change Pf Γ (Link w p R s y) (D+20000)
  exact pad (ap (back.transfer A vp big sl) found) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionTransport

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRead
section



/-! # Decoding the two checked coordinates of a forced history row -/
set_option pp.maxSteps 3000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open private lower from Hub.CodeSiteBuildRows
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p I X B V H A i x r y z j J Y : Fin n}

private theorem openChecked (E : Order.EqEnv Γ) (parent : Pf Γ (checkAt z X) 512)
    (a : Pf Γ (Atoms.EqLogic.active w p y z) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f X)) 24 → Pf Δ (checkAt (f y) b) 24 → Pf Δ .bot d) :
    Pf Γ .bot (max 1360 d + 48) := by
  have h := Decide.Graph.decode (w:=w) (p:=p) E parent a
  let P := andF (.mem 0 X.succ) (checkAt y.succ 0)
  have k : Order.Compose.Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,by unfold P; rw [depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
  exact h.exE (q:=.bot) (go (Order.added P Γ) 0 k.left.pf k.right.pf)
    (by have := Decide.childDepth y X; unfold Decide.childAt at this; unfold price K; omega)
    (by change 24 + 64 ≤ K; decide)

attribute [local irreducible] eqAt memAt checkAt

/-- At a refinement the delivered value has an actual ground
representative and is forced equal to the check of that very value. -/
theorem readMember (E : Order.EqEnv Γ) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (c : Pf Γ (checkAt Y X) 512) (h : Pf Γ (memAt w p y Y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x a, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (.mem x (f X)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (eqAt (w.map f) q (f y) a) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 208) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (o.refl p) vp) (by decide)
  refine pad (Foundation.witness (w:=w) (p:=p) (q:=p) (x:=y) (y:=Y)
    (k:=max 1360 e+48) h (pad vp (by decide)) pp ?_) (by omega)
  intro m Δ f i q a vq qp act eq
  refine openChecked (w:=w.map f) (p:=q) (E.map i) (carryCheck i c) act ?_
  intro l Ξ g k x hx cx
  exact go (comp i k) (g q) x (g a) (carryValid k vq) (carryEdge k qp)
    hx cx (carryEq k eq)

/-- When the length itself is given by forced membership in the
checked ordinal, decode it first. The resulting bound on i is
independent of the representative chosen for the length. -/
theorem readIndex (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24) (c : Pf Γ (checkAt J I) 512)
    (hj : Pf Γ (memAt w p j J) d) (hi : Pf Γ (memAt w p i j) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x a, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (.mem x (f I)) 54 → Pf Δ (checkAt a x) 24 →
      Pf Δ (eqAt (w.map f) q (f i) a) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^244)) e + 1100) := by
  refine pad (readMember (e:=max (max d (2^244)) e+892) E o vp c hj ?_) (by omega)
  intro m Δ f a q y b vq qp hy cb eq
  have v := carryValid a vp
  have u := D.map a
  have l := lower u v vq qp (carryMem a hi)
  have ix := Decide.transport (x:=f i) (y:=f i) (z:=f j) (t:=b)
    u vq (ap (u.here.refl q (f i)) vq) eq l
  refine pad (readMember (e:=e) (E.map a) (o.map a) vq (pad cb (by decide)) ix ?_)
    (by unfold Force.T; omega)
  intro l Θ g k r x t vr rq hx ct et
  have ak := comp a k
  have vq' := carryValid k vq
  have qp' := carryEdge k qp
  have rp := chainJoin (p:=g (f p)) (q:=g q) (u:=r)
    (o.map ak) (carryValid ak vp) vq' vr rq qp'
  have O := carry ak ord
  rw [Order.Compose.renOrd] at O
  have hy' : Pf Θ (.mem (g y) (g (f I))) 24 := carry k hy
  have hx' := Order.Compose.trans O hy' hx
  exact go ak r x t vr (pad rp (by decide)) hx' ct et

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows
section



/-! # Reading a member of an arbitrary forced sequence

The no-stray-elements clause identifies the member densely with an
ordered pair. Both endpoint memberships hold at the same refinement.
-/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (History openEx openBoth)
open Q5Bounds.Choice (seqFormula)
open private lower from Hub.CodeSiteBuildRows
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin k → Fin n} {a b : HF.Formula k}
  {p I X B V H A i x r y z : Fin n}

abbrev IsPair (w : Site n) (p x y z : Fin n) :=
  F p w.carrier w.order (three x y z) (ordered 0 1 2)

/-- The first conjunct may be atomic. A proof of the second
conjunct at a later condition suffices. -/
theorem takeRight (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (sz : depth (andF a b) ≤ 140) (yes : Pf Γ (F p w.carrier w.order σ (andF a b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have k : Pf Γ (F p w.carrier w.order σ (.imp a (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp _
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro j Ξ g l q vq qr bq
    have h := comp i l
    have qp := chainJoin (o.map h) (carryValid h vp)
      (pad (carry l vr) (by decide)) (pad vq (by decide)) qr (carry l rp)
    exact go h q vq (pad qp (by decide)) bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp a (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

theorem takeMember {j u : Fin k} (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (sz : depth (andF (.mem j u) b) ≤ 140)
    (yes : Pf Γ (F p w.carrier w.order σ (andF (.mem j u) b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q (f (σ j)) (f (σ u))) (2^244+4) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have k : Pf Γ (F p w.carrier w.order σ (.imp (.mem j u) (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp ar
    have m₀ : Pf Δ (memAt (w.map f) r (f (σ j)) (f (σ u))) 0 := ar
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro j Ξ g l q vq qr bq
    have h := comp i l
    have vr' := pad (carry l vr) (by decide : 0 ≤ 512)
    have v := pad vq (by decide : 0 ≤ 512)
    have qp := chainJoin (o.map h) (carryValid h vp) vr' v qr (carry l rp)
    have up := carryMem l m₀
    have down := lower (D.map h) vr' v qr up
    exact go h q vq (pad qp (by decide)) down bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp (.mem j u) (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp (.mem j u) (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

def row : HF.Formula 6 :=
  andF (.mem 1 4) (andF (.mem 0 5) (ordered 1 0 2))

def noStrays : HF.Formula 3 := .all (.imp (.mem 0 1) (ex (ex row)))

private def supplies : HF.Formula 3 :=
  .all (.imp (.mem 0 2) (ex (andF (.mem 0 4) (entry 2 1 0))))

def AtPair (Γ : List (HF.Formula n)) (w : Site n) (p I X z : Fin n) (e : Nat)
    (slack : Nat := 64) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j u, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239+slack) →
      Pf Δ (memAt (w.map f) q j (f I)) (2^245) →
      Pf Δ (memAt (w.map f) q u (f X)) (2^245) →
      Pf Δ (IsPair (w.map f) q j u (f z)) 0 → Pf Δ .bot e

private theorem rowPair {σ : Fin 6 → Fin n}
    (h : Pf Γ (F p w.carrier w.order σ (ordered 1 0 2)) 0) :
    Pf Γ (IsPair w p (σ 1) (σ 0) (σ 2)) 0 := by
  rw [show ordered (1:Fin 6) 0 2 = rename (three 1 0 2) (ordered 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at h
  exact h

private theorem memberAt {σ : Fin 4 → Fin n}
    (h : Pf Γ (memAt w p (σ 0) (σ 1)) d) :
    Pf Γ (F p w.carrier w.order σ (.mem 0 1)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem openRow (D : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (F p w.carrier w.order (Fin.cases z (three y I X)) (ex (ex row))) d)
    (go : AtPair Γ w p I X z e 40) :
    Pf Γ .bot (max (max d (2^239)) e + 100) := by
  refine pad (openEx (e:=max (2^239) e+69) o vp (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q j vq qp h₁
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^239) e+50) (o.map i) v (by decide +kernel) h₁ ?_) (by omega)
  intro l Θ g a r u vr rq h₂
  have ia := comp i a
  have v' := pad vr (by decide : 0 ≤ 512)
  have rp := chainJoin (o.map ia) (carryValid ia vp) (carry a v) v' rq (carry a qp)
  unfold row at h₂
  refine pad (takeMember (e:=max (2^239) e+25) (j:=1) (u:=4) (D.map ia) (o.map ia) v'
    (by decide +kernel) h₂ ?_) (by omega)
  intro b Λ t c s vs sr ji h₃
  have iac := comp ia c
  have v'' := pad vs (by decide : 0 ≤ 512)
  have sp := chainJoin (o.map iac) (carryValid iac vp) (carry c v') v'' sr (carry c rp)
  refine pad (takeMember (e:=e) (j:=0) (u:=5) (D.map iac) (o.map iac) v''
    (by decide +kernel) h₃ ?_) (by omega)
  intro b' Φ l' k q' vq' qs ux h₄
  have allSteps := comp iac k
  have v₄ := pad vq' (by decide : 0 ≤ 512)
  have vs' := carryValid k v''
  have q'p := chainJoin (o.map allSteps) (carryValid allSteps vp) vs' v₄ qs (carry k sp)
  have hi := carryMem k ji
  have ji' := lower (D.map allSteps) vs' v₄ qs hi
  exact go allSteps q' (l' (t (g j))) (l' (t u)) v₄ (pad q'p (by decide))
    (pad ji' (by decide)) (pad ux (by decide)) (rowPair (w:=w.map (l' ∘ t ∘ g ∘ f)) h₄)

/-- Specialize the final conjunct of Seq at an arbitrary forced member.
The pair witnesses can be chosen after any prior refinement. -/
theorem readHistory (D : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (History w p I X y) (2^245))
    (m₀ : Pf Γ (memAt w p z y) (2^245)) (go : AtPair Γ w p I X z e) :
    Pf Γ .bot (max (2^245) e + 200) := by
  change Pf Γ (F p w.carrier w.order (three y I X)
    (andF (functional 0) (andF supplies noStrays))) _ at h
  refine pad (takeRight (e:=max (2^245) e+150) o vp (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q vq qp yes
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (takeRight (e:=max (2^245) e+125) (o.map i) v
    (by decide +kernel) yes ?_) (by omega)
  intro l Θ g a r vr rq tail
  have ia := comp i a
  have v' := pad vr (by decide : 0 ≤ 512)
  have rp := chainJoin (o.map ia) (carryValid ia vp) (carry a v) v' rq (carry a qp)
  have mem := lower (D.map ia) (carryValid ia vp) v' rp (carryMem ia m₀)
  unfold noStrays at tail
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at tail
  have h₁ := everyAt (by decide +kernel) tail (g (f z))
  have z₁ := applyAt (by decide +kernel) h₁ vr (ap ((o.map ia).refl r) vr)
    (memberAt (w:=w.map (g ∘ f))
      (σ:=Fin.cases (g (f z)) (three (g (f y)) (g (f I)) (g (f X)))) mem)
  refine pad (openRow (e:=e) (D.map ia) (o.map ia) v' z₁ ?_) (by unfold Force.T; omega)
  intro b Λ t c u j x vu ur ji hx o₁
  have iac := comp ia c
  have up := chainJoin (o.map iac) (carryValid iac vp) (carry c v') vu ur (carry c rp)
  exact go iac u j x vu (pad up (by decide)) ji hx o₁

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCoordinates
section




/-! # A common refinement for both coordinates of a history entry

The index is decided before the second coordinate. Persist the equation
for that index, and the ordered-pair assertion about the original name,
to the condition where the second coordinate is decided.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Dependent (History)
open Dependent.Transition (pairBelow)
open private lower from Hub.CodeSiteBuildRows
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q I X i x a b u v z j J Y s : Fin n}

def AtCoordinates (Γ : List (HF.Formula n)) (w : Site n) (p I X z : Fin n)
    (e : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q i x a b u v, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239+80) →
      Pf Δ (.mem i (f I)) 24 → Pf Δ (.mem x (f X)) 24 →
      Pf Δ (checkAt a i) 24 → Pf Δ (checkAt b x) 24 →
      Pf Δ (eqAt (w.map f) q u a) 512 → Pf Δ (eqAt (w.map f) q v b) 512 →
      Pf Δ (IsPair (w.map f) q u v (f z)) 0 → Pf Δ .bot e

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt checkAt

private theorem carried (f : Fin n → Fin m) (k : Force.extend f Γ Δ)
    (h : Pf Γ (IsPair w p u v z) d) :
    Pf Δ (IsPair (w.map f) (f p) (f u) (f v) (f z)) d := by
  have c := carryAt (σ:=three u v z) (a:=ordered (0:Fin 3) 1 2) k h
  rw [SetArithmetic.three_map] at c
  exact c

/-- Cuts return all local hypotheses at the grades expected by the
ground product test and the equality rules. -/
private theorem supply (go : AtCoordinates Γ w p I X z e)
    (k : Force.extend f Γ Δ) {q i x a b u v : Fin m}
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239+80))
    (hi : Pf Δ (.mem i (f I)) 54) (hx : Pf Δ (.mem x (f X)) 24)
    (ci : Pf Δ (checkAt a i) 24) (cx : Pf Δ (checkAt b x) 24)
    (left : Pf Δ (eqAt (w.map f) q u a) (2^244+4))
    (right : Pf Δ (eqAt (w.map f) q v b) 512)
    (pair : Pf Δ (IsPair (w.map f) q u v (f z)) (2^239+436)) :
    Pf Δ .bot (e+2^245) := by
  let Θ := HF.Formula.mem i (f I) :: eqAt (w.map f) q u a ::
    IsPair (w.map f) q u v (f z) :: Δ
  have incl : ∀ p ∈ Δ, p ∈ Θ := fun _ h => .tail _ (.tail _ (.tail _ h))
  have l : Force.extend f Γ Θ := fun r hr => incl _ (k r hr)
  have h := go l q i x a b u v (vq.weaken incl) (qp.weaken incl)
    (get List.mem_cons_self) (hx.weaken incl) (ci.weaken incl) (cx.weaken incl)
    (get (.tail _ List.mem_cons_self)) (right.weaken incl)
    (get (.tail _ (.tail _ List.mem_cons_self)))
  have h' := h.inlineProof (hi.weaken (fun _ t => .tail _ (.tail _ t)))
  have h'' := h'.inlineProof (left.weaken (fun _ t => .tail _ t))
  exact pad (h''.inlineProof pair) (by omega)

/-- Decode the index in the checked length and then decide the value.
No choice of a simultaneous family of conditions is required. -/
private theorem decideRow (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (c : Pf Γ (checkAt J I) 512) (y : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245)) (go : AtCoordinates Γ w p I X z e) :
    AtPair Γ w p j Y z (max (2^246) e + 2^245 + 1400) := by
  intro m Δ f k q u v vq qp uj vy pair
  have v₀ := carryValid k vp
  have len := lower (D.map k) v₀ vq qp (carryMem k hj)
  have ord' := carry k ord
  rw [Order.Compose.renOrd] at ord'
  refine pad (readIndex (d:=2^246) (e:=max (2^246) e+2^245+208)
    (E.map k) (D.map k) (o.map k) vq ord' (carryCheck k c)
    (pad len (by decide)) (pad uj (by decide)) ?_) (by omega)
  intro l Θ g t r i a vr rq hi ci ei
  have kt := comp k t
  have vq' := carryValid t vq
  have yy := lower (D.map kt) vq' vr rq (carryMem t vy)
  have pr := pairBelow (o.map kt) vq' vr rq (carried g t pair)
  have qp' := carryEdge t qp
  have rp := chainJoin (o.map kt) (carryValid kt vp) vq' vr rq qp'
  refine pad (readMember (e:=e+2^245) (E.map kt) (o.map kt) vr
    (carryCheck kt y) yy ?_) (by unfold Force.T; omega)
  intro l' Ξ h n' s x b vs sr hx cx ex'
  have full := comp kt n'
  have vr' := carryValid n' vr
  have left := (D.map full).lowerEq vr' vs sr (carryEq n' ei)
  have ps := pairBelow (o.map full) vr' vs (pad sr (by decide)) (carried h n' pr)
  have rp' := carryEdge (w:=w.map (g ∘ f)) n' rp
  have sp := chainJoin (o.map full) (carryValid full vp) vr' vs sr rp'
  exact supply (q:=s) (i:=h i) (x:=x) (a:=h a) (b:=b)
    (u:=h (g u)) (v:=h (g v)) go full vs (pad sp (by decide)) (carry n' hi) hx
    (carryCheck n' ci) cx left ex' ps

theorem readCoordinates (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (c : Pf Γ (checkAt J I) 512) (y : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (hz : Pf Γ (memAt w p z s) (2^245)) (go : AtCoordinates Γ w p I X z e) :
    Pf Γ .bot (max (2^246) e + 2^245 + 1600) := by
  exact pad (readHistory D o vp hist hz (decideRow E D o vp ord c y hj go)) (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCoordinates

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble
section



/-! # Extensionality of forced doubletons at a head

An arbitrary active child of one doubleton must belong to the other.
At a condition denying this membership, open both membership laws.
Their disjunctions can be compared using just transitivity of forced
equality on the two endpoints. All names here are unrestricted.
-/
set_option pp.maxSteps 2300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Source.Forcing.Realize
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq included)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (openBoth)
open Dependent.Transition (doubleAt)
open Decide (notMem notEq carryNotMem carryNotEq denyEq denyMem)
open private lower from Hub.CodeSiteBuildRows
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Power.Recode.equality from Hub.CodeSiteRankPowerComparison
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c : Fin n}

namespace Double

private abbrev eitherAt (w : Site n) (p x u v : Fin n) :=
  Force.tr w p (three x u v) (orF (.eq 0 1) (.eq 0 2))

private theorem exclude (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p u a) (2^245+4)) (no : Pf Γ (notEq w p x a) 512) :
    Pf Γ (notEq w p x u) (2^245+100) := by
  refine pad (Decide.belowI (σ:=two x u) (a:=.eq 0 1) (b:=.bot)
    (d:=2^245+90) (by decide) ?_) (by decide)
  intro m Δ f k q vq qp xu
  rw [SetArithmetic.two_map] at xu
  have B := A.map k
  have ua := B.lowerEq (carryValid k vp) vq qp (carryEq k h)
  have xa := ap (ap (ap (B.here.trans q (f x) (f u) (f a)) vq) xu) ua
  exact pad (denyEq vq qp (carryNotEq k no) xa) (by decide)

private theorem shift (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (eqAt w p u a) (2^245)) (r : Pf Γ (eqAt w p v b) (2^245))
    (h : Pf Γ (eitherAt w p x u v) (2^245)) :
    Pf Γ (eitherAt w p x a b) (2^245+120) := by
  refine Decide.belowI (σ:=three x a b) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
    (d:=2^245+110) (by decide) ?_
  intro m Δ f k q vq qp no
  rw [SetArithmetic.three_map] at no ⊢
  have B := A.map k
  have ua := B.lowerEq (carryValid k vp) vq qp (carryEq k l)
  have vb := B.lowerEq (carryValid k vp) vq qp (carryEq k r)
  have neg := exclude (x:=f x) B vq ua no
  have hh := Force.carryTr k h
  rw [SetArithmetic.three_map] at hh
  have xv := Force.mp (σ:=three (f x) (f u) (f v)) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
    (e:=2^245+100) (by decide) hh (pad vq (by decide)) (pad qp (by decide)) neg
  exact pad (ap (ap (ap (B.here.trans q (f x) (f v) (f b)) vq) xv) vb) (by decide)

private abbrev vec (x u v z : Fin n) : Fin 4 → Fin n := Fin.cases x (three u v z)
private def casesF : HF.Formula 4 := orF (.eq 0 1) (.eq 0 2)
private def fw : HF.Formula 4 := .imp (.mem 0 3) casesF
private def bw : HF.Formula 4 := .imp casesF (.mem 0 3)
private theorem vecMap (f : Fin n → Fin m) (x u v z : Fin n) :
    f ∘ vec x u v z = vec (f x) (f u) (f v) (f z) := by
  have h : f ∘ vec x u v z = Fin.cases (f x) (f ∘ three u v z) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [h,SetArithmetic.three_map]

private theorem point (x : Fin n) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (doubleAt w p u v z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (tr q (f w.carrier) (f w.order) (vec (f x) (f u) (f v) (f z)) fw) (2^240) →
      Pf Δ (tr q (f w.carrier) (f w.order) (vec (f x) (f u) (f v) (f z)) bw) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max (max (d+2) (2^239)) e+25) := by
  have a := everyAt (φ:=andF fw bw) (σ:=three u v z) (by decide +kernel) h x
  refine openBoth (a:=fw) (b:=bw) (σ:=vec x u v z) O vp .arrow (by decide +kernel) a ?_
  intro m Δ f k q vq qp l r
  rw [vecMap] at l r
  exact go k q (pad vq (by decide)) qp l r

private theorem send (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (tr p w.carrier w.order (vec x u v z) fw) (2^240))
    (h : Pf Γ (memAt w q x z) (2^244+64)) :
    Pf Γ (eitherAt w q x u v) (2^245) := by
  unfold fw at l
  exact pad (applyAt (by decide +kernel) l vq qp h) (by decide)

private theorem receive (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (r : Pf Γ (tr q w.carrier w.order (vec x a b c) bw) 0)
    (h : Pf Γ (eitherAt w q x a b) (2^245+120)) :
    Pf Γ (memAt w q x c) (2^245+125) := by
  unfold bw at r
  exact applyAt (by decide +kernel) r vq (ap (O.refl q) vq) h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt

private theorem carryBelow (k : Force.extend f Γ Δ) {q : Fin m}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239))
    (h : Pf Γ (doubleAt w p u v z) d) :
    Pf Δ (doubleAt (w.map f) q (f u) (f v) (f z)) (max d (2^239)+200) := by
  have hh := carryAt (σ:=three u v z) (a:=doubleton (0:Fin 3) 1 2) k h
  rw [SetArithmetic.three_map] at hh
  have sz : depth (doubleton (0:Fin 3) 1 2) ≤ 16 := by decide +kernel
  exact pad (descend (a:=doubleton (0:Fin 3) 1 2) (O.map k) (.every .arrow)
    (sz.trans (by decide)) (carryValid k vp) vq qp hh) (by omega)

private theorem oppose (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) (2^244+4)) (vb : Pf Γ (eqAt w p v b) (2^244+4))
    (l : Pf Γ (doubleAt w p u v z) (2^245)) (r : Pf Γ (doubleAt w p a b c) (2^245))
    (mem : Pf Γ (memAt w p x z) (2^244+28)) (no : Pf Γ (notMem w p x c) 512) :
    Pf Γ .bot (2^245+400) := by
  refine pad (point (e:=2^245+300) x O vp l ?_) (by decide)
  intro m Δ f i q vq qp fwq _
  have second := carryBelow i O vp vq qp r
  refine pad (point (e:=2^245+160) (f x) (O.map i) vq second ?_) (by decide)
  intro t Θ g k s vs sq _ bws
  have ik := comp i k
  have os := O.map ik
  have B := A.map ik
  have hp := carryValid ik vp
  have hq := carryValid k vq
  have qp' := carryEdge k qp
  have sp := chainJoin os hp hq vs sq qp'
  have hx := lower B hp vs sp (carryMem ik mem)
  have l' := carryAt k fwq
  rw [vecMap] at l'
  have h := send (w:=w.map (g ∘ f)) vs sq l' (pad hx (by decide))
  have left := B.lowerEq hp vs sp (carryEq ik ua)
  have right := B.lowerEq hp vs sp (carryEq ik vb)
  have moved := shift B vs (pad left (by decide)) (pad right (by decide)) h
  have yes := receive os vs bws moved
  have no' := carryNotMem ik no
  exact pad (denyMem (w:=w.map (g ∘ f)) vs sp no' yes) (by decide)

private theorem inclusion (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) (2^244)) (vb : Pf Γ (eqAt w p v b) (2^244))
    (l : Pf Γ (doubleAt w p u v z) 0) (r : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (included w p z c) (2^247+14) := by
  refine includeVia ?_
  intro m Δ f i t x vt tp act
  have D := A.map i
  have member := Decide.childMember D vt act
  unfold memAt
  refine pad (Decide.regular (d:=2^245+400) (σ:=two x (f c))
    D vt (.mem 0 1) (by decide) ?_) (by decide)
  intro j Θ g k q vq qt no
  rw [SetArithmetic.two_map] at no
  have ik := comp i k
  have B := A.map ik
  have hp := carryValid ik vp
  have ht := carryValid k vt
  have tp' := carryEdge k tp
  have qp := chainJoin (O.map ik) hp ht vq qt tp'
  have ml := lower B ht vq qt (carryMem k member)
  have left := B.lowerEq hp vq qp (carryEq ik ua)
  have right := B.lowerEq hp vq qp (carryEq ik vb)
  have ll := carryBelow ik O vp vq (pad qp (by decide)) l
  have rr := carryBelow ik O vp vq (pad qp (by decide)) r
  exact oppose B (O.map ik) vq left right (pad ll (by decide)) (pad rr (by decide)) ml no

private theorem both (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (l : Pf Γ (doubleAt w p u v z) 0) (r : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (eqAt w p z c) (2^247+2^246+24) := by
  have h := inclusion A O vp (pad ua (by decide)) (pad vb (by decide)) l r
  have k := inclusion A O vp (A.symmetry vp ua) (A.symmetry vp vb) r l
  exact Power.Recode.equality A vp (pad h (by decide)) k

end Double

/-- Equality of the two coordinates suffices even if the doubletons
themselves have different realizations in the ground. -/
theorem doubleSame (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (l : Pf Γ (doubleAt w p u v z) (2^248)) (r : Pf Γ (doubleAt w p a b c) (2^248)) :
    Pf Γ (eqAt w p z c) (2^248+4) := by
  let Δ := doubleAt w p a b c :: doubleAt w p u v z :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ t)
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^247+2^246+24) :=
    Double.both (w:=w) (u:=u) (a:=a) (v:=v) (b:=b) (A.map j) (O.map j)
      (vp.weaken inc) (ua.weaken inc) (vb.weaken inc)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (l.cut ((Order.extra _ r).cut h)).enlarge _ (by decide)
  have dl : depth (doubleAt w p u v z) ≤ 640 :=
    (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
      (three u v z)).trans (by decide +kernel)
  have dr : depth (doubleAt w p a b c) ≤ 640 :=
    (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
      (three a b c)).trans (by decide +kernel)
  have h₀ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame
section


/-! # Identifying a forced ordered pair from its two coordinates

Open the two existential witnesses of the first pair at a refinement.
The three doubleton laws of the other pair persist to that refinement.
Doubleton extensionality identifies the singleton, then the unordered
pair, then the outer pair. Atomic regularity returns to the input head.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Source.Forcing.Realize
open Force (Pf K Site get pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt carryEq)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (openBoth openEx)
open Dependent.Transition (doubleAt indexDouble pairBelow)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c s t r : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt

namespace Pair
private def dataF : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private theorem extract (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (IsPair w p u v z) (2^239+218))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i x, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+32) →
      Pf Δ (doubleAt (w.map f) q (f u) (f u) i) (2^248) →
      Pf Δ (doubleAt (w.map f) q (f u) (f v) x) (2^248) →
      Pf Δ (doubleAt (w.map f) q i x (f z)) (2^248) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^240) e+88) := by
  change Pf Γ (tr p w.carrier w.order (three u v z) (ex (ex dataF))) _ at pair
  refine pad (openEx (e:=max (2^240) e+69) O vp (by decide +kernel) pair ?_) (by omega)
  intro m Δ f k q i vq qp h
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^240) e+50) (O.map k) vq' (by decide +kernel) h ?_) (by omega)
  intro l Θ g j r x vr rq h'
  have kj := comp k j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have v₁ := carryValid j vq'
  have rp := chainJoin (O.map kj) (carryValid kj vp) v₁ vr' rq (carry j qp)
  unfold dataF at h'
  refine pad (openBoth (a:=doubleton (2:Fin 5) 2 1) (e:=max (2^240) e+25) (O.map kj) vr' (.every .arrow)
    (by decide +kernel) h' ?_) (by omega)
  intro b Λ h₁ a t vt tr' one rest
  have kja := comp kj a
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₂ := carryValid a vr'
  have tp := chainJoin (O.map kja) (carryValid kja vp) v₂ vt' tr' (carry a rp)
  refine pad (openBoth (a:=doubleton (2:Fin 5) 3 0) (e:=e) (O.map kja) vt' (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro b' Ξ h₂ a' s vs st both outer
  have full := comp kja a'
  have vs' := pad vs (by decide : 0 ≤ 512)
  have v₃ := carryValid a' vt'
  have sp := chainJoin (O.map full) (carryValid full vp) v₃ vs' st (carry a' tp)
  erw [indexDouble (w:=w.map (h₁ ∘ g ∘ f))] at one
  erw [indexDouble (w:=w.map (h₂ ∘ h₁ ∘ g ∘ f))] at both outer
  have one' := Double.carryBelow a' (O.map kja) vt' vs' st one
  exact go full s (h₂ (h₁ (g i))) (h₂ (h₁ x)) vs' (pad sp (by decide))
    (pad one' (by decide)) (pad both (by decide)) (pad outer (by decide))

private theorem compare (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) d) (vb : Pf Γ (eqAt w p v b) d)
    (l : Pf Γ (doubleAt w p u v z) (2^248)) (r : Pf Γ (doubleAt w p a b c) (2^248)) :
    Pf Γ (eqAt w p z c) (max d (2^248+4)+6) := by
  let Δ := eqAt w p v b :: eqAt w p u a :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ t)
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^248+4) :=
    doubleSame (w:=w) (u:=u) (a:=a) (v:=v) (b:=b) (A.map j) (O.map j)
      (vp.weaken inc) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (l.weaken inc) (r.weaken inc)
  apply (ua.cut ((Order.extra _ vb).cut h)).enlarge _ (by omega)
  have d₁ := Atoms.EqLogic.eqDepth w p u a
  have d₂ := Atoms.EqLogic.eqDepth w p v b
  have d₃ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

private theorem down (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^240))
    (h : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (doubleAt w q a b c) (2^248) := by
  have k := Force.addContext Γ (edge w q p)
  have v := Double.carryBelow (q:=q) k O vp (carryValid k vq) (get List.mem_cons_self) h
  exact pad (v.inlineProof qp) (by decide)

private theorem fromParts (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (pair : Pf Γ (IsPair w p u v z) 0)
    (one : Pf Γ (doubleAt w p a a s) 0) (both : Pf Γ (doubleAt w p a b t) 0)
    (outer : Pf Γ (doubleAt w p s t c) 0) :
    Pf Γ (eqAt w p z c) (2^248+160) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^248+120) (σ:=two z c) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have h := carryAt (σ:=three u v z) (a:=ordered (0:Fin 3) 1 2) k pair
  rw [SetArithmetic.three_map] at h
  have pq := pairBelow (O.map k) (carryValid k vp) vq (pad qp (by decide)) h
  refine pad (extract (e:=2^248+32) (O.map k) vq pq ?_) (by decide)
  intro j Θ g l r i x vr rq first second pair'
  have kl := comp k l
  have hp := carryValid kl vp
  have hq := carryValid l vq
  have B := A.map kl
  have O' := O.map kl
  have qp' := carryEdge l qp
  have rp := chainJoin O' hp hq vr rq qp'
  have rp' := pad rp (by decide : _ ≤ 2^240)
  have ea := B.lowerEq hp vr rp (carryEq kl ua)
  have eb := B.lowerEq hp vr rp (carryEq kl vb)
  have h₁ := carryAt (σ:=three a a s) (a:=doubleton (0:Fin 3) 1 2) kl one
  have h₂ := carryAt (σ:=three a b t) (a:=doubleton (0:Fin 3) 1 2) kl both
  have h₃ := carryAt (σ:=three s t c) (a:=doubleton (0:Fin 3) 1 2) kl outer
  rw [SetArithmetic.three_map] at h₁ h₂ h₃
  have e₁ := compare B O' vr ea ea first (down O' hp vr rp' h₁)
  have e₂ := compare B O' vr ea eb second (down O' hp vr rp' h₂)
  have e₃ := compare B O' vr e₁ e₂ pair' (down O' hp vr rp' h₃)
  have no' := Decide.carryNotEq (w:=w.map f) (p:=q) (x:=f z) (y:=f c) l no
  exact pad (Decide.denyEq vr rq no' e₃) (by decide)

private theorem size (w : Site n) (p a b c : Fin n) :
    depth (doubleAt w p a b c) ≤ 640 :=
  (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
    (three a b c)).trans (by decide +kernel)
end Pair

theorem pairSame (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (pair : Pf Γ (IsPair w p u v z) 0)
    (one : Pf Γ (doubleAt w p a a s) (2^248))
    (both : Pf Γ (doubleAt w p a b t) (2^248))
    (outer : Pf Γ (doubleAt w p s t c) (2^248)) :
    Pf Γ (eqAt w p z c) (2^248+256) := by
  let Δ := doubleAt w p s t c :: doubleAt w p a b t :: doubleAt w p a a s :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ (.tail _ t))
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^248+160) :=
    Pair.fromParts (w:=w) (s:=s) (t:=t) (A.map j) (O.map j)
      (vp.weaken inc) (ua.weaken inc) (vb.weaken inc) (pair.weaken inc)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  apply (one.cut ((Order.extra _ both).cut ((Order.extra _ (Order.extra _ outer)).cut h))).enlarge _
    (by decide)
  have d₁ := Pair.size w p a a s
  have d₂ := Pair.size w p a b t
  have d₃ := Pair.size w p s t c
  have h₀ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsChecked
section




/-! # Checked doubletons are forced doubletons

Construct two literal rows with empty tags. Decoding a child of the
given check and using uniqueness of checks gives one inclusion.
Realizing each of the two ground members gives the other inclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force (Pf Site get pad ap carry comp checkAt carryValid)
open Order.Compose (Hit)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Power.Recode.equality from Hub.CodeSiteRankPowerComparison

open private Line.rename_comp from Hub.ClassCost
open Atoms.EqLogic (memAt eqAt)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Dependent.Transition (doubleAt)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {a b c i x s r p y z : Fin n}

private theorem fromChoice (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (Atoms.EqLogic.active w p a c) Decide.H)
    (cb : Pf Γ (Atoms.EqLogic.active w p b c) Decide.H)
    (choice : Pf Γ (orF (.eq y a) (.eq y b)) 1140) :
    Pf Γ (memAt w p y c) (2^246+720) := by
  have h := Hit.mk choice (of_decide_eq_true rfl)
  refine Decide.Graph.casesOr (e:=2^246+700) (j:=2^246+700) h
    ((Atoms.Mem.memDepth ..).trans (by decide)) ?_ ?_
  · have j := Force.addContext Γ (.eq y a)
    have v := carryValid j vp
    exact Decide.assignChild (A.map j) v (Order.extra _ ca)
      (Decide.toForced (E.push _) (A.map j) v (get List.mem_cons_self))
  · have j := Force.addContext Γ (.eq y b)
    have v := carryValid j vp
    exact Decide.assignChild (A.map j) v (Order.extra _ cb)
      (Decide.toForced (E.push _) (A.map j) v (get List.mem_cons_self))

private theorem fromCheck (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (dbl : Pf Γ (doubleton i x s) 48) (rows : PairRows Γ a b r)
    (hz : Pf Γ (.mem z s) 24) (cy : Pf Γ (checkAt y z) 24) :
    Pf Γ (memAt w p y r) (2^246+720) := by
  have h := Hit.mk (Order.doubletonOut dbl hz) (of_decide_eq_true rfl)
  obtain ⟨l,r'⟩ := rows.both E w p
  refine Decide.Graph.casesOr (e:=2^246+700) (j:=2^246+700) h
    ((Atoms.Mem.memDepth ..).trans (by decide)) ?_ ?_
  · have j := Force.addContext Γ (.eq z i)
    have v := carryValid j vp
    have eq := Decide.checkedEqual (E.push _) (Decide.CheckUnique.Small.unique (u.map j))
      (pad (carryCheck j cy) (by decide)) (carryCheck j ca) (get List.mem_cons_self)
    exact Decide.assignChild (A.map j) v (pad (Order.extra _ l) (by decide))
      (Decide.toForced (E.push _) (A.map j) v eq)
  · have j := Force.addContext Γ (.eq z x)
    have v := carryValid j vp
    have eq := Decide.checkedEqual (E.push _) (Decide.CheckUnique.Small.unique (u.map j))
      (pad (carryCheck j cy) (by decide)) (carryCheck j cb) (get List.mem_cons_self)
    exact Decide.assignChild (A.map j) v (pad (Order.extra _ r') (by decide))
      (Decide.toForced (E.push _) (A.map j) v eq)

private theorem sameRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48)
    (rows : PairRows Γ a b r) : Pf Γ (eqAt w p r c) (2^247+2^246+24) := by
  refine Power.Recode.equality A vp (includeVia ?_) (includeVia ?_)
  · intro m Δ f j t y vt _ act
    have l := Decide.Graph.realiseAt (w.map f) t (E.map j) (carryPair j pair) (carry j zero)
      (u.map j) (carryCheck j cc) (pad (carry j (E.leftMem dbl)) (by decide)) (carryCheck j ca)
    have r' := Decide.Graph.realiseAt (w.map f) t (E.map j) (carryPair j pair) (carry j zero)
      (u.map j) (carryCheck j cc) (pad (carry j (E.rightMem dbl)) (by decide)) (carryCheck j cb)
    exact pad (fromChoice (A.map j) (E.map j) vt (pad l (by decide)) (pad r' (by decide))
      ((rows.map j).either (E.map j) act)) (by decide)
  · intro m Δ f j t y vt _ act
    have h := Decide.Graph.decode (w:=w.map f) (p:=t) (E.map j) (carryCheck j cc) act
    let P := andF (.mem 0 (f s).succ) (checkAt y.succ 0)
    have k : Hit (P :: Δ.map (rename Fin.succ)) P 0 :=
      ⟨get List.mem_cons_self,by unfold P; rw [GraphKit.depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
    have h' := Order.added P Δ
    have m' := comp j h'
    refine pad (h.exE (q:=memAt (w.map f) t y (f r)) (e:=2^246+720) ?_
      (by have := Decide.childDepth y (f s); unfold Decide.childAt at this; unfold price Force.K; omega)
      (Atoms.Mem.cheap (Atoms.Mem.memDepth ..) (by decide))) (by decide)
    rw [Atoms.EqLogic.renMem]
    exact fromCheck (s:=(f s).succ) (A.map m') (E.map m') (u.map m') (carryValid h' vt)
      (carryCheck m' ca) (carryCheck m' cb) (carry m' dbl) (rows.map m') k.left.pf k.right.pf

private theorem fromRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (rows : PairRows Γ a b r)
    (eq : Pf Γ (eqAt w p r c) (2^247+2^246+24)) :
    Pf Γ (doubleAt w p a b c) (2^247+2^246+2^245+10000) := by
  have lit : Pf Γ (doubleAt w p a b r) (2^247+9110+4) := by
    unfold doubleAt doubleton
    apply introEvery (by decide +kernel)
    intro m Δ f j u
    let σ : Fin 5 → Fin m := Fin.cases u (Fin.cases (f r) (three (f b) (f a) u))
    have v := carryValid j vp
    have d := A.map j
    exact PairRows.point (a:=f a) (b:=f b) d (E.map j) σ (rows.map j) v
      (pad (ap (d.here.refl _ _) v) (by decide)) (pad (ap (d.here.refl _ _) v) (by decide))
  let l := 2^247+2^246+2^245
  have refl (v : Fin n) : Pf Γ (eqAt w p v v) l := pad (ap (A.here.refl p v) vp) (by decide)
  have h := Force.addContext Γ (eqAt w p r c)
  have rev := (A.map h).symmetry (x:=r) (y:=c) (carryValid h vp) (get List.mem_cons_self)
  have fwd : Pf Γ (eqAt w p r c) l := pad eq (by decide)
  have bwd : Pf Γ (eqAt w p c r) l := pad (rev.inlineProof eq) (by decide)
  have e : EqualAt Γ w p (three a b r) (three a b c) l :=
    ⟨Fin.cases (refl a) (Fin.cases (refl b) (Fin.cases fwd fun j => j.elim0)),
      Fin.cases (refl a) (Fin.cases (refl b) (Fin.cases bwd fun j => j.elim0))⟩
  have sz : depth (doubleton (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (e.transfer A vp (by decide) sz) lit) (by decide +kernel)

open Atoms.Equation (openOne)
local notation "op" => VonNeumannArithmetic.ordered

theorem checkedDoubleTight (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48) :
    Pf Γ (doubleAt w p a b c) (2^247+2^246+2^245+20000) := by
  have sm : depth (doubleAt w p a b c) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (doubleton (0:Fin 3) 1 2)
      p w.carrier w.order (three a b c)).trans (by decide +kernel)
  let d := 2^247+2^246+2^245+10000
  refine pad (openOne (e:=d+144) zero (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Θ j blank
  refine pad (openOne (e:=d+96) (Order.makePairs (carryPair j pair) a.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Ξ k l
  have jk := comp j k
  refine pad (openOne (e:=d+48) (Order.makePairs (carryPair jk pair) b.succ.succ 1)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact sm) ?_) (by decide)
  intro Λ g r'
  have f := comp jk g
  refine pad (openOne (e:=d) (Atoms.Equation.makeSet (carryPair f pair) 1 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename,depth_rename]; exact sm) ?_) (by decide)
  intro Φ m o
  have all := comp f m
  have l' : Pf Φ (op a.succ.succ.succ.succ 3 2) 0 := carry (comp g m) l
  have r'' : Pf Φ (op b.succ.succ.succ.succ 3 1) 0 := carry m r'
  have rows : PairRows Φ a.succ.succ.succ.succ b.succ.succ.succ.succ 0 :=
    ⟨3,2,1,carry (comp (comp k g) m) blank,l',r'',pad o (by decide)⟩
  have eq := sameRows (A.map all) (E.map all) (carryPair all pair) (carry all zero)
    (u.map all) (carryValid all vp) (carryCheck all ca) (carryCheck all cb) (carryCheck all cc)
    (carry all dbl) rows
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  unfold doubleAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  exact fromRows (A.map all) (E.map all) (carryValid all vp) rows eq

theorem checkedDouble (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48) :
    Pf Γ (doubleAt w p a b c) (2^248) :=
  pad (checkedDoubleTight A E pair zero u vp ca cb cc dbl) (by decide)

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsChecked

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsGround
section



/-! # Ground representatives of forced ordered pairs

The ground pair check gives both of its child checks. They in turn
give the three forced doubleton laws for the *same* outer check.
No choice of a simultaneous system of representatives is required.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq renEq renMem eqDepth)
open Atoms.Equation (openOne)
open Order.Compose (Hit)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open Decide.Graph (carryPair withContribution)
open private Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c s t r I X B V H L : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt checkAt

private theorem fromDoubleChecks (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512)
    (one : Pf Γ (doubleton i i s) 48) (both : Pf Γ (doubleton i x t) 48)
    (outer : Pf Γ (doubleton s t r) 48)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (eqAt w p z c) (2^248+448) := by
  have room := Order.room ((eqDepth w p z c).trans (by decide))
  refine pad (withContribution (d:=2^248+352) cc (pad (E.leftMem outer) (by decide))
    room ?_) (by decide)
  intro m Δ f j S cs _
  rw [renEq]
  have room' := Order.room ((eqDepth (w.map f) (f p) (f z) (f c)).trans (by decide))
  refine pad (withContribution (d:=2^248+256) (carryCheck j cc)
    (pad (carry j (E.rightMem outer)) (by decide)) room' ?_) (by decide)
  intro l Θ g k T ct _
  rw [renEq]
  have jk := comp j k
  have checked {y z d a b c : Fin l} :=
    checkedDouble (i:=y) (x:=z) (s:=d) (a:=a) (b:=b) (c:=c)
      (A.map jk) (E.map jk) (carryPair jk pair) (carry jk zero)
      (uniq.map jk) (carryValid jk vp)
  have ca' := carryCheck jk ca
  have cs' := carryCheck k cs
  have dl := checked ca' ca' cs' (carry jk one)
  have dr := checked ca' (carryCheck jk cb) ct (carry jk both)
  have dz := checked cs' ct (carryCheck jk cc) (carry jk outer)
  have result := pairSame (A.map jk) (O.map jk) (carryValid jk vp) (carryEq jk ua) (carryEq jk vb)
    (carried (g ∘ f) jk name) dl dr dz
  exact result

/-- Equality with the check of the ground Kuratowski pair. -/
theorem checkedPair (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (eqAt w p z c) (2^248+544) := by
  have sm := (eqDepth w p z c).trans (by decide : _ ≤ 256)
  unfold ordered at ord
  refine pad (openOne (e:=2^248+496) ord (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j first
  refine pad (openOne (e:=2^248+448) first (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Θ k second
  rw [Line.rename_comp,renEq]
  have jk := comp j k
  have h := Hit.mk second (of_decide_eq_true rfl)
  exact fromDoubleChecks (s:=1) (t:=0) (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) (carryValid jk vp)
    (carryCheck jk ca) (carryCheck jk cb) (carryCheck jk cc)
    (pad h.left.pf (by decide)) h.right.left.pf h.right.right.pf
    (carryEq jk ua) (carryEq jk vb) (carried _ jk name)

/-- An ordered pair with the decoded coordinates belongs to the
checked product bound already at the common refinement. -/
theorem Bounds.pairMem (h : Bounds Γ w I X B V H L)
    (A : Foundation.Data Γ w) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (hi : Pf Γ (.mem i I) 24) (hx : Pf Γ (.mem x X) 24)
    (ca : Pf Γ (checkAt a i) 24) (cb : Pf Γ (checkAt b x) 24)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (memAt w p z V) (2^248+1388) := by
  have sm : depth (memAt w p z V) ≤ 256 :=
    (Atoms.Mem.memDepth w p z V).trans (by decide : 86 ≤ 256)
  refine pad (openOne (e:=2^248+1340) (Order.makePairs pair i x)
    (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j ground
  refine pad ((h.map j).withPair (d:=2^248+1244) p.succ (carryPair j pair)
    (carry j zero) (carry j hi) (carry j hx) (pad ground (by decide))
    (Order.room ((depth_rename ..).le.trans (sm.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc act
  rw [Line.rename_comp,renMem]
  have jk := comp j k
  have o' : Pf Θ (ordered (g i.succ) (g x.succ) (g 0)) 0 := carry k ground
  have v' := carryValid jk vp
  have eq := checkedPair (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) v'
    (pad (carryCheck jk ca) (by decide)) (pad (carryCheck jk cb) (by decide)) cc
    (pad o' (by decide)) (carryEq jk ua) (carryEq jk vb) (carried _ jk name)
  exact Decide.assignChild (A.map jk) v' (pad act (by decide)) eq

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsGround
