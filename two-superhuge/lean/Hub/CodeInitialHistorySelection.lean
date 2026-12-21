import Hub.CodeInitialExclusionPathMember
import Hub.CodeHeadShortDensity
import Hub.CodeSiteRankPairReverse
import Hub.CodeHeadBoundsSubset
import Hub.CodeSitePowerShortRecords
import Hub.CodeSiteSelectorStageAssignment

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySelection
section







/-! # Reading the chosen value of a legal history -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates
open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open Q5Bounds.Choice.SetForcing
open private Paths.prefixF from Q5Bounds.Choice.LongPaths

def forwards (Γ : List (HF.Formula n)) (w : Site n) (p j u s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r i x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^241) →
      Pf Δ (memAt (w.map f) r i (f j)) (2^246) →
      Pf Δ (Link (w.map f) r (f u) i x) (2^246) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^247)

def shortAt (w : Site n) (p j u s : Fin n) :=
  tr p w.carrier w.order (three u s j) (Paths.prefixF 0 1 2)

private theorem firstMem {ρ : Fin 4 → Fin n}
    (h : Pf Γ (memAt w p (ρ 0) (ρ 3)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem carryShort (k : Force.extend f Γ Δ) (h : Pf Γ (shortAt w p j u s) d) :
    Pf Δ (shortAt (w.map f) (f p) (f j) (f u) (f s)) d := by
  have g := carryAt k h
  rw [SetArithmetic.three_map] at g
  exact g

theorem forward (C : Short.Rules Γ w) (h : Pf Γ (shortAt w p j u s) (2^242)) :
    forwards Γ w p j u s := by
  intro m Δ f k r i x vr rp mem hit
  let Q := HF.Formula.imp (entry (2:Fin 5) 1 0) (entry 3 1 0)
  let P := HF.Formula.imp (.mem (0:Fin 4) 3) (.all Q)
  let ρ : Fin 4 → Fin m := Fin.cases i (three (f u) (f s) (f j))
  let τ : Fin 5 → Fin m := Fin.cases x ρ
  have l := everyAt (φ:=P) (by unfold P Q; decide +kernel) (carryShort k h) i
  have g := applyAt (σ:=ρ) (a:=.mem 0 3) (b:=.all Q)
    (by unfold Q; decide +kernel) l vr rp (firstMem (ρ:=ρ) (w:=w.map f) mem)
  have v := everyAt (φ:=Q) (by unfold Q; decide +kernel) g x
  have l₁ : Pf Δ (tr r (f w.carrier) (f w.order) τ (entry 2 1 0)) (2^246) := by
    rw [Short.rawLinkSlots]
    exact hit
  have z := applyAt (a:=entry (2:Fin 5) 1 0) (b:=entry 3 1 0)
    (by decide +kernel) v vr (ap ((C.O.map k).refl r) vr) l₁
  rw [Short.rawLinkSlots] at z
  exact pad z (by decide)

end Coordinates

namespace Coordinates
open Q5Bounds.Choice.SetForcing
open private Paths.prefixF from Q5Bounds.Choice.LongPaths
open private Normal.supplies from Hub.CodeSiteRankPairReverse
open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private reverseEq from Hub.CodeInitialExclusionPick
variable {l h c J X : Fin n}

private def seq : HF.Formula 3 := seqFormula 0 1 2
private def move : HF.Formula 9 :=
  andF (entry 3 2 0) (rename (slots 1 0 5 6 7 8) pick)
private def rows : HF.Formula 9 :=
  andF (rename (three 1 3 2) (Paths.prefixF 0 1 2)) move
private def facts : HF.Formula 9 :=
  andF (rename (three 1 2 5) seq) rows
private def more : HF.Formula 6 := .all (.imp (.mem 0 2) (ex (ex facts)))

private theorem shape : legal = andF (rename (three 0 1 2) seq) more := rfl

private theorem atLength {ρ : Fin 7 → Fin n}
    (h : Pf Γ (memAt w p (ρ 0) (ρ 2)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 2)) d := h

private theorem bot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ (tr p C D ρ .bot) d) : Pf Γ .bot d := h

private theorem forceBot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ .bot d) : Pf Γ (tr p C D ρ .bot) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem carryLegal (k : Force.extend f Γ Δ) (h : Pf Γ (legalAt w p s i Y B F S) d) :
    Pf Δ (legalAt (w.map f) (f p) (f s) (f i) (f Y) (f B) (f F) (f S)) d := by
  have g := carryAt k h
  rw [slotsMap] at g
  exact g

theorem lowerLegal (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rp : Pf Γ (edge w r p) (2^241)) (h : Pf Γ (legalAt w p s i Y B F S) (2^245)) :
    Pf Γ (legalAt w r s i Y B F S) (2^246) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have l := descend (a:=legal) O .arrow legalDepth (Order.extra P vp)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (l.inlineProof rp) (by have := legalDepth; omega)

private theorem openLegal (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (legalAt w p s i Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Pf Δ (History (w.map f) r (f i) (f Y) (f s)) (2^240) →
        Pf Δ (tr r (f w.carrier) (f w.order) (slots (f s) (f i) (f Y) (f B) (f F) (f S)) more) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^239)) e + 25) := by
  rw [legalAt,shape] at h
  refine openBoth (a:=rename (three (0:Fin 6) 1 2) seq) (b:=more) C.O vp
    .arrow (by decide +kernel) h ?_
  intro m Δ f k r vr rp hist rest
  rw [reindex,SetArithmetic.three_map] at hist
  rw [slotsMap] at rest
  exact go k r (pad vr (by decide)) rp hist rest

structure Selection (Γ : List (HF.Formula n)) (w : Site n)
    (p s j Y B F S u x : Fin n) (d : Nat) : Prop where
  hist : Pf Γ (History w p j Y u) d
  past : Pf Γ (shortAt w p j u s) d
  entry : Pf Γ (Link w p s j x) d
  select : Pf Γ (pickAt w p u x Y B F S) d

theorem Selection.map (h : Selection Γ w p s j Y B F S u x d) (k : Force.extend f Γ Δ) :
    Selection Δ (w.map f) (f p) (f s) (f j) (f Y) (f B) (f F) (f S) (f u) (f x) d := by
  have g := carryAt k h.select
  rw [slotsMap] at g
  exact ⟨carryHistory k h.hist,carryShort k h.past,Short.carryLink k h.entry,g⟩

private theorem lowerShort (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (h : Pf Γ (shortAt w p j u s) d) :
    Pf Γ (shortAt w r j u s) (max d (2^239)+1500) := by
  have sm : depth (Paths.prefixF (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=Paths.prefixF (0:Fin 3) 1 2) O (.every .arrow) sm vp vr rp h) (by omega)

theorem Selection.below (h : Selection Γ w p s j Y B F S u x (2^240+5000))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239+64)) :
    Selection Γ w r s j Y B F S u x (2^241) := by
  let E := edge w r p
  have O : Force.Preorder (E :: Γ) w := C.O.map (Force.addContext Γ E)
  have v := Order.extra E vp
  have l := Order.extra E vr
  have e : Pf (E :: Γ) E (2^239) := get List.mem_cons_self
  have g := refineHistory O v l e (Order.extra E h.hist)
  have t := lowerShort O v l e (Order.extra E h.past)
  have b := Short.belowLink O v l e (Order.extra E h.entry)
  have z := descend (a:=pick) O .arrow pickDepth v l e (Order.extra E h.select)
  exact ⟨pad (g.inlineProof rp) (by decide),pad (t.inlineProof rp) (by decide),
    pad (b.inlineProof rp) (by decide),pad (z.inlineProof rp) (by have := pickDepth; omega)⟩

private theorem lowerHistory (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239+16))
    (h : Pf Γ (History w p j Y u) (2^240)) :
    Pf Γ (History w r j Y u) (2^240+5000) := by
  let E := edge w r p
  have g : Pf (E :: Γ) (History w r j Y u) (2^240+1500) :=
    refineHistory (O.map (Force.addContext Γ E)) (Order.extra E vp)
    (Order.extra E vr) (get List.mem_cons_self) (Order.extra E h)
  apply (rp.cut g).enlarge _ (by decide)
  have d₁ : depth (History w r j Y u) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
      r w.carrier w.order (three u j Y)).trans (by decide +kernel)
  have d₂ := Atoms.EqLogic.edgeDepth w r p
  simp only [price,depth,Force.K]
  omega

private theorem openFacts {ρ : Fin 9 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ facts) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+24) →
        Selection Δ (w.map f) r (f (ρ 3)) (f (ρ 2)) (f (ρ 5)) (f (ρ 6))
          (f (ρ 7)) (f (ρ 8)) (f (ρ 1)) (f (ρ 0)) (2^240+5000) →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^239)+75) := by
  unfold facts at h
  refine pad (openBoth (a:=rename (three (1:Fin 9) 2 5) seq) (b:=rows)
    (e:=max e (2^239)+50) C.O vp .arrow (by decide +kernel) h ?_) (by omega)
  intro m Δ f a q vq qp hist rest
  have v := pad vq (by decide : 0 ≤ 512)
  unfold rows at rest
  refine pad (openBoth (a:=rename (three (1:Fin 9) 3 2) (Paths.prefixF 0 1 2)) (b:=move)
    (e:=max e (2^239)+25) (C.O.map a) v (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro m₁ Θ g b t vt tq past last
  have ab := comp a b
  have t₁ := pad vt (by decide : 0 ≤ 512)
  unfold move at last
  refine pad (openBoth (a:=entry (3:Fin 9) 2 0) (b:=rename (slots 1 0 5 6 7 8) pick)
    (e:=e) (C.O.map ab) t₁ .arrow (by decide +kernel) last ?_) (by omega)
  intro m₂ Λ l k r vr rt got yes
  have all := comp ab k
  have bk := comp b k
  have O := C.O.map all
  have v₁ := carryValid bk v
  have v₂ := carryValid k t₁
  have v₃ := pad vr (by decide : 0 ≤ 512)
  have rq := chainJoin O v₁ v₂ v₃ rt (carryEdge k tq)
  have rp := chainJoin O (carryValid all vp) v₁ v₃ rq (carryEdge bk qp)
  rw [reindex,SetArithmetic.three_map] at hist past
  rw [reindex,slotsMap] at yes
  rw [Short.rawLinkSlots] at got
  have h₁ := carryHistory (w:=w.map f) bk hist
  have h₂ := carryShort (w:=w.map (g ∘ f)) k past
  have later := lowerShort O v₂ v₃ rt h₂
  exact go all r v₃ (pad rp (by decide))
    ⟨lowerHistory O v₁ v₃ (pad rq (by decide)) h₁,pad later (by decide),
      pad got (by decide),pad yes (by decide)⟩

private theorem memberCheck (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt j b) 512)
    (ba : Pf Γ (.mem b a) 2048) : Pf Γ (memAt w p j i) (2^245) := by
  let P := HF.Formula.mem b a
  have D := C.map (Force.addContext Γ P)
  have g := Decide.Graph.realiseAt w p D.E D.pair D.zero D.uniq
    (Order.extra P ci) (get List.mem_cons_self) (Order.extra P cj)
  have m := Decide.childMember D.A (Order.extra P vp) g
  exact pad (m.inlineProof ba) (by decide)

/-- The prefix, value and least move are supplied together. -/
theorem select (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt j b) 512)
    (ba : Pf Γ (.mem b a) 2048) (h : Pf Γ (legalAt w p s i Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r u x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+64) →
        Selection Δ (w.map f) r (f s) (f j) (f Y) (f B) (f F) (f S) u x (2^240+5000) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^245)+200) := by
  let k := max (max d e) (2^245)
  refine pad (openLegal (e:=k+150) C vp h ?_) (by unfold k; omega)
  intro m Δ f l q vq qp _ all
  have D := C.map l
  let ρ : Fin 7 → Fin m := Fin.cases (f j) (slots (f s) (f i) (f Y) (f B) (f F) (f S))
  have g := memberCheck D vq (carryCheck l ci) (carryCheck l cj) (carry l ba)
  have expected := everyAt (φ:=.imp (.mem 0 2) (ex (ex facts))) (by decide +kernel) all (f j)
  have got := applyAt (a:=.mem 0 2) (b:=ex (ex facts)) (σ:=ρ)
    (by decide +kernel) expected vq (ap (D.O.refl q) vq) (atLength (w:=w.map f) (ρ:=ρ) g)
  refine pad (openEx (e:=k+115) D.O vq (by decide +kernel) got ?_) (by unfold k; omega)
  intro m₁ Θ α l₁ v u vv vq' h₁
  have le := comp l l₁
  have v₁ := pad vv (by decide : 0 ≤ 512)
  have vq₁ := carryValid l₁ vq
  have vp₁ := chainJoin (C.O.map le) (carryValid le vp) vq₁ v₁ vq' (carryEdge l₁ qp)
  refine pad (openEx (e:=k+85) (C.O.map le) v₁ (by decide +kernel) h₁ ?_) (by unfold k; omega)
  intro m₂ Φ β z t x vt tv row
  have total := comp le z
  have v₂ := pad vt (by decide : 0 ≤ 512)
  have v₁' := carryValid z v₁
  have tp := chainJoin (C.O.map total) (carryValid total vp) v₁' v₂ tv (carryEdge z vp₁)
  refine pad (openFacts (e:=e) (C.map total) v₂ row ?_) (by unfold k; omega)
  intro m₃ Ψ γ j₁ r vr rt result
  have chain := comp total j₁
  have v₂' := carryValid j₁ v₂
  have rp := chainJoin (C.O.map chain) (carryValid chain vp) v₂' vr rt (carryEdge j₁ tp)
  exact go chain r (γ (β u)) (γ x) vr (pad rp (by decide)) result

private def reject : HF.Formula 3 :=
  .imp (functional 0) (.imp (andF Normal.supplies Normal.noStrays) .bot)

/-- The first conjunct is a negation. A denial of the sequence
therefore persists to the condition where both conjuncts are read. -/
theorem history (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (legalAt w p s i Y B F S) d) :
    Pf Γ (History w p i Y s) (max d (2^240)+2100) := by
  let k := max d (2^240)
  refine pad (introAt (d:=k+2090) (σ:=three s i Y) (a:=reject) (b:=.bot)
    (C:=w.carrier) (D:=w.order) p (by decide +kernel) ?_) (by unfold k; omega)
  intro m Δ f l r vr rp no
  rw [SetArithmetic.three_map] at no
  have D := C.map l
  have v := pad vr (by decide : 0 ≤ 512)
  have g := descend (a:=legal) D.O .arrow legalDepth (carryValid l vp) v
    (pad rp (by decide)) (carryLegal l h)
  refine forceBot (pad (openLegal (e:=2^240+10) D v g ?_) ?_)
  · intro m₁ Θ α b z vz zr seq' _
    have E := C.map (comp l b)
    have no' := carryAt b no
    rw [SetArithmetic.three_map] at no'
    have vr' := carry b v
    have up := descend (a:=reject) E.O .arrow (by decide +kernel)
      vr' vz zr no'
    have bad := applyAt (a:=reject) (b:=.bot) (by decide +kernel)
      seq' vz (ap (E.O.refl z) vz) up
    exact pad (bot bad) (by decide +kernel)
  · have := legalDepth
    unfold k
    omega

theorem entryEquality (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (History w p i Y s) (2^247))
    (l : Pf Γ (Link w p s j x) (2^241)) (r : Pf Γ (Link w p s j y) (2^241)) :
    Pf Γ (eqAt w p x y) (2^247+3000) := by
  refine pad (Decide.regular (d:=2^247+2900) (σ:=two x y) C.A vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have D := C.map k
  have h₁ := refineHistory D.O (carryValid k vp) vq (pad qp (by decide)) (carryHistory k h)
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f s) (f i) (f Y))
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at h₁
  refine pad (openBoth (a:=functional (0:Fin 3)) (b:=andF Normal.supplies Normal.noStrays)
    (e:=2^247+50) D.O vq (.every (.every (.every .arrow)))
    (by decide +kernel) h₁ ?_) (by decide)
  intro m₁ Θ α b t vt tq one _
  have all := comp k b
  have E := C.map all
  have v := pad vt (by decide : 0 ≤ 512)
  have u := carryValid all vp
  have vq' := carryValid b vq
  have qp' := carryEdge b qp
  have lq := Short.belowLink E.O u vq' (pad qp' (by decide)) (Short.carryLink all l)
  have rq := Short.belowLink E.O u vq' (pad qp' (by decide)) (Short.carryLink all r)
  have l' := Short.belowLink E.O vq' v tq lq
  have r' := Short.belowLink E.O vq' v tq rq
  rw [SetArithmetic.three_map] at one
  have eq := atSingle (i:=α (f j)) (x:=α (f x)) (y:=α (f y)) E.O v (ap (E.O.refl t) v) one (pad l' (by decide)) (pad r' (by decide))
  have bad := Decide.carryNotEq (w:=w.map f) (p:=q) (x:=f x) (y:=f y) b no
  exact pad (Decide.denyEq (w:=w.map (α ∘ f)) (p:=α q) (x:=α (f x)) (y:=α (f y)) v tq bad eq) (by decide)

theorem Selection.value (h : Selection Γ w p s j Y B F S u x (2^241))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i Y s) (2^247))
    (l : Pf Γ (Link w p s j y) (2^241)) :
    Pf Γ (pickAt w p u y Y B F S) (2^248) := by
  have g := entryEquality C vp hist h.entry l
  let k := 2^247+2^245
  have rev := reverseEq C.A vp g
  have self (z : Fin n) : Pf Γ (eqAt w p z z) k :=
    pad (ap (C.A.here.refl p z) vp) (by decide)
  have e : EqualAt Γ w p (slots u x Y B F S) (slots u y Y B F S) k :=
    ⟨Fin.cases (self u) (Fin.cases (pad g (by decide)) (fun m => self (slots u x Y B F S m.succ.succ))),
     Fin.cases (self u) (Fin.cases (pad rev (by decide)) (fun m => self (slots u x Y B F S m.succ.succ)))⟩
  exact pad (ap (e.transfer C.A vp (by decide) pickDepth) h.select)
    (by have := pickDepth; unfold k; omega)

theorem lowerLink (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rp : Pf Γ (edge w r p) (2^240)) (h : Pf Γ (Link w p s j x) 0) :
    Pf Γ (Link w r s j x) (2^241) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have l := Short.belowLink O (Order.extra P vp) (Order.extra P vr)
    (get List.mem_cons_self) (Order.extra P h)
  exact pad (l.inlineProof rp) (by decide)

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySelection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryUnique
section



/-! # Uniqueness of legal histories

Apply ground induction to the checked coordinates, comparing the
witnessing prefixes of both choices at each coordinate. The same
comparison with nested domains identifies a prefix of a longer
legal history with a shorter legal history. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates
/-- First transfer entries of the two prefixes to their respective
full histories. Then replace the common index by its actual check. -/
theorem agree (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^242))
    (ck : Pf Γ (checkAt j a) 512) (g : AtChecks Γ w p a s t)
    (l : forwards Γ w q j u s) (h : forwards Γ w q j v t) :
    Agrees Γ w q j u v (2^248+2^246+2^238) := by
  intro m Δ f k r i x y vr rq mem first second
  have left := l k r i x vr rq mem first
  have right := h k r i y vr rq mem second
  have rp := chainJoin (C.O.map k) (carryValid k vp) (carryValid k vq) vr rq (carryEdge k qp)
  exact atName (C.map k) (carryValid k vp) vr (pad rp (by decide))
    (carryCheck k ck) (g.map k) mem left right

end Coordinates

namespace Coordinates
open Q5Bounds.Choice.SetForcing
variable {l h c J X : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem joinEq (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (eqAt w p x z) d) (r : Pf Γ (eqAt w p z y) e) :
    Pf Γ (eqAt w p x y) (max (max d e) Force.T+6) :=
  pad (ap (ap (ap (C.A.here.trans p x z y) vp) l) r) (by unfold Force.T; omega)

private theorem compareAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (rq : Pf Γ (edge w r q) (2^241))
    (pickOne : UniquePick Γ w q Y B F S) (ck : Pf Γ (checkAt j b) 512)
    (old : AtChecks Γ w p b s t)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (L : Selection Γ w r s j Y B F S u l (2^241))
    (R : Selection Γ w r t j Y B F S v h (2^241))
    (sx : Pf Γ (Link w r s j x) (2^241)) (ty : Pf Γ (Link w r t j y) (2^241)) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^239+3000) := by
  have earlier : Agrees Γ w r j u v (2^248+2^246+2^238) :=
    Coordinates.agree C vp vr (pad rp (by decide)) ck old
      (forward C (pad L.past (by decide))) (forward C (pad R.past (by decide)))
  have uv := sameHistory C vr earlier L.hist R.hist
  have lh := comparePicks C pickOne vr rq uv (pad L.select (by decide)) (pad R.select (by decide))
  have left := history C vr (lowerLegal C vp vr (pad rp (by decide)) long)
  have right := history C vr (lowerLegal C vp vr (pad rp (by decide)) short)
  have e₁ := entryEquality C vr (pad left (by decide)) sx L.entry
  have e₂ := entryEquality C vr (pad right (by decide)) R.entry ty
  exact pad (joinEq C vr (joinEq C vr e₁ lh) e₂) (by decide)

set_option maxHeartbeats 800000 in
private theorem atStep (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) 512)
    (pickOne : UniquePick Γ w q Y B F S)
    (ck : Pf Γ (checkAt j b) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (ba : Pf Γ (.mem b a) 2048) (bc : Pf Γ (.mem b c) 2048)
    (old : AtChecks Γ w p b s t)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) 512)
    (sx : Pf Γ (Link w r s j x) 0) (ty : Pf Γ (Link w r t j y) 0) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^239+4000) := by
  let cost := 2^248+2^246+2^239
  refine pad (Decide.regular (σ:=two x y) (d:=cost+3900) C.A vr (.eq 0 1) (by decide) ?_)
    (by decide)
  intro n₁ Γ₁ f₁ k₁ z vz zr no
  rw [SetArithmetic.two_map] at no
  have D := C.map k₁
  have v₁ := carryValid k₁ vp
  have v₂ := carryValid k₁ vr
  have zp := chainJoin D.O v₁ v₂ vz zr (carryEdge k₁ rp)
  have first := lowerLegal D v₁ vz (pad zp (by decide)) (carryLegal k₁ long)
  refine pad (select (e:=cost+3600) D vz (carryCheck k₁ ci) (carryCheck k₁ ck)
    (carry k₁ ba) first ?_) (by decide)
  intro n₂ Γ₂ f₂ k₂ e u l ve ez L
  have k := comp k₁ k₂
  have E := C.map k
  have v₃ := carryValid k vp
  have v₄ := carryValid k₂ vz
  have ep := chainJoin E.O v₃ v₄ ve ez (carryEdge k₂ zp)
  have second := lowerLegal E v₃ ve (pad ep (by decide)) (carryLegal k short)
  refine pad (select (e:=cost+3230) E ve (carryCheck k cj) (carryCheck k ck)
    (carry k bc) second ?_) (by decide)
  intro n₃ Γ₃ f₃ k₃ e' v h ve' ee R
  have all := comp k k₃
  have back := comp k₂ k₃
  have M := C.map all
  have ve₁ := carryValid k₃ ve
  have vp₁ := carryValid all vp
  have vz₁ := carryValid back vz
  have vr₁ := carryValid all vr
  have e'p := chainJoin M.O vp₁ ve₁ ve' ee (carryEdge k₃ ep)
  have e'q := chainJoin M.O (carryValid all vq) vp₁ ve' e'p (carryEdge all pq)
  have e'z := chainJoin M.O vz₁ ve₁ ve' ee (carryEdge k₃ ez)
  have e'r := chainJoin M.O vr₁ vz₁ ve' e'z (carryEdge back zr)
  have L' := (L.map k₃).below M ve₁ ve' ee
  have R' := R.below M ve' ve' (pad (ap (M.O.refl e') ve') (by decide))
  have left := lowerLink M vr₁ ve' (pad e'r (by decide)) (Short.carryLink all sx)
  have right := lowerLink M vr₁ ve' (pad e'r (by decide)) (Short.carryLink all ty)
  have checked := carryCheck all ck
  have same := compareAt M vp₁ ve' (pad e'p (by decide)) (pad e'q (by decide))
    (pickOne.map all) checked (old.map all) (carryLegal all long) (carryLegal all short)
    L' R' left right
  have denial := Decide.carryNotEq (w:=w.map f₁) (p:=z) (x:=f₁ x) (y:=f₁ y) back no
  exact pad (Decide.denyEq ve' e'z denial same) (by decide)

/-- The right domain may be the left domain or a shorter ordinal. -/
def Under (Γ : List (HF.Formula n)) (c a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b, Pf Δ (.mem b (f c)) 0 → Pf Δ (.mem b (f a)) 2048

private theorem allEntries (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) 512)
    (paid : GroundRules.Ready Γ [coordinateRule]) (pickOne : UniquePick Γ w q Y B F S)
    (oc : Pf Γ (ordinalFormula c) 1024) (sub : Under Γ c a)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245)) :
    Hit Γ (.all (test w p c s t)) (2^248+2^246+2^240) := by
  refine (prove (d:=2^248+2^246+2^239+4000) paid ?_).pad (by decide)
  intro m Δ f k b j r x y ih bc ck vr rp sx ty
  have ord := carry k oc
  rw [Order.Compose.renOrd] at ord
  exact atStep (C.map k) (carryValid k vp) (carryValid k vq) (carryEdge k pq)
    (pickOne.map k) (pad ck (by decide)) (carryCheck k ci) (carryCheck k cj)
    (sub k b bc) (pad bc (by decide)) (before ih ord bc)
    (carryLegal k long) (carryLegal k short) vr rp sx ty

theorem ident (w : Site n) (Γ : List (HF.Formula n)) (p J t : Fin n) :
    forwards Γ w p J t t := by
  intro m Δ f k r i x vr rp mem hit
  exact pad hit (by decide)

private theorem historySize (w : Site n) (p j Y u : Fin n) :
    depth (History w p j Y u) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three u j Y)).trans (by decide +kernel)

private theorem cutThree {P Q R Z : HF.Formula n}
    (h : Pf (R :: Q :: P :: Γ) Z (2^248+2^246+2^239+2530))
    (full : Pf Γ P (2^248+2^246+2^240)) (left : Pf Γ Q (2^246)) (right : Pf Γ R (2^246))
    (a : depth P ≤ 267) (b : depth Q ≤ 640) (c : depth R ≤ 640) (d : depth Z ≤ 256) :
    Pf Γ Z (2^248+2^246+2^241) := by
  apply (((h.impI.impI.impI.mp full).mp left).mp right).enlarge _ (by decide)
  simp only [price,depth,Force.K]
  omega

/-- Use the induction result as a single hypothesis for both inclusions. -/
private theorem finish (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ck : Pf Γ (checkAt J c) 512) (fwd : forwards Γ w p J v s)
    (left : Pf Γ (History w p J Y v) (2^246)) (right : Pf Γ (History w p J Y t) (2^246))
    (full : Hit Γ (.all (test w p c s t)) (2^248+2^246+2^240)) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^241) := by
  let P := HF.Formula.all (test w p c s t)
  let Δ := History w p J Y t :: History w p J Y v :: P :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have D : Short.Rules Δ w := C.map k
  have v₁ : Pf Δ (Force.valid w p) 512 := carryValid k vp
  have g : AtChecks Δ w p c s t :=
    after ⟨get (.tail _ (.tail _ List.mem_cons_self)),full.size⟩
  have h : Agrees Δ w p J v t (2^248+2^246+2^238) :=
    Coordinates.agree D v₁ v₁ (pad (ap (D.O.refl p) v₁) (by decide)) (carryCheck k ck)
      g (fun j => fwd (comp k j)) (ident w Δ p J t)
  have l := sameHistory (Y:=Y) D v₁ h (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have d : depth P ≤ 267 := Nat.succ_le_succ (testSize w p c s t)
  exact cutThree l full.pf left right d (historySize w p J Y v) (historySize w p J Y t)
    ((Atoms.EqLogic.eqDepth w p v t).trans (by decide))

theorem equalAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^241))
    (paid : GroundRules.Ready Γ [coordinateRule]) (pickOne : UniquePick Γ w q Y B F S)
    (oc : Pf Γ (ordinalFormula c) 1024) (sub : Under Γ c a)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (hist : Pf Γ (History w p J Y v) (2^246)) (fwd : forwards Γ w p J v s) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^242) := by
  let P := edge w p q
  have k := Force.addContext Γ P
  have D : Short.Rules (P :: Γ) w := C.map k
  have v₁ := Order.extra P vp
  have v₂ := Order.extra P vq
  have full := allEntries D v₁ v₂ (get List.mem_cons_self) (paid.map k) (pickOne.map k)
    (Order.extra P oc) (fun j => sub (comp k j)) (Order.extra P ci) (Order.extra P cj)
    (Order.extra P long) (Order.extra P short)
  have right := history D v₁ (Order.extra P short)
  have g := finish (v:=v) D v₁ (Order.extra P cj) (fun j => fwd (comp k j))
    (Order.extra P hist) (pad right (by decide)) full
  apply (pq.cut g).enlarge _ (by decide)
  have e := Atoms.EqLogic.edgeDepth w p q
  have h := Atoms.EqLogic.eqDepth w p v t
  simp only [price,depth,Force.K]
  omega

end Coordinates
open Coordinates

theorem uniqueLegal (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : GroundRules.Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) : UniqueLegal Γ w q η Y B F S := by
  intro m Δ f k p a i s t vp pq lt ci l r
  have o := carry k ord
  rw [Order.Compose.renOrd] at o
  have oa := Order.Compose.ordinalDown o lt
  have hist := Coordinates.history (C.map k) vp l
  exact Coordinates.equalAt (C.map k) vp (carryValid k vq) pq (paid.map k) (u.map k)
    (pad oa (by decide)) (fun _ _ h => pad h (by decide)) ci ci l r
    (pad hist (by decide)) (Coordinates.ident _ _ _ _ _)

theorem uniquePrefix (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : GroundRules.Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t j Y B F S) (2^245))
    (seq : Pf Γ (History w p j Y v) (2^241))
    (pr : Pf Γ (Coordinates.shortAt w p j v s) (2^242)) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^242) := by
  have oa := Order.Compose.ordinalDown ord lt
  have ob := Order.Compose.ordinalDown oa ba
  have sub : Under Γ b a := by
    intro m Δ f k h hb
    have o := carry k oa
    rw [Order.Compose.renOrd] at o
    exact pad (Order.Compose.trans o (carry k ba) hb) (by decide)
  exact Coordinates.equalAt C vp vq pq paid u (pad ob (by decide)) sub ci cj long short
    (pad seq (by decide)) (forward C pr)
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingFinish
section



/-! # The same least-index law supplies functionality for every shorter listing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Coverage.byLeast (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (o : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) :
    Coverage.FunctionAt Γ w q η Y B F S := by
  intro m Δ f j a i R ae _ tab
  have oo := carry j o
  rw [Order.Compose.renOrd] at oo
  have oa := Order.Compose.ordinalDown oo ae
  let k := Force.addContext Δ (ordinalFormula a)
  have jk := comp j k
  have N := C.map jk
  have vv := carryValid jk vq
  have same : UniqueLegal (ordinalFormula a :: Δ) (w.map f) (f q) a (f Y) (f B) (f F) (f S) :=
    uniqueLegal N vv (get List.mem_cons_self) (paid.map jk) (u.map jk)
  have pf := Single.force ((tab.map k).single N vv same (u.map jk)) N.O vv i (f Y)
  exact pad (pf.inlineProof oa) (by decide)

/-- The listing required at the original length has the original range.
The forced range condition is used only after constructing its history. -/
theorem Allocated.exactHistory (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (paid : Ready Γ [coordinateRule]) (u : UniquePick Γ w q Y B F S)
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (cov : Covered Γ w q η Y B F S)
    (sub : Pf Γ (contains w q Y X) (2^247)) :
    Pf Γ (History w q t X T) (2^249) := by
  have fn := Single.force (tab.single C vq (uniqueLegal C vq o paid u) u) C.O vq t Y
  have hist := tab.history C vq ck cov (pad fn (by decide))
  exact pad (growHistory C.O vq vq (ap (C.O.refl q) vq) sub hist) (by decide)

namespace Coverage

theorem byStep (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (u : UniquePick Γ w q Y B F S)
    (r : Respond Γ w q η Y B F S)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Covered Δ w q η Y B F S → Pf Δ .bot d) :
    Pf Γ .bot (max (2^249+2^248+16) d+4) :=
  run b o (advance C vq a (byLeast C vq o paid u) r) body

open Order.Compose.Joint.Ordinals (Inputs)
/-- Discharge the common checked-listing induction before asking
the caller to allocate its final sequence. -/
theorem finish {p σ : Fin n}
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (r : Respond Γ w q η Y B F S) (prolong : Prefixes Γ w q t η X Y B F S)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) := by
  have u : UniquePick Γ w q Y B F S := Least.uniquePick C vq K len ol listed
  refine pad (byStep (d:=2^250+1300) C vq a b paid o u r ?_) (by decide)
  intro Δ k cov
  have vk := carryValid k vq
  have qpk := carryEdge k qp
  refine done k q Y F S vk qpk ?_
  intro m Ξ g j T tab
  have path := comp k j
  have oo := carry path o
  rw [Order.Compose.renOrd] at oo
  have vk₁ := carryValid path vq
  have ck₁ := Decide.carryCheck path ck
  have range := carries path sub
  exact ⟨tab.exactHistory (C.map path) vk₁ (paid.map path) (u.map path)
      oo ck₁ (cov.map j) range,
    prolong path T (cov.map j) tab⟩

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProgress
section



/-! # A legal witness at a checked predecessor gives the matching row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Atoms.EqLogic (memAt)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope
open private downBoth from Hub.CodeHeadShortDensity
open Source.Forcing.Realize.Critical (forceDepth)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Truncates (Γ : List (HF.Formula n)) (w : Site n) (q η T Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i p s, Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (legalAt (w.map f) p s i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (tr p (f w.carrier) (f w.order) (three (f T) s i) agrees) (2^249+2^245)

private theorem finishRow
    (legal : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (picked : Pf Γ (pickAt w p s b Y B F S) (2^245))
    (mem : Pf Γ (memAt w p b Y) (2^246))
    (h : Pf Γ (History w p i X s) (2^248))
    (eq : Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^249+2^245))
    (move : Pf Γ (HeadForcing.Dependent.Link w p B s b) (2^246))
    (pv : Pf Γ (edge w p v) (2^241))
    (done : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (edge w p v) (2^238+64) → Candidate Δ w p i T X Y B F S s b →
      Pf Δ .bot (2^249+2^245+160)) :
    Pf Γ .bot (2^249+2^245+180) := by
  let A := tr p w.carrier w.order (three T s i) agrees
  let L := edge w p v
  have a : depth A ≤ 600 :=
    (forceDepth agrees p w.carrier w.order (three T s i)).trans (by decide +kernel)
  have l : depth L ≤ 600 := (Atoms.EqLogic.edgeDepth w p v).le.trans (by decide)
  let Δ := L :: A :: Γ
  have ext : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have take : ∀ k ∈ Γ, k ∈ Δ := fun _ h => .tail _ (.tail _ h)
  have r := done ext (get List.mem_cons_self)
    ⟨pad (legal.weaken take) (by decide),pad (picked.weaken take) (by decide),
     pad (mem.weaken take) (by decide),h.weaken take,get (.tail _ List.mem_cons_self),
     pad (move.weaken take) (by decide)⟩
  exact pad (Exclusion.cut eq a (Exclusion.cut (Order.extra A pv) l r)) (by decide)

theorem movesOf (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    {σ : Fin n} (ck : Pf Γ (checkAt S σ) 512)
    (sub : Pf Γ (contains w q Y X) (2^247))
    (covered : Covered Γ w q η Y B F S)
    (trunc : Truncates Γ w q η T Y B F S) :
    Moves Γ w q η T X Y B F S := by
  intro m Δ f j v a i vv vq' lt ci answer
  have D := C.map j
  have yes := covered j a i lt ci
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have ok := descend (a:=ex resultF) D.O .arrow sm (carryValid j vq) vv vq' yes
  refine pad (openEx (a:=resultF) (e:=2^249+2^245+900) D.O vv sm ok ?_) (by have := presentDepth; omega)
  intro k Ξ g h r y vr rv next
  rw [resultF,reindex,slotsMap] at next
  have a₁ := comp j h
  have v₁ : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  refine pad (openNext (e:=2^249+2^245+800) (C.map a₁) v₁ next ?_) (by decide)
  intro l Θ u z p s vp pr legal pick
  have a₂ := comp a₁ z
  refine pad (Least.readPick (e:=2^249+2^245+180) (C.map a₂) vp
    (Decide.carryCheck a₂ ck) pick ?_) (by decide)
  intro o Ω t x b' a' k' vb bp facts
  have all := comp a₂ x
  have last := comp z x
  have after := comp h last
  have K := C.map all
  have vp₁ := carryValid x vp
  have vr₁ := carryValid last v₁
  have vv₁ := carryValid after vv
  have vq₁ := carryValid all vq
  have br := chainJoin K.O vr₁ vp₁ vb bp (carryEdge x pr)
  have bv := chainJoin K.O vv₁ vr₁ vb br (carryEdge last rv)
  have bq := chainJoin K.O vq₁ vv₁ vb bv (carryEdge after vq')
  have l₀ := carryAt x legal
  have p₀ := carryAt x pick
  rw [slotsMap] at l₀ p₀
  obtain ⟨l₁,p₁⟩ := downBoth K vp₁ vb bp l₀ p₀
  have hist := Coordinates.history K vb l₁
  have full := growHistory K.O vq₁ vb bq (carries all sub) hist
  have short := trunc all _ _ _ _ (carry after lt) (Decide.carryCheck after ci) vb
    (pad bq (by decide)) l₁
  refine finishRow l₁ p₁ facts.member (pad full (by decide)) short facts.move
    (pad bv (by decide)) ?_
  intro Γ' w'
  exact answer (comp after w') b' (t s) (t (u y)) (carryValid w' vb)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProgress

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTruncation
section


/-! # Truncation at arbitrary forced coordinates

An observed link in a proposed history is transported to a checked
index. Apply the checked row law under that link as a hypothesis,
then substitute the original index back into the resulting link. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates

open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private lower from Hub.CodeSiteBuildRows
open private reindexLink from Hub.CodeInitialExclusionPathMember

def RowCover (Γ : List (HF.Formula n)) (w : Site n) (p a s T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r b j x, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f p)) (2^240) →
      Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt j b) 24 →
      Pf Δ (Link (w.map f) r (f s) j x) 0 →
      Pf Δ (Link (w.map f) r (f T) j x) (2^249)

theorem RowCover.map (cover : RowCover Γ w p a s T) (k : Force.extend f Γ Δ) :
    RowCover Δ (w.map f) (f p) (f a) (f s) (f T) := fun l => cover (comp k l)

private theorem asMember {ρ : Fin 4 → Fin n}
    (h : Pf Γ (tr q w.carrier w.order ρ (.mem 0 3)) 0) :
    Pf Γ (memAt w q (ρ 0) (ρ 3)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem atIndex (cover : RowCover Γ w p a s T)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (ba : Pf Γ (.mem b a) 24) (cj : Pf Γ (checkAt j b) 24)
    (hit : Pf Γ (Link w r s j x) (2^248)) :
    Pf Γ (Link w r T j x) (2^249+4) := by
  let P := Link w r s j x
  have k := Force.addContext Γ P
  have h : Pf (P :: Γ) (Link w r T j x) (2^249) :=
    cover k r b j x (Order.extra P vr) (Order.extra P rp) (Order.extra P ba)
      (Order.extra P cj) (get List.mem_cons_self)
  apply (hit.cut h).enlarge _ (by decide)
  have a := linkSize w r s j x
  have t := linkSize w r T j x
  simp only [price,depth,Force.K]
  omega

private theorem transport (C : Short.Rules Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (same : Pf Γ (eqAt w r y j) 512) (hit : Pf Γ (Link w r T j x) (2^249+4)) :
    Pf Γ (Link w r T y x) (2^249+10) := by
  have self (a : Fin n) : Pf Γ (eqAt w r a a) (2^245) :=
    pad (ap (C.A.here.refl r a) vr) (by decide)
  have h : EqualAt Γ w r (three T j x) (three T y x) (2^245) :=
    ⟨Fin.cases (self T) (Fin.cases (pad (C.A.symmetry vr same) (by decide)) (fun _ => self x)),
     Fin.cases (self T) (Fin.cases (pad same (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (h.transfer C.A vr (by decide) sm) hit) (by omega)

private def row : HF.Formula 4 := andF (ordered 2 3 0) (.mem 0 1)

private theorem atMember (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cover : RowCover Γ w p a s T)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^238+6))
    (mem : Pf Γ (memAt w q y i) (2^245)) (hit : Pf Γ (Link w q s y x) 0) :
    Pf Γ (Link w q T y x) (2^249+500) := by
  refine pad (regularEx (P:=row) (σ:=three T y x) (d:=2^249+10) (e:=2^249+400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k u vu uq take
  have D := C.map k
  have vq' := carryValid k vq
  have old := lower D.A vq' vu uq (carryMem k mem)
  refine pad (Normal.readMember (e:=2^249+40) D.E D.O vu (carryCheck k ci) old ?_) (by decide)
  intro m₁ Ξ g l r b j vr ru ba cj same
  have all := comp k l
  have E := C.map all
  have vq₁ := carryValid all vq
  have vu₁ := carryValid l vu
  have uq' := carryEdge l uq
  have rq := chainJoin E.O vq₁ vu₁ vr ru uq'
  have rp := chainJoin E.O (carryValid all vp) vq₁ vr rq (carryEdge all qp)
  have first := reindexLink E vq₁ vr (pad rq (by decide))
    (pad (Short.carryLink all hit) (by decide)) same
  have checked := atIndex (cover.map all) vr (pad rp (by decide)) ba cj first
  have final := transport E vr same checked
  refine pad (take l r vr (pad ru (by decide)) ?_) (by decide)
  rw [SetArithmetic.three_map]
  exact final

theorem agreesAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cover : RowCover Γ w p a s T) :
    Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^249+2^245) := by
  refine pad (d:=2^249+500+10+4+10+4) ?_ (by decide)
  unfold agrees
  apply introEvery (by decide +kernel)
  intro n₁ Γ₁ f₁ k₁ y
  apply introAt _ (by decide +kernel)
  intro n₂ Γ₂ f₂ k₂ u vu up mem
  apply introEvery (by decide +kernel)
  intro n₃ Γ₃ f₃ k₃ x
  apply introAt _ (by decide +kernel)
  intro n₄ Γ₄ f₄ k₄ q vq qu hit
  have k := comp k₁ k₂
  have l := comp k₃ k₄
  have all := comp k l
  have D := C.map all
  have vu₁ : Pf Γ₄ (Force.valid (w.map ((f₄ ∘ f₃) ∘ f₂ ∘ f₁)) ((f₄ ∘ f₃) u)) 512 :=
    pad (carry l vu) (by decide)
  have vq₁ : Pf Γ₄ (Force.valid (w.map ((f₄ ∘ f₃) ∘ f₂ ∘ f₁)) q) 512 := pad vq (by decide)
  have vp₁ := carryValid all vp
  have qp := chainJoin D.O vp₁ vu₁ vq₁ qu (carry l up)
  let ρ : Fin 4 → Fin n₁ := Fin.cases y (f₁ ∘ three T s i)
  have old := asMember (w:=w.map (f₂ ∘ f₁)) (q:=u) (ρ:=f₂ ∘ ρ) mem
  have old' := carryMem l old
  have now := lower D.A vu₁ vq₁ qu old'
  rw [Short.rawLinkSlots] at hit ⊢
  exact atMember (y:=f₄ (f₃ (f₂ y))) (x:=f₄ x) D vp₁ (carryCheck all ci)
    (cover.map all) vq₁ qp (pad now (by decide)) hit

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTruncation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryHits
section




/-! # The checked-index data needed to extend a history

The hypothesis about moves describes their occurrence at some listed
index. Minimality will follow by an ordinary ground induction. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open GroundRules (Ready)
open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private lower from Hub.CodeSiteBuildRows

namespace Coverage
variable {l h c I J L R X : Fin n}

def Hits (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p b j x, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^249) →
          Pf Ξ (.mem b (g (f σ))) (2^249) → Pf Ξ (checkAt j b) (2^249) →
          Pf Ξ (memAt (w.map (g ∘ f)) p x (g (f Y))) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f B)) (g T) x) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f F)) j x) (2^249) →
          Pf Ξ .bot (2^249+2^246+2^245)) →
      Pf Δ .bot (2^249+2^247)

namespace Completion
def seq : HF.Formula 3 := seqFormula 0 1 2
def move : HF.Formula 9 :=
  andF (entry 3 2 0) (rename (slots 1 0 5 6 7 8) pick)
def rows : HF.Formula 9 :=
  andF (rename (three 3 1 2) agrees) move
def facts : HF.Formula 9 :=
  andF (rename (three 1 2 5) seq) rows
def step : HF.Formula 7 := ex (ex facts)
def more : HF.Formula 6 := .all (.imp (.mem 0 2) step)

theorem shape : legal = andF (rename (three 0 1 2) seq) more := rfl

def stepAt (w : Site n) (p j T i Y B F S : Fin n) :=
  tr p w.carrier w.order (Fin.cases j (slots T i Y B F S)) step

theorem indices (f : Fin n → Fin m) :
    f ∘ Fin.cases j (slots T i Y B F S) =
      Fin.cases (f j) (slots (f T) (f i) (f Y) (f B) (f F) (f S)) := by
  rw [← slotsMap]
  exact funext (Fin.cases rfl fun _ => rfl)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

local notation "A₀" => (2^249+2^245)

theorem record (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (i : Fin n) (hist : Pf Γ (History w p j Y s) (2^241))
    (common : Pf Γ (tr p w.carrier w.order (three T s j) agrees) A₀)
    (hit : Pf Γ (Link w p T j x) (2^249))
    (sel : Pf Γ (pickAt w p s x Y B F S) 0) :
    Pf Γ (stepAt w p j T i Y B F S) (A₀+7800) := by
  refine forceEx (φ:=ex facts) (d:=A₀+6300) (i:=s) C.O vp .arrow (by decide +kernel) ?_
  refine forceEx (φ:=facts) (d:=A₀+4800) (i:=x) C.O vp .arrow (by decide +kernel) ?_
  refine forceBoth (P:=rename (three (1:Fin 9) 2 5) seq) (S:=rows)
    (d:=A₀) (e:=A₀+3200) C.A C.O vp (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact pad hist (by decide)
  refine forceBoth (P:=rename (three (3:Fin 9) 1 2) agrees) (S:=move)
    (d:=A₀) (e:=A₀+1600) C.A C.O vp (.inl (.every .arrow)) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact common
  refine forceBoth (P:=entry (3:Fin 9) 2 0) (S:=rename (slots 1 0 5 6 7 8) pick)
    (d:=A₀) (e:=A₀) C.A C.O vp (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [Short.rawLinkSlots]
    exact pad hit (by decide)
  rw [reindex,slotsMap]
  exact pad sel (by decide)

theorem transfer (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p z j) 512)
    (ans : Pf Γ (stepAt w p j T i Y B F S) (A₀+7800)) :
    Pf Γ (stepAt w p z T i Y B F S) (A₀+8000) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (C.A.here.refl p a) vp) (by decide)
  let ρ := slots T i Y B F S
  have law : EqualAt Γ w p (Fin.cases j ρ) (Fin.cases z ρ) (2^245) :=
    ⟨Fin.cases (pad (C.A.symmetry vp same) (by decide)) (fun a => self (ρ a)),
     Fin.cases (pad same (by decide)) (fun a => self (ρ a))⟩
  have small : depth step ≤ 140 := by decide +kernel
  exact pad (ap (law.transfer C.A vp (by decide) small) ans) (by omega)

end Completion
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryHits

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEliminate
section


/-! # Induction on the listed indices of possible moves

Under denial of a least move below v, eliminate each possible row in
order. The induction statement quantifies over the check, the stronger
condition and the proposed value, so the elimination applies to any
later representative of an earlier index. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open GroundRules (Ready)
open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private lower from Hub.CodeSiteBuildRows

namespace Coverage
variable {l h c I J L R X : Fin n}

namespace Eliminate
open private Line.Ground.depth_bound from Hub.ClassCost
open private Coordinates.linkMap from Hub.CodeInitialExclusionPathMember
open Line.Ground (inductionF progressiveF beforeF)

def clause (w : Site n) (v σ s Y B F b j r x : Fin n) :=
  HF.Formula.imp (.mem b σ) (.imp (checkAt j b) (.imp (Force.valid w r)
    (.imp (edge w r v) (.imp (memAt w r x Y) (.imp (Link w r B s x)
      (.imp (Link w r F j x) .bot))))))

def row (w : Site n) (v σ s Y B F b : Fin n) :=
  HF.Formula.all (.all (.all (clause (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    v.succ.succ.succ σ.succ.succ.succ s.succ.succ.succ Y.succ.succ.succ
    B.succ.succ.succ F.succ.succ.succ b.succ.succ.succ 2 1 0)))

def prior (w : Site n) (v σ s Y B F b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 b.succ)
    (row (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0))

def test (w : Site n) (v σ s Y B F : Fin n) :=
  row (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0

theorem clauseSize (w : Site n) (v σ s Y B F b j r x : Fin n) :
    depth (clause w v σ s Y B F b j r x) ≤ 263 := by
  have k := Decide.CheckSeparation.checkHeight j b
  have l := Coordinates.linkSize w r B s x
  have h := Coordinates.linkSize w r F j x
  have u := Atoms.EqLogic.edgeDepth w r v
  have m : depth (memAt w r x Y) ≤ 86 :=
    Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) r w.carrier w.order w.names (two x Y)
  simp only [clause,Force.valid,depth]
  omega

theorem rowSize (w : Site n) (v σ s Y B F b : Fin n) :
    depth (row w v σ s Y B F b) ≤ 266 := by
  have h := clauseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    v.succ.succ.succ σ.succ.succ.succ s.succ.succ.succ Y.succ.succ.succ
    B.succ.succ.succ F.succ.succ.succ b.succ.succ.succ 2 1 0
  simp only [row,depth]
  omega

theorem priorSize (w : Site n) (v σ s Y B F b : Fin n) :
    depth (prior w v σ s Y B F b) ≤ 268 := by
  have h := rowSize (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  simp only [prior,depth]
  omega

theorem testSize (w : Site n) (v σ s Y B F : Fin n) :
    depth (test w v σ s Y B F) ≤ 266 := rowSize ..

def registration : GroundRules.Rule :=
  GroundRules.Rule.induct (test (n:=9) ⟨0,1,2⟩ 3 4 5 6 7 8)
    (by decide) ((testSize ..).trans (by decide))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w v σ s Y B F b j r x) =
      clause (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) (f j) (f r) (f x) := by
  simp only [clause,Force.valid,edge,rename,Decide.renCheck,Order.renameEntry,
    Coordinates.linkMap,Atoms.EqLogic.renMem]
  rfl

theorem rowMap (f : Fin n → Fin m) :
    rename f (row w v σ s Y B F b) =
      row (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) := by
  simp only [row,rename,clauseMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w v σ s Y B F b) =
      prior (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) := by
  simp only [prior,rename,rowMap]
  rfl

theorem universalMap (f : Fin n → Fin m) :
    rename f (.all (test w v σ s Y B F)) =
      .all (test (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F)) := by
  rw [test,rename,rowMap]
  rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem read (h : Hit Γ (row w v σ s Y B F b) d)
    (low : Pf Γ (.mem b σ) e) (cj : Pf Γ (checkAt j b) e)
    (vr : Pf Γ (Force.valid w r) 512) (rv : Pf Γ (edge w r v) e)
    (mem : Pf Γ (memAt w r x Y) e) (move : Pf Γ (Link w r B s x) e)
    (listed : Pf Γ (Link w r F j x) e) : Pf Γ .bot (max (max d e) 512+16) := by
  have l := h.atSlot j
  rw [rename,rename,clauseMap] at l
  have k := l.atSlot r
  rw [rename,clauseMap] at k
  have z := k.atSlot x
  rw [clauseMap] at z
  have g : Hit Γ (clause w v σ s Y B F b j r x) (d+6) := z
  exact pad (((((((g.ap low).ap cj).ap vr).ap rv).ap mem).ap move).ap listed).pf (by omega)

def Stage (Γ : List (HF.Formula n)) (w : Site n) (v σ s Y B F : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b j r x, Pf Δ (prior (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) b) 0 →
    Pf Δ (.mem b (f σ)) 0 → Pf Δ (checkAt j b) 0 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (edge (w.map f) r (f v)) 0 → Pf Δ (memAt (w.map f) r x (f Y)) 0 →
    Pf Δ (Link (w.map f) r (f B) (f s) x) 0 → Pf Δ (Link (w.map f) r (f F) j x) 0 →
    Pf Δ .bot d

theorem Stage.map (body : Stage Γ w v σ s Y B F d) (k : Force.extend f Γ Δ) :
    Stage Δ (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) d := by
  intro l Ξ g j
  exact body (comp k j)

private theorem proveClause (body : Stage Γ w v σ s Y B F d)
    (ih : Pf Γ (prior w v σ s Y B F b) 0) (j r x : Fin n) :
    Order.Compose.Goal Γ (clause w v σ s Y B F b j r x) (d+14) := by
  let Δ := Link w r F j x :: Link w r B s x :: memAt w r x Y :: edge w r v ::
    Force.valid w r :: checkAt j b :: HF.Formula.mem b σ :: Γ
  have inc : ∀ z ∈ Γ, z ∈ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  have h := body (Atoms.EqLogic.keep inc) b j r x (ih.weaken inc)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (Order.Compose.done h).imp.imp.imp.imp.imp.imp.imp

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem proveRow (body : Stage Γ w v σ s Y B F d) (ih : Pf Γ (prior w v σ s Y B F b) 0) :
    Order.Compose.Goal Γ (row w v σ s Y B F b) (d+26) := by
  have i := comp (comp (fresh Γ) (fresh _)) (fresh _)
  have z := carry i ih
  rw [priorMap] at z
  exact (proveClause (n:=n+3) (d:=d) (body.map i) z 2 1 0).all.all.all

theorem prove (paid : Ready Γ [registration]) (body : Stage Γ w v σ s Y B F d) :
    Hit Γ (.all (test w v σ s Y B F)) (d+33) := by
  let ρ : Fin 9 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (slots v σ s Y B F)))
  have k := paid.induct (P:=test (n:=9) ⟨0,1,2⟩ 3 4 5 6 7 8) (a:=by decide)
    (s:=(testSize ..).trans (by decide)) List.mem_cons_self ρ
  simp only [inductionF,progressiveF,beforeF,test,rename,rowMap] at k
  let P := prior (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  have i := Order.added P Γ
  have g : Order.Compose.Goal Γ (.all (.imp P (test w v σ s Y B F))) (d+32) :=
    (proveRow (d:=d) (b:=0) (w:=w.map Fin.succ) (v:=v.succ) (σ:=σ.succ)
      (s:=s.succ) (Y:=Y.succ) (B:=B.succ) (F:=F.succ)
      (fun j => body (comp i j)) (get List.mem_cons_self)).imp.all
  have h : Pf Γ ((HF.Formula.all (.imp P (test w v σ s Y B F))).imp
    (.all (test w v σ s Y B F))) 18 := k
  have u := priorSize (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  have t := testSize w v σ s Y B F
  exact ⟨pad (ap h (g (by simp only [P,depth]; omega))) (by omega),by rw [depth]; omega⟩

end Eliminate
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEliminate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPayments
section


/-! # Ground inductions used in constructing the listing

The choice comparison uses two ordinal inductions. Three more handle
the coordinate agreement, coverage and least-move arguments. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

open private Stored.grow from Hub.ForcingGraphEntrySet
open private depthClose from Hub.CodeSitePowerShortEarlier

def auxiliary : List Rule :=
  registration :: coordinateRule :: Eliminate.registration :: comparisonRules

def payments : List (HF.Formula 7) :=
  auxiliary.map (fun r => Order.closed 7 r.sentence)

theorem funded : Shared payments := by
  refine ⟨liveSeven,?_⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput auxiliary z hz))

theorem priceBound (p : HF.Formula 7) (hp : p ∈ payments) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem paymentCount : payments.length = 5 := rfl

theorem resources (paid : Ready Γ auxiliary) :
    Ready Γ [registration] ∧ Ready Γ [coordinateRule] ∧
    Ready Γ [Eliminate.registration] ∧ Ready Γ comparisonRules := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.head _)
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.tail _ (.head _))
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.tail _ (.tail _ (.head _)))
  · exact paid.restrict (fun _ h => .tail _ (.tail _ (.tail _ h)))

theorem withPayments (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^233) (stable : Stable Φ) (supply : Listing (checked (payments ++ Φ))) :
    DC.Exclusion := by
  refine ofChecked (Shared.append funded s) ?_ ?_
    (by have z : Stable payments := Stable.closedMap auxiliary _; exact fun {_} f g e => Stable.append z stable f g e) supply
  · intro p h
    exact (List.mem_append.mp h).elim (priceBound p) (cost p)
  · rw [List.length_append,paymentCount]
    omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPayments
