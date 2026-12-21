import Hub.CodeInitialHistorySelection
import Hub.CodeSetFacts
import Hub.CodeFamilyCheckFirst
import Hub.ForcingJointGuardedRowRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEarlier
section


/-! # Excluding all earlier moves at the chosen coordinate -/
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
open private Least.available from Hub.CodeHeadShortDensity
open private Coordinates.reindexLink from Hub.CodeInitialExclusionPathMember

private theorem asMember {ρ : Fin 8 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 1)) 0 := h

private theorem asBot {ρ : Fin 8 → Fin n} {C D : Fin n}
    (h : Pf Γ .bot d) : Pf Γ (tr p C D ρ .bot) d := h

private theorem memberTerm {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (memAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem u v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def listedRow : HF.Formula 9 := andF (entry 6 3 0) (entry 7 1 0)

private theorem readAvailable {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ Least.available) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Pf Δ (memAt (w.map f) r x (f (ρ 4))) (2^245) →
        Pf Δ (Link (w.map f) r (f (ρ 5)) (f (ρ 2)) x) (2^240) →
        Pf Δ (Link (w.map f) r (f (ρ 6)) (f (ρ 0)) x) 0 → Pf Δ .bot (2^248+300)) :
    Pf Γ .bot (2^248+400) := by
  refine pad (openEx (a:=andF (.mem 0 5) listedRow) (e:=2^248+370) C.O vp
    (by decide +kernel) h ?_) (by decide)
  intro m Δ f k u x vu up hu
  have D := C.map k
  have v := pad vu (by decide : 0 ≤ 512)
  refine pad (Normal.takeMember (b:=listedRow) (e:=2^248+340) D.A D.O v
    (by decide +kernel) hu ?_) (by decide)
  intro m₁ Ξ g l z vz zu mem both
  have kl := comp k l
  have vz₁ := pad vz (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=entry (6:Fin 9) 3 0) (b:=entry 7 1 0) (e:=2^248+300)
    (C.O.map kl) vz₁ .arrow (by decide +kernel) both ?_) (by decide)
  intro m₂ Θ α a r vr rz move listed
  have all := comp kl a
  have back := comp l a
  have E := C.map all
  have vr₁ := pad vr (by decide : 0 ≤ 512)
  have vu₁ := carryValid back v
  have vz₂ := carryValid a vz₁
  have mem' := carryMem a mem
  have now := lower E.A vz₂ vr₁ rz mem'
  have ru := chainJoin E.O vu₁ vz₂ vr₁ rz (carryEdge a zu)
  have rp := chainJoin E.O (carryValid all vp) vu₁ vr₁ ru (carryEdge back up)
  rw [Short.rawLinkSlots] at move listed
  exact body all r (α (g x)) vr₁ (pad rp (by decide)) (pad now (by decide)) move listed

private theorem rejectEarlier (C : Short.Rules Γ w)
    (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rv : Pf Γ (edge w r v) (2^241)) (cj : Pf Γ (checkAt j b) 0)
    (mem : Pf Γ (memAt w r z j) (2^245))
    (val : Pf Γ (memAt w r x Y) (2^245))
    (move : Pf Γ (Link w r B s x) (2^240)) (listed : Pf Γ (Link w r F z x) 0) :
    Pf Γ .bot (2^248+300) := by
  refine pad (Normal.readMember (e:=2^248+32) C.E C.O vr (pad cj (by decide)) mem ?_) (by decide)
  intro m Δ f k p c i vp pr cb ci same
  have D := C.map k
  have vr' := carryValid k vr
  have pv := chainJoin D.O (carryValid k vv) vr' vp pr (carryEdge k rv)
  have val' := lower D.A vr' vp pr (carryMem k val)
  have move' := Short.belowLink D.O vr' vp (pad pr (by decide)) (Short.carryLink k move)
  have listed' := Coordinates.reindexLink D vr' vp (pad pr (by decide))
    (pad (Short.carryLink k listed) (by decide)) same
  have old := carry k ih
  rw [priorMap] at old
  have z₁ := (Hit.mk old (small (priorSize ..))).atSlot c
  rw [rename,rowMap] at z₁
  have h := z₁.ap cb
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have cs := Order.Compose.trans o' (carry k bs) cb
  exact pad (read (e:=2^248) h (pad cs (by decide)) (pad ci (by decide)) vp
    (pad pv (by decide)) (pad val' (by decide)) (pad move' (by decide)) listed') (by decide)

private theorem unavailable {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ (ρ 2) (ρ 4) (ρ 5) (ρ 6) b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pv : Pf Γ (edge w p v) (2^239)) (cj : Pf Γ (checkAt (ρ 1) b) 0)
    (mem : Pf Γ (memAt w p (ρ 0) (ρ 1)) (2^244+4))
    (h : Pf Γ (tr p w.carrier w.order ρ Least.available) 0) :
    Pf Γ .bot (2^248+400) := by
  refine readAvailable C vp h ?_
  intro m Δ f k r x vr rp val move listed
  have D := C.map k
  have vp' := carryValid k vp
  have vv' := carryValid k vv
  have rv := chainJoin D.O vv' vp' vr rp (carryEdge k pv)
  have now := lower D.A vp' vr rp (carryMem k mem)
  have o' := carry k o
  have old := carry k ih
  rw [Order.Compose.renOrd] at o'
  rw [priorMap] at old
  exact rejectEarlier D o' (carry k bs) old vv' vr (pad rv (by decide))
    (carryCheck k cj) (pad now (by decide)) val move listed

theorem first (C : Short.Rules Γ w)
    (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rv : Pf Γ (edge w r v) 0) (cj : Pf Γ (checkAt j b) 0) (x S : Fin n) :
    Pf Γ (tr r w.carrier w.order (Fin.cases j (slots s x Y B F S)) Least.noneBefore) (2^248+424) := by
  refine introEvery (φ:=.imp (.mem 0 1) (.imp Least.available .bot)) (by decide +kernel) ?_
  intro n₁ Γ₁ f k z
  let ρ : Fin 8 → Fin n₁ := Fin.cases z (f ∘ Fin.cases j (slots s x Y B F S))
  refine introAt (a:=.mem 0 1) (b:=.imp Least.available .bot) (σ:=ρ) _ (by decide +kernel) ?_
  intro n₂ Γ₂ g l q vq qr mem
  refine introAt (a:=Least.available) (b:=.bot) _ (by decide +kernel) ?_
  intro n₃ Γ₃ α t p vp pq h
  have all := comp (comp k l) t
  have D := C.map all
  have vr' := carryValid all vr
  have vv' := carryValid all vv
  have vq' : Pf Γ₃ (Force.valid (w.map (α ∘ g ∘ f)) (α q)) 512 := pad (carry t vq) (by decide)
  have vp' : Pf Γ₃ (Force.valid (w.map (α ∘ g ∘ f)) p) 512 := pad vp (by decide)
  have pr := chainJoin D.O vr' vq' vp' pq (carry t qr)
  have pv := chainJoin D.O vv' vr' vp' pr (carryEdge all rv)
  have o' := carry all o
  have old := carry all ih
  rw [Order.Compose.renOrd] at o'
  rw [priorMap] at old
  have seen := asMember (w:=w.map (g ∘ f)) (ρ:=g ∘ ρ) (p:=q) mem
  have seen' := carryMem t seen
  have now := lower D.A vq' vp' pq seen'
  have ck := carryCheck all cj
  exact asBot (unavailable (ρ:=α ∘ g ∘ ρ) D o' (carry all bs) old vv' vp'
    (pad pv (by decide)) ck now h)

end Eliminate
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEarlier

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLegal
section


/-! # Legality of an allocated shorter table

At a checked predecessor use the already covered move and its legal
witness. Truncation supplies the prefix clause. The checked step then
transports to any name in the domain, by regularity. -/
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

namespace Completion
local notation "A₀" => (2^249+2^245)
open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope

private theorem asMem {ρ : Fin 7 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem mapTrunc (trunc : Truncates Γ w q a T Y B F S) (k : Force.extend f Γ Δ) :
    Truncates Δ (w.map f) (f q) (f a) (f T) (f Y) (f B) (f F) (f S) :=
  fun l => trunc (comp k l)

private theorem descendPresent (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^240))
    (h : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (present w p j Y B F S) (2^249) := by
  let L := edge w p q
  have O : Force.Preorder (L :: Γ) w := C.O.map (Force.addContext Γ L)
  have g := descend (a:=ex resultF) O .arrow (presentDepth.trans (by decide))
    (Order.extra L vq) (Order.extra L vp) (get List.mem_cons_self) (Order.extra L h)
  exact pad (g.inlineProof pq) (by have := presentDepth; omega)

private theorem checked (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^239))
    (ba : Pf Γ (.mem b a) 24) (cj : Pf Γ (checkAt j b) 24) :
    Pf Γ (stepAt w p j T i Y B F S) (A₀+9000) := by
  let ρ : Fin 7 → Fin n := Fin.cases j (slots T i Y B F S)
  refine pad (regularEx (p:=p) (P:=ex facts) (σ:=ρ)
    (d:=A₀+7800) (e:=A₀+8900) C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k v vv vP take
  have D := C.map k
  have vq₁ := carryValid k vq
  have vQ := chainJoin D.O vq₁ (carryValid k vp) vv vP (carryEdge k pq)
  have yes := cov k (f b) (f j) (carry k ba) (carryCheck k cj)
  have ok := descendPresent D vq₁ vv (pad vQ (by decide)) yes
  refine pad (openEx (a:=resultF) (e:=A₀+8600) D.O vv
    (presentDepth.trans (by decide)) ok ?_) (by decide)
  intro m₁ Ξ g l r x vr rv next
  rw [resultF,reindex,slotsMap] at next
  have kl := comp k l
  have vr₁ : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  refine pad (openNext (e:=A₀+8100) (C.map kl) vr₁ next ?_) (by decide)
  intro m₂ Θ u h z s vz zr legal sel
  have all := comp kl h
  have back := comp l h
  have E := C.map all
  have vv₂ := carryValid back vv
  have vr₂ := carryValid h vr₁
  have vq₂ := carryValid all vq
  have zv := chainJoin E.O vv₂ vr₂ vz zr (carryEdge h rv)
  have zq := chainJoin E.O vq₂ vv₂ vz zv (carryEdge back vQ)
  have lt := carry all ba
  have ck := carryCheck all cj
  have common := trunc all _ _ z s lt ck vz (pad zq (by decide)) (pad legal (by decide))
  have hist := Coordinates.history E vz legal
  have move := choose E.A E.O vz legal (pad sel (by decide))
  have entry := (tab.map all).toLink E vz vq₂ (pad zq (by decide)) (carryCheck all ci)
    (pad lt (by decide)) (pad ck (by decide)) move
  have row := record E vz ((u ∘ g ∘ f) i) (pad hist (by decide)) common
    (pad entry (by decide)) sel
  let L := edge (w.map (u ∘ g ∘ f)) z (u (g v))
  have ext := Force.addContext Θ L
  have z₁ := carryValid ext vz
  have low : Pf Θ L (2^241) := pad zv (by decide)
  refine pad (Exclusion.cut low ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (take (comp back ext) z z₁ (get List.mem_cons_self) ?_)) (by decide)
  unfold ρ
  rw [indices]
  exact Order.extra L row

private theorem atMember (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) 0)
    (mem : Pf Γ (memAt w p y i) 0) :
    Pf Γ (stepAt w p y T i Y B F S) (A₀+10000) := by
  let ρ : Fin 7 → Fin n := Fin.cases y (slots T i Y B F S)
  refine pad (regularEx (p:=p) (P:=ex facts) (σ:=ρ)
    (d:=A₀+9200) (e:=A₀+9800) C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k v vv vP take
  have D := C.map k
  have ry := lower D.A (carryValid k vp) vv vP (carryMem k mem)
  refine pad (Normal.readMember (e:=A₀+9300) D.E D.O vv (carryCheck k ci) ry ?_) (by decide)
  intro m₁ Θ g l r b j vr rv ba cj same
  have kl := comp k l
  have E := C.map kl
  have vq₁ := carryValid kl vq
  have vp₁ := carryValid kl vp
  have vv₁ := carryValid l vv
  have rp := chainJoin E.O vp₁ vv₁ vr rv (carryEdge l vP)
  have rq := chainJoin E.O vq₁ vp₁ vr rp (carryEdge kl pq)
  have answer := checked E vq₁ (carryCheck kl ci) (cov.map kl)
    (tab.map kl) (mapTrunc trunc kl) vr (pad rq (by decide)) ba cj
  let L := stepAt (w.map (g ∘ f)) r j (g (f T)) (g (f i)) (g (f Y))
    (g (f B)) (g (f F)) (g (f S))
  have ext := Force.addContext Θ L
  have u := transfer (w:=w.map (g ∘ f)) (T:=g (f T)) (i:=g (f i))
    (Y:=g (f Y)) (B:=g (f B)) (F:=g (f F)) (S:=g (f S))
    (E.map ext) (Order.extra L vr) (Order.extra L same) (get List.mem_cons_self)
  have d : depth L ≤ 600 :=
    (Source.Forcing.Realize.Critical.forceDepth step r (g (f w.carrier)) (g (f w.order))
      (Fin.cases j (slots (g (f T)) (g (f i)) (g (f Y)) (g (f B)) (g (f F)) (g (f S))))).trans
        (by decide +kernel)
  refine pad (Exclusion.cut answer d (take (comp l ext) r
    (Order.extra L vr) (pad (Order.extra L rv) (by decide)) ?_)) (by decide)
  unfold ρ
  rw [indices]
  exact pad u (by decide)

theorem legalTable (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (hist : Pf Γ (History w q i Y T) (2^248+2^247+10214)) :
    Pf Γ (legalAt w q T i Y B F S) (A₀+12000) := by
  rw [legalAt,shape]
  refine pad (forceBoth (P:=rename (three (0:Fin 6) 1 2) seq) (S:=more)
    (d:=2^249) (e:=A₀+10000+10+4) C.A C.O vq (.inl .arrow) (.every .arrow)
    (by decide +kernel) ?_ ?_) (by decide)
  · rw [reindex,SetArithmetic.three_map]
    exact pad hist (by decide)
  refine introEvery (φ:=.imp (.mem 0 2) step) (by decide +kernel) ?_
  intro m Δ f k y
  let ρ : Fin 7 → Fin m := Fin.cases y (f ∘ slots T i Y B F S)
  refine introAt (σ:=ρ) (a:=.mem 0 2) (b:=step) _ (by decide +kernel) ?_
  intro m₁ Θ g l p vp pq mem
  have kl := comp k l
  have seen := asMem (w:=w.map (g ∘ f)) (p:=p) (ρ:=g ∘ ρ) mem
  unfold ρ
  rw [slotsMap,indices]
  have ck := carryCheck kl ci
  exact atMember (y:=g y) (C.map kl) (carryValid kl vq) ck (cov.map kl)
    (tab.map kl) (mapTrunc trunc kl) (pad vp (by decide)) pq seen

end Completion
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLegal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCoordinate
section


/-! # The shorter legal witness selected at a checked coordinate

The selected prefix need only be a sequence. Comparison with a legal
history of that length identifies the prefix, and hence transfers its
least-listed move to the legal history. This produces the desired
entry of the common table without a second induction on legality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Atoms.EqLogic (eqAt)
open Coordinates (Selection carryLegal lowerLegal)
open private reverseEq from Hub.CodeInitialExclusionPick
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i a j x z R I : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Transfer

local notation "J" => (2^248+2^247+2^246)

private theorem swap (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p v t) (2^248+2^247+2^242))
    (h : Pf Γ (pickAt w p v x Y B F S) (2^248)) :
    Pf Γ (pickAt w p t x Y B F S) (J+6000) := by
  have self (y : Fin n) : Pf Γ (eqAt w p y y) J :=
    pad (ap (C.A.here.refl p y) vp) (by decide)
  have rev := reverseEq C.A vp eq
  have pair : EqualAt Γ w p (slots v x Y B F S) (slots t x Y B F S) J :=
    ⟨Fin.cases (pad eq (by decide)) (fun i => self (slots v x Y B F S i.succ)),
     Fin.cases (pad rev (by decide)) (fun i => self (slots v x Y B F S i.succ))⟩
  exact pad (ap (pair.transfer C.A vp (by decide) pickDepth) h)
    (by have := pickDepth; omega)

theorem entryAt (tab : Allocated Γ w I η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (top : Pf Γ (checkAt I η) 512)
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^246))
    (short : Pf Γ (legalAt w p t j Y B F S) (2^245))
    (selected : Selection Γ w p s j Y B F S v z (2^241))
    (link : Pf Γ (Link w p s j x) (2^241)) :
    Pf Γ (Link w p T j x) (J+35000) := by
  let P := legalAt w p s i Y B F S
  let k := Force.addContext Γ P
  have same := uniquePrefix (C.map k) (Order.extra P vq) (Order.extra P ord)
    (paid.map k) (u.map k) (Order.extra P vp) (Order.extra P pq)
    (Order.extra P lt) (Order.extra P ci) (Order.extra P ba) (Order.extra P cj)
    (get List.mem_cons_self) (Order.extra P short)
    (Order.extra P selected.hist) (pad (Order.extra P selected.past) (by decide))
  have eq := same.inlineProof long
  have hist := Coordinates.history C vp long
  have move := selected.value C vp (pad hist (by decide)) link
  have changed := swap C vp (pad eq (by decide)) move
  have yes := choose (d:=J+6000) C.A C.O vp (pad short (by decide)) changed
  let L := HF.Formula.mem b η
  let h := Force.addContext Γ L
  have hit := (tab.map h).toLink (C.map h) (Order.extra L vp) (Order.extra L vq)
    (pad (Order.extra L pq) (by decide)) (Order.extra L top) (get List.mem_cons_self)
    (Order.extra L cj) (Order.extra L yes)
  exact pad (hit.inlineProof (Order.Compose.trans ord lt ba)) (by decide)

end Transfer

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCoordinate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProject
section




/-! # Reading a legal prefix in the allocated table -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Atoms.EqLogic (eqAt)
open Coordinates (Selection carryLegal lowerLegal)
open Decide (carryCheck)
open private downBoth from Hub.CodeHeadShortDensity
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i a j x z R I r : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Transfer

local notation "J" => (2^248+2^247+2^246)
local notation "J₁" => (2^248+2^247+2^246+2^242)

private theorem presentBelow (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^241)) (h : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (present w r j Y B F S) J := by
  let P := edge w r q
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have yes := descend (a:=ex resultF) O .arrow sm (Order.extra P vq)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (yes.inlineProof rq) (by have := presentDepth; omega)

private theorem linkBelow (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^240+64)) (h : Pf Γ (Link w q s j x) 0) :
    Pf Γ (Link w r s j x) (2^241) := by
  let P := edge w r q
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have yes := Short.belowLink O (Order.extra P vq)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (yes.inlineProof rq) (by decide)

/-- The challenge may be made at any later condition r. First open a
shorter legal history, then select the coincident prefix from the longer
history. All equalities are used at the resulting common condition. -/
theorem project (tab : Allocated Γ w I η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) 0)
    (top : Pf Γ (checkAt I η) 512)
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (hit : Pf Γ (Link w r s j x) 0)
    (yes : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (Link w r T j x) (J₁+100000) := by
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  refine pad (regularEx (σ:=three T j x) (d:=J+36000) (e:=J₁+90000)
    C.O (by decide +kernel) ?_) (by decide)
  intro n₁ Γ₁ f₁ h₁ v vv v₁r accept
  have v₁p := chainJoin (C.O.map h₁) (carryValid h₁ vp) (carryValid h₁ vr) vv v₁r (carryEdge h₁ rp)
  have v₁q := chainJoin (C.O.map h₁) (carryValid h₁ vq) (carryValid h₁ vp) vv v₁p (carryEdge h₁ pq)
  have ok := carry h₁ yes
  rw [presentMap] at ok
  have y := presentBelow (C.map h₁) (carryValid h₁ vq) vv (pad v₁q (by decide)) ok
  refine pad (openEx (a:=resultF) (e:=J₁+86000) (C.O.map h₁) vv sm y ?_) (by have := presentDepth; omega)
  intro n₂ Γ₂ f₂ h₂ e y' ve ev next
  have h₁₂ := comp h₁ h₂
  have v₂ : Pf Γ₂ (Force.valid (w.map (f₂ ∘ f₁)) e) 512 := pad ve (by decide)
  rw [resultF,reindex,slotsMap] at next
  refine pad (openNext (e:=J₁+80000) (C.map h₁₂) v₂ next ?_) (by decide)
  intro n₃ Γ₃ f₃ h₃ d t vd de short chosen
  have k := comp h₁₂ h₃
  have k' := comp h₂ h₃
  have D := C.map k
  have dem := carryValid k' vv
  have dew := carryValid h₃ v₂
  have dv := chainJoin D.O dem dew vd de (carryEdge h₃ ev)
  have dp := chainJoin D.O (carryValid k vp) dem vd dv (carryEdge k' v₁p)
  have current := lowerLegal D (carryValid k vp) vd (pad dp (by decide)) (carryLegal k long)
  refine pad (Coordinates.select (e:=J₁+70000) D vd (carryCheck k ci) (carryCheck k cj)
    (pad (carry k ba) (by decide)) current ?_) (by decide)
  intro n₄ Γ₄ f₄ h₄ z s₀ x₀ vz zd L
  have all := comp k h₄
  have fromV := comp k' h₄
  have K := C.map all
  have vd₁ := carryValid h₄ vd
  have vv₁ := carryValid fromV vv
  have zv := chainJoin K.O vv₁ vd₁ vz zd (carryEdge h₄ dv)
  have zr := chainJoin K.O (carryValid all vr) vv₁ vz zv (carryEdge fromV v₁r)
  have zp := chainJoin K.O (carryValid all vp) (carryValid all vr) vz zr (carryEdge all rp)
  have zq := chainJoin K.O (carryValid all vq) (carryValid all vp) vz zp (carryEdge all pq)
  have seen := linkBelow K (carryValid all vr) vz (pad zr (by decide)) (Short.carryLink all hit)
  have long' := lowerLegal K (carryValid all vp) vz (pad zp (by decide)) (carryLegal all long)
  have ch := carryAt h₄ chosen
  rw [slotsMap] at ch
  have short' := (downBoth K vd₁ vz (pad zd (by decide)) (carryLegal h₄ short) ch).1
  have c := carry all ord
  rw [Order.Compose.renOrd] at c
  have L' := L.below K vz vz (pad (ap (K.O.refl z) vz) (by decide))
  have posted := entryAt (tab.map all) K (carryValid all vq) c (paid.map all)
    (u.map all) vz (pad zq (by decide)) (carryCheck all top) (carry all lt)
    (carryCheck all ci) (carry all ba) (carryCheck all cj) long' short' L' seen
  let P := edge (w.map (f₄ ∘ (f₃ ∘ (f₂ ∘ f₁)))) z (f₄ (f₃ (f₂ v)))
  have k₀ := Force.addContext Γ₄ P
  have ret := accept (comp fromV k₀) z (Order.extra P vz) (get List.mem_cons_self)
  rw [SetArithmetic.three_map] at ret
  exact pad ((ret (pad (Order.extra P posted) (by decide))).inlineProof zv) (by decide)

end Transfer

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProject

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingPrefixes
section


/-! # Every earlier legal history agrees with the common listing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Decide (carryCheck)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p σ : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.truncates (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 1024) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) (top : Pf Γ (checkAt t η) 512)
    (cov : Covered Γ w q η Y B F S) : Truncates Γ w q η T Y B F S := by
  intro m Δ f j a i v s lt ci vv vq' legal
  refine Coordinates.agreesAt (C.map j) vv (pad ci (by decide)) ?_
  intro k Ξ g h r b x y vr rv ba cx link
  have both := comp j h
  have o := carry both ord
  rw [Order.Compose.renOrd] at o
  have low := Order.Compose.trans o (carry h lt) ba
  let L := HF.Formula.mem b (g (f η))
  let P := edge (w.map (g ∘ f)) (g v) (g (f q))
  let O := ordinalFormula (g (f η))
  let Θ := P :: L :: O :: Ξ
  have e : Force.extend id Ξ Θ := Atoms.EqLogic.keep
    (fun _ k => .tail _ (.tail _ (.tail _ k)))
  have after := comp h e
  have all := comp both e
  have cj := carryCheck e cx
  have yes := cov all b x (get (.tail _ List.mem_cons_self)) cj
  have cv := carryValid after vv
  have rr := carryValid e vr
  have step := carryEdge e rv
  have prior := carryCheck after ci
  have old := Coordinates.carryLegal after legal
  have got := Short.carryLink e link
  have row := Transfer.project (tab.map all) (C.map all) (carryValid all vq)
    (get (.tail _ (.tail _ List.mem_cons_self))) (paid.map all) (u.map all)
    cv (get List.mem_cons_self) (carryCheck all top) (pad (carry after lt) (by decide))
    (pad prior (by decide)) (pad (carry e ba) (by decide)) (pad cj (by decide))
    old rr step got yes
  have r₁ := row.inlineProof (Order.extra L (Order.extra O (carryEdge h vq')))
  have r₂ := r₁.inlineProof (Order.extra O low)
  exact pad (r₂.inlineProof o) (by decide)

namespace Coverage
open Order.Compose.Joint.Ordinals (Inputs)

theorem prefixes (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) (top : Pf Γ (checkAt t η) 512)
    (len : Pf Γ (checkAt S σ) 512) (sub : Pf Γ (contains w q Y X) (2^247)) :
    Prefixes Γ w q t η X Y B F S := by
  intro m Δ f j R cov tab
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  intro k Ξ g h
  exact movesOf (C.map j) (carryValid j vq) (carryCheck j len) (carries j sub)
    cov (tab.truncates (C.map j) (carryValid j vq) (pad o (by decide))
      (paid.map j) (u.map j) (carryCheck j top) cov) h

/-- All preexisting histories and their dense move proofs are supplied
by this one induction on the common checked length. -/
theorem fromResponses (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (r : Respond Γ w q η Y B F S)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) :=
  finish C vq a b paid o ck K len ol listed sub r
    (prefixes C vq o paid (Least.uniquePick C vq K len ol listed) ck len sub) qp done

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingPrefixes

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRespond
section




/-! # A least listed move extends the completed shorter history

With a completed history fixed, deny such an extension below v.
For each candidate row, the induction hypothesis makes its index
minimal. The denial therefore excludes the row itself. A single
refinement carrying a listed move now gives a contradiction. -/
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

local notation "J₀" => (2^249+2^246)

namespace Eliminate

open Least (noneBefore indexed witnessF afterMem)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem picked (C : Short.Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (cs : Pf Γ (checkAt S σ) 512) (o : Pf Γ (ordinalFormula σ) 512)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (bs : Pf Γ (.mem b σ) 0) (cj : Pf Γ (checkAt j b) 0)
    (vr : Pf Γ (Force.valid w r) 512) (rv : Pf Γ (edge w r v) 0)
    (mem : Pf Γ (memAt w r x Y) 0) (move : Pf Γ (Link w r B s x) 0)
    (listed : Pf Γ (Link w r F j x) 0) :
    Pf Γ (pickAt w r s x Y B F S) J₀ := by
  have minimal := first C o bs ih vv vr rv cj x S
  have live := Decide.Graph.realiseAt w r C.E C.pair C.zero C.uniq cs (pad bs (by decide))
    (pad cj (by decide))
  have yes := Decide.childMember C.A vr live
  let ρ := slots s x Y B F S
  let τ : Fin 7 → Fin n := Fin.cases j ρ
  refine pad (forceBoth (σ:=ρ) (P:=.mem 1 2) (S:=afterMem) (d:=0) (e:=2^248+6800)
    C.A C.O vr (.inr ⟨1,2,rfl⟩) .arrow (by decide +kernel)
    (memberTerm (w:=w) (ρ:=ρ) (u:=1) (v:=2) mem) ?_) (by decide)
  refine forceBoth (P:=entry (3:Fin 6) 0 1) (S:=ex witnessF) (d:=0) (e:=2^248+5200)
    C.A C.O vr (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [Short.rawLinkSlots]
    exact move
  refine forceEx (i:=j) (φ:=witnessF) (d:=2^248+3700) C.O vr .arrow (by decide +kernel) ?_
  refine forceBoth (P:=.mem (0:Fin 7) 6) (S:=indexed) (d:=2^247) (e:=2^248+2100)
    C.A C.O vr (.inr ⟨0,6,rfl⟩) .arrow (by decide +kernel)
    (memberTerm (w:=w) (ρ:=τ) (u:=0) (v:=6) (pad yes (by decide))) ?_
  refine forceBoth (P:=entry (5:Fin 7) 0 2) (S:=noneBefore) (d:=0) (e:=2^248+500)
    C.A C.O vr (.inl .arrow) (.every .arrow) (by decide +kernel) ?_ (pad minimal (by decide))
  rw [Short.rawLinkSlots]
  exact listed

theorem exclude (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vq' : Pf Γ (edge w v q) 0)
    (cs : Pf Γ (checkAt S σ) 512) (o : Pf Γ (ordinalFormula σ) 512)
    (paid : Ready Γ [registration])
    (legal : Pf Γ (legalAt w q T i Y B F S) (2^249+2^245+12000))
    (deny : ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
      ∀ p b, Pf Ξ (Force.valid (w.map g) p) 512 →
        Pf Ξ (edge (w.map g) p (g v)) (2^239) →
        Pf Ξ (legalAt (w.map g) p (g T) (g i) (g Y) (g B) (g F) (g S)) J₀ →
        Pf Ξ (pickAt (w.map g) p (g T) b (g Y) (g B) (g F) (g S)) J₀ →
        Pf Ξ .bot (J₀+6500)) :
    Hit Γ (.all (test w v σ T Y B F)) (J₀+6500+33) := by
  refine prove paid ?_
  intro m Δ f k b j r x ih bs cj vr rv mem move listed
  have D := C.map k
  have vv₁ := carryValid k vv
  have vq₁ := carryValid k vq
  have rq := chainJoin D.O vq₁ vv₁ vr rv (carryEdge k vq')
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have sel := picked D vv₁ (carryCheck k cs) o' ih bs cj vr rv mem move listed
  have ok := descend (a:=PathName.legal) D.O .arrow legalDepth vq₁ vr
    (pad rq (by decide)) (Coordinates.carryLegal k legal)
  exact deny k r x vr (pad rv (by decide)) (pad ok (by have := legalDepth; omega)) sel

end Eliminate

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem respond (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (o : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (cs : Pf Γ (checkAt S σ) 512) (os : Pf Γ (ordinalFormula σ) 512)
    (extra : Ready Γ [Eliminate.registration]) (hits : Hits Γ w q η Y B F σ) :
    Respond Γ w q η Y B F S := by
  intro m Δ f k a i R v ae ci cov tab hist vv vq' deny
  have D := C.map k
  have vq₁ := carryValid k vq
  have o' := carry k o
  have os' := carry k os
  rw [Order.Compose.renOrd] at o' os'
  have oa := Order.Compose.ordinalDown o' ae
  have ck := pad ci (by decide : 0 ≤ 512)
  have trun : Truncates Δ (w.map f) (f q) a R (f Y) (f B) (f F) (f S) :=
    tab.truncates D vq₁ (pad oa (by decide)) (paid.map k) (u.map k) ck cov
  have legal := Completion.legalTable D vq₁ ck cov tab trun hist
  have none := Eliminate.exclude D vq₁ vv vq' (carryCheck k cs) os' (extra.map k) legal deny
  refine hits k a i R v ae ci hist vv vq' ?_
  intro m₁ Ξ g l p b j x vp pv bs cj mem move listed
  have all := none.map l
  rw [Eliminate.universalMap] at all
  have h := all.atSlot b
  rw [Eliminate.test,Eliminate.rowMap] at h
  exact pad (Eliminate.read h bs cj vp pv mem move listed) (by decide)

open Order.Compose.Joint.Ordinals (Inputs)

theorem fromHits (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (extra : Ready Γ [Eliminate.registration])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (hits : Hits Γ w q η Y B F σ)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) :=
  fromResponses C vq a b paid o ck K len ol listed sub
    (respond C vq o paid (Least.uniquePick C vq K len ol listed) len ol extra hits) qp done

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRespond

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingHits
section



/-! # Reading an available move at an actual checked index

Only the chosen move is looked up. The index may depend on a refinement,
and the listing need not be total on its checked ordinal. -/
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
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {q p r x a i v Y B F S σ T η : Fin n}

open private Short.rawLinkSlots from Hub.CodeSitePowerCommonRows
open private Coordinates.reindexLink from Hub.CodeInitialExclusionPathMember
open private lower from Hub.CodeSiteBuildRows

namespace Coverage

local notation "K₁" => (2^248+2^247)
local notation "K₂" => (2^249+2^246+2^245)

/-- Density of actual answers to shorter histories, with no listing in scope. -/
def Answers (Γ : List (HF.Formula n)) (w : Site n) (q η Y B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (K₁+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p x, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) K₁ →
          Pf Ξ (memAt (w.map (g ∘ f)) p x (g (f Y))) K₁ →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f B)) (g T) x) K₁ →
          Pf Ξ .bot (K₂+5000)) →
      Pf Δ .bot (2^249+2^247)

/-- The listing covers every member of Y, with no restriction on other entries. -/
def Indexed (Γ : List (HF.Formula n)) (w : Site n) (q Y F σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^249) →
      Pf Δ (memAt (w.map f) p x (f Y)) K₁ →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ r b j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) r (g p)) (2^240) →
          Pf Ξ (.mem b (g (f σ))) (2^249) → Pf Ξ (checkAt j b) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) r (g (f F)) j (g x)) (2^249) →
          Pf Ξ .bot K₂) →
      Pf Δ .bot (K₂+5000)

/-- F, S, Y. Each y in Y is listed by some index in S. -/
def onto : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (ex (andF (.mem 0 3) (entry 2 0 1))))

/-- B, T, Y. The shorter history T admits a move in Y. -/
def nextF : HF.Formula 3 := ex (andF (.mem 0 3) (entry 1 2 0))

private theorem indexAt (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) (2^249)) (h : Pf Γ (memAt w p x Y) K₁)
    (a : Pf Γ (tr q w.carrier w.order (three F S Y) onto) (2^249)) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three F S Y))
      (ex (andF (.mem 0 3) (entry 2 0 1)))) (2^249+7) := by
  unfold onto at a
  exact applyAt (by decide +kernel) (everyAt (by decide +kernel) a x) vp pq h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem hits (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (moves : Answers Γ w q η Y B) (index : Indexed Γ w q Y F σ) :
    Hits Γ w q η Y B F σ := by
  intro m Δ f k a i T v lo ci hist vv vq' go
  refine moves k a i T v lo ci hist vv vq' ?_
  intro l Ξ g h p x vp pv xY step
  have path := comp k h
  have vv₁ := carryValid h vv
  have vq₁ := carryEdge h vq'
  have pq := chainJoin (C.O.map path) (carryValid path vq) vv₁ vp pv vq₁
  refine index path p x vp (pad pq (by decide)) xY ?_
  intro d Θ u j r b z vr rp low cz found
  have N := C.map (comp path j)
  have vp' := carryValid j vp
  have vv₂ := carryValid (comp h j) vv
  have pv₂ := carryEdge j pv
  have rv := chainJoin N.O vv₂ vp' vr rp pv₂
  have m₀ := carryMem j xY
  have m' := lower N.A vp' vr rp m₀
  let E := edge (w.map (u ∘ (g ∘ f))) r (u p)
  have link := Short.carryLink j step
  have O := N.O.map (Force.addContext Θ E)
  have a₁ := Short.belowLink O (Order.extra E vp') (Order.extra E vr)
    (get List.mem_cons_self) (Order.extra E link)
  exact go (comp h j) r b z (u x) vr (pad rv (by decide)) low cz (pad m' (by decide))
    (pad (a₁.inlineProof rp) (by decide)) found

theorem indexed (C : Short.Rules Γ w) (ck : Pf Γ (checkAt S σ) 512)
    (a : Pf Γ (tr q w.carrier w.order (three F S Y) onto) (2^249)) :
    Indexed Γ w q Y F σ := by
  intro m Δ f k p x vp pq xY go
  have N := C.map k
  have onto' := carryAt k a
  rw [SetArithmetic.three_map] at onto'
  have start := indexAt vp pq xY onto'
  refine pad (openEx (e:=K₂+350) N.O vp (by decide +kernel) start ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ u l vu up ask
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := N.map j₁
  refine pad (Normal.takeMember (e:=K₂+250) (j:=0) (u:=3) (b:=entry 2 0 1)
    L.A L.O v₁ (by decide +kernel) ask ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ v vv vu' mem row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := N.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  have ck' := carryCheck (comp k path) ck
  refine pad (Normal.readMember (e:=K₂) (y:=f₂ l) M.E M.O v₂ ck' mem ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ r b j vr rv low check same
  have all := comp path j₃
  have R := N.map all
  have v₂' := carryValid j₃ v₂
  have rp := chainJoin R.O (carryValid all vp) v₂' vr rv (carryEdge j₃ vp')
  rw [Short.rawLinkSlots] at row
  have old := carryAt j₃ row
  rw [SetArithmetic.three_map] at old
  have checked := Coordinates.reindexLink (s:=f₃ (f₂ (f₁ (f F)))) (i:=f₃ (f₂ l))
    (x:=f₃ (f₂ (f₁ x))) R v₂' vr (pad rv (by decide)) (pad old (by decide)) same
  exact go all r b j vr (pad rp (by decide)) (pad low (by decide)) (pad check (by decide))
    (pad checked (by decide))

/-- The move may be known before the request for a particular refinement. -/
theorem answers (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (K₁+10214) →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three (f B) T (f Y)) nextF) (2^249)) :
    Answers Γ w q η Y B := by
  intro m Δ f k b i T v low check h vv vq' go
  have N := C.map k
  have sm : depth nextF ≤ 140 := by decide +kernel
  have start := descend N.O .arrow sm (carryValid k vq) vv (pad vq' (by decide))
    (a k b i T low check h)
  refine pad (openEx (a:=andF (.mem 0 3) (entry 1 2 0)) (e:=K₂+5100) N.O vv
    (by decide +kernel) start ?_) (by decide +kernel)
  intro n₁ Γ₁ f₁ j₁ u x vu uv yes
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := N.map j₁
  refine pad (Normal.takeMember (e:=K₂+5000) (j:=0) (u:=3) (b:=entry 1 2 0)
    L.A L.O v₁ (by decide +kernel) yes ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ p vp pu mem row
  have all := comp j₁ j₂
  have v₂ := pad vp (by decide : 0 ≤ 512)
  have v₁' := carryValid j₂ v₁
  have uv' := carryEdge j₂ uv
  have pv := chainJoin (N.O.map all) (carryValid all vv) v₁' v₂ pu uv'
  rw [Short.rawLinkSlots] at row
  exact go all p (f₂ x) v₂ (pad pv (by decide)) (pad mem (by decide)) (pad row (by decide))

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingHits

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryListing
section




/-! # Reduction of path reflection to a listing of the old children

The remaining graph construction may strengthen the starting condition.
It supplies the later range, an ordinal listing of its elements, and
availability of a move for every proper history over the later range.
There is no requirement on the listing away from the chosen range. -/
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

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

structure Data (Γ : List (HF.Formula n)) (w : Site n) (v η B X Y F S σ : Fin n) : Prop where
  len : Pf Γ (checkAt S σ) 512
  ord : Pf Γ (ordinalFormula σ) 512
  single : Pf Γ (tr v w.carrier w.order (three F S Y) (functional 0)) (2^247)
  range : Pf Γ (contains w v Y X) (2^247)
  answers : Answers Γ w v η Y B
  indexed : Indexed Γ w v Y F σ

def Accept (Γ : List (HF.Formula n)) (w : Site n) (q η B X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y F S σ, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (edge (w.map f) v (f q)) (2^249) →
      Data Δ (w.map f) v (f η) (f B) (f X) Y F S σ →
      Pf Δ .bot (2^250+1400)

theorem accept {κ : Fin n}
    (C : Short.Rules Γ w) (site : SiteAt Γ w.carrier w.order κ)
    (r : Ready Γ rules) (paid : Ready Γ auxiliary)
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (done : Finish Γ w q t η B X) : Accept Γ w q η B X := by
  intro m Δ f k v Y F S σ vv vq data
  have D := C.map k
  obtain ⟨a,b,c,cmp⟩ := resources (paid.map k)
  have K := comparisonInputs (site.map k) (r.map k) cmp
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have final : Finish Δ (w.map f) (f q) (f t) (f η) (f B) (f X) := by
    intro l Ξ g h
    exact done (comp k h)
  exact fromHits D vv (r.map k) a b c o' (Decide.carryCheck k ck) K
    data.len data.ord data.single data.range (hits D vv data.answers data.indexed) vq final

/-- Only the image range, its enumeration and history transfer remain
as graph inputs. The path and all truncations are supplied internally. -/
def Enumeration (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules → Ready Γ auxiliary →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Short.Rules Γ ⟨C,B,q⟩ → Short.Rules Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Accept Γ ⟨C',B',q⟩ q η r' x' →
    Pf Γ .bot (2^250+2^248)

theorem listing (a : Enumeration Φ) : Listing (checked (payments ++ Φ)) := by
  intro n Γ f i r c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid reply
  have j : Force.extend f (payments ++ Φ) Γ := fun _ h => i _ (.tail _ h)
  have k : Force.extend f Φ Γ := fun _ h => j _ (List.mem_append_right _ h)
  have h : Ready Γ auxiliary := (GroundRules.ready auxiliary Φ).map j
  have P := useChecks i r c.upper.eq c.upper.pairs A (low.pre q)
  have Q := useChecks i r c.upper.eq c.upper.pairs H (high.pre q)
  have o := Order.Compose.ordinalDown (c.toCore.ord c.first) z.shorter
  exact a k r h c ord p t η R x C B T C' B' R' x' q z im low high v qp parts P Q valid
    (accept Q high r h (pad o (by decide)) (pad z.check (by decide)) reply)

theorem ofEnumeration (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^233) (stable : Stable Φ) (a : Enumeration Φ) : DC.Exclusion :=
  withPayments s cost len stable (listing a)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryListing

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRank
section



/-! # Rank and index bounds of a singleton condition

Only the one row can occur. At each regular level, either it lies
below the level and can be bounded one stage above the ranks of its
members, or there are no relevant rows. A coordinate test likewise
has at most one possible index. -/
set_option pp.maxSteps 500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.Insert
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (inLevelF dep_in coordinateF regularF)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit)
open private Line.rename_and Line.rename_ex from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {z t σ θ b i y a : Fin n} {P Q : HF.Formula n}

private theorem resolve (u : Pf (P :: Γ) Q d) (v : Pf (P.imp .bot :: Γ) Q e)
    (a : depth P ≤ 430) (b : depth Q ≤ 430) : Pf Γ Q (max d e + 24) := by
  let t := Q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have no := ((Order.extra P k).mp (u.weaken (Θ:=P :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp no)
  apply bad.impI.classical.enlarge
  · simp only [t,price,depth,K]; omega
  · omega

private theorem startFullRank (reg : Pf Γ (regularF θ) 24) : Hit Γ (ex (.mem 0 θ.succ)) 72 := by
  have h := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.right.left

private theorem transportLevel (E : EqEnv Γ) (i : Pf Γ (.eq z t) d)
    (h : Pf Γ (inLevelF z θ) e) : Pf Γ (inLevelF t θ) (max d e+6000) := by
  have same : ∀ j, Pf Γ (.eq (two z θ j) (two t θ j)) (d+2) :=
    Fin.cases (pad i (by omega)) (Fin.cases (pad (E.refl θ) (by omega)) fun h => h.elim0)
  have sm := dep_in (0 : Fin 2) 1
  have v := E.substitute _ (sm.trans (by decide)) (two z θ) (two t θ) same
  rw [renIn,renIn] at v
  exact pad (ap v h) (by omega)

private theorem carrySingle (h : Force.extend f Γ Δ) (s : Pf Γ (doubleton z z t) 0) :
    Pf Δ (doubleton (f z) (f z) (f t)) 0 := carry h s

private theorem carryRow (h : Force.extend f Γ Δ) (r : Pf Γ (rowF z σ i y a) 0) :
    Pf Δ (rowF (f z) (f σ) (f i) (f y) (f a)) 0 := carry h r

private theorem atRank (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (m : Pf Γ (.mem b θ) 24)
    (u : Pf Γ ((inLevelF z θ).imp (inLevelF z b)) (2^102)) :
    Goal Γ (ranks t θ) (2^103) := by
  let M := HF.Formula.mem 0 t.succ
  let L := inLevelF 0 θ.succ
  let Ξ := L :: M :: Γ.map (rename Fin.succ)
  have h := comp (added M Γ) (Force.addContext _ L)
  have pair : Pf Ξ (doubleton z.succ z.succ t.succ) 0 := carry h s
  have eq := singletonOut (w:=0) (pad pair (by decide)) (get (d:=0) (.tail _ List.mem_cons_self))
  have zθ := transportLevel (E.map h) eq (θ:=θ.succ) (get (d:=0) List.mem_cons_self)
  have k := carry h u
  rw [rename,renIn,renIn] at k
  have zb := transportLevel (E.map h) ((E.map h).symm eq) (ap k zθ)
  refine Goal.raise (Goal.witness (P:=andF (.mem 0 θ.succ) (rank t.succ θ.succ 0)) (d:=2^102+7000) b ?_) (by decide)
  rw [Line.rename_and,renRank]
  exact ((done m).leftRight (done zb).imp.imp.all).raise (by decide)

private theorem fromImpossible (no : Pf Γ (P.imp .bot) 0) (sp : depth P ≤ 430) (sq : depth Q ≤ 430) :
    Pf Γ (P.imp Q) 24 := by
  have bad := ap (Order.extra P no) (get (d:=0) List.mem_cons_self)
  apply (Order.extra (Q.imp .bot) bad).impI.classical.impI.enlarge
  · simp only [price,K,depth]; omega
  · omega

private theorem ranksSmall (t θ : Fin n) : depth (ranks t θ) ≤ 100 := by
  have a := dep_in (0 : Fin (n+2)) θ.succ.succ
  have b := dep_in (0 : Fin (n+2)) (Fin.succ 0)
  simp only [ranks,rank,depth_ex,depth_and,depth]
  omega

private theorem ranksAt (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0)
    (reg : Pf Γ (regularF θ) 24) : Pf Γ (ranks t θ) (2^110) := by
  let P := inLevelF z θ
  let N := P.imp .bot
  have hP : depth P ≤ 430 := Order.Compose.small (dep_in ..)
  have hQ : depth (ranks t θ) ≤ 430 := Order.Compose.small (ranksSmall ..)
  refine pad (resolve (d:=2^106) (e:=2^106) ?_ ?_ hP hQ) (by decide)
  · have g := G.push P
    have reg₁ := Order.extra P reg
    have u := lowerOfIn (g.uniformAt (ordOfReg reg₁)) (x:=z) (get (d:=0) List.mem_cons_self)
    have v := Hit.mk u (Order.Compose.small (lowerDepth ..))
    let V := andF (.mem 0 θ.succ) (bounded z.succ 0)
    have k := added V (P :: Γ)
    have r := carry k reg₁
    rw [renReg] at r
    have bigger := supportLimit r v.opened.left.pf
    let B := andF (.mem 1 0) (.mem 0 θ.succ.succ)
    have j := added B (V :: (P :: Γ).map (rename Fin.succ))
    have jr := carry j r
    rw [renReg] at jr
    have both := comp k j
    have lay := supportLayer (g.map both) jr bigger.opened.right.pf
    have per := carry j v.opened.right.pf
    rw [renBounded] at per
    have low := lowerOfBound bigger.opened.left.pf per
    have inside := fromLower lay.ground lay.ordinal lay.existsLevel low
    have good : Pf (B :: (V :: (P :: Γ).map (rename Fin.succ)).map (rename Fin.succ))
        ((inLevelF z.succ.succ θ.succ.succ).imp (inLevelF z.succ.succ 0)) (2^102) := by
      refine pad ((done (Order.extra (inLevelF z.succ.succ θ.succ.succ) inside)).imp ?_) (by decide)
      rw [depth]
      have a := dep_in z.succ.succ θ.succ.succ
      have b := dep_in z.succ.succ 0
      omega
    refine pad (v.elim (e:=2^105) ?_ hQ) (by decide)
    rw [ranks,Line.rename_ex,Line.rename_and,renRank]
    refine Goal.raise (bigger.elim (e:=2^103) ?_) (by decide)
    rw [Line.rename_ex,Line.rename_and,renRank]
    exact atRank ((G.equality.push P).map both) (carrySingle both (Order.extra P s))
      bigger.opened.right.pf good
  · have w := startFullRank (Order.extra N reg)
    have j := added (.mem 0 θ.succ) (N :: Γ)
    have no : Pf (N :: Γ) (P.imp .bot) 0 := get List.mem_cons_self
    have k := carry j no
    unfold P at k
    simp only [rename,renIn] at k
    refine pad (w.elim (e:=2^103) ?_ hQ) (by decide)
    rw [ranks,Line.rename_ex,Line.rename_and,renRank]
    exact atRank ((G.push N).map j).equality (carrySingle j (Order.extra N s)) (pad w.opened.pf (by decide))
      (pad (fromImpossible k (Order.Compose.small (dep_in ..)) (Order.Compose.small (dep_in ..))) (by decide))

theorem singletonRanks (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0) :
    Pf Γ (allRanks t) (2^120) := by
  have j := added (regularF 0) Γ
  have ans := ranksAt (G.map j) (carrySingle j s) (θ:=0) (get List.mem_cons_self)
  refine pad ((done ans).imp.all ?_) (by decide)
  rw [depth,depth]
  have a := regDepth (0 : Fin (n+1))
  have b := ranksSmall t.succ (0 : Fin (n+1))
  omega

theorem singletonLevel {H : Fin n} (k : Decide.CheckRank.Frame Γ θ H)
    (s : Pf Γ (doubleton z z t) 0) (vz : Pf Γ (inLevelF z θ) (2^148)) :
    Pf Γ (inLevelF t θ) (2^149) := by
  have bounds : Hit Γ (ranks t θ) (2^110) :=
    ⟨ranksAt k.ground s k.reg,Order.Compose.small (ranksSmall ..)⟩
  let A := andF (.mem 0 θ.succ) (rank t.succ θ.succ 0)
  have h := added A Γ
  have old := k.map h
  have pair := pad (carrySingle h s) (show 0 ≤ 48 by decide)
  have inside := old.ground.equality.leftMem pair
  have lim := old.below bounds.opened.left.pf
  have row := bounds.opened.right.atSlot z.succ
  simp only [rename,renIn] at row
  have oldZ := Rank.carryIn h vz
  have below := ((row.ap inside).ap oldZ).pf
  have mem := old.into bounds.opened.left.pf (Rank.boundedDouble lim pair below below)
  refine pad (bounds.elim (p:=inLevelF t θ) (e:=2^148+1000) ?_ (Order.Compose.small (dep_in ..))) (by decide)
  rw [renIn]
  exact (done (inOfMem old.lev mem)).raise (by decide)

private theorem atIndex {j u v : Fin n} (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (next : Pf Γ ((HF.Formula.mem i θ).imp (.mem i b)) 256)
    (h : Pf Γ (hasF t θ j u v) 0) : Pf Γ (.mem j b) 6600 := by
  let P := andF (.mem 0 t.succ) (rowF 0 θ.succ j.succ u.succ v.succ)
  have k := added P Γ
  have a' : Hit Γ (ex P) 0 := ⟨h,of_decide_eq_true rfl⟩
  refine pad (a'.elim (p:=.mem j b) (e:=6192) ?_ (of_decide_eq_true rfl)) (by decide)
  apply done
  refine compareRow (d:=6000) (x:=0) (τ:=θ.succ) (j:=j.succ) (u:=u.succ) (b:=v.succ)
    (E.map k) (carrySingle k s) (carryRow k row)
    a'.opened.left.pf a'.opened.right.pf (of_decide_eq_true rfl) ?_
  intro m Δ f j' et ei _
  have kj := comp k j'
  have e := E.map kj
  have lt := ap (e.mem (e.refl _) (e.symm et)) (carry kj ix)
  have lt' := ap (carry kj next) lt
  exact pad (ap (e.mem (e.symm ei) (e.refl _)) lt') (by decide)

private theorem idxOf (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (m : Pf Γ (.mem b θ) 24) (next : Pf Γ ((HF.Formula.mem i θ).imp (.mem i b)) 256) :
    Goal Γ (Order.Compose.indices t θ) 6700 := by
  let p := hasF t.succ.succ.succ θ.succ.succ.succ 2 1 0
  have k := comp (comp (up Γ) (up _)) (added p _)
  have r := atIndex (j:=2) (u:=1) (v:=0) (θ:=θ.succ.succ.succ) (b:=b.succ.succ.succ)
    (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) (carry k next) (get List.mem_cons_self)
  refine Goal.raise (Goal.witness (P:=andF (.mem 0 θ.succ)
    (idx t.succ θ.succ 0)) (d:=6650) b ?_) (by decide)
  rw [Line.rename_and,renIdx]
  exact ((done m).leftRight (done r).imp.all.all.all).raise (by decide)

private theorem indicesAt (E : EqEnv Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0)
    (reg : Pf Γ (regularF θ) 24) : Pf Γ (Order.Compose.indices t θ) 7000 := by
  let P := HF.Formula.mem i θ
  let N := P.imp .bot
  have hQ : depth (Order.Compose.indices t θ) ≤ 430 := of_decide_eq_true rfl
  refine pad (resolve (P:=P) (d:=6800) (e:=6800) ?_ ?_ (of_decide_eq_true rfl) hQ) (by decide)
  · have w := supportLimit (Order.extra P reg) (β:=i) (get List.mem_cons_self)
    have k := comp (Force.addContext Γ P) (added (andF (.mem i.succ 0) (.mem 0 θ.succ)) _)
    refine pad (w.elim (e:=6700) ?_ hQ) (by decide)
    rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
    exact idxOf (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) w.opened.right.pf
      (pad ((done (Order.extra (.mem i.succ θ.succ) w.opened.left.pf)).imp (of_decide_eq_true rfl)) (by decide))
  · have w := startFullRank (Order.extra N reg)
    have k := comp (Force.addContext Γ N) (added (.mem 0 θ.succ) _)
    have no : Pf (.mem 0 θ.succ :: (N :: Γ).map (rename Fin.succ)) (rename Fin.succ N) 0 :=
      carry (added (.mem 0 θ.succ) _) (get List.mem_cons_self)
    refine pad (w.elim (e:=6700) ?_ hQ) (by decide)
    rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
    exact idxOf (E.map k) (carrySingle k s) (carryRow k row) (carry k ix) (pad w.opened.pf (by decide))
      (pad (fromImpossible (P:=.mem i.succ θ.succ) no (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))

theorem singletonIndices (G : Ground Γ) (s : Pf Γ (doubleton z z t) 0)
    (row : Pf Γ (rowF z σ i y a) 0) (ix : Pf Γ (.mem i σ) 0) :
    Pf Γ (allIndices t) (2^120) := by
  have j := added (coordinateF 0) Γ
  have ans := indicesAt (G.equality.map j) (carrySingle j s) (carryRow j row) (carry j ix)
    (regularAt (t:=0) (get List.mem_cons_self))
  refine pad ((done ans).imp.all ?_) (by decide)
  rw [depth,depth]
  have a := GraphKit.Orders.dep_coord (0 : Fin (n+1))
  have b : depth (Order.Compose.indices t.succ 0) ≤ 100 := of_decide_eq_true rfl
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.Insert
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster
section





/-! Install an independent singleton row at an unused ordinal. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}

open Order.Compose (small)
open Transversal (assigned)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open private Union.opening from Hub.CodeSiteRankUnionProjectionRow
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF cutF)
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in)
open Prepared.Bearing.HeadSite.Five.Mixing (typedSize packageType)
namespace Insert

open private Order.spec from Hub.CodeSetOrderPairs
open private Common.diagonal from Hub.CodeSiteRankPairLive
open private Order.Compose.Joint.GuardRow.put Order.Compose.Joint.GuardRow.witness
  Order.Compose.Joint.GuardRow.withRow from Hub.ForcingJointGuardedRowRank
open Prepared.Bearing.HeadSite.Five.Mixing (contain subGuard)
open Order.Compose.Joint.Ordinals (asRelation rawJoin)
open GraphKit.Orders (dep_relation)

/-- The consumer of the fresh row needs a condition and its actual assignment. -/
def Need (Γ : List (HF.Formula n)) (w : Site n) (H σ p y : Fin n) (d : Nat) : Prop :=
  ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
    ∀ h i, Pf Ξ (.mem i (g σ)) 48 → Pf Ξ (.mem h (g H)) 48 →
    Pf Ξ (Force.valid (w.map g) h) 512 → Pf Ξ (edge (w.map g) h (g p)) 512 →
    Pf Ξ (assigned (w.map g) (g σ) h i (g y)) 512 → Pf Ξ .bot d

theorem Need.map (k : Need Γ w H σ p y d) (i : Force.extend f Γ Δ) :
    Need Δ (w.map f) (f H) (f σ) (f p) (f y) d := fun j => k (comp i j)

open private NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem Fresh.singleton (h : Fresh Γ p s q z σ i y a)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0) :
    Pf Γ (Order.Compose.raw s) (2^120+256) := by
  let P := HF.Formula.mem 0 s.succ
  have ext := added P Γ
  have u := h.map ext
  have r := moveRow (x:=0) u.laws.ground.equality u.one u.row
    (get (Γ:=P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  have v := (done r).leftRight ((done u.coord).leftRight ((done u.index).leftRight
    ((done (Rank.carryIn ext iy)).leftRight (done (Rank.carryIn ext ia)))))
  have typed := packageType (Hit.mk (v (typedSize ..)) (typedSize ..))
  have ranks := singletonRanks h.laws.ground h.one
  have indices := singletonIndices h.laws.ground h.one h.row h.index
  have sz := small (depthRaw s)
  rw [Order.Compose.rawEq] at sz ⊢
  exact pad (((done typed).imp.all.leftRight ((done ranks).leftRight (done indices))) sz) (by decide)

/-- The diagram of the order may use either the rank where a row is
inserted, or a higher rank. Only the carrier and the rule for writing
edges are needed from the order description. -/
structure Window (Γ : List (HF.Formula n)) (w : Site n) (θ H b : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Atoms.Equation.Unions Γ
  high : θ = b ∨ ∃ M, CheckRank.Frame Γ b M ∧ Pf Γ (.mem θ b) 24
  carrier : Pf Γ (describes carrierF w.carrier b) 128
  post : ∀ {k d} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
    ∀ {p q}, Pf Ξ (GraphKit.Orders.relationF (g b) p q) d →
    Pf Ξ (GraphKit.Orders.relationF (g b) q q) d →
    Pf Ξ (entry (g w.order) p q) (max d 512 + 256)

theorem Window.map (Z : Window Γ w θ H b) (j : Force.extend f Γ Δ) :
    Window Δ (w.map f) (f θ) (f H) (f b) := by
  have c := carry j Z.carrier
  rw [describes,Line.rename_comp,SetArithmetic.two_map] at c
  refine ⟨Z.lo.map j,Z.env.map j,Graph.carryPair j Z.pair,Z.un.map j,?_,c,
    fun i => Z.post (comp j i)⟩
  rcases Z.high with e | ⟨M,u,v⟩
  · exact .inl (congrArg f e)
  · exact .inr ⟨f M,u.map j,carry j v⟩

private theorem Window.write (Z : Window Γ w θ H b) {x y : Fin n}
    (i : Pf Γ (GraphKit.Orders.relationF b x y) d)
    (j : Pf Γ (GraphKit.Orders.relationF b y y) d) :
    Pf Γ (entry w.order x y) (max d 512 + 256) :=
  Z.post (Atoms.EqLogic.keep fun _ m => m) i j

theorem Fresh.finish (h : Fresh Γ p s q z σ i y a) (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0)
    (ea : Pf Γ (empty a) 0) (iq : Pf Γ (inLevelF q θ) 0) (m : Pf Γ (.mem z q) 120)
    (go : Need Γ w H σ p y d) : Pf Γ .bot (max d (2^220)+2^209) := by
  have rs := h.singleton iy ia
  have rawS : Hit (Order.Compose.raw s :: Γ) (Order.Compose.raw s) 72 := ⟨get List.mem_cons_self,small (depthRaw ..)⟩
  have ext := Force.addContext Γ (Order.Compose.raw s)
  have rawQ := rawJoin (Z.env.map ext) (h.map ext).split
    ((unpack step).right.right.left.shiftRaw ext) rawS
  have high : Pf Γ (inLevelF q b) (2^120) := by
    rcases Z.high with eq | ⟨M,t,lt⟩
    · rw [eq] at iq
      exact pad iq (by decide)
    · exact pad (mono t.ground (ordOfReg t.reg)
        (NameChild.existsLevel (unpack step).left.pf) lt iq) (by decide)
  have k := h.refineStep hist step high
    (pad (rawQ.inlineProof rs) (by decide))
  have pq := asRelation (pad hist (by decide)) (pad k (by decide))
  have diag := asRelation (pad hist (by decide)) (pad (stepSelf k) (by decide))
  have link := Z.write pq
    (asRelation (pad hist (by decide)) (pad step (by decide)))
  have self := Z.write diag diag

  have bound : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have valid := (Order.spec Z.carrier q bound).2
  rw [Order.renameCarrier] at valid
  have vq : Pf Γ (Force.valid w q) (2^200+37) := ap valid diag
  have mq := memOfIn (Z.lo.ground.uniformAt (ordOfReg Z.lo.reg)) Z.lo.lev iq
  let A := Force.valid w q
  let B := HF.Formula.mem q H
  let C := edge w q p
  let D := assigned w σ q i y
  have u := contain m h.row
  have v := Transversal.assignedIntro (w:=w) (u:=q) (h:=q) (z:=a) (σ:=σ) (i:=i) (y:=y)
    (get (Γ:=A :: Γ) List.mem_cons_self) (Order.extra A self)
    (Order.extra A (pad ea (by decide))) (Order.extra A (pad u (by decide)))
  have e : Force.extend id Γ (D :: C :: B :: A :: Γ) := Atoms.EqLogic.keep fun _ i =>
    .tail _ (.tail _ (.tail _ (.tail _ i)))
  have out := go e q i (pad (carry e h.index) (by decide))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := out.inlineProof (Order.extra C (Order.extra B v))
  exact pad (((t.inlineProof (Order.extra B (Order.extra A link))).inlineProof
    (Order.extra A mq)).inlineProof vq) (by omega)

open private Order.Compose.Joint.regularRow from Hub.ForcingJointLift

theorem install (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (ip : Pf Γ (inLevelF p θ) 0) (coord : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (ii : Pf Γ (.mem i σ) 0) (limit : Pf Γ (Order.Compose.idx p σ i) 24)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0)
    (ea : Pf Γ (empty a) 0) (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^222)+2^210) := by
  apply pad (d:=max 4 (max (2^149) (max d (2^220)+2^209+2^120)+3)+48+600) _ (by omega)
  refine Order.Compose.Joint.GuardRow.withRow (Q:=.bot) Z.pair σ i y a
    (of_decide_eq_true rfl) ?_
  intro m Δ f k z row
  have drow := Order.Compose.Joint.regularRow (Z.map k).lo (carry k lt)
    (Hit.mk row (of_decide_eq_true rfl)) (carry k ii) (Rank.carryIn k iy) (Rank.carryIn k ia)
  refine Order.Compose.Joint.GuardRow.witness (Q:=.bot) (Atoms.Equation.makeSet (Z.map k).pair z z)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ e s
  have bnd := singletonLevel ((Z.map k).map e).lo (t:=0) (z:=z.succ) s (Rank.carryIn e drow)
  refine Order.Compose.Joint.GuardRow.put (Q:=.bot) bnd (small (dep_in ..)) (of_decide_eq_true rfl) ?_
  intro Φ l ins
  have a₁ := comp k (comp e l)
  have j := Z.map a₁
  refine Order.Compose.Joint.GuardRow.withUnion (Q:=.bot) j.env j.pair j.un j.lo.reg (Rank.carryIn a₁ ip) ins (of_decide_eq_true rfl) ?_
  intro r Ξ g' u q union iq
  have ke := comp (comp e l) u
  have all := comp k ke
  have z₁ := Z.map all
  have yp := Rank.carryIn all iy
  have ap := Rank.carryIn all ia
  have st := stepCarry all step
  have single : Pf Ξ (doubleton (g' z.succ) (g' z.succ) (g' 0)) 0 := carry (comp l u) s
  have member := z₁.env.ground.equality.leftMem (pad single (by decide))
  have mem := ((Hit.mk (subGuard union).2 (of_decide_eq_true rfl)).atSlot (g' z.succ)).ap member
  have cc := carry all coord
  rw [renCoord] at cc
  have args : Fresh Ξ (g' (f p).succ) (g' 0) q (g' z.succ) (g' (f σ).succ)
      (g' (f i).succ) (g' (f y).succ) (g' (f a).succ) := ⟨z₁.env,single,carry ke row,
    Order.Compose.Joint.GuardRow.covered union,pad (subGuard union).1 (by decide),carry all limit,cc,carry all ii⟩
  have hst := carry all hist
  rw [Order.renameHistory] at hst
  exact args.finish z₁ hst st yp ap
    (carry all ea) iq (pad mem.pf (by decide)) (go.map all)

/-- The old allIndices law supplies a strict bound i on the indices at σ.
Since i belongs to σ, i itself may be used for the new row. -/
private theorem choose (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (ip : Pf Γ (inLevelF p θ) 0) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (iy : Pf Γ (inLevelF y σ) 0)
    (ea : Pf Γ (empty a) 0) (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^223)+2^211) := by
  have h := (unpack step).right.right.left.fields.right.right.atSlot σ
  simp only [rename,renCoord,Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx] at h
  have data : Hit Γ (Order.Compose.indices p σ) 123 := h.ap co
  have e := Union.opening data
  let A := HF.Formula.mem 0 σ.succ
  let E := inLevelF a.succ σ.succ
  have h₀ := data.opened.left.pf
  have v := (Z.map e).lo.below (pad (carry e lt) (by decide))
  have rank := fromLower v.ground v.ordinal v.existsLevel
    (lowerOfBound h₀ (CheckRank.emptyBound (y:=a.succ) (pad (carry e ea) (by decide)) 0))
  let Θ := andF (.mem 0 σ.succ) (Order.Compose.idx p.succ σ.succ 0) :: Γ.map (rename Fin.succ)
  have k := comp (Force.addContext Θ A) (Force.addContext _ E)
  have j := comp e k
  have gh := carry j hist
  rw [Order.renameHistory] at gh
  have cc := carry j co
  rw [renCoord] at cc
  have z := install (Z.map j) gh (stepCarry j step) (Rank.carryIn j ip) cc
    (carry j lt) (i:=0) (get (.tail _ List.mem_cons_self)) (carry k data.opened.right.pf)
    (Rank.carryIn j iy) (a:=a.succ) (get List.mem_cons_self) (carry j ea) (go.map j)
  refine pad (data.elim (p:=.bot) (e:=max d (2^222)+2^210+2^103) ?_ (of_decide_eq_true rfl)) (by omega)
  exact (done ((z.inlineProof (Order.extra A rank)).inlineProof h₀)).raise (by omega)

theorem fromWindow (Z : Window Γ w θ H b)
    (hist : Hit Γ (ex (Order.witness b p p)) 513) (ip : θ = b ∨ Pf Γ (.mem p H) (2^108))
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ θ) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  have k := Union.opening hist
  let A := history (0 : Fin (n+1)) b.succ
  let B := stepF 0 b.succ p.succ p.succ

  let X := inLevelF p.succ θ.succ
  let Y := inLevelF y.succ σ.succ
  let Θ := Order.witness b p p :: Γ.map (rename Fin.succ)
  have j : Force.extend id Θ (Y :: X :: B :: A :: Θ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ (.tail _ m)))
  have h := comp k j
  have z : Hit (Y :: X :: B :: A :: Θ) (ex (empty 0)) 512 :=
    ⟨carry h zero,of_decide_eq_true rfl⟩
  have l := Union.opening z
  have g := comp h l
  have gh : Pf (Y :: X :: B :: A :: Θ) A 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have gi := carry l gh
  unfold A at gi
  rw [Order.renameHistory] at gi
  have cc := carry g co
  rw [renCoord] at cc
  have st : Pf (Y :: X :: B :: A :: Θ) B 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have xv : Pf (Y :: X :: B :: A :: Θ) X 0 := get (.tail _ List.mem_cons_self)
  have yv : Pf (Y :: X :: B :: A :: Θ) Y 0 := get List.mem_cons_self
  have x := choose (Z.map g) gi (stepCarry l st) (Rank.carryIn (σ:=Fin.succ) l xv) cc
    (carry g lt) (Rank.carryIn (σ:=Fin.succ) l yv) (a:=0) z.opened.pf (go.map g)
  have a := z.elim (p:=.bot) (e:=max d (2^223)+2^211) (done x) (of_decide_eq_true rfl)
  have pa : Pf Θ X (2^109) := by
    rcases ip with eq | mem
    · subst θ
      exact pad (unpack hist.opened.right.pf).left.pf (by decide)
    · exact pad (Rank.carryIn k (inOfMem Z.lo.lev mem)) (by decide)
  have s := a.inlineProof (Order.extra X (Order.extra B (Order.extra A (Rank.carryIn k iy))))
  have b₁ := s.inlineProof (Order.extra B (Order.extra A pa))
  have b₂ := b₁.inlineProof (Order.extra A hist.opened.right.pf)
  refine pad (hist.elim (p:=.bot) (e:=max d (2^224)+2^212+2^201) ?_ (of_decide_eq_true rfl)) (by omega)
  exact (done (b₂.inlineProof hist.opened.left.pf)).raise (by omega)

theorem start (Z : Region Γ w θ H b M)
    (vr : Pf Γ (Force.valid w p) 512) (ip : Pf Γ (.mem p H) (2^108))
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ θ) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  apply fromWindow (b:=b) _ (Common.diagonal Z vr) (.inr ip) co lt iy zero go
  refine ⟨Z.lo,Z.env,Z.pair,Z.un,.inr ⟨M,Z.hi,Z.lt⟩,Z.table.carrier,?_⟩
  intro _ _ _ _ f _ _ a c
  exact (Z.map f).table.write (Z.map f).pair a c

end Insert

theorem Region.roster (Z : Region Γ w θ H b M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (z : Pf Γ (ex (empty 0)) 512)
    (below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f u)) 48 → Pf Δ (inLevelF y (f σ)) (2^200)) :
    Roster Γ w u H σ := by
  intro m d Δ f e j p ju ph vp go
  have cc := carry e co
  rw [renCoord] at cc
  exact Insert.start (Z.map e) vp ph cc (carry e lt) (below e j ju) (carry e z) go

theorem Query.roster (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    Roster Γ (targetSite α) u H σ := by
  refine h.zone.roster h.slice.coord h.slice.below h.paid.zero ?_
  intro m Δ f e y mem
  have k := h.map e
  have r := (Hit.mk k.size (small (boundedDepth ..))).atSlot y
  rw [rename,renIn] at r
  have l := k.zone.lo.below (pad k.slice.below (by decide))
  exact pad (mono l.ground l.ordinal l.existsLevel k.slice.above (r.ap mem).pf) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRegion
section



/-! # Order access at the second stage

The original order frame retains the distinguished final height. For
the earlier graph site, the carrier and edge descriptions suffice.
The diagonal already bounds every valid condition at this level. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {b g z : Fin n}

open private Order.spec from Hub.CodeSetOrderPairs
open private Order.putBody from Hub.CodeSetOrderPairs
open private LowTag.Cut.decode from Hub.CodeJointLowCut

structure Region (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) : Prop where
  lo : CheckRank.Frame Γ b M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Unions Γ
  table : SiteAt Γ w.carrier w.order b

theorem Region.map (Z : Region Γ w b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f b) (f M) :=
  ⟨Z.lo.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,Z.table.map i⟩

theorem Region.carrier (Z : Region Γ w b M) :
    Pf Γ (describes GraphKit.Orders.carrierF w.carrier b) 128 :=
  pad Z.table.carrier (by decide)

theorem Region.edges (Z : Region Γ w b M) :
    Pf Γ (describes GraphKit.Orders.edgeF w.order b) 128 :=
  pad Z.table.order (by decide)

theorem Region.diagonal (Z : Region Γ w b M) (vr : Pf Γ (Force.valid w r) 512) :
    Hit Γ (ex (Order.witness b r r)) 513 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec Z.carrier r s).1
  rw [renameCarrier] at k
  exact ⟨ap k vr,small (dep_relation b r r)⟩

theorem Region.write (a : Region Γ w s M)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (entry w.order p q) (max d 512 + 256) := by
  let uv := ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have t := (Order.spec (a.map (added uv Γ)).edges 0 GraphKit.Orders.dep_edge).2
  rw [renameEdge] at t
  have edge := ap t (Order.putBody ord pp vv)
  have label := ord.andI edge (of_decide_eq_true rfl)
  have z := label.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs a.pair p q).exE (q:=entry w.order p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem Region.readEdge (o : Region Γ w b M)
    (h : Pf Γ (Force.edge w q s) 512) :
    Pf Γ (relationF b q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have t := (Order.spec (o.map (added P Γ)).edges 0 GraphKit.Orders.dep_edge).1
  rw [renameEdge] at t
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap t hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := LowTag.Cut.decode ((o.env.ground.equality.next P).map f) (b:=b.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRegion
