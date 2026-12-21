import Hub.CodeInitialExclusionPick
import Hub.CodeHeadShortDensity
import Hub.CodeSitePowerCommonRead
import Hub.CodeNumericCheck
import Hub.CodeSitePowerCommonRows
import Hub.CodeSiteRankPairReverse
import Hub.CodeHeadBoundsSubset
import Hub.CodeSitePowerShortRecords
import Hub.CodeSiteSelectorStageAssignment

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathMember
section



/-! # Every legal successor belongs to the recorded range -/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (openEx)
open HeadForcing.Normal (takeMember takeRight)
open Atoms.EqLogic (memAt)
open Decide (denyMem carryNotMem)
open private Q5Bounds.Choice.SetForcing.Paths.pathF Q5Bounds.Choice.SetForcing.Paths.pickF Q5Bounds.Choice.SetForcing.Paths.availableF
  from Q5Bounds.Choice.LongPaths
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η Y B F S T t : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def rest : HF.Formula 7 :=
  andF (entry 4 0 2) (ex (andF (.mem 0 7) (andF (entry 6 0 3)
    (.all (.imp (.mem 0 1) (.imp (Q5Bounds.Choice.SetForcing.Paths.availableF 5 6 7 2 0) .bot))))))

theorem nextMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (memAt w p b Y) (max d (2^245)+5000) := by
  let N := max d (2^245)
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  refine pad (Decide.regular (σ:=two b Y) (d:=N+4100) A vp (.mem 0 1) (by decide) ?_)
    (by unfold N Force.T; omega)
  intro m Δ f j v vv low deny
  rw [SetArithmetic.two_map] at deny
  have v' := carryValid j vp
  have yes := carry j h
  rw [nextMap] at yes
  have now := descend (a:=nextF) (O.map j) .arrow sm v' vv (pad low (by decide)) yes
  let P := Q5Bounds.Choice.SetForcing.Paths.pathF (3:Fin 7) 4 6 5 0 1
  let Q := andF (HF.Formula.mem (2:Fin 7) 3) rest
  have sz : depth (andF P Q) ≤ 140 := by
    change depth (ex (andF P Q)) ≤ 140 at sm
    rw [GraphKit.depth_ex] at sm; omega
  refine pad (openEx (a:=andF P Q) (e:=N+1600) (O.map j) vv sm now ?_)
    (by unfold N; omega)
  intro l Λ g r q s vq qv both
  have j₁ := comp j r
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (takeRight (a:=P) (b:=Q) (e:=N+1300) (O.map j₁) vq' sz both ?_)
    (by unfold N; omega)
  intro u Ξ y z t vt tq chosen
  have j₂ := comp j₁ z
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₁ := carryValid (comp r z) vv
  have q₁ := carryValid z vq'
  have edge₁ := carryEdge z qv
  have tv := chainJoin (O.map j₂) v₁ q₁ vt' tq edge₁
  refine pad (takeMember (j:=2) (u:=3) (b:=rest) (e:=N+1000) (A.map j₂) (O.map j₂)
    vt' (by decide +kernel) chosen ?_) (by unfold N; omega)
  intro k Θ a l' x vx xt member _
  have back := comp (comp r z) l'
  have v₂ := carryValid back vv
  have t₂ := carryValid l' vt'
  have live := pad vx (by decide : 0 ≤ 512)
  have edge₂ := carryEdge l' tv
  have xv := chainJoin (O.map (comp j back)) v₂ t₂ live xt edge₂
  have denied := carryNotMem back deny
  exact pad (denyMem live xv denied member) (by unfold N; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLink
section



/-! # Publishing every forced legal move at each checked index

A fresh representative for the value may be chosen after the
refinement. Only the literal child enters the bounded table.
The final entry refers again to the caller's original value.
-/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition
open private accompany from Hub.CodeHeadShortDensity
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η a Y B F S T t : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.toLink (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^245))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (yes : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (Link w p T i b) (max d (2^248)+18000) := by
  let k := max d (2^248)
  have bound : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  have mem := nextMember C.A C.O vp yes
  refine pad (regularEx (σ:=three T i b) (d:=k+15000) (e:=k+17000) C.O bound ?_) (by unfold k; omega)
  intro m Δ f j v vv low take
  have mc := Foundation.carryMem j mem
  refine pad (Foundation.witness (k:=k+16000) mc vv (pad low (by decide)) ?_) (by unfold k; omega)
  intro u Θ g h r y vr rv act eq
  have back := comp j h
  have L := C.map back
  have v₁ := carryValid h vv
  have p₁ := carryValid back vp
  have q₁ := carryValid back vq
  have e₁ := carryEdge h low
  have rp := chainJoin L.O p₁ v₁ vr rv e₁
  have rq := chainJoin L.O q₁ p₁ vr rp (carryEdge back pq)
  have moves := carry back yes
  rw [nextMap] at moves
  have later := descend (a:=nextF) L.O .arrow sm p₁ vr (pad rp (by decide)) moves
  obtain ⟨forw,rev⟩ := accompany L.A vr eq (g (f i)) (g (f Y)) (g (f B)) (g (f F)) (g (f S)) (g (f T))
  have next := ap (forw.transfer L.A vr (by decide) sm) later
  have t₁ := Decide.carryCheck back parent
  have i₁ := Decide.carryCheck back ck
  have child := (tab.map back).insert L.A L.O L.E L.pair L.zero L.uniq vr
    (pad rq (by decide)) t₁ (carry back lt) i₁ act next
  have out := ap (rev.transfer L.A vr (by decide) bound) child
  refine pad (take h r vr (pad rv (by decide)) ?_) (by unfold k; omega)
  rw [SetArithmetic.three_map]
  exact pad out (by unfold k; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRow
section



/-! # A decoded checked path row satisfies the sequence matrix

At the condition which sees the literal tag we recover the associated
index, its ground membership in the length, and the legal move. Equality
transports the ordered pair from that tag to the originally queried name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
local notation "row" => HeadForcing.Normal.row
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
open private Short.replaceCode from Hub.CodeSitePowerCommonRead
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η a Y X B F S T t x z : Fin n}
private theorem forceMem {u v : Fin 6} {σ : Fin 6 → Fin n}
    (h : Pf Γ (memAt w p (σ u) (σ v)) d) : Pf Γ (tr p w.carrier w.order σ (.mem u v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem movePair (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x z) 512) (o : Pf Γ (pairAt w p i b z) (2^240)) :
    Pf Γ (pairAt w p i b x) (2^247) := by
  have h := C.A.symmetry vp eq
  let r := eqAt w p z x
  have j := Force.addContext Γ r
  have he : Pf (r :: Γ) (eqAt w p z x) 512 := get List.mem_cons_self
  have out := Short.replaceCode (w:=w) (x:=i) (y:=b) (C.A.map j)
    (Order.extra r vp) he (pad (Order.extra r o) (by decide))
  exact pad (out.inlineProof h) (by decide)

private theorem emit {σ : Fin 6 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (idx : Pf Γ (memAt w p (σ 1) (σ 4)) (2^245))
    (mem : Pf Γ (memAt w p (σ 0) (σ 5)) (2^247))
    (o : Pf Γ (pairAt w p (σ 1) (σ 0) (σ 2)) (2^247)) :
    Pf Γ (tr p w.carrier w.order σ row) (2^247+3200) := by
  have h : Pf Γ (tr p w.carrier w.order σ (ordered 1 0 2)) (2^247) := by
    rw [show ordered (1:Fin 6) 0 2 = rename (three 1 0 2) (ordered 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact o
  have tail := forceBoth (σ:=σ) (P:=.mem 0 5) (S:=ordered (1:Fin 6) 0 2) (d:=2^247)
    C.A C.O vp (.inr ⟨0,5,rfl⟩) .arrow (by decide +kernel) (forceMem (σ:=σ) (u:=0) (v:=5) mem) h
  exact forceBoth (σ:=σ) (P:=.mem 1 4) (S:=andF (.mem 0 5) (ordered (1:Fin 6) 0 2)) (d:=2^245)
    C.A C.O vp (.inr ⟨1,4,rfl⟩) .arrow (by decide +kernel) (forceMem (σ:=σ) (u:=1) (v:=4) idx) tail

theorem closeRow (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 168)
    (ck : Pf Γ (checkAt i a) 168) (mem : Pf Γ (memAt w p b X) (2^247))
    (eq : Pf Γ (eqAt w p x z) 512) (o : Pf Γ (pairAt w p i b z) (2^240))
    (T : Fin n) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three T t X)) (ex (ex row))) (2^247+6200) := by
  have ix := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent
    (pad lt (by decide)) (pad ck (by decide))
  have hit := Decide.childMember C.A vp ix
  have po := movePair C vp eq o
  let σ : Fin 4 → Fin n := Fin.cases x (three T t X)
  let ρ : Fin 5 → Fin n := Fin.cases i σ
  let α : Fin 6 → Fin n := Fin.cases b ρ
  have h := emit (σ:=α) C vp (pad hit (by decide)) mem po
  have h' := forceEx (φ:=row) (σ:=ρ) (i:=b) C.O vp .arrow (by decide +kernel) h
  exact forceEx (φ:=ex row) (σ:=σ) (i:=i) C.O vp .arrow (by decide +kernel) h'

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingClean
section




/-! # No stray members of the checked path name

A member of T need not itself be a stored pair. At each refinement,
read its literal representative, inspect that row, then transport
the representation to the original member before closing the two
existentials.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
local notation "row" => HeadForcing.Normal.row
open HeadForcing.Normal (noStrays)
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x : Fin n}

private theorem readMem {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 1)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem coded (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x T) 0) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three T t Y)) (ex (ex row))) (2^248) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three T t Y)
  refine pad (regularEx (P:=ex row) (σ:=σ) (d:=2^247+6200) (e:=2^247+9000)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  refine pad (Foundation.witness (k:=2^247+8700) (Foundation.carryMem j mem)
    vu (pad up (by decide)) ?_) (by decide)
  intro l Ξ g k v z vv vu' act eq
  have a := comp j k
  refine pad ((tab.map a).inspect (d:=2^247+7200) (Q:=.bot)
    (C.E.map a) (C.O.map a) vv act (of_decide_eq_true rfl) ?_) (by decide)
  intro r Λ h l' d i b lt ck pr mv
  have all := comp a l'
  have back := comp k l'
  have live := carryValid l' vv
  have range := nextMember (C.A.map all) (C.O.map all) live mv
  have eq' := Atoms.EqLogic.carryEq l' eq
  have c := closeRow (C.map all) live (Decide.carryCheck all parent) lt ck
    (pad range (by decide)) eq' pr (h (g (f T)))
  refine pad (take back (h v) live (pad (carryEdge l' vu') (by decide)) ?_) (by decide)
  have arg : ((h ∘ g) ∘ f) ∘ σ = Fin.cases (h (g (f x)))
      (three (h (g (f T))) (h (g (f t))) (h (g (f Y)))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact c

theorem Allocated.noStray (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (parent : Pf Γ (checkAt t η) 512) (p : Fin n) :
    Pf Γ (tr p w.carrier w.order (three T t Y) noStrays) (2^248+14) := by
  refine introEvery (φ:=.imp (.mem 0 1) (ex (ex row))) (d:=2^248+10) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f T) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 1) (b:=ex (ex row)) (d:=2^248) (f p)
    (by decide +kernel) ?_
  intro b Θ g k v _ _ h
  have a := comp j k
  have mem := readMem (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  have arg : g ∘ σ = Fin.cases (g x) (three (g (f T)) (g (f t)) (g (f Y))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact coded (p:=v) (x:=g x) (tab.map a) (C.map a)
    (Decide.carryCheck a parent) mem

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingClean

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingOffer
section



/-! # Publishing moves and inserting legal values at checked indices -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

/-- The bound slot 0 is the new value, followed by the checked index. -/
def resultF : HF.Formula 6 := rename (slots 1 0 2 3 4 5) nextF

def present (w : Site n) (p i Y B F S : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (tail B F S Y)) (ex resultF)

theorem presentDepth : depth (ex resultF) ≤ 80 := by
  rw [depth_ex,resultF,depth_rename]; have := nextDepth; omega

/-- The actual matrix for the middle conjunct of the sequence formula. -/
def foundF : HF.Formula 5 := andF (.mem 0 4) (entry 2 1 0)
def found (w : Site n) (p T t Y i : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (three T t Y)) (ex foundF)

def supply : HF.Formula 3 := .all (.imp (.mem 0 2) (ex foundF))

theorem presentMap (f : Fin n → Fin m) :
    rename f (present w p i Y B F S) = present (w.map f) (f p) (f i) (f Y) (f B) (f F) (f S) := by
  unfold present tr
  rw [Hierarchy.FirstHead.renameAtomic,rowMap]; rfl

theorem vectorMap (f : Fin n → Fin m) (i T t Y : Fin n) :
    f ∘ Fin.cases i (three T t Y) = Fin.cases (f i) (three (f T) (f t) (f Y)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))

theorem foundMap (f : Fin n → Fin m) :
    rename f (found w p T t Y i) = found (w.map f) (f p) (f T) (f t) (f Y) (f i) := by
  unfold found tr
  rw [Hierarchy.FirstHead.renameAtomic,vectorMap]; rfl

private theorem memLeaf {σ : Fin 5 → Fin n} (h : Pf Γ (memAt w p (σ 0) (σ 4)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 4)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem publish (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (present w p i Y B F S) (max d (2^239)+1500) := by
  unfold present
  refine forceEx (φ:=resultF) (i:=b) (d:=d) C.O vp .arrow (presentDepth.trans (by decide)) ?_
  rw [resultF,reindex,slotsMap]
  exact h

private theorem offered {σ : Fin 5 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p (σ 0) (σ 4)) (2^247))
    (l : Pf Γ (Link w p (σ 2) (σ 1) (σ 0)) (2^248+18000)) :
    Pf Γ (tr p w.carrier w.order σ foundF) (2^248+19600) := by
  unfold foundF
  refine forceBoth (P:=.mem 0 4) (S:=entry 2 1 0) (σ:=σ) (d:=2^247) (e:=2^248+18000)
    C.A C.O vp (.inr ⟨0,4,rfl⟩) .arrow (by decide +kernel) (memLeaf (σ:=σ) mem) ?_
  rw [show entry (2:Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact l

theorem Allocated.offer (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^245))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (yes : Pf Γ (nextAt w p i b Y B F S) 0) :
    Pf Γ (found w p T t Y i) (2^248+21100) := by
  have link := tab.toLink C vp vq pq parent lt ck yes
  have mem := nextMember C.A C.O vp yes
  let σ : Fin 4 → Fin n := Fin.cases i (three T t Y)
  let ρ : Fin 5 → Fin n := Fin.cases b σ
  have h := offered (σ:=ρ) C vp (pad mem (by decide)) link
  exact forceEx (φ:=foundF) (σ:=σ) (i:=b) C.O vp .arrow (by decide +kernel) h

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingOffer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingSupply
section


/-! # Existence at a checked index -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A forced existential yields a link without deciding which representative
will witness it. The observer may first strengthen the condition. -/
theorem Allocated.output (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 24) (ck : Pf Γ (checkAt i a) 24)
    (yes : Pf Γ (present w q i Y B F S) (2^248+2^247)) :
    Pf Γ (found w q T t Y i) (2^248+2^247+3200) := by
  let σ : Fin 4 → Fin n := Fin.cases i (three T t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+21100) (e:=2^248+2^247+2700)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j v vv vq' take
  have now := carry j yes
  rw [presentMap] at now
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have tr₁ := descend (a:=ex resultF) (C.O.map j) .arrow sm
    (carryValid j vq) vv (pad vq' (by decide)) now
  refine pad (openEx (a:=resultF) (e:=2^248+22300) (C.O.map j) vv sm tr₁ ?_)
    (by have := presentDepth; omega)
  intro l Ξ g k p b vp pv mv
  have all := comp j k
  have act := pad vp (by decide : 0 ≤ 512)
  have vp' := carryValid all vq
  have v₁ := carryValid k vv
  have v₂ := carryEdge k vq'
  have pq := chainJoin (C.O.map all) vp' v₁ act pv v₂
  rw [resultF,reindex,slotsMap] at mv
  have h := (tab.map all).offer (a:=(g ∘ f) a) (i:=(g ∘ f) i) (b:=b) (C.map all) act vp'
    (pad pq (by decide)) (Decide.carryCheck all parent) (pad (carry all lt) (by decide))
    (pad (Decide.carryCheck all ck) (by decide)) mv
  refine pad (take k p act (pad pv (by decide)) ?_) (by decide)
  unfold σ
  rw [vectorMap]
  exact h

/-- This is the only information needed from the induction on the
length. The language of the hypothesis does not mention T. -/
def Covered (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i, Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      Pf Δ (present (w.map f) (f q) i (f Y) (f B) (f F) (f S)) (2^248+2^247)

theorem Covered.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (r : Covered Γ w q η Y B F S) (j : Force.extend f Γ Δ) :
    Covered Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) := by
  intro k Ξ g h
  exact r (comp j h)

theorem transportFound (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x i) 512) (ans : Pf Γ (found w p T t Y i) d) :
    Pf Γ (found w p T t Y x) (max d (2^246)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (Fin.cases i (three T t Y)) (Fin.cases x (three T t Y)) (2^245) :=
    ⟨Fin.cases (pad (A.symmetry vp eq) (by decide)) (fun j => self (three T t Y j)),
     Fin.cases (pad eq (by decide)) (fun j => self (three T t Y j))⟩
  have law := same.transfer (a:=ex foundF) A vp (by decide) (by decide +kernel)
  have pull := pad law (by decide +kernel : _ ≤ 2^246)
  exact pad (ap pull ans) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Totality for every name from existence at each checked predecessor -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}
open private lower from Hub.CodeSiteBuildRows

theorem Allocated.answer (tab : Allocated Γ w t η q Y B F S T) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) 0)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x t) 0)
    (cov : Covered Γ w q η Y B F S) :
    Pf Γ (found w p T t Y x) (2^248+2^247+7000) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three T t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+2^247+5600) (e:=2^248+2^247+6400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  have old := lower (C.A.map j) (carryValid j vp) vu up (Foundation.carryMem j mem)
  refine pad (HeadForcing.Normal.readMember (e:=2^248+2^247+5700)
    (C.E.map j) (C.O.map j) vu (Decide.carryCheck j parent) old ?_) (by decide)
  intro l Ξ g k v a i vv vu' lt ck eq
  have all := comp j k
  have o := C.O.map all
  have vp₁ := carryValid all vp
  have vq₁ := carryValid all vq
  have lu := carryValid k vu
  have toP := carryEdge k up
  have v₁ := chainJoin o vp₁ lu vv vu' toP
  have vq' := chainJoin o vq₁ vp₁ vv v₁ (carryEdge all pq)
  have out := (tab.map all).output (C.map all) vq₁ (Decide.carryCheck all parent)
    lt ck (cov all a i lt ck)
  have yes := descend (a:=ex foundF) o .arrow (by decide +kernel)
    vq₁ vv (pad vq' (by decide)) out
  have r := transportFound (i:=i) (T:=(g ∘ f) T) (t:=(g ∘ f) t) (Y:=(g ∘ f) Y)
    (C.A.map all) vv eq yes
  refine pad (take k v vv (pad vu' (by decide)) ?_) (by decide)
  unfold σ
  rw [vectorMap]
  exact pad r (by decide +kernel)

open HeadForcing.Normal (noStrays)

private theorem extract {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.supplies (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Covered Γ w q η Y B F S) :
    Pf Γ (tr q w.carrier w.order (three T t Y) supply) (2^248+2^247+7014) := by
  refine introEvery (φ:=.imp (.mem 0 2) (ex foundF)) (d:=2^248+2^247+7010) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f T) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 2) (b:=ex foundF) (d:=2^248+2^247+7000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv vq' h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  unfold σ
  rw [vectorMap]
  exact (tab.map a).answer (x:=g x) (C.map a) (carryValid a vq) (pad vv (by decide))
    vq' (Decide.carryCheck a parent) mem (cov.map a)

/-- No forced-member and coverage verification is left to the ground
induction. It suffices to supply functionality and existence of moves
at each checked predecessor. -/
theorem Allocated.history (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Covered Γ w q η Y B F S)
    (fn : Pf Γ (tr q w.carrier w.order (three T t Y) (VonNeumannArithmetic.functional 0)) (2^248+2^247)) :
    Pf Γ (History w q t Y T) (2^248+2^247+10214) := by
  have rest := forceBoth (P:=supply) (S:=noStrays) C.A C.O vq
    (.inl (.every .arrow)) (.every .arrow) (by decide +kernel)
    (tab.supplies C vq parent cov) (tab.noStray C parent q)
  exact forceBoth (P:=VonNeumannArithmetic.functional 0) (S:=andF supply noStrays)
    C.A C.O vq (.inl (.every (.every (.every .arrow)))) .arrow (by decide +kernel) fn rest

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingSupply

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCover
section



/-! # Ground induction obtaining the checked moves at all earlier indices

The induction predicate has nine parameters and includes the forcing
translation of the existential in the real order, at the given condition.
The truth of the predicate at a stage licenses a fresh allocation for
that particular stage.
-/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

open GroundRules (Rule)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit done renOrd trans)
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open Source.Forcing.Realize.Critical (forceDepth)
namespace Coverage

def clause (w : Site n) (q η Y B F S a : Fin n) : HF.Formula n :=
  .imp (.mem a η) (.all (.imp (checkAt 0 a.succ)
    (present (w.map Fin.succ) q.succ 0 Y.succ B.succ F.succ S.succ)))

def earlier (w : Site n) (q η Y B F S a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (clause (w.map Fin.succ) q.succ η.succ
    Y.succ B.succ F.succ S.succ 0))

def testAt : HF.Formula 10 :=
  clause ⟨1,2,3⟩ 4 5 6 7 8 9 0

def args (w : Site n) (q η Y B F S : Fin n) : Fin 9 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (slots q η Y B F S)))

theorem clauseMap (f : Fin n → Fin m) : rename f (clause w q η Y B F S a) =
    clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a) := by
  rw [clause,rename,rename,rename,rename,Decide.renCheck,presentMap]
  rfl

theorem earlierMap (f : Fin n → Fin m) : rename f (earlier w q η Y B F S a) =
    earlier (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a) := by
  simp only [earlier,rename,clauseMap]; rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem budgetFor (e : Nat) (h : e ≤ 80) : 86 + 4 * e ≤ 406 := by omega

private theorem cost (z a b : Fin n) (σ : Fin 5 → Fin n) :
    depth (tr z a b σ (ex resultF)) ≤ 406 :=
  Nat.le_trans (forceDepth (ex resultF) z a b σ) (budgetFor (depth (ex resultF)) presentDepth)

private theorem cap {k : Nat} (P : HF.Formula (k+1)) (a η : Fin k)
    (h : depth P ≤ 406) :
    depth ((HF.Formula.mem a η).imp (.all (.imp (checkAt 0 a.succ) P))) ≤ 410 := by
  have t := Decide.CheckSeparation.checkHeight 0 a.succ
  rw [depth,depth,depth,depth]; omega

theorem size (w : Site n) (q η Y B F S a : Fin n) : depth (clause w q η Y B F S a) ≤ 410 := by
  unfold clause
  apply cap
  unfold present
  exact cost _ _ _ _

theorem earlierSize (w : Site n) (q η Y B F S a : Fin n) : depth (earlier w q η Y B F S a) ≤ 412 := by
  have s := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
  rw [earlier,depth,depth,depth]; omega

theorem testSize : depth testAt ≤ 410 := size (n:=10) ⟨1,2,3⟩ 4 5 6 7 8 9 0

def registration : Rule := Rule.induct testAt (by decide) (testSize.trans (by decide))

def reached (w : Site n) (q η Y B F S : Fin n) :=
  HF.Formula.all (clause (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0)

def progress (w : Site n) (q η Y B F S : Fin n) :=
  HF.Formula.all (.imp (earlier (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0)
    (clause (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0))

theorem reachedMap (f : Fin n → Fin m) : rename f (reached w q η Y B F S) =
    reached (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) := by
  simp only [reached,rename,clauseMap]; rfl

open private Line.rename_comp from Hub.ClassCost
private theorem moveInduction {k : Nat} (φ : HF.Formula (k+1)) (ρ : Fin k → Fin n) :
    rename ρ (inductionF φ) =
      inductionF (rename (Fin.cases 0 (Fin.succ ∘ ρ)) φ) := by
  simp only [inductionF,progressiveF,beforeF,rename,Line.rename_comp]
  congr 6 <;> funext i <;> cases i using Fin.cases <;> rfl

theorem ax (h : GroundRules.Ready Γ [registration]) (w : Site n) (q η Y B F S : Fin n) :
    Pf Γ (.imp (progress w q η Y B F S) (reached w q η Y B F S)) 18 := by
  have a := h.induct (P:=testAt) (a:=by decide) (s:=testSize.trans (by decide))
    List.mem_cons_self (args w q η Y B F S)
  rw [moveInduction,testAt,clauseMap] at a
  unfold inductionF progressiveF beforeF at a
  rw [clauseMap] at a
  exact a

def Step (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Covered Δ (w.map f) (f q) a (f Y) (f B) (f F) (f S) →
      Pf Δ (present (w.map f) (f q) i (f Y) (f B) (f F) (f S)) (2^249+2^248)

private theorem specialise {k : Nat}
    (h : Hit Γ (clause w q η Y B F S a) k)
    (ae : Pf Γ (.mem a η) 1024) (ck : Pf Γ (checkAt i a) 24) :
    Pf Γ (present w q i Y B F S) (max k 1024+4) := by
  unfold clause at h
  have a' := (h.ap ae).atSlot i
  simp only [rename,Decide.renCheck,presentMap] at a'
  have v := a'.ap ck
  exact pad v.pf (by omega)

private theorem prior (o : Pf Γ (ordinalFormula η) 512)
    (h : Pf Γ (earlier w q η Y B F S a) 0) (lt : Pf Γ (.mem a η) 0) :
    Covered Γ w q a Y B F S := by
  intro m Δ f j b i ba ck
  have o' := carry j o
  rw [renOrd] at o'
  have gain := trans (t:=f a) o' (carry j lt) ba
  have u := carry j h
  rw [earlierMap] at u
  have p₀ := Hit.mk u ((earlierSize (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a)).trans (by decide))
  unfold earlier at p₀
  have l := p₀.atSlot b
  simp only [rename,clauseMap] at l
  have p : Hit Δ (clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) b) 25 := l.ap ba
  exact pad (specialise p (pad gain (by decide)) ck) (by decide)

private theorem stage (o : Pf Γ (ordinalFormula η) 512)
    (step : Step Γ w q η Y B F S) :
    Pf Γ (progress w q η Y B F S) (2^249+2^248+14) := by
  let A := earlier (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
  let L := HF.Formula.mem (0:Fin (n+1)) η.succ
  let Δ := L :: A :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have o' := carry j o
  rw [renOrd] at o'
  have h : Covered Δ (w.map Fin.succ) q.succ 0 Y.succ B.succ F.succ S.succ :=
    prior (w:=w.map Fin.succ) (q:=q.succ) (a:=0) (Y:=Y.succ) (B:=B.succ)
      (F:=F.succ) (S:=S.succ) o' (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k := Order.added (checkAt 0 (0:Fin (n+1)).succ) Δ
  have base : Pf Δ L 0 := get List.mem_cons_self
  have u := step (comp j k) (0:Fin (n+1)).succ 0 (carry k base)
    (get List.mem_cons_self) (h.map k)
  have len : depth (progress w q η Y B F S) ≤ 430 := by
    have l := earlierSize (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    have t := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    rw [progress,depth,depth]; omega
  exact (done u).imp.all.imp.imp.all len

private theorem via (h : Pf Γ (reached w q η Y B F S) 0) :
    Covered Γ w q η Y B F S := by
  intro m Δ f j b i ba ck
  have a := carry j h
  rw [reachedMap] at a
  have sm : depth (reached (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S)) ≤ 430 := by
    have l := size ((w.map f).map Fin.succ) (f q).succ (f η).succ
      (f Y).succ (f B).succ (f F).succ (f S).succ 0
    rw [reached,depth]; omega
  have z := Hit.mk a sm
  unfold reached at z
  have l := z.atSlot b
  rw [clauseMap] at l
  have p : Hit Δ (clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) b) 2 := l
  exact pad (specialise p (pad ba (by decide)) ck) (by decide)

open private Exclusion.cut from Hub.CodeInitialExclusionTablesScope

/-- Run the induction once and use the resulting universal at arbitrarily
many arguments under the new ground hypothesis. -/
theorem run {d : Nat} (law : GroundRules.Ready Γ [registration])
    (o : Pf Γ (ordinalFormula η) 512) (step : Step Γ w q η Y B F S)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Covered Δ w q η Y B F S → Pf Δ .bot d) :
    Pf Γ .bot (max (2^249+2^248+16) d+4) := by
  let P := reached w q η Y B F S
  have given := ap (ax law w q η Y B F S) (stage o step)
  have post := body (Force.addContext Γ P) (via (w:=w) (q:=q) (η:=η) (Y:=Y) (B:=B) (F:=F) (S:=S) (get List.mem_cons_self))
  have sm : depth P ≤ 430 := by
    have l := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    unfold P; rw [reached,depth]; omega
  exact pad (Exclusion.cut given (sm.trans (by decide)) post) (by omega)

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRange
section


/-! # Monotonicity in the range of the forced sequence formula -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

open SetArithmetic (two)
open Order.Compose (sub)
variable {r h j l : Nat} {α : Fin r → Fin n} {u v : Fin r} {P Q : HF.Formula r}

/-- Changing a positive range occurrence has a cost determined solely by
its path in the formula. A branch with no changes is shared verbatim. -/
inductive Enlarges : {r : Nat} → Fin r → Fin r → HF.Formula r → HF.Formula r → Nat → Prop
  | same {k : Nat} {x y : Fin k} {a : HF.Formula k} : Enlarges x y a a 0
  | test {k : Nat} {i x y : Fin k} : Enlarges x y (.mem i x) (.mem i y) 1
  | arrow {k : Nat} {x y : Fin k} {a b a' b' : HF.Formula k} {m n}
      (ha : Enlarges x y a' a m) (hb : Enlarges x y b b' n) :
      Enlarges x y (.imp a b) (.imp a' b') (m+n+1)
  | all {k : Nat} {x y : Fin k} {a b : HF.Formula (k+1)} {m}
      (ha : Enlarges x.succ y.succ a b m) : Enlarges x y (.all a) (.all b) (m+1)

theorem Enlarges.depthEq (law : Enlarges u v P Q h) : depth P = depth Q := by
  induction law with
  | same => rfl
  | test => rfl
  | all _ h => rw [depth,depth,h]
  | arrow _ _ h l => rw [depth,depth,h,l]

def contains (w : Site n) (p Y X : Fin n) := tr p w.carrier w.order (two Y X) (sub 0 1)

theorem carries {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {X : Fin n}
    (k : Force.extend f Γ Δ) (r : Pf Γ (contains w p Y X) d) :
    Pf Δ (contains (w.map f) (f p) (f Y) (f X)) d := by
  have g := carryAt k r
  rw [SetArithmetic.two_map] at g
  exact g

private theorem seen {i : Fin r} (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) j) (r : Pf Γ (contains w q (α u) (α v)) l)
    (h : Pf Γ (tr p w.carrier w.order α (.mem i u)) d) :
    Pf Γ (tr p w.carrier w.order α (.mem i v)) (max (max (max l j) d) (2^240) + 32) := by
  let σ : Fin 3 → Fin n := Fin.cases (α i) (two (α u) (α v))
  have t := everyAt (φ:=.imp (.mem (0:Fin 3) 1) (.mem 0 2)) (by decide) r (α i)
  exact pad (applyAt (σ:=σ) (a:=.mem 0 1) (b:=.mem 0 2) (e:=d)
    (by decide) t vp pq h) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def bill (l j d : Nat) := max (max (max l j) d) (2^240)

private theorem billSpec (l j d : Nat) :
    l ≤ bill l j d ∧ j ≤ bill l j d ∧ d ≤ bill l j d ∧ 2^240 ≤ bill l j d :=
  ⟨(le_max_left l j).trans ((le_max_left _ d).trans (le_max_left _ _)),
   (le_max_right l j).trans ((le_max_left _ d).trans (le_max_left _ _)),
   (le_max_right _ d).trans (le_max_left _ _),le_max_right _ _⟩

private theorem limitBill {l j d u : Nat} (a : l ≤ u) (b : j ≤ u) (c : d ≤ u)
    (e : 2^240 ≤ u) : max (max (max l j) d) (2^240) ≤ u :=
  max_le (max_le (max_le a b) c) e

private theorem unitCharge (k m n : Nat) :
    k+32*(m+n)+22+10 ≤ k+32*(m+n+1) := by omega

theorem Enlarges.move (law : Enlarges u v P Q h)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) j)
    (r : Pf Γ (contains w q (α u) (α v)) l) (sm : depth P ≤ 140)
    (h₁ : Pf Γ (tr p w.carrier w.order α P) d) :
    Pf Γ (tr p w.carrier w.order α Q) (max (max (max l j) d) (2^240) + 32*h) := by
  induction law generalizing n d j with
  | same => exact pad h₁ ((billSpec l j d).2.2.1)
  | @test k i x y => exact seen (i:=i) (α:=α) (u:=x) (v:=y) vp pq r h₁
  | @all k x y a b m ha ih =>
    have s : depth (.all b) ≤ 140 := by rw [depth,←ha.depthEq]; exact sm
    obtain ⟨bl,bj,bd,bk⟩ := billSpec l j d
    let K := bill l j d
    refine pad (introEvery (σ:=α) (φ:=b) (d:=K+2+32*m) s ?_) ?_
    · intro k₁ Δ f e z
      let ρ : Fin (k + 1) → Fin k₁ := Fin.cases z (f ∘ α)
      have input := everyAt sm (carryAt e h₁) z
      refine pad (ih (α:=ρ) (O.map e) (carryValid e vq)
        (carryValid e vp) (carryEdge e pq) (carries e r) (by rw [depth] at sm; omega) input) ?_
      exact Nat.add_le_add (limitBill (by omega) (by omega) (by omega) (by omega)) le_rfl
    change K+2+32*m+4 ≤ K+32*(m+1)
    omega
  | @arrow k x y a b a' b' m n₁ ha hb ia ib =>
    have s : depth (.imp a' b') ≤ 140 := by rw [depth,ha.depthEq,←hb.depthEq]; exact sm
    obtain ⟨bl,bj,bd,bk⟩ := billSpec l j d
    let K := bill l j d
    refine pad (introAt (a:=a') (b:=b') (σ:=α)
      (d:=K+32*(m+n₁)+22) p s ?_) (unitCharge K m n₁)
    intro k Δ f e z vz zp arg
    have o := O.map e
    have u' := carryValid e vq
    have live := pad vz (by decide : 0 ≤ 512)
    have zq := pad (chainJoin o u' (carryValid e vp) live zp (carryEdge e pq))
      (show _ ≤ K+6 from Nat.add_le_add (max_le (max_le (Nat.zero_le _) bj) (by omega)) le_rfl)
    have t := carries e r
    have aa := ia (α:=f ∘ α) o u' live zq t (by rw [depth] at s; omega) arg
    have aa' := pad aa (show _ ≤ K+6+32*m from Nat.add_le_add
      (limitBill (by omega) le_rfl (Nat.zero_le _) (by omega)) le_rfl)
    have bb := applyAt sm (carryAt e h₁) vz zp aa'
    have bb' := pad bb (show _ ≤ K+6+32*m+5 from Nat.add_le_add
      (max_le (max_le (max_le (by omega) (Nat.zero_le _)) (Nat.zero_le _)) le_rfl) le_rfl)
    refine pad (ib (α:=f ∘ α) o u' live zq t (by rw [depth] at sm; omega) bb') ?_
    apply Nat.le_trans (Nat.add_le_add
      (limitBill (u:=K+6+32*m+5) (by omega) (by omega) le_rfl (by omega)) le_rfl)
    omega

theorem Enlarges.both {A B : HF.Formula r} (ha : Enlarges u v P Q h)
    (hb : Enlarges u v A B d) :
    Enlarges u v (andF P A) (andF Q B) (h+(d+0+1)+1+0+1) :=
  .arrow (m:=h+(d+0+1)+1) (n:=0) (.arrow (m:=h) (n:=d+0+1) ha (.arrow (m:=d) (n:=0) hb .same)) .same

theorem Enlarges.some {P Q : HF.Formula (r+1)} (ha : Enlarges u.succ v.succ P Q h) :
    Enlarges u v (ex P) (ex Q) (h+0+1+1+0+1) :=
  .arrow (m:=h+0+1+1) (n:=0) (.all (m:=h+0+1) (.arrow (m:=h) (n:=0) ha .same)) .same

open Q5Bounds.Choice (seqFormula)
private theorem enlargeRange :
    Enlarges (2:Fin 4) 3 (seqFormula 0 1 2) (seqFormula 0 1 3) 30 :=
  .both (h:=0) (d:=27) .same (.both (h:=9) (d:=15)
    (.all (.arrow (m:=0) (n:=7) .same (.some (.both (h:=1) (d:=0) .test .same))))
    (.all (.arrow (m:=0) (n:=13) .same (.some (.some (.both (h:=0) (d:=4) .same
      (.both (h:=1) (d:=0) .test .same)))))))

private theorem seqSlots {s t X : Fin 4} :
    seqFormula s t X = rename (three s t X) (seqFormula 0 1 2) := rfl

theorem growHistory {X : Fin n} (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) j)
    (r : Pf Γ (contains w q Y X) l) (h₁ : Pf Γ (History w p t Y T) d) :
    Pf Γ (History w p t X T) (max (max (max l j) d) (2^240) + 960) := by
  let σ : Fin 4 → Fin n := Fin.cases T (three t Y X)
  have h : Pf Γ (tr p w.carrier w.order σ (seqFormula 0 1 2)) d := by
    rw [seqSlots,reindex,SetArithmetic.three_map]
    exact h₁
  have out := enlargeRange.move (α:=σ) O vq vp pq r (by decide +kernel) h
  rw [seqSlots,reindex,SetArithmetic.three_map] at out
  exact out

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialListingAdvance
section




/-! # Constructing a shorter listing in the inductive step -/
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

namespace Coverage
/-- The two remaining local obligations after the common listing has been
chosen. Functionality is used only at the current checked length. Respond
operates at an arbitrary stronger condition, using a completed history. -/
def FunctionAt (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Allocated Δ (w.map f) i a (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three T i (f Y)) (functional 0)) (2^248+2^247)

local notation "J₀" => (2^249+2^246)
def Respond (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Covered Δ (w.map f) (f q) a (f Y) (f B) (f F) (f S) →
      Allocated Δ (w.map f) i a (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p b, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
         Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^239) →
         Pf Ξ (legalAt (w.map (g ∘ f)) p (g T) (g i) (g (f Y)) (g (f B)) (g (f F)) (g (f S))) J₀ →
         Pf Ξ (pickAt (w.map (g ∘ f)) p (g T) b (g (f Y)) (g (f B)) (g (f F)) (g (f S))) J₀ →
         Pf Ξ .bot (J₀+6500)) →
      Pf Δ .bot (2^249+2^247)

theorem advance (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ready : GroundRules.Ready Γ rules)
    (fn : FunctionAt Γ w q η Y B F S) (r : Respond Γ w q η Y B F S) :
    Step Γ w q η Y B F S := by
  intro m Δ f j a i ae ci cov
  let σ : Fin 5 → Fin m := Fin.cases i (tail (f B) (f F) (f S) (f Y))
  refine pad (regularEx (P:=resultF) (σ:=σ) (d:=J₀+6000) (e:=2^249+2^247+1500)
    (C.O.map j) (presentDepth.trans (by decide)) ?_) (by decide)
  intro k Ξ g h v vv low deny
  have all := comp j h
  have R := ready.map all
  have M := C.map all
  refine pad (allocate (d:=2^249+2^247) R (.head _) (w.map (g ∘ f)) (g i) (g a)
    (g (f q)) (g (f Y)) (g (f B)) (g (f F)) (g (f S)) M.E M.pair
    (unions R) (pwr R) M.zero ?_) (by decide)
  intro l Θ u d T tab
  have c := comp h d
  have jj := comp j c
  have ck := Decide.carryCheck c ci
  have pre : Covered Θ (w.map ((u ∘ g) ∘ f)) (u (g (f q))) (u (g a))
      (u (g (f Y))) (u (g (f B))) (u (g (f F))) (u (g (f S))) := cov.map c
  have rel := carry c ae
  have arg := fn jj (u (g a)) (u (g i)) T rel ck tab
  have live := carryValid jj vq
  have hist := tab.history (C.map jj) live (pad ck (by decide)) pre arg
  refine r jj (u (g a)) (u (g i)) T (u v) rel ck pre tab hist (carryValid d vv)
    (carryEdge d low) ?_
  intro m' Γ' f' b p x vp pv lead picked
  have K := C.map (comp jj b)
  have yes := publish K vp (choose K.A K.O vp lead picked)
  refine pad (deny (comp d b) p vp pv ?_) (by decide)
  unfold σ
  rw [rowMap]
  exact pad yes (by decide)

/-- Move generation only needs to return the legal choices at single
checked indices. The history proof at the full length is automatic. -/
def Prefixes (Γ : List (HF.Formula n)) (w : Site n) (q t η X Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ T, Covered Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) →
      Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) T →
      Moves Δ (w.map f) (f q) (f η) T (f X) (f Y) (f B) (f F) (f S)

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialListingAdvance

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCoordinate
section




/-! # Agreement of two histories at a checked coordinate

The original histories stay fixed throughout the induction. At a
successor choice, agreement at all earlier coordinates suffices for
equality of the two witnessing prefixes. The induction does not need
to assert that either prefix is itself a completed history. -/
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

def compare (w : Site n) (p a s t b i r x y : Fin n) :=
  HF.Formula.imp (.mem b a) (.imp (checkAt i b) (.imp (Force.valid w r)
    (.imp (edge w r p) (.imp (Link w r s i x) (.imp (Link w r t i y) (eqAt w r x y))))))

def statement (w : Site n) (p a s t b : Fin n) :=
  HF.Formula.all (.all (.all (.all (compare ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    p.succ.succ.succ.succ a.succ.succ.succ.succ s.succ.succ.succ.succ t.succ.succ.succ.succ
    b.succ.succ.succ.succ 3 2 1 0))))

def prior (w : Site n) (p a s t b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 b.succ)
    (statement (w.map Fin.succ) p.succ a.succ s.succ t.succ 0))

def test (w : Site n) (p a s t : Fin n) :=
  statement (w.map Fin.succ) p.succ a.succ s.succ t.succ 0

theorem linkSize (w : Site n) (p s i x : Fin n) : depth (Link w p s i x) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    p w.carrier w.order (three s i x)).trans (by decide +kernel)

theorem compareSize (w : Site n) (p a s t b i r x y : Fin n) :
    depth (compare w p a s t b i r x y) ≤ 262 := by
  have k := Decide.CheckSeparation.checkHeight i b
  have l := linkSize w r s i x
  have h := linkSize w r t i y
  have u := Atoms.EqLogic.edgeDepth w r p
  have v := Atoms.EqLogic.eqDepth w r x y
  simp only [compare,Force.valid,depth]
  omega

theorem size (w : Site n) (p a s t b : Fin n) : depth (statement w p a s t b) ≤ 266 := by
  have h := compareSize ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    p.succ.succ.succ.succ a.succ.succ.succ.succ s.succ.succ.succ.succ t.succ.succ.succ.succ
    b.succ.succ.succ.succ 3 2 1 0
  simp only [statement,depth]
  omega

theorem priorSize (w : Site n) (p a s t b : Fin n) : depth (prior w p a s t b) ≤ 268 := by
  have h := size (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  simp only [prior,depth]
  omega

theorem testSize (w : Site n) (p a s t : Fin n) : depth (test w p a s t) ≤ 266 :=
  size ..

end Coordinates

def coordinateRule : GroundRules.Rule :=
  GroundRules.Rule.induct (Coordinates.test (n:=7) ⟨0,1,2⟩ 3 4 5 6)
    (by decide) ((Coordinates.testSize ..).trans (by decide))

namespace Coordinates
open Hierarchy.FirstHead (renameAtomic)
open Line.Ground (inductionF progressiveF beforeF)

private theorem linkMap (f : Fin n → Fin m) :
    rename f (Link w r s i x) = Link (w.map f) (f r) (f s) (f i) (f x) := by
  change rename f (tr r w.carrier w.order (three s i x) (entry 0 1 2)) = _
  unfold tr
  rw [renameAtomic,SetArithmetic.three_map]
  rfl

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare w p a s t b i r x y) =
      compare (w.map f) (f p) (f a) (f s) (f t) (f b) (f i) (f r) (f x) (f y) := by
  simp only [compare,Force.valid,edge,rename,Decide.renCheck,Order.renameEntry,linkMap,Atoms.EqLogic.renEq]
  rfl

theorem statementMap (f : Fin n → Fin m) :
    rename f (statement w p a s t b) = statement (w.map f) (f p) (f a) (f s) (f t) (f b) := by
  simp only [statement,rename,compareMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w p a s t b) = prior (w.map f) (f p) (f a) (f s) (f t) (f b) := by
  simp only [prior,rename,statementMap]
  rfl

theorem universalMap (f : Fin n → Fin m) :
    rename f (.all (test w p a s t)) = .all (test (w.map f) (f p) (f a) (f s) (f t)) := by
  rw [test,rename,statementMap]
  rfl

theorem read (h : Hit Γ (statement w p a s t b) d)
    (low : Pf Γ (.mem b a) 2048) (ci : Pf Γ (checkAt i b) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^243))
    (sx : Pf Γ (Link w r s i x) (2^248)) (ty : Pf Γ (Link w r t i y) (2^248)) :
    Pf Γ (eqAt w r x y) (max d (2^248)+20) := by
  have l := h.atSlot i
  rw [rename,rename,rename,compareMap] at l
  have k := l.atSlot r
  rw [rename,rename,compareMap] at k
  have z := k.atSlot x
  rw [rename,compareMap] at z
  have u := z.atSlot y
  rw [compareMap] at u
  have g : Hit Γ (compare w p a s t b i r x y) (d+8) := u
  exact pad ((((((g.ap low).ap ci).ap vr).ap rp).ap sx).ap ty).pf (by omega)

def Step (Γ : List (HF.Formula n)) (w : Site n) (p a s t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b i r x y, Pf Δ (prior (w.map f) (f p) (f a) (f s) (f t) b) 0 →
    Pf Δ (.mem b (f a)) 0 → Pf Δ (checkAt i b) 0 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (edge (w.map f) r (f p)) 512 →
    Pf Δ (Link (w.map f) r (f s) i x) 0 → Pf Δ (Link (w.map f) r (f t) i y) 0 →
    Pf Δ (eqAt (w.map f) r x y) d

theorem Step.map (body : Step Γ w p a s t d) (k : Force.extend f Γ Δ) :
    Step Δ (w.map f) (f p) (f a) (f s) (f t) d := by
  intro l Ξ g j
  exact body (comp k j)

private theorem proveComparison (body : Step Γ w p a s t d)
    (ih : Pf Γ (prior w p a s t b) 0) (i r x y : Fin n) :
    Order.Compose.Goal Γ (compare w p a s t b i r x y) (d+12) := by
  let Δ := Link w r t i y :: Link w r s i x :: edge w r p :: Force.valid w r ::
    checkAt i b :: HF.Formula.mem b a :: Γ
  have inc : ∀ z ∈ Γ, z ∈ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have h := body (Atoms.EqLogic.keep inc) b i r x y (ih.weaken inc)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (Order.Compose.done h).imp.imp.imp.imp.imp.imp

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem proveStatement (body : Step Γ w p a s t d) (ih : Pf Γ (prior w p a s t b) 0) :
    Order.Compose.Goal Γ (statement w p a s t b) (d+28) := by
  have i := comp (comp (comp (fresh Γ) (fresh _)) (fresh _)) (fresh _)
  have z := carry i ih
  rw [priorMap] at z
  exact (proveComparison (n:=n+4) (d:=d) (body.map i) z 3 2 1 0).all.all.all.all

theorem prove (paid : GroundRules.Ready Γ [coordinateRule]) (body : Step Γ w p a s t d) :
    Hit Γ (.all (test w p a s t)) (d+35) := by
  let σ : Fin 7 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (Fin.cases p (three a s t))))
  have k := paid.induct (P:=test (n:=7) ⟨0,1,2⟩ 3 4 5 6) (a:=by decide)
    (s:=(testSize ..).trans (by decide)) List.mem_cons_self σ
  simp only [inductionF,progressiveF,beforeF,test,rename,statementMap] at k
  let P := prior (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  have i := Order.added P Γ
  have g : Order.Compose.Goal Γ (.all (.imp P (test w p a s t))) (d+34) :=
    (proveStatement (d:=d) (b:=0) (w:=w.map Fin.succ) (p:=p.succ) (a:=a.succ) (s:=s.succ) (t:=t.succ)
      (fun j => body (comp i j)) (get List.mem_cons_self)).imp.all
  have h : Pf Γ ((HF.Formula.all (.imp P (test w p a s t))).imp (.all (test w p a s t))) 14 := k
  have u := priorSize (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  have v := testSize w p a s t
  exact ⟨pad (ap h (g (by simp only [P,depth]; omega))) (by omega),by rw [depth]; omega⟩

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCoordinate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExtensional
section







/-! # Extensionality from agreement along a checked domain

The two sequences may use different pair names and different names
for the values in individual rows. Decode each member by no-strays,
use totality for the other sequence, and compare the two ordered pairs
at a common refinement. -/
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
open private Normal.Pair.extract from Hub.CodeSiteRankPairReverse
open private lower from Hub.CodeSiteBuildRows
open Decide (notMem carryNotMem denyMem)
open Atoms.EqLogic (included carryActive)
variable {c l h J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered
local notation "B₀" => (2^248+2^246+2^239)

private theorem carryPair (k : Force.extend f Γ Δ) (p₁ : Pf Γ (pairAt w p i x z) d) :
    Pf Δ (pairAt (w.map f) (f p) (f i) (f x) (f z)) d := by
  have g := carry k p₁
  rw [Short.Inject.pairRename] at g
  exact g

private theorem pairSize (w : Site n) (p i x z : Fin n) :
    depth (pairAt w p i x z) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (op (0:Fin 3) 1 2)
    p w.carrier w.order (three i x z)).trans (by decide +kernel)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A literal representative of the outer pair is not required. -/
private theorem pairByRows (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) d) (same : Pf Γ (eqAt w p x y) e)
    (one : Pf Γ (doubleAt w p i i s) (2^248))
    (both : Pf Γ (doubleAt w p i y t) (2^248))
    (outer : Pf Γ (doubleAt w p s t c) (2^248)) :
    Pf Γ (eqAt w p z c) (max (max d e) (2^248)+290) := by
  let Δ := pairAt w p i x z :: eqAt w p x y :: eqAt w p i i :: Γ
  have inc : ∀ a ∈ Γ, a ∈ Δ := fun _ h => .tail _ (.tail _ (.tail _ h))
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have g := Normal.pairSame (w:=w) (u:=i) (v:=x) (z:=z)
    (C.A.map j) (C.O.map j) (vp.weaken inc)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (one.weaken inc) (both.weaken inc) (outer.weaken inc)
  have self := ap (C.A.here.refl p i) vp
  apply (((g.impI.impI.impI.mp self).mp same).mp left).enlarge _ (by unfold Force.T; omega)
  have d₁ := pairSize w p i x z
  have d₂ := Atoms.EqLogic.eqDepth w p x y
  have d₃ := Atoms.EqLogic.eqDepth w p i i
  have d₄ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,Force.K]
  omega

theorem lowerPair (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (left : Pf Γ (pairAt w p i x z) 0) :
    Pf Γ (pairAt w r i x z) (2^242) := by
  let E := edge w r p
  have O : Force.Preorder (E :: Γ) w := C.O.map (Force.addContext Γ E)
  have g := pairBelow O (Order.extra E vp) (Order.extra E vr)
    (get List.mem_cons_self) (Order.extra E left)
  exact pad (g.inlineProof rp) (by decide)

private theorem fromActive (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) (2^243)) (same : Pf Γ (eqAt w p x y) (B₀+4))
    (right : Pf Γ (pairAt w p i y c) (2^246)) (obs : Pf Γ (Atoms.EqLogic.active w p c t) 512)
    (no : Pf Γ (notMem w q z t) 512) (pq : Pf Γ (edge w p q) (2^241))
    (vq : Pf Γ (Force.valid w q) 512) : Pf Γ .bot (B₀+1500) := by
  let P := pairAt w p i y c
  have a := Force.addContext Γ P
  have g : Pf (P :: Γ) .bot (B₀+1490) := by
    refine pad (Normal.Pair.extract (w:=w) (u:=i) (v:=y) (z:=c) (e:=B₀+1400)
      (C.O.map a) (Order.extra P vp) (get List.mem_cons_self) ?_) (by decide)
    intro m Δ f j r l h vr rp one both outer
    have k := comp a j
    have D := C.map k
    have vp' := carryValid k vp
    have e₁ := D.A.lowerEq vp' vr rp (carryEq k same)
    let E := edge (w.map f) r (f p)
    have O : Force.Preorder (E :: Δ) (w.map f) := D.O.map (Force.addContext Δ E)
    have pair := pairBelow O (Order.extra E vp') (Order.extra E vr)
      (get List.mem_cons_self) (Order.extra E (carryPair k left))
    have e₂ := pairByRows D vr (pair.inlineProof rp) e₁ one both outer
    have live := Force.active_down (x:=f c) (y:=f t) O
      (Order.extra E vp') (Order.extra E vr) (get List.mem_cons_self)
      (Order.extra E (carryActive k obs))
    have seen := Decide.assignChild (z:=f t) D.A vr (pad (live.inlineProof rp) (by decide)) e₂
    have rq := chainJoin D.O (carryValid k vq) vp' vr rp (carryEdge k pq)
    exact pad (denyMem vr rq (carryNotMem k no) seen) (by decide)
  apply (right.cut g).enlarge _ (by decide)
  have := pairSize w p i y c
  simp only [price,depth,Force.K]
  omega

private theorem fromLink (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) (2^242)) (same : Pf Γ (eqAt w p x y) B₀)
    (right : Pf Γ (Link w p t i y) 0)
    (no : Pf Γ (notMem w q z t) 512) (pq : Pf Γ (edge w p q) (2^240+16))
    (vq : Pf Γ (Force.valid w q) 512) : Pf Γ .bot (B₀+1800) := by
  refine pad (Short.openLink (e:=B₀+1500) C vp right ?_) (by decide)
  intro m Δ f j r c vr rp obs pair
  have D := C.map j
  have vp' := carryValid j vp
  have vq' := carryValid j vq
  have rq := chainJoin D.O vq' vp' vr rp (carryEdge j pq)
  have l := pairBelow D.O vp' vr (pad rp (by decide)) (carryPair j left)
  have e := D.A.lowerEq vp' vr rp (carryEq j same)
  exact fromActive D vr (pad l (by decide)) e pair obs (carryNotMem j no) (pad rq (by decide)) vq'

/-- The common index may be any name forced into the checked domain. -/
def Agrees (Γ : List (HF.Formula n)) (w : Site n) (p J s t : Fin n) (cost : Nat := B₀) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r i x y, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^241) →
      Pf Δ (memAt (w.map f) r i (f J)) (2^246) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^246) →
      Pf Δ (Link (w.map f) r (f t) i y) (2^246) →
      Pf Δ (eqAt (w.map f) r x y) cost

theorem Agrees.map (h : Agrees Γ w p J s t d) (k : Force.extend f Γ Δ) :
    Agrees Δ (w.map f) (f p) (f J) (f s) (f t) d := fun j => h (comp k j)

private theorem viaRow (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (h : Agrees Γ w p J s t)
    (left : Pf Γ (History w q J Y s) (2^245)) (right : Pf Γ (History w q J Y t) (2^245))
    (zs : Pf Γ (memAt w q z s) (2^245)) (no : Pf Γ (notMem w q z t) 512) :
    Pf Γ .bot (B₀+2400) := by
  refine pad (Normal.readHistory (e:=B₀+2100) C.A C.O vq left zs ?_) (by decide)
  intro m Δ f k u i x vu uq inJ _ pair
  have D := C.map k
  have vq' := carryValid k vq
  let P := edge (w.map f) u (f q)
  have O : Force.Preorder (P :: Δ) (w.map f) := D.O.map (Force.addContext Δ P)
  have hist := refineHistory O (Order.extra P vq') (Order.extra P vu)
    (get List.mem_cons_self) (Order.extra P (carryHistory k right))
  refine pad (Short.Origin.obtainValue (e:=B₀+1800) D vu inJ (hist.inlineProof uq) ?_)
    (by decide)
  intro n₁ Θ g j v y vv vu' _ ty
  have all := comp k j
  have R := C.map all
  have vq₂ := carryValid all vq
  have vu₂ := carryValid j vu
  have uq' := carryEdge j uq
  have vq₁ := chainJoin R.O vq₂ vu₂ vv vu' uq'
  have vp₁ := chainJoin R.O (carryValid all vp) vq₂ vv vq₁ (carryEdge all qp)
  have pair'₁ := carryPair (w:=w.map f) (p:=u) (i:=i) (x:=x) (z:=f z) j pair
  have pair' := lowerPair R vu₂ vv vu' pair'₁
  have zi := lower R.A vq₂ vv vq₁ (carryMem all zs)
  have sx := link R.A R.O vv pair' zi
  have inJ' := carryMem j inJ
  have idx := lower R.A vu₂ vv vu' inJ'
  have xy := h all v (g i) (g x) y vv (pad vp₁ (by decide))
    (pad idx (by decide)) (pad sx (by decide)) (pad ty (by decide))
  have bad := carryNotMem all no
  have ty' : Pf Θ (Link (w.map (g ∘ f)) v (g (f t)) (g i) y) 0 := ty
  exact fromLink R vv pair' xy ty' bad (pad vq₁ (by decide)) vq₂

private theorem includedBy (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t)
    (left : Pf Γ (History w p J Y s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (included w p s t) (B₀+2514) := by
  apply Normal.includeVia
  intro m Δ f k r z vr rp obs
  refine pad (Decide.regular (d:=B₀+2400) (σ:=two z (f t)) (C.A.map k) vr
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m₁ Ξ g j q vq qr no
  rw [SetArithmetic.two_map] at no
  have all := comp k j
  have D := C.map all
  have v := carryValid all vp
  have u := carryValid j vr
  have qp := chainJoin D.O v u vq qr (carryEdge j rp)
  have l := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all left)
  have a := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all right)
  have live := Force.active_down (x:=g z) (y:=g (f s)) D.O u vq
    (pad qr (by decide)) (carryActive j obs)
  have yes := Decide.childMember (x:=g z) (y:=g (f s)) D.A vq live
  exact viaRow D v vq (pad qp (by decide)) (h.map all) (pad l (by decide))
    (pad a (by decide)) (pad yes (by decide)) no

theorem sameHistory (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t (2^248+2^246+2^238))
    (left : Pf Γ (History w p J Y s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (eqAt w p s t) (B₀+2530) := by
  have l : Agrees Γ w p J s t := by
    intro m Δ f k r i x y vr rp hi sx ty
    exact pad (h k r i x y vr rp hi sx ty) (by decide)
  have rev : Agrees Γ w p J t s := by
    intro m Δ f k r i y x vr rp hi ty sx
    have e := h k r i x y vr rp hi sx ty
    let P := eqAt (w.map f) r x y
    have D := (C.map k).map (Force.addContext Δ P)
    have g : Pf (P :: Δ) (eqAt (w.map f) r y x) Force.T :=
      D.A.symmetry (x:=x) (y:=y) (Order.extra P vr) (get List.mem_cons_self)
    apply (e.cut g).enlarge _ (by decide)
    have a := Atoms.EqLogic.eqDepth (w.map f) r x y
    have b := Atoms.EqLogic.eqDepth (w.map f) r y x
    simp only [price,depth,Force.K]
    omega
  have first := includedBy C vp l left right
  have last := includedBy C vp rev right left
  let Δ := included w p t s :: included w p s t :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have g : Pf Δ (eqAt w p s t) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=s) (y:=t) (w:=w) (C.A.map k).expand (carryValid k vp)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((g.impI.impI.mp first).mp last).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p s t
  have k := Atoms.EqLogic.inclDepth w p t s
  have l := Atoms.EqLogic.eqDepth w p s t
  simp only [price,depth,Force.K]
  omega

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExtensional

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement
section


/-! # Transfer of coordinate agreement to arbitrary names

A name forced into the checked domain can be identified, after
refining the condition, with a check. The index in both entries
can then be replaced using substitution. -/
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
open private lower from Hub.CodeSiteBuildRows

/-- At a checked index a comparison can use the corresponding ground ordinal. -/
def AtChecks (Γ : List (HF.Formula n)) (w : Site n) (p a s t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b i r x y, Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt i b) 24 →
      Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^243) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^248) →
      Pf Δ (Link (w.map f) r (f t) i y) (2^248) →
      Pf Δ (eqAt (w.map f) r x y) (2^248+2^246+2^237)

theorem AtChecks.map (h : AtChecks Γ w p a s t) (k : Force.extend f Γ Δ) :
    AtChecks Δ (w.map f) (f p) (f a) (f s) (f t) := fun j => h (comp k j)

theorem before (ih : Pf Γ (prior w p a s t b) 0)
    (o : Pf Γ (ordinalFormula a) 1024) (ba : Pf Γ (.mem b a) 0) :
    AtChecks Γ w p b s t := by
  intro m Δ f k c i r x y cb ci vr rp sx ty
  have h := carry k ih
  rw [priorMap] at h
  have l := (Hit.mk h (small (priorSize ..))).atSlot c
  rw [rename,statementMap] at l
  have z := l.ap cb
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have ca := Order.Compose.trans o' (carry k ba) cb
  exact pad (read z (pad ca (by decide)) (pad ci (by decide)) vr rp sx ty) (by decide)

theorem after (all : Hit Γ (.all (test w p a s t)) (2^248+2^246+2^236)) :
    AtChecks Γ w p a s t := by
  intro m Δ f k b i r x y ba ci vr rp sx ty
  have h := all.map k
  rw [universalMap] at h
  have g := h.atSlot b
  rw [test,statementMap] at g
  exact pad (read g (pad ba (by decide)) (pad ci (by decide)) vr rp sx ty) (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem reindexLink (C : Short.Rules Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qr : Pf Γ (edge w q r) (2^239))
    (link : Pf Γ (Link w r s i x) (2^247)) (eq : Pf Γ (eqAt w q i j) 512) :
    Pf Γ (Link w q s j x) (2^248) := by
  have self (a : Fin n) : Pf Γ (eqAt w q a a) (2^245) :=
    pad (ap (C.A.here.refl q a) vq) (by decide)
  have h : EqualAt Γ w q (three s i x) (three s j x) (2^245) :=
    ⟨Fin.cases (self s) (Fin.cases (pad eq (by decide)) (fun _ => self x)),
      Fin.cases (self s) (Fin.cases (pad (C.A.symmetry vq eq) (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have up := Short.belowLink C.O vr vq qr link
  exact pad (ap (h.transfer C.A vq (by decide) sm) up) (by omega)

theorem atName (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^242+16))
    (ck : Pf Γ (checkAt j a) 512) (g : AtChecks Γ w p a s t)
    (mem : Pf Γ (memAt w r i j) (2^246))
    (left : Pf Γ (Link w r s i x) (2^247)) (right : Pf Γ (Link w r t i y) (2^247)) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^238) := by
  let d := 2^248+2^246+2^237
  refine pad (Decide.regular (σ:=two x y) (d:=d+230) C.A vr (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m₁ Θ α e z vz zr no
  rw [SetArithmetic.two_map] at no
  have D := C.map e
  have vr' := carryValid e vr
  have mem' := carryMem e mem
  have low := lower D.A vr' vz zr mem'
  have check := carryCheck e ck
  refine pad (Normal.readMember (e:=d+10) D.E D.O vz check low ?_) (by unfold d; decide)
  intro m₂ Ξ β b w' c i' vw wz ca ci same
  have back := comp e b
  have R := C.map back
  have vr₁ := carryValid back vr
  have vz₁ := carryValid b vz
  have zr' := carryEdge b zr
  have wr := chainJoin R.O vr₁ vz₁ vw wz zr'
  have wp := chainJoin R.O (carryValid back vp) vr₁ vw wr (carryEdge back rp)
  have left' := Short.carryLink back left
  have right' := Short.carryLink back right
  have sw := reindexLink (i:=β (α i)) (j:=i') (x:=β (α x)) R vr₁ vw (pad wr (by decide)) left' same
  have tw := reindexLink (i:=β (α i)) (j:=i') (x:=β (α y)) R vr₁ vw (pad wr (by decide)) right' same
  have xy := g back c i' w' (β (α x)) (β (α y)) ca ci vw (pad wp (by decide)) sw tw
  have no' := Decide.carryNotEq (w:=w.map α) (p:=z) (x:=α x) (y:=α y) b no
  exact pad (Decide.denyEq (w:=w.map (β ∘ α)) (p:=β z) (x:=β (α x)) (y:=β (α y)) vw wz no' xy) (by unfold d; decide)

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement
