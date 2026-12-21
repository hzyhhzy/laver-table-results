import Hub.CodeEquationForward
import Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
import Hub.CodeGroundReflection
import Hub.CodeSetOrderPairs
import Hub.CodeGroundUniversal
import Hub.CodeOwnerNames
import Hub.CodeChainActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceCongruence
section


/-! # Simultaneous substitution of forced equals

Each recursive proof gives an implication. In the arrow case this keeps
the cost of the two recursive proofs under a maximum, even though the
antecedent and consequent are used successively. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

open private CodeInduction.Line.Ground.depth_bound from Hub.ClassCost

private theorem link {z : Nat} (small : depth u ≤ 2^246)
    (body : Pf (tr w p σ u :: Γ) (tr w p τ u) z) :
    Pf Γ ((tr w p σ u).imp (tr w p τ u)) (z+2) := by
  have a : depth (tr w p σ u) ≤ 86+4*depth u := CodeInduction.Line.Ground.depth_bound ..
  have b : depth (tr w p τ u) ≤ 86+4*depth u := CodeInduction.Line.Ground.depth_bound ..
  apply body.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold K; omega

private theorem fit {u : HF.Formula r} (s : depth u ≤ 2^246) : depth u ≤ B+4 :=
  s.trans (by decide)

theorem Related.transfer (a : Related Γ w p σ τ h) (laws : Laws Γ w)
    (eqs : Congruence Γ w) (large : 2^249 ≤ h) (v : Pf Γ (valid w p) (T+64))
    (small : depth u ≤ 2^246) :
    Pf Γ ((tr w p σ u).imp (tr w p τ u)) (h+32+32*depth u) := by
  induction u generalizing n h with
  | bot =>
    exact pad (link (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) (τ:=τ) (z:=0) small
      (get List.mem_cons_self)) (by omega)
  | eq i j =>
    have c := eqs.here.trans v (a.second i) (a.first i) (a.second j)
    have b := eqs.here.trans v (a.first i) (a.first j) (a.second j)
    let E := eqAt w p (σ i) (σ j)
    have s : Pf (E :: Γ) E 0 := get List.mem_cons_self
    have t := ap (ap (b.weaken (Θ:=E :: Γ) (fun _ g => .tail _ g)) s)
      ((a.go j).weaken (fun _ g => .tail _ g))
    have z := ap ((ap c (a.back i)).weaken (fun _ g => .tail E g)) t
    exact pad (link (w:=w) (p:=p) (σ:=σ) (τ:=τ) small z) (by omega)
  | mem i j =>
    have c := eqs.here.mem v (a.first i) (a.second i) (a.first j) (a.second j)
    exact pad (ap (ap c (a.go i)) (a.go j)) (by omega)
  | imp b c ih jh =>
    let D := tr w p σ (.imp b c) :: Γ
    have i : extend id Γ D := addContext _ _
    have j := intoBelow D w p τ b
    have k := comp i j
    have u := topValid D w p τ b
    have e := topEdge D w p τ b
    have u' := pad u (Nat.le_add_right T 64)
    have g := (a.map k).below (laws.map k) large (carryValid k v)
      u' (pad e (Nat.le_add_right T 64))
    have left := ih g.flip (laws.map k) (eqs.map k) (by omega) u'
      (by rw [depth] at small; omega)
    have right := jh g (laws.map k) (eqs.map k) (by omega) u'
      (by rw [depth] at small; omega)
    have f : Pf D (tr w p σ (.imp b c)) 0 := get List.mem_cons_self
    have arg := ap left (topForced D w p τ b)
    have body := mp (fit small) (carryTr j f) (pad u (by unfold T; omega))
      (pad e (by unfold T; omega)) arg
    have result := impI (Γ:=D) (p:=p) (σ:=τ) (fit small) (ap right body)
    exact pad (link (σ:=σ) (τ:=τ) small result) (by rw [depth]; unfold T; omega)
  | all b ih =>
    let D := tr w p σ (.all b) :: Γ
    have i : extend id Γ D := addContext _ _
    have j := intoBinder D w
    have k := comp i j
    have g := (a.add (tr w p σ (.all b))).fresh (eqs.map i) large (carryValid i v)
    have b' := ih g (laws.map k) (eqs.map k) large (carryValid k v)
      (by rw [depth] at small; omega)
    have f : Pf D (tr w p σ (.all b)) 0 := get List.mem_cons_self
    have arg := allE (fit small) (carryTr j f) (topName D w)
    have result := allI (Γ:=D) (p:=p) (σ:=τ) (fit small) (ap b' arg)
    exact pad (link (σ:=σ) (τ:=τ) small result) (by rw [depth]; unfold T; omega)

/-- A single direction of equality in every slot suffices. Repetitions
in either list and quantifiers in the body are allowed. -/
theorem substitute (laws : Laws Γ w) (eqs : Congruence Γ w)
    (small : depth u ≤ 2^246) (v : Pf Γ (valid w t) (T+64))
    (liveσ : ∀ i, Pf Γ (named w (σ i)) (T+64)) (liveτ : ∀ i, Pf Γ (named w (τ i)) (T+64))
    (eq : ∀ i, Pf Γ (tr w t (two (σ i) (τ i)) (.eq 0 1)) (2^248))
    (h : Pf Γ (tr w t σ u) (2^248)) : Pf Γ (tr w t τ u) (2^252) := by
  have a := eqs.relate v liveσ liveτ eq
  exact pad (ap (a.transfer laws eqs le_rfl v small) h) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceCongruence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution
section



/-! # Substitution at a site supporting the ground induction argument

The same equality expansion, reflexivity and transitivity suffice for
both Foundation and substitution. No separate axiom of congruence of
forced membership is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Hub.ClassCost
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

private theorem symmetric (a : Data Γ w) (v : Pf Γ (valid w p) (T+64)) (x y : Fin n) :
    Pf Γ ((eqAt w p x y).imp (eqAt w p y x)) (2^248) := by
  let D := eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ g)
  have b : Pf D (eqAt w p y x) T :=
    (a.map i).symmetry (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (v.cut b.impI).enlarge _ (by decide)
  have r := eqDepth w p x y
  have t := eqDepth w p y x
  simp only [price,valid,depth,K]; omega

private theorem membership (a : Data Γ w) (v : Pf Γ (valid w p) (T+64)) (x y z t : Fin n) :
    Pf Γ ((eqAt w p x y).imp ((eqAt w p z t).imp
      ((memAt w p x z).imp (memAt w p y t)))) (2^248) := by
  let D := memAt w p x z :: eqAt w p z t :: eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have b : Pf D (memAt w p y t) (T+630) :=
    (a.map i).member (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  apply (v.cut b.impI.impI.impI).enlarge _ (by decide)
  have r := eqDepth w p x y
  have s := eqDepth w p z t
  have u : depth (memAt w p x z) ≤ 86 := Atoms.Mem.memDepth ..
  have w' : depth (memAt w p y t) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,valid,depth,K]; omega

theorem Data.congruence (a : Data Γ w) : Force.Congruence Γ w := by
  intro m Δ f i
  have b := a.map i
  constructor
  · intro p x v _
    exact pad (ap (b.here.refl p x) v) (by decide)
  · intro p x y v _ _
    exact symmetric b v x y
  · intro p x y z v _ _ _
    exact pad (ap (b.here.trans p x y z) v) (by decide)
  · intro p x y z t v _ _ _ _
    exact membership b v x y z t

end Q5Bounds.Frontend.SetProof.Foundation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
section






/-! # Using the internal derivation at the chosen condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Hub.ClassCost

open private point fiveFields fivePrice siteDepth seedDepth
  from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {p : Fin n} {w : Site n}
    {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}

/-- R records the facts about the chosen condition, for example the
two inclusions for the projected filters. Its proof is part of the
ground existential premise. -/
def bearing (R : HF.Formula 6) : HF.Formula 6 :=
  andF (siteAt location) <| andF (inputAt 4 5) <| andF (valid location 0) <|
  andF (named location 4) R

def chosen (R : HF.Formula 6) := telescope 1 5 (bearing R)

def ground (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :=
  bearing R :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 5))

def localAt (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :=
  siteAt location :: ground Ω R

def checkSlots : Fin 1 → Fin 6 := fun _ => 4

private theorem atLocation (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Foundation.Data (localAt Ω R) location := by
  have ι : Force.extend point (Prepare.site :: raised Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  exact L.map ι

/-- Equality reflexivity is obtained from the site data in a fresh name
slot. It is paid even though it is used only on the two header slots. -/
private theorem reflexive (L : Foundation.Data Γ w) (v : Pf Γ (valid w p) T)
    (σ : Fin 1 → Fin n) : Pf Γ (tr w p σ (.all (.eq 0 0))) floorHeight := by
  have i := intoBinder Γ w
  have e := ap ((L.equal i).refl p.succ 0) (carryValid i v)
  exact pad (allI (Γ:=Γ) (u:=.eq 0 0) (w:=w) (σ:=σ) (p:=p) (by decide) e) (by decide)

private theorem inputDepth (bound : ∀ u ∈ Δ, depth u ≤ 2^246) :
    ∀ u ∈ inputs Δ, depth u ≤ 2^246 := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Line.acceptable_depth245.trans (by decide)
  rcases List.mem_cons.mp hu with rfl | hu
  · decide
  exact bound u hu

/-- The ordinary proof of the book, active row and conditional readout
is forced once. Each extra axiom still needs its own forced proof. -/
theorem Stages.force (h : Stages Δ G) (L : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) T) (σ : Fin 1 → Fin n)
    (names : ∀ i, Pf Γ (named w (σ i)) T)
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf Γ (tr w p σ Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) floorHeight) :
    Pf Γ (tr w p σ success) (116*2^246) := by
  apply forceBudget h.internal le_rfl le_rfl (inputDepth bound) L.order v names
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact screen
  rcases List.mem_cons.mp hu with rfl | hu
  · exact reflexive L v σ
  exact facts u hu

private theorem bearingSize (sm : depth R ≤ 2^252) : depth (bearing R) ≤ 2^253 := by
  have a := siteDepth location
  have b : depth (inputAt (4 : Fin 6) 5) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  have c : depth (valid location 0) ≤ 1 := by decide
  have e : depth (named location 4) ≤ 1 := by decide
  rw [bearing,depth_and,depth_and,depth_and,depth_and]
  omega

private theorem joinFive {a b c e g : HF.Formula n}
    (sm : depth (andF a (andF b (andF c (andF e g)))) ≤ 2^253)
    (x : Pf Γ a T) (y : Pf Γ b T) (z : Pf Γ c T) (t : Pf Γ e T)
    (h : Pf Γ g (116*2^246)) :
    Pf Γ (andF a (andF b (andF c (andF e g)))) (116*2^246+96) := by
  have rooms : price (andF a (andF b (andF c (andF e g)))) ≤ K ∧
      price (andF b (andF c (andF e g))) ≤ K ∧ price (andF c (andF e g)) ≤ K ∧
      price (andF e g) ≤ K := by
    simp only [price,depth_and,K] at sm ⊢
    omega
  exact pad (x.andI (y.andI (z.andI (t.andI h rooms.2.2.2) rooms.2.2.1) rooms.2.1)
    rooms.1) (by decide)

private theorem openSite (sm : depth R ≤ 2^252)
    (yes : Pf (localAt Ω R) (valid location 0) T →
      Pf (localAt Ω R) (named location 4) T →
      Pf (localAt Ω R) (tr location 0 checkSlots success) (116*2^246)) :
    Pf (ground Ω R) seed (T+(116*2^246+96)) := by
  have h := fiveFields (Γ:=ground Ω R) (bearingSize sm) List.mem_cons_self
  have take {u : HF.Formula 6} (a : Pf (ground Ω R) u T) : Pf (localAt Ω R) u T :=
    a.weaken fun _ i => .tail _ i
  have cond := take h.2.2.1
  have name := take h.2.2.2.1
  exact (joinFive seedDepth (take h.1) (take h.2.1) cond name (yes cond name)).inlineProof h.1

private theorem enclose {u v : HF.Formula 6} {Θ : List (HF.Formula 1)}
    (a : Pf Θ (telescope 1 5 u) (2^253-2048))
    (b : Pf (u :: Θ.map (rename (shiftSlots 1 5))) v (T+(116*2^246+96)))
    (su : price (telescope 1 5 u)+64 ≤ K) (sv : price (telescope 1 5 v)+64 ≤ K) :
    Pf Θ (telescope 1 5 v) (2^253-2040) := by
  rw [← renameId v] at b
  have c := closeBlock (r:=1) (m:=5) (f:=id) b ((Nat.le_add_right _ 64).trans sv)
  exact pad (openBlock (v:=telescope 1 5 v) a c su sv) (by decide)

/-- The sharper bound leaves room for a final cut on the rejection test. -/
theorem Stages.initialTight (h : Stages Δ G)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-2040) := by
  apply enclose (u:=bearing R) (v:=seed) start _ (fivePrice (bearingSize sm)) initialPrice
  exact openSite sm fun v name =>
    h.force (atLocation L) v checkSlots (fun _ => name) bound screen facts

theorem Stages.initial (h : Stages Δ G)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  exact pad (h.initialTight L sm start bound screen facts) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationInstances
section



/-! # Three closed Collection instances in the original verifier background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Hub.ClassCost
variable {Ω : List (HF.Formula 1)} {D : Fin n}

/-- Slots A,u,s,P,R. The argument set A is specialised to D. -/
def atV : HF.Formula 5 := collectV ⟨3,4,4⟩ 0 2 1

/-- Slots A,s,D,P,R. A remains independent of D in the closed sentence. -/
def atU : HF.Formula 5 :=
  (allIn 0 (rows ⟨4,5,5⟩ 3 2 0)).imp
    (ex (forEach 1 0 (row ⟨6,7,7⟩ 5 4 1 0)))

/-- Slots A,D,P,R. The outermost argument set A is specialised to P. -/
def atS : HF.Formula 4 :=
  (allIn 0 (blocks ⟨3,4,4⟩ 2 0)).imp
    (ex (forEach 1 0 (block ⟨5,6,6⟩ 4 1 0)))

def closeFive (p : HF.Formula 5) : HF.Formula 0 := .all (.all (.all (.all (.all p))))
def closeFour (p : HF.Formula 4) : HF.Formula 0 := .all (.all (.all (.all p)))

structure Instances (Ω : List (HF.Formula 1)) : Prop where
  inner : closedAtInput (closeFive atV) ∈ Ω
  middle : closedAtInput (closeFive atU) ∈ Ω
  outer : closedAtInput (closeFour atS) ∈ Ω

def Closed (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1)) : Prop :=
  ∀ p, closedAtInput p ∈ Ω → rename (Fin.elim0 : Fin 0 → Fin n) p ∈ Γ

theorem Closed.map (h : Closed Γ Ω) (i : Force.extend f Γ Δ) : Closed Δ Ω := by
  intro p hp
  have a := i _ (h p hp)
  rw [Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun i => i.elim0)] at a
  exact a

theorem atBase (Ω : List (HF.Formula 1)) : Closed (context Ω) Ω := by
  intro p hp
  have a : last (closedAtInput p) ∈ raised Ω := List.mem_map_of_mem hp
  have b : rename old (last (closedAtInput p)) ∈ context Ω :=
    List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)
  rw [last,closedAtInput,Line.rename_comp,Line.rename_comp] at b
  exact (congrArg (fun σ : Fin 0 → Fin 16 => rename σ p ∈ context Ω) (funext (fun i => i.elim0))).mp b

private theorem slot {σ : Fin m → Fin n} {p : HF.Formula (m+1)} {k : Nat}
    (a : Deriv Γ (rename σ (.all p)) k d) (i : Fin n) :
    Deriv Γ (rename (Fin.cases i σ) p) (max k (price (.all p))) (d+2) :=
  (a.enlarge (le_max_left ..) le_rfl).specialise i (le_max_right ..)

theorem fiveAt {p : HF.Formula 5} (h : Closed Γ Ω) (a : closedAtInput (closeFive p) ∈ Ω)
    (b : depth p ≤ 110) (v u s P R : Fin n) :
    Pf Γ (rename (Fin.cases v (Fin.cases u (Fin.cases s
      (Fin.cases P (Fin.cases R Fin.elim0))))) p) 10 := by
  have k := Deriv.hyp (h _ a)
  apply (slot (slot (slot (slot (slot k R) P) s) u) v).enlarge _ le_rfl
  simp only [price,depth,K]; omega

theorem fourAt {p : HF.Formula 4} (h : Closed Γ Ω) (a : closedAtInput (closeFour p) ∈ Ω)
    (b : depth p ≤ 110) (v u P R : Fin n) :
    Pf Γ (rename (Fin.cases v (Fin.cases u (Fin.cases P (Fin.cases R Fin.elim0)))) p) 10 := by
  have k := Deriv.hyp (h _ a)
  apply (slot (slot (slot (slot k R) P) u) v).enlarge _ (by decide)
  simp only [price,depth,K]; omega

theorem Closed.freshAt (h : Closed Γ Ω) : Closed (fresh Γ) Ω :=
  h.map (f:=Fin.succ) fun _ hi => List.mem_map_of_mem hi

set_option maxHeartbeats 560000 in
private theorem giveV (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf (fresh (fresh Γ)) (collectV (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0) 10 :=
  fiveAt h.freshAt.freshAt a.inner (by decide +kernel) D.succ.succ 0 1
    w.carrier.succ.succ w.order.succ.succ

set_option maxHeartbeats 560000 in
private theorem giveU (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf (fresh Γ) (collectU (w.map Fin.succ) D.succ 0) 10 :=
  fiveAt h.freshAt a.middle (by decide +kernel) D.succ 0 D.succ
    w.carrier.succ w.order.succ

set_option maxHeartbeats 560000 in
private theorem giveS (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf Γ (collectS w D) 10 :=
  fourAt h a.outer (by decide +kernel) w.carrier D w.carrier w.order

theorem instances (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Collection Γ w D :=
  ⟨giveV h a w D,giveU h a w D,giveS h a w D⟩

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationInstances

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationFinish
section




/-! # Decoding a member of the filtered union with a single entry added -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Hub.ClassCost
variable {L H k U W : Fin n}

abbrev limit := 2^228
abbrev room := 2^231

theorem openOne {b : HF.Formula (n+1)} {q : HF.Formula n}
    (h : Pf Γ (ex b) d) (c : depth (ex b) ≤ 256) (cq : depth q ≤ 256)
    (step : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ b 0 → Pf Ξ (rename Fin.succ q) e) : Pf Γ q (max d e + 48) :=
  h.exE (step liftBind (get List.mem_cons_self)) (Mem.cheap c (by decide))
    (Mem.cheap cq (by decide))

private theorem branch {a b q : HF.Formula n}
    (h : Pf Γ (orF a b) d) (l : Pf (a :: Γ) q e) (r : Pf (b :: Γ) q e)
    (ha : depth a ≤ 256) (hb : depth b ≤ 256) (hq : depth q ≤ 256) :
    Pf Γ q (max d e + 20) := by
  let Δ := q.imp .bot :: Γ
  have no : Pf (a :: Δ) (q.imp .bot) 0 := get (.tail _ List.mem_cons_self)
  have yes : Pf (a :: Δ) q e := by
    apply l.weaken
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i)
  have bad := (ap no yes).impI
  have witness := (h.weaken (Θ:=Δ) fun _ i => .tail _ i).mp bad
  have answer := (r.impI.weaken (Θ:=Δ) fun _ i => .tail _ i).mp witness
  have fin : Pf Δ (q.imp .bot) 0 := get List.mem_cons_self
  apply (fin.mp answer).impI.classical.enlarge
  · simp only [price,depth,K]; omega
  · omega

/-- The successive witnesses are U, W and g. -/
def leaf (w : Site n) (g z : Fin n) := andF (good w g) (.mem z g)
def atGraph (w : Site n) (W z : Fin n) :=
  ex (andF (.mem 0 W.succ) (leaf (w.map Fin.succ) 0 z.succ))
def atRow (w : Site n) (U z : Fin n) :=
  ex (andF (.mem 0 U.succ) (atGraph (w.map Fin.succ) 0 z.succ))
def pool (w : Site n) (L z : Fin n) :=
  ex (andF (.mem 0 L.succ) (atRow (w.map Fin.succ) 0 z.succ))

def describe (w : Site n) (L H k z : Fin n) :=
  andF ((pool w L z).imp (.mem z H)) ((HF.Formula.mem z H).imp
    (orF (.eq z k) (pool w L z)))

def adjoined (w : Site n) (L H k : Fin n) :=
  andF (.mem k H) (.all (describe (w.map Fin.succ) L.succ H.succ k.succ 0))

theorem leafDepth (w : Site n) (g z : Fin n) : depth (leaf w g z) ≤ 69 := by
  have h := goodDepth w g
  simp only [leaf,depth_and,depth]; omega

theorem graphDepth (w : Site n) (W z : Fin n) : depth (atGraph w W z) ≤ 75 := by
  have h := leafDepth (w.map Fin.succ) 0 z.succ
  simp only [atGraph,depth_ex,depth_and,depth]; omega

theorem rowBound (w : Site n) (U z : Fin n) : depth (atRow w U z) ≤ 81 := by
  have h := graphDepth (w.map Fin.succ) 0 z.succ
  simp only [atRow,depth_ex,depth_and,depth]; omega

theorem poolDepth (w : Site n) (L z : Fin n) : depth (pool w L z) ≤ 87 := by
  have h := rowBound (w.map Fin.succ) 0 z.succ
  simp only [pool,depth_ex,depth_and,depth]; omega

open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
theorem descDepth (w : Site n) (L H k z : Fin n) : depth (describe w L H k z) ≤ 92 := by
  have h := poolDepth w L z
  simp only [describe,depth_and,orF,LaverWA0.VonNeumannArithmetic.neg,depth]; omega

theorem addDepth (w : Site n) (L H k : Fin n) : depth (adjoined w L H k) ≤ 96 := by
  have h := descDepth (w.map Fin.succ) L.succ H.succ k.succ 0
  simp only [adjoined,depth_and,depth]; omega

theorem atElement (t : Pf Γ (adjoined w L H k) 0) (z : Fin n) :
    Pf Γ (describe w L H k z) 26 := by
  have c := Mem.cap (addDepth w L H k) (by decide)
  apply ((t.right c).allE z).enlarge _ le_rfl
  simp only [adjoined,price,depth_and] at c
  unfold price; omega

theorem insert (t : Pf Γ (adjoined w L H k) 0)
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24) (c : Pf Γ (.mem g W) 24)
    (h : Pf Γ (good w g) 1024) (m : Pf Γ (.mem z g) 48) :
    Pf Γ (.mem z H) 1200 := by
  have p : Pf Γ (leaf w g z) 1048 := h.andI m (Mem.cap (leafDepth ..) (by decide))
  have q : Pf Γ (atGraph w W z) 1084 := by
    have small : price (andF (.mem g W) (leaf w g z)) ≤ K := by
      have r := leafDepth w g z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI g (c.andI p small) (Mem.cap (graphDepth ..) (by decide))
  have r : Pf Γ (atRow w U z) 1120 := by
    have small : price (andF (.mem W U) (atGraph w W z)) ≤ K := by
      have r := graphDepth w W z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI W (b.andI q small) (Mem.cap (rowBound ..) (by decide))
  have s : Pf Γ (pool w L z) 1156 := by
    have small : price (andF (.mem U L) (atRow w U z)) ≤ K := by
      have r := rowBound w U z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI U (a.andI r small) (Mem.cap (poolDepth ..) (by decide))
  exact pad (ap ((atElement t z).left (Mem.cap (descDepth ..) (by decide))) s) (by decide)

/-- Make a triple from a fixed code without appealing to extensionality. -/
theorem put {a : Fin n} (inner : Pf Γ (ordered x y a) 48) (outer : Pf Γ (ordered p a z) 48)
    (m : Pf Γ (.mem z H) 1200) : Pf Γ (tripleF H p x y) 1272 := by
  have e : Pf Γ (entry H p a) 1236 :=
    Deriv.exI z (outer.andI m (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact Deriv.exI a (inner.andI e (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem openTriple {a : HF.Formula n} (h : Pf Γ (tripleF g p x y) 1024)
    (r : depth a ≤ 256)
    (step : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Ξ → ∀ b z, Pf Ξ (ordered (f x) (f y) b) 48 →
      Pf Ξ (ordered (f p) b z) 48 → Pf Ξ (.mem z (f g)) 48 → Pf Ξ (rename f a) d) :
    Pf Γ a (max 1024 d+96) := by
  refine pad (openOne (q:=a) (e:=max 1024 d+48) h (of_decide_eq_true rfl) r ?_) (by omega)
  intro Ξ i body
  have u := body.left (of_decide_eq_true rfl)
  have v := body.right (of_decide_eq_true rfl)
  refine pad (openOne (q:=rename Fin.succ a) (e:=d) v (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact r) ?_) (by omega)
  intro Θ j b
  rw [Line.rename_comp]
  exact step (Force.comp i j) 1 0 (pad (carry j u) (by decide))
    (pad (b.left (of_decide_eq_true rfl)) (by decide))
    (pad (b.right (of_decide_eq_true rfl)) (by decide))

theorem retain (t : Pf Γ (adjoined w L H k) 0) : Retain Γ w L H := by
  intro m Ξ f i U W g p x y a b c h old
  refine pad (openTriple (d:=1272) (a:=tripleF (f H) p x y) old (of_decide_eq_true rfl)
    ?_) (by decide)
  intro r Θ u j v z inner outer mem
  have t' : Pf Θ (adjoined (w.map (u ∘ f)) (u (f L)) (u (f H)) (u (f k))) 0 :=
    carry (Force.comp i j) t
  exact put (H:=u (f H)) (p:=u p) (x:=u x) (y:=u y) (a:=v) (z:=z) inner outer
    (insert (U:=u U) (W:=u W) (g:=u g) t' (carry j a) (carry j b) (carry j c)
      (carryGood j h) mem)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # The inherited and singleton cases for any bounded test of a triple -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock
variable {L H k : Fin n}

theorem openPool {a : HF.Formula n} (h : Pf Γ (pool w L z) 128) (r : depth a ≤ 256)
    (step : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Ξ → ∀ U W g, Pf Ξ (.mem U (f L)) 24 →
      Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
      Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (.mem (f z) g) 48 → Pf Ξ (rename f a) d) :
    Pf Γ a (max 128 d+144) := by
  have pc := poolDepth w L z
  refine pad (openOne (q:=a) (e:=max 128 d+96) h (pc.trans (by decide)) r ?_) (by omega)
  intro Ξ i b
  have cb := Mem.cap (show depth (andF (.mem 0 L.succ)
    (atRow (w.map Fin.succ) 0 z.succ)) ≤ 87 by rw [pool,depth_ex] at pc; omega) (by decide)
  have u := b.left cb
  let w₁ := w.map Fin.succ
  have rc := rowBound w₁ 0 z.succ
  refine pad (openOne (q:=rename Fin.succ a) (e:=max 128 d+48) (b.right cb)
    (rc.trans (by decide)) (by rw [depth_rename]; exact r) ?_) (by omega)
  intro Θ j c
  have cc := Mem.cap (show depth (andF (.mem 0 (0 : Fin (n+1)).succ)
    (atGraph (w₁.map Fin.succ) 0 z.succ.succ)) ≤ 81 by rw [atRow,depth_ex] at rc; omega)
    (by decide)
  have t := c.left cc
  let w₂ := w₁.map Fin.succ
  have gc := graphDepth w₂ 0 z.succ.succ
  refine pad (openOne (q:=rename Fin.succ (rename Fin.succ a)) (e:=d) (c.right cc)
    (gc.trans (by decide)) (by rw [depth_rename,depth_rename]; exact r) ?_) (by omega)
  intro Λ l g
  have cg := Mem.cap (show depth (andF (.mem 0 (0 : Fin (n+2)).succ)
    (leaf (w₂.map Fin.succ) 0 z.succ.succ.succ)) ≤ 75 by
      rw [atGraph,depth_ex] at gc; omega) (by decide)
  have cd := Mem.cap (leafDepth (w₂.map Fin.succ) 0 z.succ.succ.succ) (by decide)
  rw [Line.rename_comp,Line.rename_comp]
  exact step (Force.comp i (Force.comp j l)) 2 1 0 (carry (Force.comp j l) u) (carry l t)
    (g.left cg) (pad ((g.right cg).left cd) (by decide)) ((g.right cg).right cd)

/-- A test respects two readings of equal codes. This is the one
congruence rule used to pass from the singleton to its three slots. -/
def Decode (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ {r : Nat} (Q : HF.Formula (r+3)) (τ : Fin r → Fin m),
    depth Q ≤ 100 → ∀ p x y j k t a b l z,
    Pf Δ (ordered x y j) 48 → Pf Δ (ordered p j k) 48 →
    Pf Δ (ordered a b l) 48 → Pf Δ (ordered t l z) 48 → Pf Δ (.eq z k) 0 →
    Pf Δ (test Q τ p x y) room → Pf Δ (test Q τ t a b) (room+2^229)

theorem Decode.map (h : Decode Γ) (i : Force.extend f Γ Δ) : Decode Δ :=
  fun j => h (Force.comp i j)

theorem renTest {r : Nat} (Q : HF.Formula (r+3)) (f : Fin r → Fin n)
    (u : Fin n → Fin m) (t a b : Fin n) :
    rename u (test Q f t a b) = test Q (u ∘ f) (u t) (u a) (u b) := by
  rw [test,Line.rename_comp,test]
  apply congrArg (fun v => rename v Q)
  refine funext (Fin.cases rfl ?_)
  exact Fin.cases rfl (Fin.cases rfl fun _ => rfl)

def Inherited (Γ : List (HF.Formula n)) (w : Site n) (L : Fin n)
    (Q : HF.Formula (n+3)) : Prop :=
  ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g t a b,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g t a b) 1024 →
    Pf Ξ (test Q f t a b) room

private theorem fromPool {Q : HF.Formula (n+3)}
    (small : depth Q ≤ 100) (h : Inherited Γ w L Q)
    (i : Force.extend f Γ Δ) {a b t l z : Fin m}
    (inner : Pf Δ (ordered a b l) 48) (outer : Pf Δ (ordered t l z) 48)
    (src : Pf Δ (pool (w.map f) (f L) z) 128) :
    Pf Δ (test Q f t a b) (room+144) := by
  have r : depth (test Q f t a b) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (openPool (d:=room) src r ?_) (by decide)
  intro j Ξ u m U W g a' b' c' ok mem
  have en : Pf Ξ (entry g (u t) (u l)) 84 :=
    Deriv.exI (u z) ((carry m outer).andI mem (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have gr : Pf Ξ (tripleF g (u t) (u a) (u b)) 120 :=
    Deriv.exI (u l) ((carry m inner).andI en (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  rw [renTest]
  exact h (Force.comp i m) U W g _ _ _ a' b' c' ok (pad gr (by decide))

variable {j : Fin n}
private theorem reason {Q : HF.Formula (n+3)}
    (dec : Decode Γ) (s : depth Q ≤ 100) (old : Inherited Γ w L Q)
    (inRoot : Pf Γ (ordered x y j) 48) (outRoot : Pf Γ (ordered p j k) 48)
    (adj : Pf Γ (adjoined w L H k) 0) (base : Pf Γ (test Q id p x y) room)
    (i : Force.extend f Γ Δ) {t a b : Fin m} (tr : Pf Δ (tripleF (f H) t a b) 1024) :
    Pf Δ (test Q f t a b) (room+2^229+116) := by
  have small : depth (test Q f t a b) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (openTriple (d:=room+2^229+20) tr small ?_) (by decide)
  intro l Ξ u m v z c d mem
  rw [renTest]
  let ρ := u ∘ f
  have ext := Force.comp i m
  have h : Pf Ξ (adjoined (w.map ρ) (ρ L) (ρ H) (ρ k)) 0 := carry ext adj
  have casesAt := ap ((atElement h z).right (Mem.cap (descDepth ..) (by decide))) mem
  have r : depth (test Q ρ (u t) (u a) (u b)) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (branch (e:=room+2^229) casesAt ?_ ?_ (Nat.zero_le _)
    ((poolDepth ..).trans (by decide)) r) (by decide)
  · let Θ := HF.Formula.eq z (ρ k) :: Ξ
    have n : Force.extend id Ξ Θ := EqLogic.keep fun _ hu => .tail _ hu
    have cn := Force.comp ext n
    have root := carry cn base
    rw [renTest] at root
    exact dec cn Q ρ s (ρ p) (ρ x) (ρ y) (ρ j) (ρ k) (u t) (u a) (u b) v z
      (carry cn inRoot) (carry cn outRoot) (c.weaken fun _ h => .tail _ h)
      (d.weaken fun _ h => .tail _ h) (get List.mem_cons_self) root
  · let Θ := pool (w.map ρ) (ρ L) z :: Ξ
    have n : Force.extend id Ξ Θ := EqLogic.keep fun _ hu => .tail _ hu
    have cn := Force.comp ext n
    exact pad (fromPool (a:=u a) (b:=u b) (t:=u t) (l:=v) (z:=z) s old cn
      (c.weaken fun _ h => .tail _ h) (d.weaken fun _ h => .tail _ h)
      (get List.mem_cons_self)) (by decide)

private theorem proveCases
    (dec : Decode Γ) (a : Pf Γ (ordered x y j) 48) (b : Pf Γ (ordered p j k) 48)
    (h : Pf Γ (adjoined w L H k) 0) : Cases Γ w L H p x y := by
  intro Q s root old
  let R := tripleF H.succ.succ.succ 2 1 0
  let Θ := R :: fresh (fresh (fresh Γ))
  let ρ : Fin n → Fin (n+3) := fun i => i.succ.succ.succ
  have lift : ∀ {k : Nat} {Γ : List (HF.Formula k)}, Force.extend Fin.succ Γ (fresh Γ) :=
    fun _ hu => List.mem_map_of_mem hu
  have i : Force.extend ρ Γ Θ := fun _ hu =>
    .tail _ (Force.comp lift (Force.comp lift lift) _ hu)
  have t : Pf Θ (tripleF (ρ H) 2 1 0) 1024 := get List.mem_cons_self
  have out := reason dec s old a b h root i t
  have eq : test Q ρ 2 1 0 = Q := by
    have id' : Fin.cases 0 (Fin.cases 1 (Fin.cases 2 ρ)) = id :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    rw [test,id',renameId]
  rw [eq] at out
  apply out.impI.allI.allI.allI.enlarge _ (by decide)
  have d : depth R = 30 := rfl
  simp only [K,price,depth,d]; omega

theorem graphOfEntry
    (dec : Decode Γ) (a : Pf Γ (ordered x y j) 48) (b : Pf Γ (ordered p j k) 48)
    (h : Pf Γ (adjoined w L H k) 0) : Graph Γ w L H p x y := by
  refine ⟨?_,retain h,?_⟩
  · exact pad (put a b (pad (h.left (Mem.cap (addDepth ..) (by decide))) (by decide))) (by decide)
  · intro m Ξ f i
    exact proveCases (j:=f j) (k:=f k) (dec.map i) (carry i a) (carry i b) (carry i h)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # Ordered pair witnesses and the filtered union construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Hub.ClassCost
variable {Ω : List (HF.Formula 1)} {L k : Fin n}

/-- The element to add can be any set. The collection need not have
a table property, and its members need not be graphs. -/
def filtered (w : Site n) (L k : Fin n) :=
  ex (adjoined (w.map Fin.succ) L.succ 0 k.succ)

def filteredLaw : HF.Formula 0 := closeFour (filtered ⟨2,3,3⟩ 1 0)

theorem filteredDepth (w : Site n) (L k : Fin n) : depth (filtered w L k) ≤ 99 := by
  rw [filtered,depth_ex]; exact Nat.add_le_add_right (addDepth ..) 3

theorem filterAt (h : Closed Γ Ω) (hyp : closedAtInput filteredLaw ∈ Ω)
    (w : Site n) (L k : Fin n) : Pf Γ (filtered w L k) 10 :=
  fourAt h hyp ((filteredDepth ..).trans (by decide)) k L w.carrier w.order

theorem adjoinWith (h : Closed Γ Ω) (dec : Decode Γ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ (w : Site m) (L k : Fin m), Pf Δ (filtered w L k) 4096)
    (w : Site n) (L p x y : Fin n) :
    Adjoin Γ w L p x y := by
  intro q bound step
  have t := Order.makePairs (h _ pair) x y
  refine pad (openOne (e:=2^233+96) t (of_decide_eq_true rfl)
      (bound.trans (by decide)) ?_) (by decide)
  intro Γ₁ a xy
  have t' := Order.makePairs ((h.map a) _ pair) p.succ 0
  refine pad (openOne (e:=2^233+48) t' (of_decide_eq_true rfl)
      (by rw [depth_rename]; exact bound.trans (by decide)) ?_) (by decide)
  intro Γ₂ b pi
  let w₂ := w.map (Fin.succ ∘ Fin.succ)
  have u := filter (Force.comp a b) w₂ L.succ.succ 0
  refine pad (openOne (e:=2^233) u ((filteredDepth ..).trans (by decide))
      (by rw [depth_rename,depth_rename]; exact bound.trans (by decide)) ?_) (by decide)
  intro Γ₃ c add
  rw [Line.rename_comp,Line.rename_comp]
  have j := Force.comp a (Force.comp b c)
  have i : Pf Γ₃ (ordered x.succ.succ.succ y.succ.succ.succ 2) 48 :=
    pad (carry (Force.comp b c) xy) (by decide)
  have o : Pf Γ₃ (ordered p.succ.succ.succ 2 1) 48 := pad (carry c pi) (by decide)
  exact step j 0 (graphOfEntry (dec.map j) i o add)

theorem adjoin (h : Closed Γ Ω) (dec : Decode Γ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (w : Site n) (L p x y : Fin n) :
    Adjoin Γ w L p x y :=
  adjoinWith h dec pair
    (fun i w L k => pad (filterAt (h.map i) filter w L k) (by decide)) w L p x y

theorem build (a : Instances Ω) (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (dec : Decode (context Ω))
    (bound : Pf (context Ω) (domain site 2 3) (2^234)) : Construction Ω := by
  let Γ := withDomain (context Ω) site 2 3
  have i : Force.extend Fin.succ (context Ω) Γ := liftBind
  have j : Force.extend Fin.succ Γ (withFamily (context Ω) site 2 3) := liftBind
  have k := Force.comp i j
  have h := atBase Ω
  exact ⟨bound,instances (h.map i) a _ _,adjoin (h.map k) (dec.map k) pair filter _ _ _ _ _⟩

theorem ofInstances (a : Instances Ω) (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (dec : Decode (context Ω))
    (bound : Pf (context Ω) (domain site 2 3) (2^234)) : EqLaw Ω :=
  ofConstruction (build a pair filter dec bound)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion
section




/-! # Triple decoding and upper bounds from three applications of Union -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open SetProof.Order (EqEnv)
open SetArithmetic (three)
variable {Ω : List (HF.Formula 1)} {u v j k : Fin n}

theorem env (eqs : Order.Equality Ω) : EqEnv (context Ω) :=
  let h := atBase Ω
  ⟨h _ eqs.refl,h _ eqs.symm,h _ eqs.trans,h _ eqs.mem⟩

/-- Transport the second reading to the first code, then compare both
coordinates with the ordered pair hypotheses discharged. -/
theorem comparePairs (eqs : EqEnv Γ) (h : Pf Γ (ordered x y j) 48)
    (t : Pf Γ (ordered u v k) 48) (kj : Pf Γ (.eq k j) d) :
    Pf Γ (.eq x u) (d+1024) ∧ Pf Γ (.eq y v) (d+1024) := by
  let P := ordered (0 : Fin 3) 1 2
  have c : depth P ≤ 40 := by decide
  have same : ∀ i, Pf Γ (.eq (three u v k i) (three u v j i)) (d+2) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (eqs.refl u) (by omega)
    · exact pad (eqs.refl v) (by omega)
    · exact pad kj (by omega)
  have s : Pf Γ ((ordered u v k).imp (ordered u v j)) (d+2+69+12*depth P) :=
    eqs.substitute P (c.trans (by decide)) (three u v k) (three u v j) same
  have r := ((eqs.push (ordered x y j)).push (ordered u v j)).components
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=j) (.tail _ List.mem_cons_self) List.mem_cons_self
  have a : Pf Γ (andF (.eq x u) (.eq y v)) (d+990) := by
    apply ((r.impI.impI.mp h).mp (ap s t)).enlarge
    · have a : depth (ordered x y j) ≤ 40 := of_decide_eq_true rfl
      have b : depth (ordered u v j) ≤ 40 := of_decide_eq_true rfl
      simp only [price,depth,depth_and,K]
      omega
    · omega
  exact ⟨pad (a.left (of_decide_eq_true rfl)) (by omega),
    pad (a.right (of_decide_eq_true rfl)) (by omega)⟩

theorem decode (eqs : EqEnv Γ) : Decode Γ := by
  intro m Δ f i r Q τ small p x y j k t a b l z inner outer inner' outer' zk root
  have h := eqs.map i
  obtain ⟨pt,jl⟩ := comparePairs h outer outer' zk
  obtain ⟨xa,yb⟩ := comparePairs h inner inner' (h.symm jl)
  let σ : Fin (r+3) → Fin m := Fin.cases y (Fin.cases x (Fin.cases p τ))
  let ρ : Fin (r+3) → Fin m := Fin.cases b (Fin.cases a (Fin.cases t τ))
  have same : ∀ i, Pf Δ (.eq (σ i) (ρ i)) 2053 := by
    refine Fin.cases yb (Fin.cases xa (Fin.cases ?_ ?_))
    · exact pad pt (by decide)
    · intro s
      exact pad (h.refl (τ s)) (by decide)
  have step := h.substitute Q (small.trans (by decide)) σ ρ same
  exact pad (ap step root) (by unfold room; omega)

open private Line.rename_comp from Hub.ClassCost
open private Order.make from Hub.CodeSetOrderPairs

def joinIn (S z : Fin n) := ex (andF (.mem 0 S.succ) (.mem z.succ 0))
def join (S T : Fin n) : HF.Formula n :=
  .all (andF ((HF.Formula.mem 0 T.succ).imp (joinIn S.succ 0))
             ((joinIn S.succ 0).imp (.mem 0 T.succ)))

variable {S T U D : Fin n}

def Unions (Γ : List (HF.Formula n)) :=
  rename (Fin.elim0 : Fin 0 → Fin n) (PureZFCore.sentence .union) ∈ Γ

theorem Unions.map (a : Unions Γ) (i : Force.extend f Γ Δ) : Unions Δ := i _ a

theorem Unions.give (a : Unions Γ) (S : Fin n) : Pf Γ (ex (join S.succ 0)) 2 := by
  have g : Deriv Γ (.all (ex (join 1 0))) 0 0 := .hyp a
  exact (g.allE S).enlarge (of_decide_eq_true rfl) le_rfl

theorem joinIntro (h : Pf Γ (join S T) 0) (a : Pf Γ (.mem x S) d)
    (b : Pf Γ (.mem z x) e) : Pf Γ (.mem z T) (max d e + 37) := by
  have h' : Pf Γ (andF ((HF.Formula.mem z T).imp (joinIn S z))
      ((joinIn S z).imp (.mem z T))) 2 :=
    (h.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf Γ (joinIn S z) (max d e+36) :=
    Deriv.exI x (a.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (ap (h'.right (of_decide_eq_true rfl)) t) (by omega)

/-- Every four-edge path from S ends in D. -/
def Covers (Γ : List (HF.Formula n)) (S D : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x b a z, Pf Δ (.mem x (f S)) 80 → Pf Δ (.mem b x) 80 →
      Pf Δ (.mem a b) 80 → Pf Δ (.mem z a) 80 → Pf Δ (.mem z (f D)) 191

theorem Covers.map (cover : Covers Γ S D) (i : Force.extend f Γ Δ) : Covers Δ (f S) (f D) :=
  fun j => cover (Force.comp i j)

theorem paths (a : Pf Γ (join S T) 0) (b : Pf Γ (join T U) 0)
    (c : Pf Γ (join U D) 0) : Covers Γ S D := by
  intro m Δ f i x b' a' z hx hb ha hz
  have first : Pf Δ (join (f S) (f T)) 0 := carry i a
  have second : Pf Δ (join (f T) (f U)) 0 := carry i b
  have third : Pf Δ (join (f U) (f D)) 0 := carry i c
  exact joinIntro third (joinIntro second (joinIntro first hx hb) ha) hz

variable {goal : HF.Formula n}

theorem flatten (h : Unions Γ) (S : Fin n) (small : depth goal ≤ 256)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
        Force.extend f Γ Δ → ∀ D, Covers Δ (f S) D → Pf Δ (rename f goal) d) :
    Pf Γ goal (d+146) := by
  refine pad (openOne (e:=d+98) (h.give S) (of_decide_eq_true rfl) small ?_) (by omega)
  intro Γ₁ i a
  refine pad (openOne (e:=d+50) ((h.map i).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact small) ?_) (by omega)
  intro Γ₂ j b
  refine pad (openOne (e:=d) ((h.map (Force.comp i j)).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename,depth_rename]; exact small) ?_) (by omega)
  intro Γ₃ k c
  rw [Line.rename_comp,Line.rename_comp]
  exact step (Force.comp i (Force.comp j k)) 0
    (paths (T:=2) (U:=1) (carry (Force.comp j k) a) (carry k b) c)

theorem makeSet (pair : Order.pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 4 :=
  Order.make pair x y

theorem boundedOn (eqs : EqEnv Γ) (w : Site n) (cover : Covers Γ S D)
    (a : Pf Γ (.mem x S) 80) : Pf Γ (bounded w D x) 396 := by
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := bind Γ₁ (leftChild w x)
  let ρ := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have i : Force.extend ρ Γ Γ₂ := Force.comp
    (show Force.extend Fin.succ Γ Γ₁ from fun _ h => List.mem_map_of_mem h) liftBind
  have h : Pf Γ₂ (EqLogic.active (w.map ρ) 1 0 (ρ x)) 0 := get List.mem_cons_self
  have t : Pf Γ₂ (.mem 0 (ρ D)) 386 := by
    refine Foundation.Chain.fromActive (e:=191) (eqs.map i) (of_decide_eq_true rfl) ?_ h
    intro m Δ f j u b zu ub bx
    exact cover (Force.comp i j) (f (ρ x)) b u (f 0) (carry (Force.comp i j) a) bx ub zu
  have b := boundedDepth w D x
  apply t.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,bounded] at b ⊢
  omega

theorem domainDepth (w : Site n) (x y : Fin n) : depth (domain w x y) ≤ 95 := by
  rw [domain,depth_ex]
  exact Nat.add_le_add_right (boundsDepth ..) 3

theorem boundOn (eqs : EqEnv Γ) (w : Site n) (cover : Covers Γ S D)
    (a : Pf Γ (doubleton x y S) 0) : Pf Γ (domain w x y) 432 := by
  have t := pad a (show 0 ≤ 48 by decide)
  have l := boundedOn eqs w cover (eqs.leftMem t)
  have r := boundedOn eqs w cover (eqs.rightMem t)
  exact Deriv.exI D (l.andI r (Mem.cap (boundsDepth ..) (by decide)))
    (Mem.cap (domainDepth ..) (by decide))

theorem allBounded (eqs : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (union : Unions Γ)
    (w : Site n) (x y : Fin n) : Pf Γ (domain w x y) 626 := by
  have r := (domainDepth w x y).trans (show 95 ≤ 256 by decide)
  refine openOne (e:=578) (makeSet pair x y) (of_decide_eq_true rfl) r ?_
  intro Γ₁ i t
  refine flatten (d:=432) (union.map i) 0 (by rw [depth_rename]; exact r) ?_
  intro m Δ f j D cover
  rw [Line.rename_comp]
  exact boundOn (eqs.map (Force.comp i j)) (w.map (f ∘ Fin.succ)) cover
    (x:=f x.succ) (y:=f y.succ) (carry j t)

theorem ofFilter (a : Instances Ω) (eqs : Order.Equality Ω)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (union : closedAtInput (PureZFCore.sentence .union) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) : EqLaw Ω :=
  ofInstances a pair filter (decode (env eqs)) (pad (allBounded (env eqs) (Order.pairIn pair)
    (atBase Ω _ union) site 2 3) (by decide))

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeEquationSeparation
section


/-! # Constructing the new graph using one ordinary Separation instance -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Hub.CodeOwnerNames

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open SetProof.Order (EqEnv)
open private Line.rename_comp from Hub.ClassCost
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
variable {Ω : List (HF.Formula 1)} {A H L k D B C : Fin n}

def eligible (w : Site n) (k L z : Fin n) := orF (.eq z k) (pool w L z)
def target (w : Site n) (A k L z : Fin n) := andF (.mem z A) (eligible w k L z)
def atCandidate (w : Site n) (A k L H z : Fin n) :=
  andF ((HF.Formula.mem z H).imp (target w A k L z)) ((target w A k L z).imp (.mem z H))

def subsetLaw (w : Site n) (A k L H : Fin n) :=
  HF.Formula.all (atCandidate (w.map Fin.succ) A.succ k.succ L.succ H.succ 0)
def separate (w : Site n) (A k L : Fin n) :=
  ex (subsetLaw (w.map Fin.succ) A.succ k.succ L.succ 0)

/-- Ordinary Separation for z=k ∨ ∃ U∈L, ∃ W∈U, ∃ g∈W, Good(g) ∧ z∈g.
The five universally closed slots are A, k, L, P, R. -/
def separation : HF.Formula 0 := closeFive (separate ⟨3,4,4⟩ 0 1 2)

theorem eligibleDepth (w : Site n) (k L z : Fin n) : depth (eligible w k L z) ≤ 88 := by
  have a := poolDepth w L z
  simp only [eligible,orF,LaverWA0.VonNeumannArithmetic.neg,depth]
  omega

theorem targetDepth (w : Site n) (A k L z : Fin n) : depth (target w A k L z) ≤ 91 := by
  have a := eligibleDepth w k L z
  simp only [target,depth_and,depth]
  omega

theorem candidateDepth (w : Site n) (A k L H z : Fin n) :
    depth (atCandidate w A k L H z) ≤ 95 := by
  have a := targetDepth w A k L z
  simp only [atCandidate,depth_and,depth]
  omega

theorem separateDepth (w : Site n) (A k L : Fin n) : depth (separate w A k L) ≤ 99 := by
  rw [separate,depth_ex,subsetLaw,depth]
  exact Nat.add_le_add_right (Nat.succ_le_succ (candidateDepth ..)) 3

theorem separateAt (h : Closed Γ Ω) (sep : closedAtInput separation ∈ Ω)
    (w : Site n) (A k L : Fin n) : Pf Γ (separate w A k L) 10 :=
  fiveAt h sep ((separateDepth ..).trans (by decide)) A k L w.carrier w.order

theorem useSubset (a : Pf Γ (subsetLaw w A k L H) 0) (z : Fin n) :
    Pf Γ (atCandidate w A k L H z) 2 := by
  have small := candidateDepth (w.map Fin.succ) A.succ k.succ L.succ H.succ 0
  apply (a.allE z).enlarge _ le_rfl
  simp only [price,K,depth]
  omega

theorem fromTarget (a : Pf Γ (subsetLaw w A k L H) 0) (b : Pf Γ (.mem z A) 512)
    (c : Pf Γ (eligible w k L z) 30) : Pf Γ (.mem z H) 537 :=
  ap ((useSubset a z).right (Mem.cap (candidateDepth ..) (by decide)))
    (b.andI c (Mem.cap (targetDepth ..) (by decide)))

theorem eligibleSelf (eqs : EqEnv Γ) (w : Site n) (k L : Fin n) :
    Pf Γ (eligible w k L k) 30 := by
  have a := poolDepth w L k
  let t := (HF.Formula.eq k k).imp .bot
  have b : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have c := ap b ((eqs.push t).refl k)
  have d := Order.extra ((pool w L k).imp .bot) c
  apply d.impI.classical.impI.enlarge _ (by decide)
  simp only [price,K,t,depth]; omega

theorem eligiblePool (b : Pf Γ (pool w L z) 0) (k : Fin n) :
    Pf Γ (eligible w k L z) 30 := by
  have a := poolDepth w L z
  apply (Order.extra ((HF.Formula.eq z k).imp .bot) b).impI.enlarge _ (by decide)
  simp only [price,K,depth]; omega

theorem toEligible (a : Pf Γ (subsetLaw w A k L H) 0) (z : Fin n) :
    Pf Γ ((HF.Formula.mem z H).imp (eligible w k L z)) 53 := by
  have h := (useSubset a z).left (Mem.cap (candidateDepth ..) (by decide))
  have b : Pf (.mem z H :: Γ) (.mem z H) 0 := get List.mem_cons_self
  have t : Pf (.mem z H :: Γ) (target w A k L z) 27 := ap (Order.extra _ h) b
  apply (t.right (Mem.cap (targetDepth ..) (by decide))).impI.enlarge _ le_rfl
  have s := eligibleDepth w k L z
  simp only [price,K,depth]
  omega

/-- A need only bound the pool, with arbitrary extra members. -/
structure PoolBound (Γ : List (HF.Formula n)) (A k L : Fin n) : Prop where
  root : Pf Γ (.mem k A) 512
  all : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ (w : Site m) (z : Fin m),
      Pf Δ (pool w (f L) z) 0 → Pf Δ (.mem z (f A)) 512

theorem PoolBound.map (a : PoolBound Γ A k L) (i : Force.extend f Γ Δ) :
    PoolBound Δ (f A) (f k) (f L) :=
  ⟨carry i a.root, fun j => a.all (Force.comp i j)⟩

theorem poolBound (eqs : EqEnv Γ) (cover : Covers Γ L D)
    (one : Pf Γ (doubleton k k B) 0) (both : Pf Γ (doubleton D B C) 0)
    (u : Pf Γ (join C A) 0) : PoolBound Γ A k L := by
  have b := eqs.rightMem (pad both (by decide))
  have t := eqs.leftMem (pad both (by decide))
  have l := eqs.leftMem (pad one (by decide))
  refine ⟨pad (joinIntro u b l) (by decide),?_⟩
  intro m Δ f i w z h
  refine pad (openPool (a:=.mem z (f A)) (d:=228) (pad h (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro r Ξ g j U W G a b c _ mem
  have path := cover (Force.comp i j) U W G (g z) (pad a (by decide)) (pad b (by decide))
    (pad c (by decide)) (pad mem (by decide))
  have un : Pf Ξ (join (g (f C)) (g (f A))) 0 := carry (Force.comp i j) u
  exact joinIntro un (carry (Force.comp i j) t) path

theorem hitPool (a : PoolBound Γ A k L) (sep : Pf Γ (subsetLaw w A k L H) 0)
    (z : Fin n) : Pf Γ ((pool w L z).imp (.mem z H)) 539 := by
  let Δ := pool w L z :: Γ
  have h : Pf Δ (pool w L z) 0 := get List.mem_cons_self
  have i : Force.extend id Γ Δ := EqLogic.keep fun _ h => .tail _ h
  have t := fromTarget (Order.extra (pool w L z) sep) (a.all i w z h) (eligiblePool h k)
  apply t.impI.enlarge _ le_rfl
  have b := poolDepth w L z
  simp only [price,K,depth]; omega

theorem realise (eqs : EqEnv Γ) (a : PoolBound Γ A k L) (sep : Pf Γ (subsetLaw w A k L H) 0) :
    Pf Γ (adjoined w L H k) 591 := by
  have root := fromTarget sep a.root (eligibleSelf eqs w k L)
  let Δ := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have sep' : Pf Δ (subsetLaw (w.map Fin.succ) A.succ k.succ L.succ H.succ) 0 := carry i sep
  have desc : Pf Δ (describe (w.map Fin.succ) L.succ H.succ k.succ 0) 563 :=
    (hitPool (a.map i) sep' 0).andI (toEligible sep' 0) (Mem.cap (descDepth ..) (by decide))
  have all : Pf Γ (.all (describe (w.map Fin.succ) L.succ H.succ k.succ 0)) 567 := by
    apply desc.allI.enlarge _ le_rfl
    have b := descDepth (w.map Fin.succ) L.succ H.succ k.succ 0
    simp only [price,K,depth]; omega
  exact root.andI all (Mem.cap (addDepth ..) (by decide))

theorem select (h : Closed Γ Ω) (eqs : EqEnv Γ) (sep : closedAtInput separation ∈ Ω)
    (a : PoolBound Γ A k L) (w : Site n) : Pf Γ (filtered w L k) 651 := by
  refine openOne (e:=603) (separateAt h sep w A k L) ((separateDepth ..).trans (by decide))
    ((filteredDepth ..).trans (by decide)) ?_
  intro Ξ i sub
  exact (realise (eqs.map i) (a.map i) sub).exFresh (Mem.cap (filteredDepth ..) (by decide))

/-- The closed premises use the four elementary equality laws, Pairing,
Union, and a single instance of Separation. -/
structure Sets (Ω : List (HF.Formula 1)) : Prop where
  equality : Order.Equality Ω
  pairing : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω
  union : closedAtInput (PureZFCore.sentence .union) ∈ Ω
  filter : closedAtInput separation ∈ Ω

theorem Sets.env (a : Sets Ω) (h : Closed Γ Ω) : EqEnv Γ :=
  ⟨h _ a.equality.refl,h _ a.equality.symm,h _ a.equality.trans,h _ a.equality.mem⟩

theorem Sets.unions (a : Sets Ω) (h : Closed Γ Ω) : Unions Γ := h _ a.union

theorem Sets.select (a : Sets Ω) (h : Closed Γ Ω) (cover : Covers Γ L D)
    (w : Site n) (k : Fin n) : Pf Γ (filtered w L k) 795 := by
  have r := (filteredDepth w L k).trans (show 99 ≤ 256 by decide)
  refine openOne (e:=747) (makeSet (h _ a.pairing) k k) (of_decide_eq_true rfl) r ?_
  intro Γ₁ i one
  refine openOne (e:=699) (makeSet ((h.map i) _ a.pairing) D.succ 0) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact r) ?_
  intro Γ₂ j two
  have hj := h.map (Force.comp i j)
  refine openOne (e:=651) ((a.unions hj).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename,depth_rename]; exact r) ?_
  intro Γ₃ l u
  let m := Force.comp i (Force.comp j l)
  have hl := h.map m
  have e := a.env hl
  have bound := poolBound (B:=2) (C:=1) (k:=k.succ.succ.succ) (A:=0) e
    (cover.map m) (carry (Force.comp j l) one) (carry l two) u
  rw [Line.rename_comp,Line.rename_comp]
  exact Equation.select hl e a.filter bound (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ))

theorem Sets.filtered (a : Sets Ω) (h : Closed Γ Ω) (w : Site n) (L k : Fin n) :
    Pf Γ (filtered w L k) 941 := by
  refine flatten (d:=795) (a.unions h) L ((filteredDepth ..).trans (by decide)) ?_
  intro m Δ f i D cover
  exact a.select (h.map i) cover (w.map f) (f k)

/-- All three parts of the graph construction, from closed laws alone. -/
theorem Sets.build (sets : Sets Ω) (a : Instances Ω) : Construction Ω := by
  let Γ := withDomain (context Ω) site 2 3
  have i : Force.extend Fin.succ (context Ω) Γ := liftBind
  have j : Force.extend Fin.succ Γ (withFamily (context Ω) site 2 3) := liftBind
  have k := Force.comp i j
  have h := atBase Ω
  have e := sets.env h
  refine ⟨pad (allBounded e (h _ sets.pairing) (sets.unions h) site 2 3)
    (by decide),instances (h.map i) a _ _,?_⟩
  refine adjoinWith (h.map k) (decode (e.map k)) sets.pairing ?_ _ _ _ _ _
  intro m Δ f l w L k'
  exact pad (sets.filtered ((h.map k).map l) w L k') (by decide)

theorem ofSets (sets : Sets Ω) (a : Instances Ω) : EqLaw Ω :=
  ofConstruction (sets.build a)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeEquationSeparation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderCongr
section


/-! # Bidirectional implications in changing contexts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (regularF stepF dep_step)
open private Order.allCongr Order.impCongr from Hub.CodeSetOrderPairs

variable {p' q' : HF.Formula n} {s g f t : Fin n}

namespace Change

def Match (Γ : List (HF.Formula n)) (p q : HF.Formula n) :=
  depth p ≤ 400 → depth q ≤ 400 →
  Pf Γ (p.imp q) (64+12*(depth p + depth q)) ∧
  Pf Γ (q.imp p) (64+12*(depth p + depth q))

theorem same : Match Γ p p := by
  intro h _
  have c : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have b : Pf Γ (p.imp p) 2 := by
    apply c.impI.enlarge _ le_rfl
    simp only [K,price,depth]
    omega
  exact ⟨pad b (by omega),pad b (by omega)⟩

theorem imp (a : Match Γ p p') (b : Match Γ q q') :
    Match Γ (p.imp q) (p'.imp q') := by
  intro h k
  rw [depth] at h k
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  obtain ⟨b₁,b₂⟩ := b (by omega) (by omega)
  simp only [depth]
  constructor
  · apply pad (Order.impCongr a₂ b₁ ?_) (by omega)
    simp only [depth]; omega
  · apply pad (Order.impCongr a₁ b₂ ?_) (by omega)
    simp only [depth]; omega

theorem all {P Q : HF.Formula (n+1)}
    (a : Match (Γ.map (rename Fin.succ)) P Q) : Match Γ (.all P) (.all Q) := by
  intro h k
  rw [depth] at h k
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  simp only [depth]
  constructor
  · apply pad (Order.allCongr a₁ ?_) (by omega)
    simp only [depth]; omega
  · apply pad (Order.allCongr a₂ ?_) (by omega)
    simp only [depth]; omega

theorem and (a : Match Γ p p') (b : Match Γ q q') :
    Match Γ (andF p q) (andF p' q') :=
  imp (imp a (imp b same)) same

theorem existsCase {P Q : HF.Formula (n+1)}
    (a : Match (Γ.map (rename Fin.succ)) P Q) : Match Γ (ex P) (ex Q) :=
  imp (all (imp a same)) same

theorem domain (h : Pf (p :: Γ) (q.imp q') d)
    (r : depth (p.imp q) ≤ 400) (s : depth (p.imp q') ≤ 400) :
    Pf Γ ((p.imp q).imp (p.imp q')) (d+6) := by
  let Δ := p :: p.imp q :: Γ
  have b : Pf Δ (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ (q.imp q') d := h.weaken (by
    intro u m
    rcases List.mem_cons.mp m with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i))
  apply (ap a (ap b (get (d:=0) List.mem_cons_self))).impI.impI.enlarge
  · simp only [K,price,depth] at r s ⊢
    omega
  · omega

theorem given (a : Match (p :: Γ) q q') : Match Γ (p.imp q) (p.imp q') := by
  intro h k
  have t := h
  have u := k
  rw [depth] at t u
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  simp only [depth]
  exact ⟨pad (domain a₁ h k) (by omega),pad (domain a₂ k h) (by omega)⟩

end Change

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderCongr

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderChange
section


/-! # Changing the history of a step using only agreement below it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (regularF stepF dep_step)

variable {p' q' : HF.Formula n} {s g f t : Fin n}

namespace Change

def agrees (g f t : Fin n) : HF.Formula n :=
  let p := tripleF g.succ.succ t.succ.succ 1 0
  let q := tripleF f.succ.succ t.succ.succ 1 0
  .all (.all (andF (p.imp q) (q.imp p)))

def below (g f s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0))

theorem agreesDepth (g f t : Fin n) : depth (agrees g f t) ≤ 66 := by
  have a := GraphKit.Orders.dep_triple g.succ.succ t.succ.succ 1 0
  have b := GraphKit.Orders.dep_triple f.succ.succ t.succ.succ 1 0
  simp only [agrees,depth,depth_and]
  omega

theorem belowDepth (g f s : Fin n) : depth (below g f s) ≤ 68 := by
  have p := agreesDepth g.succ f.succ 0
  simp only [below,depth]
  omega

private theorem lift (a : Pf Γ (agrees g f t) 3) :
    Pf (Γ.map (rename Fin.succ)) (agrees g.succ f.succ t.succ) 3 :=
  a.subst Fin.succ

private theorem specializeTwo {P : HF.Formula (n+2)}
    (a : Pf Γ (.all (.all P)) 3) (x y : Fin n) (h : depth P ≤ 400) :
    Pf Γ (rename (atSlot y) (rename (Fin.cases 0 (Fin.succ ∘ atSlot x)) P)) 7 := by
  have t := a.allE x
  rw [rename] at t
  apply (t.allE y).enlarge _ le_rfl
  simp only [price,depth,depth_rename,K]
  omega

private theorem pairPrice {P Q : HF.Formula n} (h : depth P ≤ 60)
    (k : depth Q ≤ 60) : depth (andF (P.imp Q) (Q.imp P)) ≤ 400 := by
  simp only [depth_and,depth]
  omega

private theorem lookup (a : Pf Γ (agrees g f t) 3) (x y : Fin n) :
    Match Γ (tripleF g t x y) (tripleF f t x y) := by
  intro h k
  let p := tripleF g t x y
  let q := tripleF f t x y
  have b : Pf Γ (andF (p.imp q) (q.imp p)) 7 :=
    specializeTwo a x y (pairPrice (GraphKit.Orders.dep_triple ..) (GraphKit.Orders.dep_triple ..))
  have k' := fits ((pairPrice (P:=p) (Q:=q) (GraphKit.Orders.dep_triple ..)
    (GraphKit.Orders.dep_triple ..)).trans (by decide))
  have le : 31 ≤ 64+12*(depth p + depth q) := Nat.le_trans (by decide : 31 ≤ 64)
    (Nat.le_add_right _ _)
  exact ⟨pad (b.left k') le,
    pad (b.right k') le⟩

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

private theorem fire (a : Pf Γ (agrees g f t) 3) (p r i y : Fin n) :
    Match Γ (Q5Bounds.Choice.SetForcing.Term.fireF g p t r i y)
      (Q5Bounds.Choice.SetForcing.Term.fireF f p t r i y) := by
  apply existsCase
  apply Change.and same
  exact lookup (lift a) r.succ 0

private theorem consistent (a : Pf Γ (agrees g f t) 3) (p q r : Fin n) :
    Match Γ (Term.consistentF g p q t r) (Term.consistentF f p q t r) := by
  have h := lift (lift a)
  have x := fire h p.succ.succ r.succ.succ 1 0
  have y := fire h q.succ.succ r.succ.succ 1 0
  have z := fire (lift h) p.succ.succ.succ r.succ.succ.succ 2 0
  apply Change.all
  apply Change.all
  apply Change.and
  · apply Change.imp x
    apply Change.all
    exact Change.imp z same
  · exact Change.imp y x

private theorem step (a : Pf Γ (below g f s) 0) (x y : Fin n) :
    Match Γ (stepF g s x y) (stepF f s x y) := by
  let Δ := HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)
  have r := fits ((belowDepth g f s).trans (by decide))
  have h : Pf Δ ((HF.Formula.mem 0 s.succ).imp (agrees g.succ f.succ 0)) 2 :=
    extra _ (a.fresh.enlarge (max_le le_rfl r) le_rfl)
  have b := ap h (get (d:=0) List.mem_cons_self)
  have c := consistent (lift b) x.succ.succ y.succ.succ 0
  have d := lookup (lift (lift b)) (Fin.succ 0) 0
  unfold stepF
  apply Change.and same
  apply Change.and same
  apply Change.and same
  apply Change.all
  apply Change.given
  apply Change.imp same
  apply Change.all
  refine Change.imp ?_ c
  apply existsCase
  exact Change.and same d

theorem transfer (a : Pf Γ (below g f s) 0) (x y : Fin n) :
    Pf Γ ((stepF g s x y).imp (stepF f s x y)) 8224 ∧
    Pf Γ ((stepF f s x y).imp (stepF g s x y)) 8224 := by
  have u := dep_step g s x y
  have v := dep_step f s x y
  have h := step a x y (u.trans (by decide)) (v.trans (by decide))
  have c := Nat.add_le_add_left (Nat.mul_le_mul_left 12 (Nat.add_le_add u v)) 64
  exact ⟨pad h.1 c,pad h.2 c⟩

end Change

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderChange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction
section



/-! # Progress of agreement from the two history equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (regularF stepF dep_step dep_triple)

namespace Change
variable {g f t s : Fin n}

private def cell (g b x y : Fin n) :=
  andF ((tripleF g b x y).imp (stepF g b x y)) ((stepF g b x y).imp (tripleF g b x y))

private def row (g b : Fin n) : HF.Formula n :=
  .all (.all (cell g.succ.succ b.succ.succ 1 0))

private theorem cellDepth (g t x y : Fin n) : depth (cell g t x y) ≤ 344 := by
  have a := dep_triple g t x y
  have b := dep_step g t x y
  simp only [cell,depth_and,depth]
  omega

private theorem historyDepth (g s : Fin n) : depth (history g s) ≤ 350 := by
  change depth (HF.Formula.all (.imp (.mem 0 s.succ) (row g.succ 0))) ≤ 350
  have a := cellDepth g.succ.succ.succ (Fin.succ (Fin.succ 0)) 1 0
  simp only [depth,row]
  omega

private theorem pair {p q : HF.Formula n}
    (a : Pf (p :: Γ) q 8226) (b : Pf (q :: Γ) p 8226) (r : depth p ≤ 60) (s : depth q ≤ 60) :
    Pf Γ (andF (p.imp q) (q.imp p)) 8300 := by
  have i : Pf Γ (p.imp q) 8228 := a.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  have j : Pf Γ (q.imp p) 8228 := b.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  exact pad (i.andI j (fits (by simp only [depth_and,depth]; omega))) (by decide)

private theorem point (b : Pf Γ (below g f t) 0)
    (u : Pf Γ (cell g t x y) 7) (v : Pf Γ (cell f t x y) 7) :
    Pf Γ (andF ((tripleF g t x y).imp (tripleF f t x y))
      ((tripleF f t x y).imp (tripleF g t x y))) 8300 := by
  have a := fits ((cellDepth g t x y).trans (by decide))
  have c := fits ((cellDepth f t x y).trans (by decide))
  obtain ⟨h,k⟩ := transfer b x y
  let p := tripleF g t x y
  let q := tripleF f t x y
  have r : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have d : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have pq := ap (extra p (v.right c)) (ap (extra p h) (ap (extra p (u.left a)) r))
  have qp := ap (extra q (u.right a)) (ap (extra q k) (ap (extra q (v.left c)) d))
  exact pair pq qp (dep_triple ..) (dep_triple ..)

private theorem cells (h : Pf Γ (row g t) 3) :
    Pf ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cell g.succ.succ t.succ.succ 1 0) 7 := by
  have e := cellDepth g.succ.succ t.succ.succ 1 0
  apply h.fresh.fresh.enlarge _ le_rfl
  simp only [K,price,depth]
  omega

private theorem compareRow (h : Pf Γ (row g t) 3) (k : Pf Γ (row f t) 3)
    (b : Pf Γ (below g f t) 0) : Pf Γ (agrees g f t) 8308 := by
  have d : Pf ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (below g.succ.succ f.succ.succ t.succ.succ) 0 :=
    (b.subst Fin.succ).subst Fin.succ
  have z := agreesDepth g f t
  apply (point d (cells h) (cells k)).allI.allI.enlarge _ le_rfl
  simp only [agrees,price,K,depth] at z ⊢
  omega

def progressive (g f s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) ((below g.succ f.succ 0).imp (agrees g.succ f.succ 0)))

private theorem prior (a : Pf Γ (history g s) 0) :
    Pf (HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)) (row g.succ 0) 3 := by
  have p := fits ((historyDepth g s).trans (by decide))
  have h : Pf (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 s.succ).imp (row g.succ 0)) 2 :=
    a.fresh.enlarge (max_le le_rfl p) le_rfl
  exact ap (extra _ h) (get (d:=0) List.mem_cons_self)

theorem progress (a : Pf Γ (history g s) 0) (c : Pf Γ (history f s) 0) :
    Pf Γ (progressive g f s) 8316 := by
  let p := below g.succ f.succ 0
  have b : Pf (p :: HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)) p 0 :=
    get List.mem_cons_self
  have h := compareRow (extra p (prior a)) (extra p (prior c)) b
  have q := agreesDepth g.succ f.succ 0
  have r : depth p ≤ 68 := belowDepth ..
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

/-- Bounded membership induction on the regular stage, for the formula
stating that the two graphs have identical triples at a given level. -/
def Induction (Ω : List (HF.Formula 1)) :=
  Pf (base 5 Ω) ((regularF 0).imp ((progressive 1 2 0).imp (below 1 2 0))) (2^224)

private theorem useAgree (h : Pf Γ (below g f s) (2^224+2))
    (i : Pf Γ (stepF f s x y) 0) : Pf Γ (stepF g s x y) (2^224+3) := by
  have d : Pf (below g f s :: Γ) (below g f s) 0 := get List.mem_cons_self
  have c := ap (transfer d x y).2 (extra _ i)
  have z := belowDepth g f s
  have w := dep_step g s x y
  apply (h.cut c).enlarge _ (by decide)
  simp only [price,K,depth]
  omega

private theorem viaInduction {A : HF.Formula n} (α : depth A ≤ 200)
    (r : Pf Γ (A.imp ((progressive g f s).imp (below g f s))) (2^224))
    (x y : Fin n) :
    Pf Γ (A.imp ((history g s).imp ((history f s).imp
      ((stepF f s x y).imp (stepF g s x y))))) (2^225) := by
  let D := stepF f s x y
  let C := history f s
  let B := history g s
  let Δ := D :: C :: B :: A :: Γ
  have j : Pf Δ A 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have b : Pf Δ B 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have c : Pf Δ C 0 := get (.tail _ List.mem_cons_self)
  have d : Pf Δ D 0 := get List.mem_cons_self
  have e := ap (extra D (extra C (extra B (extra A r)))) j
  have m := useAgree (ap e (progress b c)) d
  have β : depth B ≤ 350 := historyDepth ..
  have γ : depth C ≤ 350 := historyDepth ..
  have δ : depth D ≤ 340 := dep_step ..
  have ε := dep_step g s x y
  apply m.impI.impI.impI.impI.enlarge _ (by decide)
  simp only [price,K,depth]
  omega

theorem changeHistory (r : Induction Ω) :
    Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((history 2 0).imp
      ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225) :=
  viaInduction (s:=0) (g:=1) (f:=2) (by unfold regularF; rw [depth_rename]; exact regularDepth) r 3 4

end Change

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open GraphKit.Orders (regularF regular)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
namespace Change
variable {s t g f : Fin n}

/-- The only free parameters are the stage and the two graphs. -/
def condition : HF.Formula 4 :=
  .imp (.mem 0 1) (agrees 2 3 0)

theorem conditionDepth : depth condition ≤ 67 := by
  have b := agreesDepth (2 : Fin 4) 3 0
  rw [condition,depth,depth]
  omega

def law : HF.Formula 0 := close (inductionF condition)

private def previous (g f s t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 t.succ) (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0)))

private def ordinary (g f s : Fin n) : HF.Formula n :=
  .all (.imp (previous g.succ f.succ s.succ 0)
    (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0)))

private theorem progressDepth (g f s : Fin n) :
    depth (progressive g f s) ≤ 72 := by
  have b := agreesDepth g.succ f.succ 0
  have a := belowDepth g.succ f.succ 0
  simp only [progressive,depth]
  omega

private theorem prevDepth (g f s t : Fin n) :
    depth (previous g f s t) ≤ 70 := by
  have b := agreesDepth g.succ f.succ 0
  simp only [previous,depth]
  omega

private theorem project {a b : HF.Formula m} {σ : Fin m → Fin n}
    (h : Pf Γ (rename σ (andF a b)) d) (k : depth (andF a b) ≤ 200) :
    Pf Γ (rename σ a) (d+24) ∧ depth a ≤ 200 := by
  have r := fits ((depth_rename σ (andF a b)).le.trans (k.trans (by decide)))
  rw [Line.rename_and] at r h
  exact ⟨h.left r,by rw [depth_and] at k; omega⟩

private theorem transitiveAt (u : Pf Γ (regularF s) 0) :
    Pf Γ (transitiveFormula s) 48 := by
  obtain ⟨v,r⟩ := project u regularDepth
  exact (project v r).1

private theorem child (h : Pf Γ (.all (.imp (.mem 0 t.succ) (.mem 0 s.succ))) 51)
    (k : Pf Γ (previous g f s t) 0) : Pf Γ (below g f t) 61 := by
  let p := HF.Formula.mem 0 t.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  have u : Pf Δ p 0 := get List.mem_cons_self
  have b : Pf Δ (.mem 0 s.succ) 54 :=
    ap (extra p (h.fresh.enlarge (of_decide_eq_true rfl) le_rfl)) u
  have r := fits ((prevDepth g f s t).trans (by decide))
  have c := ap (ap (extra p (k.fresh.enlarge (max_le le_rfl r) le_rfl)) u) b
  have a := agreesDepth g.succ f.succ 0
  apply c.impI.allI.enlarge _ le_rfl
  simp only [price,depth,K,p]
  omega

private theorem liftProgress (u : Pf Γ (transitiveFormula s) 48) (v : Pf Γ (progressive g f s) 0) :
    Pf Γ (ordinary g f s) 70 := by
  let i := previous g.succ f.succ s.succ 0
  let p := HF.Formula.mem 0 s.succ
  let Δ := p :: i :: Γ.map (rename Fin.succ)
  have s₀ : Pf Δ p 0 := get List.mem_cons_self
  have ih : Pf Δ i 0 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ (.all (.imp (.mem 0 1) (.mem 0 s.succ.succ))) 51 :=
    ap (extra p (extra i (u.fresh.enlarge (of_decide_eq_true rfl) le_rfl))) s₀
  have b := child (g:=g.succ) (f:=f.succ) (s:=s.succ) (t:=0) a ih
  have r := fits ((progressDepth g f s).trans (by decide))
  have h := ap (ap (extra p (extra i (v.fresh.enlarge (max_le le_rfl r) le_rfl))) s₀) b
  have small : depth i ≤ 70 := prevDepth ..
  have z := agreesDepth g.succ f.succ 0
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,p,depth]
  omega

private theorem reopen (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinary 1 2 0).imp (below 1 2 0)) 6 := by
  have u : rename (fun _ => Fin.last 5) (closedAtInput law) ∈ base 5 Ω :=
    List.mem_map_of_mem a
  rw [closedAtInput,Line.rename_comp,show ((fun _ : Fin 1 => Fin.last 5) ∘
      (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 from funext fun i => i.elim0] at u
  have r : depth (inductionF condition) + 3 ≤ 2^252 + 32 := by
    rw [depth_induction]
    have t := conditionDepth
    omega
  exact reopenAt (p:=inductionF condition) (three 0 1 2) r u

private theorem discharge {a : HF.Formula n} (r : depth a ≤ 200)
    (tr : ∀ {Δ : List (HF.Formula n)}, Pf Δ a 0 → Pf Δ (transitiveFormula s) 48)
    (h : Pf Γ ((ordinary g f s).imp (below g f s)) 6) :
    Pf Γ (a.imp ((progressive g f s).imp (below g f s))) 75 := by
  let b := progressive g f s
  have v : Pf (b :: a :: Γ) a 0 := get (.tail _ List.mem_cons_self)
  have w : Pf (b :: a :: Γ) b 0 := get List.mem_cons_self
  have j := ap (extra b (extra a h)) (liftProgress (tr v) w)
  have t : depth b ≤ 72 := progressDepth ..
  have z := belowDepth g f s
  apply j.impI.impI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

theorem ofOrdinary (a : closedAtInput law ∈ Ω) : Induction Ω :=
  pad (discharge (by unfold regularF; rw [depth_rename]; exact regularDepth)
    transitiveAt (reopen a)) (by decide)

/-- The history at an intermediate stage only uses transitivity.
No regularity of that stage is needed. -/
theorem agreeOrdinal (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinalFormula 0).imp ((history 1 0).imp
      ((history 2 0).imp (below 1 2 0)))) (2^224) := by
  let A := ordinalFormula (0 : Fin 6)
  let B := history (1 : Fin 6) 0
  let C := history (2 : Fin 6) 0
  let Δ := C :: B :: A :: base 5 Ω
  have z : Pf (base 5 Ω) (A.imp ((progressive 1 2 0).imp (below 1 2 0))) 75 :=
    discharge (of_decide_eq_true rfl)
      (fun h => pad (h.left (of_decide_eq_true rfl)) (by decide)) (reopen a)
  have i : Pf Δ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have j : Pf Δ B 0 := get (.tail _ List.mem_cons_self)
  have k : Pf Δ C 0 := get List.mem_cons_self
  have p := ap (ap (extra C (extra B (extra A z))) i) (progress j k)
  have s : depth A ≤ 200 := of_decide_eq_true rfl
  have t : depth B ≤ 350 := historyDepth ..
  have u : depth C ≤ 350 := historyDepth ..
  have v := belowDepth (1 : Fin 6) 2 0
  apply p.impI.impI.impI.enlarge _ (by decide)
  simp only [price,K,depth]; omega

theorem changeOrdinal (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinalFormula 0).imp ((history 1 0).imp ((history 2 0).imp
      ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225) := by
  refine viaInduction (s:=0) (g:=1) (f:=2) (of_decide_eq_true rfl) ?_ 3 4
  exact pad (discharge (of_decide_eq_true rfl)
    (fun h => pad (h.left (of_decide_eq_true rfl)) (by decide)) (reopen a)) (by decide)

end Change

/-- Composition for three comparisons read from the same regular-stage history. -/
def StepComposition (Ω : List (HF.Formula 1)) :=
  Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((stepF 1 0 2 3).imp
    ((stepF 1 0 3 3).imp ((stepF 1 0 3 4).imp (stepF 1 0 2 4)))))) (2^225)

theorem fromOrdinary (a : closedAtInput Change.law ∈ Ω) (c : StepComposition Ω) :
    Steps Ω := ⟨Change.changeHistory (Change.ofOrdinary a),c⟩

end Q5Bounds.Frontend.SetProof.Order
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction
