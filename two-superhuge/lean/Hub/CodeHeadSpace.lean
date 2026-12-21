import Hub.CodeSiteSelectorStageAssignment
import Hub.ForcingHierarchyTable
import Hub.CodeSiteRankPowerComparison
import Hub.ForcingGraphFirstFrame
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
import Hub.CodeRecognizePacket
import Hub.CodeDecideChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadSpace
section



/-! # One ground set of potential tags for all names of subsets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open Atoms.Equation (bounded bounds domainDepth boundedDepth Unions join joinIntro openOne)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  Hierarchy.FirstHead.pairMem from Hub.ForcingHierarchyTable
open DecoderArithmetic.Values (closedMap)

variable {T M L A : Fin n}

private theorem child (t : Pf Γ (bounded w B u) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s x u) 512) : Pf Γ (.mem x B) 513 := by
  have a := boundedDepth w B u
  have h : Pf Γ ((Atoms.EqLogic.active w s x u).imp (.mem x B)) 28 := by
    apply ((t.allE s).allE x).enlarge _ le_rfl
    simp only [Atoms.Equation.bounded,K,price,depth,depth_rename,rename] at a ⊢
    omega
  exact pad (ap h act) (by decide)

private theorem build (E : Order.EqEnv Γ)
    (bd : Pf Γ (bounded w B u) 24) (pt : Pf Γ (pow w.carrier T) 0)
    (mix : Pf Γ (doubleton B T M) 0) (l : Pf Γ (join M L) 0)
    (pa : Pf Γ (pow L A) 0) (ph : Pf Γ (pow A H) 0) : Space Γ w u H := by
  intro m Δ f i x s c r vs act tag ord
  have E' := E.map i
  have xB := child (B:=f B) (carry i bd) act
  have ct := Hierarchy.FirstHead.doubleMem (A:=f w.carrier) (B:=f T) E'
    (carry i pt) (pad tag (by decide)) vs vs
  have t : Pf Δ (doubleton (f B) (f T) (f M)) 48 := pad (carry i mix) (by decide)
  have xL := joinIntro (T:=f L) (carry i l) (E'.leftMem t) xB
  have cL := joinIntro (T:=f L) (carry i l) (E'.rightMem t) ct
  exact pad (Hierarchy.FirstHead.pairMem (L:=f L) (A:=f A) (B:=f H) E'
    (carry i pa) (carry i ph) ⟨pad ord (by decide),of_decide_eq_true rfl⟩
    (pad xL (by decide : _ ≤ 600)) (pad cL (by decide))) (by decide)

/-- First bound the activated children, then take two powers of the union
of this bound and the power set of the forcing carrier. -/
theorem withSpace (w : Site n) (u : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Space Δ (w.map f) (f u) H → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+288) := by
  refine pad (openOne (e:=max 2 d+240) (Atoms.Equation.allBounded E pair un w u u)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i both
  have bd := both.left (Atoms.Mem.cap (Atoms.Equation.boundsDepth ..) (by decide))
  refine pad (openOne (q:=.bot) (e:=max 2 d+192)
    (Hierarchy.FirstHead.makePower (closedMap i pwr) w.carrier.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j pt
  have ij := comp i j
  refine pad (openOne (q:=.bot) (e:=max 2 d+144)
    (Atoms.Equation.makeSet (Graph.carryPair ij pair) 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k mix
  have ijk := comp ij k
  refine pad (openOne (q:=.bot) (e:=max 2 d+96) ((un.map ijk).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ a l
  have g := comp ijk a
  refine pad (openOne (q:=.bot) (e:=max 2 d+48) (Hierarchy.FirstHead.makePower (closedMap g pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Φ b pa
  refine pad (openOne (q:=.bot) (e:=d) (Hierarchy.FirstHead.makePower (closedMap (comp g b) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ c ph
  have bc := comp b c
  have abc := comp a bc
  have kabc := comp k abc
  have full := comp (comp g b) c
  exact go full 0 (build (w:=w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) (u:=u.succ.succ.succ.succ.succ.succ) (H:=0) (B:=5) (T:=4) (M:=3) (L:=2) (A:=1) (E.map full)
    (carry (comp j kabc) bd) (carry kabc pt) (carry abc mix) (carry bc l) (carry c pa) ph)

end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadSpace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadDC
section




/-! # Dependent choice at one head and its witnessed solution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

/-- The witness and its law arrive together at one refinement. -/
theorem openEx {a : HF.Formula (k+1)}
    (o : Force.Preorder Γ w) (hp : Pf Γ (Force.valid w p) 512)
    (sz : depth (ex a) ≤ 140) (yes : Pf Γ (F p w.carrier w.order σ (ex a)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (F q (f w.carrier) (f w.order) (Fin.cases y (f ∘ σ)) a) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 19) := by
  have denied : Pf Γ (F p w.carrier w.order σ (.all (.imp a .bot))) (e+10+4) := by
    apply introEvery (by simp only [depth_ex,depth] at sz ⊢; omega)
    intro m Δ f i y
    apply introAt _ (by simp only [depth_ex,depth] at sz ⊢; omega)
    intro b Ξ g j q vq qp ay
    have eq : g ∘ (Fin.cases y (f ∘ σ)) = Fin.cases (g y) ((g ∘ f) ∘ σ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [eq] at ay
    exact go (comp i j) q (g y) vq qp ay
  change Pf Γ (F p w.carrier w.order σ (.imp (.all (.imp a .bot)) .bot)) d at yes
  change depth (.imp (.all (.imp a .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes hp (ap (o.refl p) hp) denied) (by omega)

def runLaw : HF.Formula 4 :=
  let ext : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  andF (seqFormula 0 3 2) (.all (.imp (.mem 0 4) (ex (ex
    (andF (seqFormula 1 2 5) (andF ext (andF (entry 3 2 0) (entry 4 1 0))))))))

def Run (w : Site n) (q κ X R u : Fin n) :=
  F q w.carrier w.order (Fin.cases u (three R X κ)) runLaw

theorem applyDC (o : Force.Preorder Γ w) (hq : Pf Γ (Force.valid w q) 512)
    (dc : Pf Γ (dcAt w.carrier w.order q x) d)
    (ax : Pf Γ (F q w.carrier w.order (three z y x) nonemptyF) e)
    (ar : Pf Γ (F q w.carrier w.order (three z y x) Q5Bounds.Choice.total) l) :
    Pf Γ (F q w.carrier w.order (three z y x) solution)
      (max (max d (2^239)) (max e l)+14) := by
  have t := everyAt (by decide +kernel) (show Pf Γ (F q w.carrier w.order
    (fun _ => x) dcFormula) (d) from dc) y
  have left : Pf Γ (F q w.carrier w.order (three z y x) instanceF) (d+4) := by
    have e : Fin.cases z (Fin.cases y (fun _ : Fin 1 => x)) = three z y x :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have t' := everyAt (by decide +kernel) t z
    rw [e] at t'
    exact t'

  unfold instanceF at left
  have qq := ap (o.refl q) hq
  have a := applyAt (by decide +kernel) left hq qq ax
  exact pad (applyAt (by decide +kernel) a hq qq ar) (by omega)

theorem withRun (o : Force.Preorder Γ w) (hp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) d)
    (x : Pf Γ (F p w.carrier w.order (three R X κ) nonemptyF) e)
    (r : Pf Γ (F p w.carrier w.order (three R X κ) Q5Bounds.Choice.total) l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (Run (w.map f) q (f κ) (f X) (f R) y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d (2^239)) (max (max e l) l') + 33) := by
  refine pad (openEx (a:=runLaw) (e:=l') (σ:=three R X κ) o hp (by decide +kernel)
    (applyDC o hp dc x r) ?_) (by omega)
  intro m Δ f i q y vq qp law
  rw [SetArithmetic.three_map] at law
  exact go i q y vq qp law

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadDC

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadNormalize
section



/-! # Bounded representatives at the original head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open GraphCollect.Assemble.Gap.Early.Index.DC.First
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

/-- Translate the unrestricted universal of the forced subset formula
to the child test used by the equality law. -/
theorem asInclusion (A : Foundation.Data Γ w)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d) :
    Pf Γ (included w p y u) (max (d+2) (2^244+24) + 5 + 14) := by
  refine includeVia ?_
  intro m Δ f i t x vt tp act
  unfold sub at inc
  have a := everyAt (by decide +kernel) (carryAt i inc) x
  have b := childMember (A.map i) vt act
  exact pad (applyAt (by decide +kernel) a vt tp b) (by unfold Force.T; omega)

theorem Sheet.atHead (h : Sheet Γ w p y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d) :
    Pf Γ (eqAt w p y z) (max d (2^247+2^246) + 27) := by
  have i := Force.addContext Γ (included w p y u)
  have a := (h.map i).equal (E.map i) (O.map i) (A.map i) (Graph.carryPair i pair)
    (R.map i) (carryValid i vp) (get List.mem_cons_self)
  apply ((asInclusion A inc).cut a).enlarge _ (by omega)
  have u := Atoms.EqLogic.inclDepth w p y u
  have v := Atoms.EqLogic.eqDepth (w.map id) p y z
  simp only [price,depth,K,id]
  omega

/-- Normalisation retains the actual head p. Supply H once using withSpace,
then reuse it for any number of independent names y and refinements. -/
theorem normalize {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f y) (f u) (f H) z →
        Pf Δ (sub z (f H)) 512 →
        Pf Δ (eqAt (w.map f) (f p) (f y) z) (max d (2^247+2^246)+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) := by
  refine BoundedName.withTable ready paid (args w p y u) H ?_
  intro m Δ f i z table
  have e : f ∘ args w p y u = args (w.map f) (f p) (f y) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [e] at table
  have h : Sheet Δ (w.map f) (f p) (f y) (f u) (f H) z := ⟨table⟩
  have l := carryAt i inc
  rw [SetArithmetic.two_map] at l
  exact go i z h table.subset (h.atHead (E.map i) (O.map i) (A.map i)
    (Graph.carryPair i pair) (R.map i) (carryValid i vp) l)

/-- Every row, not just every activated child, has a check-name
first component and a singleton label below the original head. -/
theorem Sheet.readTag (h : Sheet Γ w p y u H z) (E : Order.EqEnv Γ)
    (ck : Pf Γ (checkAt u B) 0) (mem : Pf Γ (.mem r z) 24)
    (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a x c s, Pf Δ (.mem a (f B)) 24 → Pf Δ (checkAt x a) 24 →
        Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
        Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (edge (w.map f) s (f p)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max 1360 d + 560) := by
  refine read (d:=max 1360 d+48) (h.selected mem) (Order.room sz) ?_
  intro m Δ f i x c s ord tag vs sp act _
  refine readCheck (w:=w.map f) (p:=s) (y:=x) (z:=f u) (B:=f B)
    (E.map i) (carry i ck) (pad act (by decide))
    (Order.room (by rw [depth_rename]; exact sz)) ?_
  intro k Ξ g j a ab ca
  rw [Line.rename_comp]
  exact go (comp i j) a (g x) (g c) (g s) ab ca (carry j ord) (carry j tag)
    (carryValid j vs) (carryEdge j sp)

end Normal
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadNormalize

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadBounds
section


/-! # One ground set of representatives for every history on a product

For a ground index set I and value set X, choose a set B containing
every ordered pair from I × X. Its check V supplies a check for each
such pair. The space of tags for V is H. Every normalized graph then
belongs to the same power set A of H, independently of the condition
and of the input name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt)
open Atoms.EqLogic (eqAt)
open Atoms.Equation (Unions join joinIntro openOne)
open Order.Compose (sub Hit)
open Decide (carryCheck)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.pairMem
  from Hub.ForcingHierarchyTable
open DecoderArithmetic.Values (closedMap)
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {p I X B V H A i x a r y z : Fin n}

/-- Containment suffices. No separation for exact Cartesian products
is needed to bound a graph. -/
def ProductBound (Γ : List (HF.Formula n)) (I X B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i x r, Pf Δ (.mem i (f I)) 24 → Pf Δ (.mem x (f X)) 24 →
    Pf Δ (ordered i x r) 24 → Pf Δ (.mem r (f B)) 512

theorem ProductBound.map (h : ProductBound Γ I X B) (j : Force.extend f Γ Δ) :
    ProductBound Δ (f I) (f X) (f B) := fun k => h (comp j k)

private theorem product {M L D : Fin n} (E : Order.EqEnv Γ)
    (m : Pf Γ (doubleton I X M) 0) (l : Pf Γ (join M L) 0)
    (d₁ : Pf Γ (pow L D) 0) (d₂ : Pf Γ (pow D B) 0) :
    ProductBound Γ I X B := by
  intro k Ξ g j i x r hi hx o
  have E' := E.map j
  have t : Pf Ξ (doubleton (g I) (g X) (g M)) 48 := pad (carry j m) (by decide)
  have iL := joinIntro (T:=g L) (carry j l) (E'.leftMem t) hi
  have xL := joinIntro (T:=g L) (carry j l) (E'.rightMem t) hx
  exact pad (Hierarchy.FirstHead.pairMem (L:=g L) (A:=g D) (B:=g B)
    E' (carry j d₁) (carry j d₂) ⟨o,of_decide_eq_true rfl⟩ iL xL) (by decide)

theorem withProduct (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B, ProductBound Δ (f I) (f X) B → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d + 192) := by
  refine pad (openOne (e:=max 2 d+144) (Atoms.Equation.makeSet pair I X)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j m
  refine pad (openOne (q:=.bot) (e:=max 2 d+96) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ k l
  refine pad (openOne (q:=.bot) (e:=max 2 d+48)
    (Hierarchy.FirstHead.makePower (closedMap (comp j k) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ b d₁
  refine pad (openOne (q:=.bot) (e:=d)
    (Hierarchy.FirstHead.makePower (closedMap (comp (comp j k) b) pwr) 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Φ c d₂
  have full := comp (comp j k) (comp b c)
  exact go full 0 (product (I:=I.succ.succ.succ.succ) (X:=X.succ.succ.succ.succ)
    (B:=0) (M:=3) (L:=2) (D:=1) (E.map full)
    (carry (comp k (comp b c)) m) (carry (comp b c) l) (carry c d₁) d₂)

structure Bounds (Γ : List (HF.Formula n)) (w : Site n) (I X B V H A : Fin n) : Prop where
  pairs : ProductBound Γ I X B
  checked : Pf Γ (checkAt V B) 0
  tags : Space Γ w V H
  sets : Pf Γ (pow H A) 0

theorem Bounds.map (h : Bounds Γ w I X B V H A) (j : Force.extend f Γ Δ) :
    Bounds Δ (w.map f) (f I) (f X) (f B) (f V) (f H) (f A) :=
  ⟨ProductBound.map h.pairs j, carryCheck j h.checked, Space.map h.tags j, carry j h.sets⟩

theorem withBounds (w : Site n) (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (checks : Checks Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B V H A, Bounds Δ (w.map f) (f I) (f X) B V H A → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+576) := by
  refine pad (withProduct (d:=max 626 d+384) I X E pair un pwr ?_) (by omega)
  intro m Δ f j B dom
  refine pad (withCheck (Q:=.bot) (d:=max 626 d+336) (checks.map j) B
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Θ g k V ck
  have jk := comp j k
  refine pad (withSpace (d:=max 2 d+48) (w.map (g ∘ f)) V (E.map jk)
    (Decide.Graph.carryPair jk pair) (un.map jk) (closedMap jk pwr) ?_) (by omega)
  intro o Ξ t b H tags
  have jkb := comp jk b
  refine pad (openOne (q:=.bot) (e:=d)
    (Hierarchy.FirstHead.makePower (closedMap jkb pwr) H)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ c pw
  exact go (comp jkb c) (t (g B)).succ (t V).succ H.succ 0
    ⟨ProductBound.map (ProductBound.map (ProductBound.map dom k) b) c,
      carryCheck c (carryCheck b ck), Space.map tags c, pw⟩

theorem Bounds.member (h : Bounds Γ w I X B V H A) (hz : Pf Γ (sub z H) d) :
    Pf Γ (.mem z A) (max 26 d+1) := by
  have t : Hit Γ (Order.Compose.iffF (.mem z A) (sub z H)) 2 :=
    (Hit.mk h.sets (of_decide_eq_true rfl)).atSlot z
  exact pad (ap t.right.pf hz) (by omega)

/-- A graph contained in V at the current head has a ground code in A.
The same bound can be reused after any extension via Bounds.map. -/
theorem Bounds.normalize (h : Bounds Γ w I X B V H A)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (D : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y V) (sub 0 1)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f y) (f V) (f H) z →
        Pf Δ (.mem z (f A)) 513 →
        Pf Δ (eqAt (w.map f) (f p) (f y) z) (max d (2^247+2^246)+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) := by
  refine Normal.normalize ready paid E O D pair h.tags vp inc ?_
  intro m Δ f j z sheet subz eqz
  exact go j z sheet ((h.map j).member subz) eqz

/-- Open the parent's check graph to obtain the actual child at a
specified pair. Its empty tag activates it at any condition. -/
theorem Bounds.withPair (h : Bounds Γ w I X B V H A) (p : Fin n)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (hi : Pf Γ (.mem i I) 24) (hx : Pf Γ (.mem x X) 24)
    (o : Pf Γ (ordered i x r) 24) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (checkAt a (f r)) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) (f p) a (f V)) 683 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 550 d + 96) := by
  have rB := h.pairs (Force.sameContext Γ) i x r hi hx o
  refine Decide.Graph.withContribution (pad h.checked (by decide)) rB room ?_
  intro m Δ f j a c u
  have z : Pf Δ (ex (empty 0)) 512 := carry j zero
  refine go j a c (Decide.Graph.fromTags (d:=515) (w.map f) (f p) a (f V)
    (Decide.Graph.carryPair j pair) z ?_)
  intro l Θ g k t tag
  exact Decide.Graph.actTag (u:=g a) (z:=g (f V)) (carry k u) tag

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionSpace
section


/-! # Bounding two layers of empty-tag doubletons and an outer condition tag -/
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

/-- Plug two membership proofs of arbitrary heights into the product test. -/
private theorem productAt (a : ProductBound Γ S L D)
    (i : Pf Γ (.mem b S) d) (j : Pf Γ (.mem c L) e)
    (o : Pf Γ (op b c r) 0) : Pf Γ (.mem r D) (d+e+512) := by
  let p := HF.Formula.mem b S
  let q := HF.Formula.mem c L
  have h := comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have v := a h b c r (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (Order.extra _ (Order.extra _ o)) (by decide))
  exact pad ((v.inlineProof (Order.extra _ j)).inlineProof i) (by omega)

/-- S is the space of possible children. D contains empty-tag doubletons
of those children, uniformly in the subsequent ground context. -/
def Layer (Γ : List (HF.Formula n)) (ε S D : Fin n) : Prop :=
  ∀ {m k} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y r t z, Pf Δ (.mem x (f S)) k → Pf Δ (.mem y (f S)) k →
      Pf Δ (op x (f ε) r) 0 → Pf Δ (op y (f ε) t) 0 →
      Pf Δ (doubleton r t z) 0 → Pf Δ (.mem z (f D)) (k+1024)

theorem Layer.map (a : Layer Γ ε S D) (i : Force.extend f Γ Δ) :
    Layer Δ (f ε) (f S) (f D) := fun j => a (comp i j)

private theorem withLayer (S : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (seed : Pf Γ (.mem ε L) 128)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Layer Δ (f ε) (f S) D → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d + 240) := by
  refine pad (withProduct (d:=max 2 d+48) S L E pair un pwr ?_) (by omega)
  intro m Δ f i labels a
  refine openOne (q:=.bot) (e:=d) (Hierarchy.FirstHead.makePower (closedMap i pwr) labels)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j h
  refine go (comp i j) 0 ?_
  intro k l Ξ g r x y u v z ix iy left right out
  have e := comp j r
  have t := carry (comp i e) seed
  have l₁ := productAt (ProductBound.map a e) ix t left
  have l₂ := productAt (ProductBound.map a e) iy t right
  exact pad (Hierarchy.FirstHead.doubleMem (A:=g labels.succ) (B:=g 0)
    (E.map (comp i e)) (carry r h) (pad out (by decide)) l₁ l₂) (by omega)

structure Carrier (Γ : List (HF.Formula n)) (w : Site n) (ε S H : Fin n) : Prop where
  blank : Pf Γ (empty ε) 0
  levels : ∃ D M T, Layer Γ ε S D ∧ Layer Γ ε D M ∧
    Pf Γ (pow w.carrier T) 0 ∧ ProductBound Γ M T H

theorem Carrier.map (h : Carrier Γ w ε S H) (i : Force.extend f Γ Δ) :
    Carrier Δ (w.map f) (f ε) (f S) (f H) := by
  obtain ⟨D,M,T,u,v,p,z⟩ := h.levels
  exact ⟨carry i h.blank,f D,f M,f T,Layer.map u i,Layer.map v i,carry i p,
    ProductBound.map z i⟩

/-- The final bound H is chosen before the history, output and condition
which will be used to pay for the transition. -/
theorem withCarrier (w : Site n) (S : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (blank : Pf Γ (empty ε) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Carrier Δ (w.map f) (f ε) (f S) H → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d+768) := by
  let j := max 4 d
  refine pad (openOne (q:=.bot) (e:=j+720) (Atoms.Equation.makeSet pair ε ε)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold j; omega)
  intro Δ i e
  have seed : Pf Δ (.mem ε.succ 0) 128 :=
    pad ((E.map i).leftMem (pad e (by decide))) (by decide)
  refine pad (withLayer (d:=j+480) S.succ (E.map i) (carryPair i pair)
    (un.map i) (closedMap i pwr) seed ?_) (by unfold j; omega)
  intro k Θ f a D l
  have u := comp i a
  refine pad (withLayer (d:=j+240) D (E.map u) (carryPair u pair)
    (un.map u) (closedMap u pwr) (carry a seed) ?_) (by unfold j; omega)
  intro b Φ g s M h
  have us := comp u s
  refine pad (openOne (q:=.bot) (e:=j+192)
    (Hierarchy.FirstHead.makePower (closedMap us pwr) (g (f w.carrier.succ)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold j; omega)
  intro Ξ v p
  have all := comp us v
  refine pad (withProduct (d:=d) M.succ 0 (E.map all) (carryPair all pair)
    (un.map all) (closedMap all pwr) ?_) (by unfold j; omega)
  intro u Λ t z H tr
  have full := comp all z
  exact go full H ⟨carry full blank,t (g D).succ,t M.succ,t 0,
    Layer.map l (comp s (comp v z)),Layer.map h (comp v z),carry z p,tr⟩

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionSpace

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadStep
section



/-! # A dependent choice step at a refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open private lower from Hub.CodeSiteBuildRows
open Source.Forcing Source.Forcing.Realize Q5Bounds.Choice.SetForcing
open Hierarchy.FirstHead (renameAtomic success)

theorem atHead (h : Pf Γ (rename (three w.carrier w.order κ) allForceDC) d)
    (hp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (dcAt w.carrier w.order p κ) (max (d+2) 512+1) := by
  have g : depth (rename (three w.carrier w.order κ) allForceDC) ≤ 500 :=
    (depth_rename ..).le.trans (by
      have u := Hierarchy.FirstHead.successDepth
      rwa [success,depth_rename] at u)
  rw [allForceDC,rename] at h g
  have t := (h.allE p).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (g.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,renameAtomic,renameAtomic] at t
  have z : atSlot p ∘ Fin.cases 0 (Fin.succ ∘ three w.carrier w.order κ) ∘ Atomic.slots =
      (fun _ : Fin 1 => κ) := funext (Fin.cases rfl fun i => i.elim0)
  rw [z] at t
  exact ap t hp

abbrev History (w : Site n) (p i X s : Fin n) :=
  F p w.carrier w.order (three s i X) (seqFormula 0 1 2)

abbrev Link (w : Site n) (p R s y : Fin n) :=
  F p w.carrier w.order (three R s y) (entry 0 1 2)

theorem answer (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (hp : Pf Γ (Force.valid w p) 512) {σ : Fin 6 → Fin n}
    (hx : Pf Γ (memAt w p (σ 0) (σ 4)) d)
    (he : Pf Γ (Link w p (σ 3) (σ 1) (σ 0)) e) :
    Pf Γ (F p w.carrier w.order σ (andF (.mem 0 4) (entry 3 1 0)))
      (max (max d e) (2^245)+2000+10) := by
  apply introAt _ (by decide +kernel)
  intro m Δ f i q hq qp no
  have v := pad hq (by decide : 0 ≤ 512)
  have j := carryValid i hp
  have a := lower (A.map i) j v qp (carryMem i hx)
  have b := descend (a:=entry (0 : Fin 3) 1 2) (o.map i) .arrow (by decide +kernel) j v (pad qp (by decide)) (carryAt i he)
  have qq := ap ((o.map i).refl q) hq
  have k := applyAt (by decide +kernel) no hq qq a
  exact pad (applyAt (by decide +kernel) k hq qq b) (by
    have cost : depth (entry (0 : Fin 3) 1 2) ≤ 140 := by decide +kernel
    unfold Force.T
    omega)

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTotal
section



/-! # Forcing the whole history step -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
/-- A history need not have a ground representative when the rule starts.
The length bound, history and the challenge may arrive at distinct conditions. -/
def Steps (Γ : List (HF.Formula n)) (w : Site n) (p κ X R : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s q r t, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (memAt (w.map f) q i (f κ)) 0 →
      Pf Δ (Force.valid (w.map f) r) 0 → Pf Δ (edge (w.map f) r q) 0 →
      Pf Δ (History (w.map f) r i (f X) s) 0 →
      Pf Δ (Force.valid (w.map f) t) 0 → Pf Δ (edge (w.map f) t r) 0 →
      (∀ {b} {Ξ : List (HF.Formula b)} {g : Fin m → Fin b}, Force.extend g Δ Ξ →
        ∀ v y, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) v (g t)) (2^239) →
        Pf Ξ (memAt (w.map (g ∘ f)) v y (g (f X))) d →
        Pf Ξ (Link (w.map (g ∘ f)) v (g (f R)) (g s) y) d →
        Pf Ξ .bot (max d (2^245)+2048)) →
      Pf Δ .bot (max d (2^245)+4096)

def bothF : HF.Formula 6 := andF (.mem 0 4) (entry 3 1 0)

theorem conflict (A : Foundation.Data Γ w) (o : Force.Preorder Γ w) {σ : Fin 6 → Fin n}
    (no : Pf Γ (F t w.carrier w.order σ (.imp bothF .bot)) 2)
    (v : Pf Γ (Force.valid w p) 512) (lt : Pf Γ (edge w p t) (2^239))
    (hit : Pf Γ (memAt w p (σ 0) (σ 4)) d)
    (link : Pf Γ (Link w p (σ 3) (σ 1) (σ 0)) d) :
    Pf Γ .bot (max d (2^245)+2048) := by
  unfold bothF at no
  have b := Dependent.answer (σ:=σ) A o v hit link
  exact pad (applyAt (by decide +kernel) no v lt b) (by omega)

private theorem asMember {σ : Fin 4 → Fin n}
    (l : Pf Γ (F p w.carrier w.order σ (.mem 0 3)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 3)) 0 := l

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
theorem respond (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    {σ : Fin 5 → Fin n}
    (no : Pf Γ (F t w.carrier w.order σ (.all (.imp bothF .bot))) 0)
    (v : Pf Γ (Force.valid w p) 512) (lt : Pf Γ (edge w p t) (2^239))
    (hit : Pf Γ (memAt w p y (σ 3)) d)
    (link : Pf Γ (Link w p (σ 2) (σ 0) y) d) :
    Pf Γ .bot (max d (2^245)+2048) := by
  have reject := everyAt (by decide +kernel) no y
  have use := conflict (d:=d) (t:=t) (p:=p) (σ:=Fin.cases y σ) A o reject v lt
  exact use hit link

theorem hist {σ : Fin 5 → Fin n} (v : Pf Γ (F p C D σ (seqFormula 0 1 3)) 0) :
    Pf Γ (F p C D (three (σ 0) (σ 1) (σ 3)) (seqFormula 0 1 2)) 0 := by
  rw [show seqFormula (0:Fin 5) 1 3 = rename (three 0 1 3) (seqFormula 0 1 2) by rfl] at v
  rw [reindex,SetArithmetic.three_map] at v
  exact v

theorem totalAt (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (h : Steps Γ w p κ X R d) :
    Pf Γ (F p w.carrier w.order (three R X κ) Q5Bounds.Choice.total)
      (max d (2^245)+4096+10+10+4+10+4) := by
  unfold Q5Bounds.Choice.total
  apply introEvery (by decide +kernel)
  intro m Δ f a i
  apply introAt _ (by decide +kernel)
  intro b Θ g c q vq qp iq
  apply introEvery (by decide +kernel)
  intro k Λ l j s
  apply introAt _ (by decide +kernel)
  intro u Ξ n z r vr rq sr
  apply introAt _ (by decide +kernel)
  intro t' Φ o' e t vt tr' deny
  have ce := comp z e
  have chain := comp (comp a c) (comp j ce)
  let i' := o' (n (l (g i)))
  let s' := o' (n s)
  have hs := hist (carryAt e sr)
  have hq := carryAt (comp j ce) iq
  have hm := asMember (w:=w.map (o' ∘ n ∘ l ∘ g ∘ f)) hq
  rw [GraphCollect.Assemble.Gap.Early.Index.DC.First.tr,Q5Bounds.Choice.SetForcing.Atomic.translate]
  refine h chain i' s' (o' (n (l q))) (o' r) t
    (carry (comp j ce) vq) (carry (comp j ce) qp)
    hm (carry e vr) (carry e rq) hs vt tr' ?_
  intro h' Ψ g' k' v y vv vlt hit link
  have uk := comp chain k'
  have a' := carryAt k' deny
  refine respond (y:=y) (d:=d) (A.map uk) (o.map uk) a' vv vlt ?_ ?_
  · exact hit
  · exact link

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTotal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadSequence
section


/-! # Construct the transition relation and obtain its sequence -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table Test withTable)

/-- Separate the tagged transition relation and prove its totality at
the head. The step deduction sees the actual separated table. The
solution law refers to that same table at the chosen refinement. -/
theorem withSequence {rules : List GroundRules.Rule} {P : Test k}
    (ready : GroundRules.Ready Γ rules) (paid : P.rule ∈ rules) (args : Fin k → Fin n)
    (bound X : Fin n) (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) d)
    (nonempty : Pf Γ (F p w.carrier w.order (three X X κ) nonemptyF) e)
    (steps : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R, Table Δ P (f ∘ args) (f bound) R → Steps Δ (w.map f) (f p) (f κ) (f X) R l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ P (f ∘ args) (f bound) R →
        Pf Δ (Run (w.map f) q (f κ) (f X) R y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d e) (max (max l (2^245)) l') + 4360) := by
  refine pad (withTable (d:=max (max d e) (max (max l (2^245)) l')+4264)
    ready paid args bound ?_) (by omega)
  intro m Δ f i R table
  have ne := carryAt i nonempty
  have dc' := carryAt i (show Pf Γ (F p w.carrier w.order (fun _ => κ) dcFormula) d from dc)
  have dc'' : Pf Δ (dcAt (f w.carrier) (f w.order) (f p) (f κ)) d := dc'
  have tot := totalAt (A.map i) (o.map i) (steps i R table)
  refine pad (withRun (l':=l') (R:=R) (X:=f X) (o.map i) (carryValid i vp) dc'' ne tot ?_) (by omega)
  intro b Ξ g j q y vq qp law
  exact go (comp i j) q (g R) y vq qp (table.map j) law

end Dependent
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadSequence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal
section


/-! # Local transitions and sequence elimination -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open private lower from Hub.CodeSiteBuildRows

/-- It suffices to give a step for an arbitrary length and history
at one condition. In particular this interface hides the distinct
refinements introduced by the two implications in the DC axiom. -/
theorem Steps.ofLocal (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (hp : Pf Γ (Force.valid w p) 512)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i s t, Pf Δ (Force.valid (w.map f) t) 0 → Pf Δ (edge (w.map f) t (f p)) (2^239) →
        Pf Δ (memAt (w.map f) t i (f κ)) (2^245) →
        Pf Δ (History (w.map f) t i (f X) s) (2^245) →
        (∀ {b} {Ξ : List (HF.Formula b)} {g : Fin m → Fin b}, Force.extend g Δ Ξ →
          ∀ v y, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v (g t)) (2^239) →
          Pf Ξ (memAt (w.map (g ∘ f)) v y (g (f X))) d →
          Pf Ξ (Link (w.map (g ∘ f)) v (g (f R)) (g s) y) d →
          Pf Ξ .bot (max d (2^245)+2048)) →
        Pf Δ .bot (max d (2^245)+4096)) :
    Steps Γ w p κ X R d := by
  intro m Δ f i j s q r t vq qp ij vr rq hist vt rt
  have o := O.map i
  have a := pad vq (by decide : 0 ≤ 512)
  have b := pad vr (by decide : 0 ≤ 512)
  have c := pad vt (by decide : 0 ≤ 512)
  have tq := chainJoin o a b c rt rq
  have tp := chainJoin o (carryValid i hp) a c tq qp
  have now := lower (A.map i) a c tq ij
  have seq := descend (a:=seqFormula (0:Fin 3) 1 2) o .arrow (by decide +kernel) b c
    (pad rt (by decide)) hist
  exact step i j s t vt (pad tp (by decide)) (pad now (by decide)) (pad seq (by decide +kernel))

/-- From a live first value obtain the non-emptiness premise of DC. -/
theorem start (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (memAt w p y X) d) (κ : Fin n) :
    Pf Γ (F p w.carrier w.order (three X X κ) nonemptyF) (max d (2^244)+12+10) := by
  apply introAt _ (by decide +kernel)
  intro m Δ f i q vq qp no
  have a := lower (A.map i) (carryValid i vp) (pad vq (by decide)) qp (carryMem i h)
  have reject := everyAt (by decide +kernel) no (f y)
  have ne := applyAt (a:=.mem (0:Fin 4) 2) (b:=.bot)
    (by decide +kernel) reject vq (ap ((o.map i).refl q) vq) a
  exact pad ne
    (by unfold Force.T; omega)

/-- Eliminate the negative encoding of a conjunction. The first proof
is brought down to the condition where the second proof was delivered. -/
theorem openBoth {a b : HF.Formula k}
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (g : Guarded a) (sz : depth (andF a b) ≤ 140)
    (yes : Pf Γ (F p w.carrier w.order σ (andF a b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have ha : depth a ≤ 140 := by rw [depth_and] at sz; omega
  have hb : depth b ≤ 139 := by rw [depth_and] at sz; omega
  have k : Pf Γ (F p w.carrier w.order σ (.imp a (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp ar
    apply introAt _ (by simp only [depth]; omega)
    intro k Ξ l j q vq qr bq
    have z := comp i j
    have h := o.map z
    have u := pad (carry j vr) (by decide : 0 ≤ 512)
    have v := pad vq (by decide : 0 ≤ 512)
    have qp := chainJoin h (carryValid z vp) u v qr (carry j rp)
    have aq := descend h g ha u v (pad qr (by decide)) (carryAt j ar)
    exact go z q vq (pad qp (by decide)) (pad aq (by omega)) bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp a (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

private theorem indexMember {σ : Fin 4 → Fin n}
    (mem : Pf Γ (memAt w p i (σ 3)) d) :
    Pf Γ (F p w.carrier w.order (Fin.cases i σ) (.mem 0 4)) d := mem

/-- Slots are the value, the preceding history, the index, the whole
sequence, the transition relation, the value set and the length. -/
def atIndex : HF.Formula 7 :=
  let ext : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  andF (seqFormula 1 2 5) (andF ext (andF (entry 3 2 0) (entry 4 1 0)))

def nextLaw : HF.Formula 4 :=
  .all (.imp (.mem 0 4) (ex (ex atIndex)))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem parts (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (run : Pf Γ (Run w p κ X R u) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (History (w.map f) q (f κ) (f X) (f u)) (2^240) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ Fin.cases u (three R X κ)) nextLaw) 0 →
        Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  unfold Run at run
  refine openBoth (k:=4) (a:=seqFormula (0:Fin 4) 3 2) (b:=nextLaw) (σ:=fun j => Fin.cases u (three R X κ) j)
    o vp .arrow (by decide +kernel) run ?_
  intro m Δ f i q vq qp sq law
  rw [show seqFormula (0:Fin 4) 3 2 = rename (three 0 3 2) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at sq
  exact go i q vq qp sq law
/-- Read a history and a value of the same sequence at a chosen index.
The earlier history and the later value can arrive at different stages. -/
theorem readIndex {σ : Fin 4 → Fin n}
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (F p w.carrier w.order σ nextLaw) d)
    (mem : Pf Γ (memAt w p i (σ 3)) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q s y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order)
          (Fin.cases y (Fin.cases s (f ∘ Fin.cases i σ))) atIndex) 0 → Pf Δ .bot l) :
    Pf Γ .bot (max (max d e) (max (2^239) l)+48) := by
  unfold nextLaw at law
  have h := everyAt (by decide +kernel) law i
  have hn := applyAt (by decide +kernel) h vp (ap (o.refl p) vp) (indexMember (σ:=σ) mem)
  refine pad (openEx (e:=max (2^239) l+19) o vp (by decide +kernel) hn ?_) (by omega)
  intro m Δ f j r s vr rp ryes
  have v := pad vr (by decide : 0 ≤ 512)
  refine pad (openEx (e:=l) (o.map j) v (by decide +kernel) ryes ?_) (by omega)
  intro m' Ξ g k q y vq qr h
  have jk := comp j k
  have qp := chainJoin (o.map jk) (carryValid jk vp) (carry k v)
    (pad vq (by decide)) qr (carry k rp)
  have eq : g ∘ Fin.cases s (f ∘ Fin.cases i σ) =
      Fin.cases (g s) ((g ∘ f) ∘ Fin.cases i σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at h
  exact go jk q (g s) y vq (pad qp (by decide)) h

end Dependent
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadHistory
section


/-! # The eight-parameter history relation for the forced rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table Test)
open Source.Forcing.Realize (allForceDC)

namespace Transition
/-- A value is active, below the starting point, meets the dense
requirement for this index and is below every earlier value. -/
def next {n} (i s y U B T t : Fin n) : HF.Formula n :=
  andF (.mem y U) (andF (entry B y t) (andF (entry T i y)
    (.all (.imp (.mem 0 i.succ) (.all (.imp (entry s.succ.succ 1 0)
      (entry B.succ.succ y.succ.succ 0)))))))

def good {n} (d s U B T t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 d.succ) (.all (.imp (entry s.succ.succ 1 0)
    (next 1 s.succ.succ 0 U.succ.succ B.succ.succ T.succ.succ t.succ.succ))))

/-- Slots are d, s, y, pair, length, X, U, B, T, t. A history failing
the prefix test uses the default t. No history is excluded from DC. -/
def allowed : HF.Formula 10 :=
  let g := good (0:Fin 10) 1 6 7 8 9
  andF (seqFormula 1 0 5) (andF (.mem 2 5)
    (andF (g.imp (next 0 1 2 6 7 8 9)) ((g.imp .bot).imp (.eq 2 9))))

def accepts : HF.Formula 9 :=
  ex (andF (.mem 0 4) (andF (VonNeumannArithmetic.ordered 1 2 3) allowed))

/-- Ground binders are pair, label, condition, history and output.
The parameters are carrier, order, length, X, U, B, T and t. -/
def slots : Fin 9 → Fin 14 :=
  Fin.cases 1 (Fin.cases 0 (Fin.cases 4 (Fin.cases 8 (Fin.cases 9
    (Fin.cases 10 (three 11 12 13))))))

def filter : HF.Formula 9 :=
  ex (ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 4 3 5)
    (andF (doubleton 2 2 3) (andF (.mem 2 6) (F 2 6 7 slots accepts))))))))

theorem acceptSize : depth accepts = 61 := by decide +kernel

private theorem filterBound (a : HF.Formula 14) (h : depth a ≤ 86+4*61) :
    depth (ex (ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 4 3 5)
      (andF (doubleton 2 2 3) (andF (.mem 2 6) a)))))))) ≤ 354 := by
  have b : depth (VonNeumannArithmetic.ordered (4:Fin 14) 3 5) ≤ 19 := by decide +kernel
  have c : depth (doubleton (2:Fin 14) 2 3) ≤ 30 := by decide +kernel
  rw [depth_ex,depth_ex,depth_ex,depth_ex,depth_ex,depth_and,depth_and,depth_and,
    show depth (HF.Formula.mem (2:Fin 14) 6) = 0 by rfl]
  omega

theorem filterSize : depth filter ≤ 354 := by
  have a := Source.Forcing.Realize.Critical.forceDepth accepts 2 6 7 slots
  rw [acceptSize] at a
  exact filterBound _ a

def test : Test 8 := ⟨filter, by decide, filterSize.trans (by decide)⟩

def params (w : Site n) (κ X U B T t : Fin n) : Fin 8 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases κ
    (Fin.cases X (Fin.cases U (three B T t)))))

/-- Use the DC assertion from the actual head order. The step and
continuation both see the transition table selected by the same filter. -/
theorem withHistory (ready : GroundRules.Ready Γ [test.rule])
    (X U B T t bound : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (rename (three w.carrier w.order κ) allForceDC) d)
    (first : Pf Γ (memAt w p t X) e)
    (steps : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R, Table Δ test (f ∘ params w κ X U B T t) (f bound) R →
      Steps Δ (w.map f) (f p) (f κ) (f X) R l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (f ∘ params w κ X U B T t) (f bound) R →
        Pf Δ (Run (w.map f) q (f κ) (f X) R y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d e) (max (max l (2^245)) l') + 4382) :=
  pad (withSequence (P:=test) ready List.mem_cons_self (params w κ X U B T t)
    bound X A O vp (atHead (κ:=κ) dc vp) (start A O vp first κ) steps go) (by omega)

end Transition

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadHistory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionRows
section


/-! # Rows of the history relation in the unrestricted forcing order -/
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

/-- Slots in the translation of the transition clause. -/
def arguments (a y b κ X U B T t : Fin n) : Fin 9 → Fin n :=
  Fin.cases a (Fin.cases y (Fin.cases b (Fin.cases κ (Fin.cases X
    (Fin.cases U (three B T t))))))

def forces (w : Site n) (p a y b κ X U B T t : Fin n) : HF.Formula n :=
  tr p w.carrier w.order (arguments a y b κ X U B T t) accepts

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w κ X U B T t = params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))

theorem forcesMap (f : Fin n → Fin m) :
    rename f (forces w p a y b κ X U B T t) =
      forces (w.map f) (f p) (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t) := by
  have h : f ∘ arguments a y b κ X U B T t =
      arguments (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))))
  unfold forces tr
  rw [renameAtomic,h]
  rfl

theorem forcesSize (w : Site n) (p a y b κ X U B T t : Fin n) :
    depth (forces w p a y b κ X U B T t) ≤ 330 := by
  have z := Source.Forcing.Realize.Critical.forceDepth accepts p w.carrier w.order
    (arguments a y b κ X U B T t)
  rw [acceptSize] at z
  exact z

private def fields (w : Site n) (κ X U B T t r b c p a y : Fin n) :=
  andF (op b c r) (andF (doubleton p p c)
    (andF (Force.valid w p) (forces w p a y b κ X U B T t)))

private theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w κ X U B T t r b c p a y) =
      fields (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) (f r) (f b) (f c) (f p)
        (f a) (f y) := by
  simp only [fields,Line.rename_and,forcesMap]
  rfl

private def clause (w : Site n) (κ X U B T t r : Fin n) :=
  let j : Fin n → Fin (n+5) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (fields (w.map j) (j κ) (j X) (j U) (j B) (j T) (j t)
    (j r) 4 3 2 1 0)))))

private theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w κ X U B T t r) =
      clause (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

private theorem evalRow (w : Site n) (κ X U B T t r : Fin n) :
    test.atRow (params w κ X U B T t) r = clause w κ X U B T t r := by
  change rename _ (clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0) = _
  rw [clauseMap]
  rfl

theorem put (h : Table Γ test (params w κ X U B T t) H R) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op b c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (law : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Γ (.mem r R) (d+160) := by
  have z : Goal Γ (fields w κ X U B T t r b c p a y) (d+72) := by
    unfold fields
    exact ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight (done law)))).raise (by omega)
  have j : Goal Γ (clause w κ X U B T t r) (d+132) := by
    unfold clause
    refine Goal.witness (d:=d+120) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+108) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+96) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+84) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+72) y ?_
    rw [fieldsMap]
    exact z
  rw [← evalRow] at j
  exact pad (h.put (e:=d+132) l (j ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

open private Union.single from Hub.CodeSiteRankPowerEntry

/-- Read the ground row and its label, retaining the very history and value
used when the forced transition was inserted. -/
theorem read (row : Hit Γ (test.atRow (params w κ X U B T t) r) 51)
    (sz : price Q+64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b c p a y, Pf Δ (op b c (f r)) 24 → Pf Δ (doubleton p p c) 24 →
      Pf Δ (Force.valid (w.map f) p) 24 →
      Pf Δ (forces (w.map f) p a y b (f κ) (f X) (f U) (f B) (f T) (f t)) 24 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+512) := by
  rw [evalRow] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+96) h₄ s₄ ?_) (by omega)
  intro Ξ u h _
  unfold fields at h
  have split {P S Z : HF.Formula (n+5)} (a : Hit Ξ (andF P (andF S Z)) 0)
      (body : ∀ {Λ : List (HF.Formula (n+5))}, Force.extend id Ξ Λ →
        Pf Λ P 24 → Pf Λ S 24 → Hit Λ Z 0 → Pf Λ (rename
          (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q) d) :
      Pf Ξ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q)
        (d+96) := by
    let Λ := andF S Z :: Z :: Ξ
    have m : Force.extend id Ξ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
    have s : Hit Λ (andF S Z) 0 := ⟨get List.mem_cons_self,a.right.size⟩
    have b := body m (Order.extra _ (Order.extra _ a.left.pf)) s.left.pf
      ⟨get (.tail _ List.mem_cons_self),a.right.right.size⟩
    exact pad ((b.inlineProof (Order.extra _ a.right.pf)).inlineProof a.right.right.pf)
      (by omega)
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp,Line.rename_comp]
  refine split h ?_
  intro Λ g o tag rest
  have ext := comp i (comp j (comp k (comp l (comp u g))))
  have v := go ext 4 3 2 1 0 o tag rest.left.pf rest.right.pf
  exact v

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransition
section


/-! # Activating and redeeming an actual tagged transition -/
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

open Atoms.EqLogic (memAt)
variable {z : Fin n}

theorem carryForces (i : Force.extend f Γ Δ) (h : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Δ (forces (w.map f) (f p) (f a) (f y) (f b)
      (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  rw [←forcesMap]
  exact carry i h

/-- The association of the two values to the code b persists below its tag. -/
theorem below (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) (h : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Γ (forces w q a y b κ X U B T t) (max d (2^239)+638) := by
  have s := descend (a:=accepts) (σ:=arguments a y b κ X U B T t)
    o .arrow (acceptSize.le.trans (by decide)) vp vq qp h
  rw [acceptSize] at s
  exact pad s (by omega)

private theorem movePair (E : Order.EqEnv Γ)
    (i : Pf Γ (.eq z b) 600) (law : Pf Γ (forces w p a y z κ X U B T t) 24) :
    Pf Γ (forces w p a y b κ X U B T t) 5000 := by
  let P := forces (w.map Fin.succ) p.succ a.succ y.succ 0
    κ.succ X.succ U.succ B.succ T.succ t.succ
  let s : Fin (n+1) → Fin n := Fin.cases z id
  let r : Fin (n+1) → Fin n := Fin.cases b id
  have sz : depth P ≤ 330 := forcesSize ..
  have c : ∀ x, Pf Γ (.eq (s x) (r x)) 600 := Fin.cases i fun j => pad (E.refl j) (by decide)
  have m := E.substitute P (sz.trans (by decide)) s r c
  unfold P at m
  rw [forcesMap,forcesMap] at m
  have k : Pf Γ ((forces w p a y z κ X U B T t).imp
      (forces w p a y b κ X U B T t)) (600+69+12*depth P) := m
  exact pad (ap k law) (by omega)

/-- The observed row may have been put into the table at an earlier condition.
Its actual singleton label supplies the comparison needed to descend. -/
theorem decode (h : Table Γ test (params w κ X U B T t) H R)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (a₀ : Pf Γ (Atoms.EqLogic.active w q b R) e)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a y, Pf Δ (forces (w.map f) (f q) a y (f b)
        (f κ) (f X) (f U) (f B) (f T) (f t)) (2^240) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+610) := by
  refine pad (h.readAt (d:=d+512) a₀ sz ?_) (by omega)
  intro m Δ f i tag r o mark _ row
  rw [paramsMap] at row
  have room := Order.room ((depth_rename f Q).le.trans sz)
  refine read (d:=d) row room ?_
  intro j Ξ g k z c p a y ord label v law
  have u := comp i k
  obtain ⟨l,r'⟩ := Union.Read.matchRow (E.map u) ord (carry k o)
  have e := Union.Read.below (w:=w.map (g ∘ f)) (t:=g (f q)) (E.map u)
    (carry k mark) label r'
  have t' := movePair (E.map u) l law
  have down := below (O.map u) (pad v (by decide)) (carryValid u vq) (pad e (by decide)) t'
  rw [Line.rename_comp]
  exact body u a y (pad down (by decide))

/-- Insertion produces an active child at any refinement of the chosen tag. -/
theorem activate (h : Table Γ test (params w κ X U B T t) H R)
    (l : Pf Γ (.mem r H) d) (o : Pf Γ (op b c r) 0)
    (tag : Pf Γ (doubleton p p c) 0) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (law : Pf Γ (forces w p a y b κ X U B T t) e) :
    Pf Γ (Atoms.EqLogic.active w q b R) (max (max d e) (2^240)+256) := by
  let u := max (max d e) (2^240)
  have z := put (d:=u) h (pad l (by unfold u; omega))
    (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _)) (pad vp (by unfold u; omega))
    (pad law (by unfold u; omega))
  have x := Decide.Graph.entryIntro o z
  exact pad (Filter.activateAt vq vp qp tag x (by unfold u; omega)) (by unfold u; omega)

theorem mapTable (h : Table Γ test (params w κ X U B T t) H R) (i : Force.extend f Γ Δ) :
    Table Δ test (params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t)) (f H) (f R) := by
  rw [← paramsMap]
  exact h.map i

/-- Construct the actual tagged row and force membership of its pair name.
Only this row has to be shown to lie in the chosen ambient set. -/
theorem write (h : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (law : Pf Γ (forces w p a y b κ X U B T t) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) e) :
    Pf Γ (memAt w q b R) (max (max d e) (2^244)+512) := by
  let C := doubleton p.succ p.succ 0
  let P := op b.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have r := activate (mapTable h g) (room g 1 0 c o) o c
    (carryValid g vp) (carryValid g vq) (carryEdge g qp) (carryForces g law)
  let l := max (max d e) (2^240)
  have sz := (Atoms.EqLogic.activeDepth w q b R).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair i pair) b.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w q b R)) (e:=l+256)
    (by rw [Line.rename_comp]; exact pad r (by unfold l; omega))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have act := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active w q b R) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad (Decide.childMember A vq act) (by unfold l Force.T; omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransition

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionLink
section


/-! # From a forced ordered pair to the entry given to dependent choice -/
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

open Atoms.EqLogic (memAt)
open Foundation (carryMem)
open private lower from Hub.CodeSiteBuildRows
variable {h : Nat}

abbrev pairAt (w : Site n) (p a y b : Fin n) :=
  tr p w.carrier w.order (three a y b) (op 0 1 2)

theorem indexPair {k : Nat} (σ : Fin k → Fin n) (x u v : Fin k) :
    tr p w.carrier w.order σ (op x u v) =
      pairAt w p (σ x) (σ u) (σ v) := by
  rw [show op x u v = rename (three x u v) (op 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

theorem pairBelow (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) (v : Pf Γ (pairAt w p a y b) d) :
    Pf Γ (pairAt w q a y b) (max d (2^239)+218) := by
  have z := descend (a:=op (0:Fin 3) 1 2) (σ:=three a y b) O .arrow
    (by decide +kernel) vp vq qp v
  have sz : depth (op (0:Fin 3) 1 2) = 19 := by decide +kernel
  exact pad z (by omega)

/-- The forced relation entry has a single witness b, shared by the
ordered-pair equation and the membership test. -/
theorem link (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (o : Pf Γ (pairAt w p a y b) d)
    (m : Pf Γ (memAt w p b R) e) :
    Pf Γ (Link w p R a y) (max (max d e) (2^244)+512) := by
  let k := max (max d e) (2^244)
  unfold Link entry
  refine pad (d:=k+260+10) ?_ (by unfold k; omega)
  apply introAt _ (by decide +kernel)
  intro j Δ f i q vq qp no
  let σ : Fin 4 → Fin j := Fin.cases (f b) (f ∘ three R a y)
  have u : Pf Δ (tr q (f w.carrier) (f w.order) σ
      (andF (op 2 3 0) (.mem 0 1))) (k+229+10) := by
    apply introAt _ (by decide +kernel)
    intro j' Ξ g s r vr rq denied
    have z := comp i s
    have o' := O.map z
    have u := carryValid z vp
    have v := pad (carry s vq) (by decide : 0 ≤ 512)
    have l := pad vr (by decide : 0 ≤ 512)
    have rp := chainJoin o' u v l rq (carry s qp)
    have pp := carryAt z o
    rw [SetArithmetic.three_map] at pp
    have first : Pf Ξ (tr r (w.map (g ∘ f)).carrier (w.map (g ∘ f)).order
        (g ∘ σ) (op 2 3 0)) (max d (2^239)+218) := by
      rw [indexPair (w:=w.map (g ∘ f))]
      exact pairBelow o' u l (pad rp (by decide)) pp
    have second := lower (A.map z) u l rp (carryMem z m)
    have rr := ap (o'.refl _) vr
    have bad := applyAt (by decide +kernel) denied vr rr first
    exact pad (applyAt (a:=.mem (0:Fin 4) 1) (b:=.bot) (by decide +kernel) bad vr rr second)
      (by unfold k Force.T; omega)
  have c := everyAt (by decide +kernel) no (f b)
  exact pad (applyAt (a:=andF (op (2:Fin 4) 3 0) (.mem 0 1)) (b:=.bot)
    (by decide +kernel) c vq (ap ((O.map i).refl _) vq) u)
    (by unfold k; omega)

/-- This is the entry expected by Steps.ofLocal, with the same history and
output as the tagged transition. -/
theorem writeLink (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (o : Pf Γ (pairAt w p a y b) h)
    (law : Pf Γ (forces w p a y b κ X U B T t) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) e) :
    Pf Γ (Link w p R a y) (max (max (max d e) h) (2^244)+1024) := by
  have v := write table A pair vp vp (pad (ap (O.refl _) vp) (by decide)) law room
  exact pad (link A O vp o v) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionLink

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionAccept
section


/-! # A concrete legal move supplies the tagged transition -/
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

open Atoms.EqLogic (memAt)
open private lower from Hub.CodeSiteBuildRows
variable {h k l : Nat} {σ : Fin k → Fin n} {P S : HF.Formula k} {i : Fin n}

/-- Introduce a forced conjunction when the first input is guarded or a
membership test and the second is guarded. Both are used below the same edge. -/
theorem forceBoth (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Guarded P ∨ ∃ x y, P = .mem x y) (right : Guarded S)
    (sz : depth (andF P S) ≤ 140)
    (u : Pf Γ (tr p w.carrier w.order σ P) d)
    (v : Pf Γ (tr p w.carrier w.order σ S) e) :
    Pf Γ (tr p w.carrier w.order σ (andF P S)) (max (max d e) (2^244)+1600) := by
  have l : depth P ≤ 140 := by rw [depth_and] at sz; omega
  have r : depth S ≤ 140 := by rw [depth_and] at sz; omega
  change depth (.imp (.imp P (.imp S .bot)) .bot) ≤ 140 at sz
  refine pad (d:=max (max d e) (2^244)+1500+10) ?_ (by omega)
  apply introAt _ sz
  intro m Δ f j q vq qp no
  have vq' := pad vq (by decide : 0 ≤ 512)
  have vp' := carryValid j vp
  have o := O.map j
  have a : Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) P)
      (max d (2^244)+1428) := by
    rcases left with hp|⟨x,y,rfl⟩
    · exact pad (descend o hp l vp' vq' (pad qp (by decide)) (carryAt j u)) (by omega)
    · have m : Pf Γ (memAt w p (σ x) (σ y)) d := u
      exact pad (lower (A.map j) vp' vq' qp (Foundation.carryMem j m))
        (by unfold Force.T; omega)
  have b := descend o right r vp' vq' (pad qp (by decide)) (carryAt j v)
  have qq := ap (o.refl _) vq
  have x := applyAt (a:=P) (b:=.imp S .bot) (by simp only [depth] at sz ⊢; omega) no vq qq a
  exact pad (applyAt (a:=S) (b:=.bot) (by simp only [depth] at sz ⊢; omega) x vq qq b) (by omega)

theorem forceEx {φ : HF.Formula (k+1)} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (g : Guarded φ) (sz : depth (ex φ) ≤ 140)
    (u : Pf Γ (tr p w.carrier w.order (Fin.cases i σ) φ) d) :
    Pf Γ (tr p w.carrier w.order σ (ex φ)) (max d (2^239)+1500) := by
  have sm : depth φ ≤ 137 := by rw [depth_ex] at sz; omega
  change depth (.imp (.all (.imp φ .bot)) .bot) ≤ 140 at sz
  refine pad (d:=max d (2^239)+1480+10) ?_ (by omega)
  apply introAt _ sz
  intro m Δ f j q vq qp no
  have o := O.map j
  have a := descend o g (sm.trans (by decide)) (carryValid j vp)
    (pad vq (by decide)) (pad qp (by decide)) (carryAt j u)
  have m₁ : f ∘ (Fin.cases i σ) = Fin.cases (f i) (f ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [m₁] at a
  have b := everyAt (φ:=.imp φ .bot) (by simp only [depth] at sz ⊢; omega) no (f i)
  exact pad (applyAt (a:=φ) (b:=.bot) (by simp only [depth] at sz ⊢; omega) b vq (ap (o.refl _) vq) a)
    (by omega)

abbrev moveAt (w : Site n) (p i a y b κ X U B T t : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (arguments a y b κ X U B T t)) allowed

theorem accept (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (idx : Pf Γ (memAt w p i κ) d)
    (pair : Pf Γ (pairAt w p a y b) e) (law : Pf Γ (moveAt w p i a y b κ X U B T t) h) :
    Pf Γ (forces w p a y b κ X U B T t) (max (max (max d e) h) (2^244)+4700) := by
  let vec : Fin 10 → Fin n := Fin.cases i (arguments a y b κ X U B T t)
  have o : Pf Γ (tr p w.carrier w.order vec (op 1 2 3)) e := by
    rw [indexPair (w:=w)]
    exact pair
  have x : Pf Γ (tr p w.carrier w.order vec (.mem 0 4)) d := idx
  have tail := forceBoth (P:=op (1:Fin 10) 2 3) (S:=allowed) A O vp
    (.inl .arrow) .arrow (by decide +kernel) o law
  have z := forceBoth (P:=.mem (0:Fin 10) 4) (S:=andF (op 1 2 3) allowed)
    A O vp (.inr ⟨0,4,rfl⟩)
    .arrow (by decide +kernel) x tail
  have r := forceEx (φ:=andF (.mem 0 4) (andF (op 1 2 3) allowed))
    (σ:=arguments a y b κ X U B T t) (i:=i)
    O vp .arrow (acceptSize.le.trans (by decide)) z
  exact pad r (by omega)

/-- The caller supplies the in-range index and the legal move at that index.
The same witnessed pair certifies the filter and the relation entry. -/
theorem insert (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (idx : Pf Γ (memAt w p i κ) d)
    (o : Pf Γ (pairAt w p a y b) e) (law : Pf Γ (moveAt w p i a y b κ X U B T t) h)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) l) :
    Pf Γ (Link w p R a y) (max (max (max d e) (max h l)) (2^244)+5800) :=
  pad (writeLink table A O pair vp o (accept A O vp idx o law) room) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionAccept

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairForward
section




/-! # From the two active rows to the forced disjunction -/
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

namespace PairRows

private theorem reversed (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w s) 512)
    (e : Pf Γ (eqAt w s x a) (J+64)) : Pf Γ (eqAt w s a x) (2^246) := by
  have i := Force.addContext Γ (eqAt w s x a)
  have g := (A.map i).symmetry (x:=x) (y:=a) (carryValid i v) (get List.mem_cons_self)
  exact pad (g.inlineProof e) (by decide)

private theorem exclude (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vs : Pf Γ (Force.valid w s) 512) (sp : Pf Γ (edge w s p) (2^245))
    (uc : Pf Γ (eqAt w s u c) 512) (xa : Pf Γ (eqAt w s x a) (J+64))
    (no : Pf Γ (notEq w p u x) 512) (ca : Pf Γ (.eq c a) 0) :
    Pf Γ .bot (2^246+32) := by
  have e := toForced E A vs (pad ca (by decide))
  have h := ap (ap (ap (A.here.trans s u c a) vs) uc) e
  have k := ap (ap (ap (A.here.trans s u a x) vs) h) (reversed A vs xa)
  exact pad (denyEq vs sp no k) (by decide)

private theorem contradictionAt (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s r) (2^245)) (sp : Pf Γ (edge w s p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w s c z) 512) (uc : Pf Γ (eqAt w s u c) 512)
    (xa : Pf Γ (eqAt w s x a) (J+64)) (yb : Pf Γ (eqAt w s y b) (J+64))
    (nx : Pf Γ (notEq w r u x) 512) (ny : Pf Γ (notEq w p u y) 512) :
    Pf Γ .bot (2^246+52) := by
  have split := Hit.mk (rows.either E act) (of_decide_eq_true rfl)
  refine Graph.casesOr (R:=.bot) (e:=2^246+32) (j:=2^246+32) split (of_decide_eq_true rfl) ?_ ?_
  · have i := Force.addContext Γ (.eq c a)
    exact exclude (A.map i) (E.push _) (carryValid i vs) (carryEdge i sq)
      (carryEq i uc) (carryEq i xa) (carryNotEq i nx) (get List.mem_cons_self)
  · have i := Force.addContext Γ (.eq c b)
    exact exclude (A.map i) (E.push _) (carryValid i vs) (pad (carryEdge i sp) (by decide))
      (carryEq i uc) (carryEq i yb) (carryNotEq i ny) (get List.mem_cons_self)

theorem forward (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245)) (yb : Pf Γ (eqAt w t y b) (2^245))
    (m : Pf Γ (memAt w t u z) 512) :
    Pf Γ (tr w t (three u x y) (orF (.eq 0 1) (.eq 0 2))) (2^247) := by
  refine pad (belowI (σ:=three u x y) (a:=N (.eq 0 1)) (b:=.eq 0 2)
    (d:=2^246+1900) (by decide) ?_) (by decide)
  intro l Λ g j q vq qt no
  rw [SetArithmetic.three_map] at no ⊢
  have n : Pf Λ (notEq (w.map g) q (g u) (g x)) 512 := no
  change Pf Λ (tr (w.map g) q (two (g u) (g y)) (.eq 0 1)) _
  refine pad (regular (σ:=two (g u) (g y)) (d:=2^246+1800)
    (A.map j) vq (.eq 0 1) (by decide) ?_) (by decide)
  intro r Θ h k p vp pq ne
  rw [SetArithmetic.two_map] at ne
  have D := (A.map j).map k
  have vv := carryValid k vq
  have tt := carryValid (comp j k) vt
  have pt := Foundation.chain D (pad tt (by decide)) (pad vv (by decide))
    (pad vp (by decide)) pq (carryEdge k qt)
  have m' := Foundation.carryMem (comp j k) m
  refine pad (Foundation.witness (k:=2^246+52) m' (pad vp (by decide)) pt ?_) (by decide)
  intro w' Ξ f i s c vs sp act uc
  have d := D.map i
  have sq := Foundation.chain d (pad (carryValid i vv) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pq)
  have st := Foundation.chain d (pad (carryValid i tt) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pt)
  have l := comp (comp j k) i
  have ca := carryEq l xa
  have cb := carryEq l yb
  have sa := d.lowerEq (carryValid i tt) vs st ca
  have sb := d.lowerEq (carryValid i tt) vs st cb
  have ny : Pf Θ (notEq ((w.map g).map h) p (h (g u)) (h (g y))) 512 := ne
  have nx := carryNotEq (comp k i) n
  exact contradictionAt d (E.map l) (rows.map l) vs (pad sq (by decide)) sp act uc
    (pad sa (by decide)) (pad sb (by decide)) nx (carryNotEq i ny)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairForward
