import Hub.CodeSiteRankListing
import Hub.ForcingJointCut
import Hub.CodeInitialExclusionTablesScope
import Hub.CodeDecoderExchange
import Hub.ForcingMeasureMonotone
import Hub.CodeSiteRankPowerEntry
import Hub.CodeSiteRankPairLive
import Hub.CodeSiteRankPairReverse
import Hub.CodeSiteBuildRows
import Hub.CodeSetNumeral
import Hub.ForcingMeasureSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedForward
section



/-! # The positive sign at the actual cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open GraphKit.Orders (cutF)
open Measure.Pinned (sourceSite targetSite actionAt forwardGraph atImages linked)
open Prepared.Bearing
open private Line.Ground.depth_bound from Hub.ClassCost

private theorem forwardCuts {A B C G : HF.Formula n} {h : Nat}
    (p : depth A ≤ 430) (q : depth B ≤ 430) (r : depth C = 0)
    (u : depth G ≤ 86+4*2^220) (pay : 2*T ≤ h)
    (a : Pf Γ A T) (b : Pf Γ B (T+48)) (c : Pf Γ C (2*T))
    (z : Pf (C :: B :: A :: Γ) G (h+65)) : Pf Γ G (h+74) := by
  apply (a.cut ((extra A b).cut ((extra B (extra A c)).cut z))).enlarge _ (by omega)
  simp only [price,K,depth]
  omega

theorem forwardOfImages {k h l : Nat} {S x c : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ) (col : Atoms.Equation.Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : k+192 ≤ h) (high : 2*T ≤ h)
    (yes : Pf Γ (Force.tr (sourceSite α R S) c σ a) h) :
    Pf Γ (Force.tr (targetSite α) x τ a) (h+74) := by
  let A := Order.describes carrierF (α 3) (α 9)
  let B := Order.describes edgeF R (α 9)
  let C := HF.Formula.mem c (α 3)
  let Ξ := C :: B :: A :: Γ
  have car : Pf Γ A T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have w : ∀ X ∈ Γ, X ∈ Ξ := fun _ m => .tail _ (.tail _ (.tail _ m))
  have j : Force.extend α (head Ω) Ξ := fun _ m => w _ (i _ m)
  have early := earlyPreorder (R:=R) j (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) S
  have cc := Force.ap (early.refl c) (get (d:=0) List.mem_cons_self)
  have f := crossUp (R:=R) (y:=c) j (get (.tail _ List.mem_cons_self)) (vq.weaken w)
    (cut.weaken w) (get List.mem_cons_self) (Force.pad cc (by decide))
  have pos := actionAt i R S (a:=a) room (by omega) sets
  have out := forwardGraph (q:=x) (c:=c) (σ:=σ) (τ:=τ) (a:=a) j
    (setupSite (collectionAtHead col)) R S (vq.weaken w) (qp.weaken w)
    (get List.mem_cons_self) (Force.pad f high) (pos.weaken w) sm (by omega) high (yes.weaken w)
  have p : depth A ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have q : depth B ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have u : depth (Force.tr (targetSite α) x τ a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound a x (α 14) (α 15) (α 16) τ
  exact forwardCuts p q (show depth C = 0 from rfl)
    (u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 86)) high car desc (validCutAt i vq cut) out

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedForward

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedRead
section



/-! A linked point transports both directions of the relativized formula. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

open GraphKit (Clause)
open Source.Forcing.Realize (tests)

/-- Discharge a conclusion that follows from the two readings in every extension. -/
theorem Scope.proveFrom (run : Calc.PointTransfer) (a : Scope Γ e H U V h)
    (A : HF.Formula r) (pt : Fin r) (small : depth A ≤ 1024) (rr : r ≤ 1024)
    (mass : Calc.mass A ≤ 2^130)
    {σ τ : Fin r → Fin n} (lo : ∀ i, Pf Γ (.mem (σ i) U) h)
    (links : ∀ i, Pf Γ (entry e (σ i) (τ i)) h) (s : depth P ≤ 8192)
    (build : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Reading Δ (rename f (rel A U σ)) (.mem (f (σ pt)) R) 2200 (h+2^80) →
        Reading Δ (rename f (rel A V τ)) (.mem (f (τ pt)) R') 2200 (h+2^80) →
        Pf Δ (rename f P) (h+2^90)) :
    Pf Γ P (h+2^190) := by
  let q := P.imp .bot
  have j := Force.addContext Γ q
  have b : Pf (q :: Γ) .bot (max (h+2^90+1) h + 2^180) := by
    refine run (d:=h+2^90+1) (σ:=σ) (τ:=τ) (a.map j) A pt small rr mass
      (fun i => Order.extra q (lo i)) (fun i => Order.extra q (links i)) ?_
    intro m Δ f i R R' t l v
    have proof := build (Force.comp j i) R R' t l v
    have no : Pf Δ ((rename f P).imp .bot) 0 := get (i q List.mem_cons_self)
    exact Force.pad (Force.ap no proof) (by omega)
  apply b.impI.classical.enlarge
  · simp only [price,K,q,depth]; omega
  · omega

private theorem readMember (g : Registry Γ e) (l : Pf Γ (entry e x y) h)
    (u : Pf Γ (entry e R R') h) :
    Reading Γ (.mem x R) (.mem y R') 2200 (h+2^80) := by
  have m : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have b : Pf Γ (value (.mem x R) (.mem y R')) (max 560 (h+48)+1) :=
    g.applyTwo (P:=.mem 0 1) (List.mem_append_right _ m) (by decide) l u
  exact ⟨Nat.zero_le _,Nat.zero_le _,
    Force.pad (b.left (of_decide_eq_true rfl)) (by omega),
    Force.pad (b.right (of_decide_eq_true rfl)) (by omega)⟩

private theorem throughSets {L R : HF.Formula n}
    (b : Reading Γ P L 2200 d) (u : Reading Γ L R 2200 d) (c : Reading Γ Q R 2200 d) :
    Pf Γ (value P Q) (d+32) := by
  have w := Calc.chain b u (by decide) (by decide)
  have rev : Reading Γ R Q 2200 d := ⟨c.right,c.left,c.write,c.read⟩
  have z := Calc.chain w rev (by decide) (by decide)
  have l := b.left
  have v := c.left
  have cost : price (value P Q) ≤ K := by simp only [price,K,value,depth_and,depth]; omega
  exact Force.pad (z.read.andI z.write cost) (by omega)

theorem Scope.readingFrom (run : Calc.PointTransfer) (a : Scope Γ e H U V h)
    (A : HF.Formula r) (pt : Fin r) (small : depth A ≤ 100) (rr : r ≤ 1024)
    {σ τ : Fin r → Fin n} (lo : ∀ i, Pf Γ (.mem (σ i) U) h)
    (links : ∀ i, Pf Γ (entry e (σ i) (τ i)) h) :
    Reading Γ (rel A U σ) (rel A V τ) 2200 (h+T) := by
  have l := Measure.relDepth A U σ
  have v := Measure.relDepth A V τ
  let P := value (rel A U σ) (rel A V τ)
  have s : depth P ≤ 8192 := by simp only [P,value,depth_and,depth]; omega
  have p : Pf Γ P (h+2^190) := by
    refine a.proveFrom run A pt (small.trans (by decide)) rr (Calc.massOrdinary A small)
      lo links s ?_
    intro m Δ f i R R' t b c
    have u := readMember (x:=f (σ pt)) (y:=f (τ pt)) (a.tags.graph.map i)
      (carry i (links pt)) t
    simp only [P,value,Line.rename_and,rename]
    exact Force.pad (throughSets b u c) (by omega)
  have cost : price P ≤ K := by unfold price K; omega
  exact ⟨by omega,by omega,Force.pad (p.left cost) (by unfold T; omega),
    Force.pad (p.right cost) (by unfold T; omega)⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingSignedCompute
section


/-! The compiled table query uses the carrier at slot 1 as its evaluation point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

open GraphKit.Table (compile hasF)
open private twoMore from Hub.ForcingBearingPin

private theorem compileBound (a : HF.Formula r) (p c d s e b : Fin n) (σ : Fin r → Fin n) :
    depth (compile a p c d s e b σ) ≤ 32 + 4 * depth a := by
  induction a generalizing n with
  | bot => exact Nat.zero_le _
  | eq i j | mem i j =>
    have sm (w : Fin n) : depth (hasF w p (σ i) (σ j)) = 30 := rfl
    simp only [compile,sm,depth]
    decide
  | imp a b l v =>
    have a₁ := l 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have b₁ := v 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have sm : depth (entry d.succ 0 p.succ) = 24 := rfl
    simp only [compile,depth,sm]
    omega
  | all a l =>
    have a₁ := l p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [compile,depth]
    omega

private theorem witnessAt {P : HF.Formula (n+1)} (f : Fin n → Fin m) (x : Fin m)
    (s : depth P ≤ 8192) (w : Pf Δ (rename (Fin.cases x f) P) d) :
    Pf Δ (rename f (ex P)) (d+12) := by
  rw [Line.rename_ex]
  refine Deriv.exI x ?_ (by simp only [price,K,depth_ex,depth_rename]; omega)
  have e : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,e]
  exact w

private theorem writeValue {u v : HF.Formula n} (a : Reading Γ u v 2200 h) :
    Pf Γ (value u v) (h+24) := by
  have l := a.left
  have r := a.right
  exact Force.pad (a.read.andI a.write (by simp only [price,K,depth_and,depth]; omega)) (by omega)

private theorem packValues (t : Pf Γ (entry e R R') h)
    (l : Reading Γ P (.mem x R) 2200 d)
    (v : Reading Γ Q (.mem y R') 2200 d) (pay : h ≤ d) :
    Pf Γ (andF (entry e R R') (andF (value P (.mem x R)) (value Q (.mem y R'))))
      (d+72) := by
  have s := l.left
  have r := v.left
  have ent : depth (entry e R R') = 24 := rfl
  have both := (writeValue l).andI (writeValue v) (by
    simp only [price,K,value,depth_and,depth]; omega)
  exact Force.pad (t.andI both (by simp only [price,K,value,depth_and,depth,ent]; omega)) (by omega)

private def testPair (P Q : HF.Formula n) (e x y : Fin n) :=
  andF (entry e.succ.succ 1 0)
    (andF (value (rename twoMore P) (.mem x.succ.succ 1))
      (value (rename twoMore Q) (.mem y.succ.succ 0)))

private theorem testPairAt (f : Fin n → Fin m) (u v : Fin m) :
    rename (Fin.cases v (Fin.cases u f)) (testPair P Q e x y) =
      andF (entry (f e) u v) (andF (value (rename f P) (.mem (f x) u))
        (value (rename f Q) (.mem (f y) v))) := by
  have g : Fin.cases v (Fin.cases u f) ∘ twoMore = f := rfl
  simp only [testPair,value,Line.rename_and,rename,Line.rename_comp,g]
  rfl

private theorem twoWitnesses {p : HF.Formula (n+2)} (f : Fin n → Fin m) (u v : Fin m)
    (s : depth p ≤ 4096) (w : Pf Δ (rename (Fin.cases v (Fin.cases u f)) p) d) :
    Pf Δ (rename f (ex (ex p))) (d+24) :=
  witnessAt (P:=ex p) f u (by rw [depth_ex]; omega)
    (witnessAt (P:=p) (Fin.cases u f) v (s.trans (by decide)) w)

private theorem paired {u v : Fin m} (f : Fin n → Fin m)
    (s : depth (testPair P Q e x y) ≤ 4096) (t : Pf Δ (entry (f e) u v) h)
    (l : Reading Δ (rename f P) (.mem (f x) u) 2200 (h+2^80))
    (r : Reading Δ (rename f Q) (.mem (f y) v) 2200 (h+2^80)) :
    Pf Δ (rename f (ex (ex (testPair P Q e x y)))) (h+2^90) := by
  refine Force.pad (twoWitnesses (d:=h+2^80+72) f u v s ?_) (by omega)
  rw [testPairAt]
  exact packValues t l r (Nat.le_add_right ..)

theorem Scope.computeFrom (run : Calc.PointTransfer) (b : Scope Γ e H U V (12*T))
    (E F : Site n) (X Y Z W p q : Fin n) (σ τ : Fin 3 → Fin n) (a : HF.Formula 3)
    (sa : depth a ≤ 100) (live : ∀ j, Pf Γ (.mem (args E X Y p σ j) U) (12*T))
    (links : ∀ j, Pf Γ (entry e (args E X Y p σ j) (args F Z W q τ j)) (12*T)) :
    Pf Γ (computation E F U X Y V Z W e p q σ τ a) (14*T) := by
  have bound : depth (GraphKit.Table.run a) ≤ 1024 := by
    unfold GraphKit.Table.run
    exact (compileBound ..).trans (by omega)
  let P := testPair (test E U X Y p σ a) (test F V Z W q τ a) e E.carrier F.carrier
  have size : depth P ≤ 4096 := by
    have l := Measure.relDepth (GraphKit.Table.run a) U (args E X Y p σ)
    have r := Measure.relDepth (GraphKit.Table.run a) V (args F Z W q τ)
    have ent : depth (entry e.succ.succ 1 0) = 24 := rfl
    simp only [P,testPair,value,test,depth_and,depth,depth_rename,ent]
    omega
  have s : depth (ex (ex P)) ≤ 8192 := by rw [depth_ex,depth_ex]; omega
  refine Force.pad (b.proveFrom (P:=ex (ex P)) run (GraphKit.Table.run a) 1 bound (by decide) (Calc.massRun a sa)
    (σ:=args E X Y p σ) (τ:=args F Z W q τ) live links s ?_) (by decide)
  intro m Δ f _ R R' t l v
  exact paired f size t l v

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingSignedCompute

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound
section





/-! # The graph of a bijection from a predecessor of κ lies in P³(λ)

Transitivity puts both coordinates of each row in λ. The singleton
and doubleton therefore lie in the first power, their Kuratowski pair
in the second and the entire graph in the third. This deduction uses
only the range clause of the bijection hypothesis and equality laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (transitiveFormula)
open SetArithmetic (rename three)
open Measure (Pr specialize take ap pad)
open Measure.Seed.Support (Env doubletonOut orCases recordF equality)
open Superhuge (subset both)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v t a k l : Fin n}

def graphTests : List (HF.Formula 7) :=
  [transitiveFormula 2, transitiveFormula 1, .mem 1 2, .mem 0 1,
    Superhuge.bijective 3 0 1, rename (three 4 2 0) Power.claim,
    rename (three 5 4 0) Power.claim, rename (three 6 5 0) Power.claim] ++ equality

private def power (u v : Fin n) : HF.Formula n :=
  .all (both (.mem 0 v.succ) (subset 0 u.succ))

private theorem includeSub (h : Pr Γ (power u v) 0) (s : Pr Γ (subset x u) d) :
    Pr Γ (.mem x v) (d+30) := by
  have hit : Pr Γ (both (.mem x v) (subset x u)) 2 :=
    specialize h x (of_decide_eq_true rfl)
  exact pad (ap (hit.right (of_decide_eq_true rfl)) s) (by omega)

private theorem intoLeft (h : Env Γ) (m : Pr Γ (.mem x u) d) :
    Pr (.eq z x :: Γ) (.mem z u) (d+20) := by
  have E := h.push (.eq z x)
  have eq : Pr (.eq z x :: Γ) (.eq z x) 0 := take List.mem_cons_self
  exact pad (ap (Env.mem E (Env.symm E eq) (Env.refl E u)) (Order.AtRank.extra _ m)) (by omega)

private theorem inPower (h : Env Γ) (l : Pr Γ (power u v) 0)
    (a : Pr Γ (.mem x u) d) (b : Pr Γ (.mem y u) d)
    (t : Pr Γ (doubleton x y z) 48) : Pr Γ (.mem z v) (d+160) := by
  let p := HF.Formula.mem 0 z.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  have E : Env Δ := h.next p
  have a' : Pr Δ (.mem x.succ u.succ) d := Order.AtRank.extra p (a.subst Fin.succ)
  have b' : Pr Δ (.mem y.succ u.succ) d := Order.AtRank.extra p (b.subst Fin.succ)
  have t' : Pr Δ (doubleton x.succ y.succ z.succ) 48 := Order.AtRank.extra p (t.subst Fin.succ)
  have cs := doubletonOut t' (w:=0) (take (d:=0) List.mem_cons_self)
  have item := orCases cs (intoLeft E a') (intoLeft E b')
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have sub : Pr Γ (subset z u) (d+130) :=
    item.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)
  exact includeSub l sub

private theorem pairIn (h : Env Γ) (l : Pr Γ (power u v) 0) (m : Pr Γ (power v t) 0)
    (a : Pr Γ (.mem x u) 100) (b : Pr Γ (.mem y u) 100)
    (row : Pr Γ (VonNeumannArithmetic.ordered x y z) 48) : Pr Γ (.mem z t) 516 := by
  let body : HF.Formula (n+2) := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} {d : Nat} (p : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (power u.succ.succ v.succ.succ) 0 := lift l
  have hi : Pr Θ (power v.succ.succ t.succ.succ) 0 := lift m
  have ax : Pr Θ (.mem x.succ.succ u.succ.succ) 100 := lift a
  have by' : Pr Θ (.mem y.succ.succ u.succ.succ) 100 := lift b
  have raw : Pr Θ body 0 := take List.mem_cons_self
  unfold body at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have i := inPower E lo ax ax (pad (raw.left (of_decide_eq_true rfl)) (by decide))
  have j := inPower E lo ax by' (rest.left (of_decide_eq_true rfl))
  have result := inPower E hi i j (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ t.succ) 468 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  change Pr Γ (ex (ex body)) 48 at row
  exact row.exE (q:=.mem z t) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem below (h : Pr Γ (transitiveFormula u) 0)
    (a : Pr Γ (.mem y u) 0) (b : Pr Γ (.mem x y) d) : Pr Γ (.mem x u) (d+10) := by
  have l := specialize h y (of_decide_eq_true rfl)
  have r := specialize (ap l a) x (of_decide_eq_true rfl)
  exact pad (ap r b) (by omega)

private theorem rowIn (h : Env Γ) (l₁ : Pr Γ (power l u) 0) (l₂ : Pr Γ (power u v) 0)
    (trL : Pr Γ (transitiveFormula l) 0) (trK : Pr Γ (transitiveFormula k) 0)
    (kl : Pr Γ (.mem k l) 0) (ak : Pr Γ (.mem a k) 0)
    (row : Pr Γ (ex (ex (recordF z a k))) 80) : Pr Γ (.mem z v) 612 := by
  let body := recordF z a k
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} (p : Pr Γ P 0) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) 0 :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (power l.succ.succ u.succ.succ) 0 := lift l₁
  have hi : Pr Θ (power u.succ.succ v.succ.succ) 0 := lift l₂
  have low : Pr Θ (transitiveFormula k.succ.succ) 0 := lift trK
  have high : Pr Θ (transitiveFormula l.succ.succ) 0 := lift trL
  have ka : Pr Θ (.mem a.succ.succ k.succ.succ) 0 := lift ak
  have lk : Pr Θ (.mem k.succ.succ l.succ.succ) 0 := lift kl
  have raw : Pr Θ (recordF z a k) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have xk := below low ka (raw.left (of_decide_eq_true rfl))
  have xl := below high lk xk
  have yl := below high lk (rest.left (of_decide_eq_true rfl))
  have result := pairIn E lo hi (pad xl (by decide)) (pad yl (by decide))
    (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ v.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact row.exE (q:=.mem z v) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem graphBound : Pr graphTests (.mem 3 6) 4000 := by
  have E : Env graphTests :=
    ⟨List.mem_append_right _ List.mem_cons_self,
     List.mem_append_right _ (.tail _ List.mem_cons_self),
     List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)),
     List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩
  have trL : Pr graphTests (transitiveFormula 2) 0 := take List.mem_cons_self
  have trK : Pr graphTests (transitiveFormula 1) 0 := take (.tail _ List.mem_cons_self)
  have kl : Pr graphTests (.mem 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have ak : Pr graphTests (.mem 0 1) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have law : Pr graphTests (Superhuge.bijective 3 0 1) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p₁ : Pr graphTests (power 2 4) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have p₂ : Pr graphTests (power 4 5) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have p₃ : Pr graphTests (power 5 6) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
  unfold Superhuge.bijective at law
  have fn := law.left (by decide +kernel)
  unfold Superhuge.mapOn at fn
  have rows : Pr graphTests (.all (.imp (.mem 0 4) (ex (ex (recordF 0 1 2))))) 72 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let hit := HF.Formula.mem (0 : Fin 8) 4
  let Δ := hit :: graphTests.map (rename Fin.succ)
  have lift {P : HF.Formula 7} (h : Pr graphTests P 0) : Pr Δ (rename Fin.succ P) 0 :=
    Order.AtRank.extra hit (h.subst Fin.succ)
  have recd : Pr Δ (ex (ex (recordF 0 1 2))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have part : Pr Δ (.mem 0 6) 612 := rowIn (l:=3) (u:=5) (a:=1) (k:=2) (E.next hit)
    (lift p₁) (lift p₂) (lift trL) (lift trK) (lift kl) (lift ak) recd
  have sub : Pr graphTests (subset 3 5) 618 := part.impI.allI.enlarge (by decide) le_rfl
  exact pad (includeSub p₃ sub) (by decide)

/-! ## Forcing the graph bound at the same seven names -/
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Force.trRename from Hub.CodeSiteTagRank
variable {h : Nat} {w : Site n} {ρ : Fin 7 → Fin n} {p : Fin n}

attribute [local irreducible] Force.tr

private theorem literalLaw {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

private theorem room : ∀ q ∈ graphTests, depth q ≤ 2^220 := by
  simp only [graphTests,equality,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem boundAt (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (names : ∀ j, Pf Γ (Force.named w (ρ j)) T)
    (large : Pf Γ (tr w p ρ (transitiveFormula 2)) (310*T))
    (small : Pf Γ (tr w p ρ (transitiveFormula 1)) (310*T))
    (kl : Pf Γ (tr w p ρ (.mem 1 2)) (310*T))
    (ak : Pf Γ (tr w p ρ (.mem 0 1)) (310*T))
    (bij : Pf Γ (tr w p ρ (Superhuge.bijective 3 0 1)) (310*T))
    (p₁ : Pf Γ (tr w p ρ (rename (three 4 2 0) Power.claim)) (310*T))
    (p₂ : Pf Γ (tr w p ρ (rename (three 5 4 0) Power.claim)) (310*T))
    (p₃ : Pf Γ (tr w p ρ (rename (three 6 5 0) Power.claim)) (310*T)) :
    Pf Γ (tr w p ρ (.mem 3 6)) (311*T) := by
  have eq : ForcedUnique.Equalities Γ w p (310*T) := ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ graphTests (310*T) := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [graphTests,equality,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact large
    · exact small
    · exact kl
    · exact ak
    · exact bij
    · exact p₁
    · exact p₂
    · exact p₃
    · exact literalLaw eq.refl
    · exact literalLaw eq.symm
    · exact literalLaw eq.trans
    · exact literalLaw eq.mem
  exact Force.pad (b.force graphBound le_rfl room A.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestRange
section


/-! # The range of the restriction at λ

The graph witnessing the order type of the seed s is the restriction
of the trace J to λ. Retain just its bijection law and inclusion in J.
Totality proves enumeration, and surjectivity gives the preimages used
by regression, with the very same seed and graph at every index. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Hub.CodeSiteTagRank

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

private theorem liftEntry (sub : Pr Γ (subset j J) 0) (r : Pr Γ (entry j x y) 24) :
    Pr Γ (entry J x y) 109 := by
  let A := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 j.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  have t : Pr Δ A 0 := take List.mem_cons_self
  have u : Pr Δ (subset j.succ J.succ) 0 := move (Order.added A Γ) sub
  have inside : Pr Δ (.mem 0 J.succ) 25 :=
    ap (specialize u 0 (of_decide_eq_true rfl)) (t.right (of_decide_eq_true rfl))
  have entry' := (t.left (of_decide_eq_true rfl)).andI inside (of_decide_eq_true rfl)
  exact r.exE (q:=entry J x y) (entry'.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem bound (j l s : Fin n) : depth (bijective j l s) ≤ 1024 := by
  change depth (rename (three j l s) (bijective 0 1 2)) ≤ 1024
  rw [GraphKit.depth_rename]
  decide +kernel

private theorem split {p q : HF.Formula n}
    (a : Pr Γ (andF p q) h) (b : depth (andF p q) ≤ 1024) :
    (Pr Γ p (h+24) ∧ depth p ≤ 1024) ∧ (Pr Γ q (h+24) ∧ depth q ≤ 1024) := by
  have s := Measure.cost b
  rw [GraphKit.depth_and] at b
  exact ⟨⟨a.left s,by omega⟩,⟨a.right s,by omega⟩⟩

private theorem enumerate (b : Pr Γ (bijective j l s) 0) (sub : Pr Γ (subset j J) 0) :
    Pr Γ (enumerates J s l) 199 := by
  let a := HF.Formula.mem 0 l.succ
  let Δ := a :: Γ.map (rename Fin.succ)
  let B := andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0)
  let Θ := B :: Δ.map (rename Fin.succ)
  have b' := (split b (bound ..)).1
  have c := (split b'.1 b'.2).2
  have total : Pr Γ (.all (.imp (.mem 0 l.succ) (ex B))) 72 := (split c.1 c.2).1.1
  have atArg : Pr Δ (a.imp (ex B)) 74 :=
    (total.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).enlarge (of_decide_eq_true rfl) le_rfl
  have val := ap atArg (take (d:=0) List.mem_cons_self)
  have found : Pr Θ B 0 := take List.mem_cons_self
  have t : Pr Θ (subset j.succ.succ J.succ.succ) 0 :=
    move (Force.comp (Order.added a Γ) (Order.added B Δ)) sub
  have ent := liftEntry (x:=1) (y:=0) t (found.right (of_decide_eq_true rfl))
  have answer := ent.andI (found.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have result : Pr Δ (point J.succ s.succ 0) 193 :=
    val.exE (answer.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (result.impI.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) le_rfl

private theorem cover (b : Pr Γ (bijective j l s) 0) (sub : Pr Γ (subset j J) 0) :
    Pr Γ (covers J s l) 199 := by
  let a := HF.Formula.mem 0 s.succ
  let Δ := a :: Γ.map (rename Fin.succ)
  let B := andF (.mem 0 l.succ.succ) (entry j.succ.succ 0 1)
  let Θ := B :: Δ.map (rename Fin.succ)
  have b' := (split b (bound ..)).2
  have onto : Pr Γ (.all (.imp (.mem 0 s.succ) (ex B))) 48 := (split b'.1 b'.2).1.1
  have atArg : Pr Δ (a.imp (ex B)) 50 :=
    (onto.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).enlarge (of_decide_eq_true rfl) le_rfl
  have val := ap atArg (take (d:=0) List.mem_cons_self)
  have found : Pr Θ B 0 := take List.mem_cons_self
  have t : Pr Θ (subset j.succ.succ J.succ.succ) 0 :=
    move (Force.comp (Order.added a Γ) (Order.added B Δ)) sub
  have ent := liftEntry (x:=0) (y:=1) t (found.right (of_decide_eq_true rfl))
  have answer := (found.left (of_decide_eq_true rfl)).andI ent (of_decide_eq_true rfl)
  have result : Pr Δ (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1))) 193 :=
    val.exE (answer.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (result.impI.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) le_rfl

private def rangeTests : List (HF.Formula 4) := [bijective 0 1 2, subset 0 3]

private theorem size : ∀ v ∈ rangeTests, depth v ≤ 2^220 := by
  simp only [rangeTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] Force.tr

/-- The representative j need not be one of the seven final names. -/
theorem range (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (named : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (live : Pf Γ (Force.named w j) T)
    (bij : Pf Γ (tr w p (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) h)
    (sub : Pf Γ (tr w p (two j (ρ 5)) (subset 0 1)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p ρ (enumerates 5 6 2)) (h+3980) ∧
    Pf Γ (tr w p ρ (covers 5 6 2)) (h+3980) := by
  let σ : Fin 4 → Fin n := Fin.cases j (three (ρ 2) (ρ 6) (ρ 5))
  have env : Bundle.Ready Γ w p σ rangeTests h := by
    refine ⟨⟨fun q mem => ?_⟩,vp,?_⟩
    · rcases List.mem_cons.mp mem with rfl | m
      · rw [show bijective (0 : Fin 4) 1 2 = rename (three 0 1 2) (bijective 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact bij
      · obtain rfl := List.mem_singleton.mp m
        rw [show subset (0 : Fin 4) 3 = rename (two 0 3) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
    · exact Fin.cases live (Fin.cases (named 2) (Fin.cases (named 6) (fun _ => named 5)))
  have b : Pr rangeTests (bijective 0 1 2) 0 := take List.mem_cons_self
  have u : Pr rangeTests (subset 0 3) 0 := take (.tail _ List.mem_cons_self)
  have e := env.force (enumerate b u) le_rfl size laws room
  have c := env.force (cover b u) le_rfl size laws room
  rw [show enumerates (3 : Fin 4) 2 1 = rename (three 3 2 1) (enumerates 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at e
  rw [show covers (3 : Fin 4) 2 1 = rename (three 3 2 1) (covers 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at c
  rw [show enumerates (5 : Fin 7) 6 2 = rename (three 5 6 2) (enumerates 0 1 2) from rfl,
    show covers (5 : Fin 7) 6 2 = rename (three 5 6 2) (covers 0 1 2) from rfl,
    Force.trRename,Force.trRename,SetArithmetic.three_map]
  exact ⟨e,c⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestRange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairName
section





/-! # Interpreting the ordered pair of two names

The doubleton test quantifies over all live names. Its proof specializes
the membership equivalence at a fresh argument without a region guard.
The outer doubleton has both inner names active, so closure supplies
their liveness. The three doubleton equations give the ordered pair by
ordinary existential introduction under the forcing translation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T K get pad comp carry named tr)
open private Line.rename_comp from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin n → Fin m} {α : Fin 19 → Fin n} {w : Force.Site n}
  {B W M δ V p x y z c u v a b : Fin n}
local notation "op" => VonNeumannArithmetic.ordered
open private PairRows.point from Hub.CodeSiteRankPairReverse
open private Listing.basis from Hub.CodeSiteBuildRows
open private Force.trRename from Hub.CodeSiteTagRank
open Force (Bundle carryValid)

/-! The regular level V may be higher than the lower listing. The two
tags and their ordered pair belong to V. The requested doubleton is a
component of that ordered pair, so it too belongs to V. Raise its
membership to the final level and certify liveness from the two rows. -/
open private PairRows.withTags PairRows.below
  from Hub.CodeSiteRankPairLive
open private setupLaws from Hub.CodeSearchProject
open private Line.rename_and Line.rename_ex from Hub.ClassCost
open Order.Compose (Hit Goal done)

private theorem renDouble (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (doubleton x y z) = doubleton (f x) (f y) (f z) := rfl

private theorem renEmpty (f : Fin n → Fin m) (x : Fin n) :
    rename f (empty x) = empty (f x) := rfl

private theorem ofRows (rows : PairRows Γ x y z) : Goal Γ (dbl x y z) 156 := by
  obtain ⟨c,a,b,vac,pa,pb,row⟩ := rows
  unfold dbl
  refine Goal.witness c ?_
  rw [Line.rename_ex, Line.rename_ex]
  refine Goal.witness a ?_
  rw [Line.rename_ex]
  refine Goal.witness b ?_
  simp only [Line.rename_and,renEmpty,Decide.Graph.orderedEq,renDouble]
  exact (done vac).leftRight ((done pa).leftRight ((done pb).leftRight (done row)))

private theorem ofThree (l : PairRows Γ x x u) (r : PairRows Γ x y v)
    (s : PairRows Γ u v z) : Pf Γ (pair x y z) 228 := by
  have a : Goal Γ (pair x y z) 228 := by
    unfold pair
    refine Goal.witness u ?_
    rw [Line.rename_ex]
    refine Goal.witness v ?_
    simp only [Line.rename_and,renDbl]
    exact (ofRows l).leftRight ((ofRows r).leftRight (ofRows s))
  exact a ((pairDepth ..).trans (by decide))

private theorem shorten (h : Inside Γ w V x T)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Inside Δ w V x 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d T+6) := by
  let P := HF.Formula.mem x V
  let Q := named w x
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have b := go i ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  apply (h.low.cut ((Order.extra P h.live).cut b)).enlarge
  · simp only [price,K,Force.named,depth]
    omega
  omega

private theorem certify (un : Universe Γ α B W M) (k : Decide.Family.Laws Γ)
    (F : Decide.CheckRank.Frame Γ δ V) (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x 0) (ly : Inside Γ (targetSite α) V y 0)
    (h : PairRows Γ x y z) (lo : Pf Γ (.mem z V) (2^224)) :
    Inside Γ (targetSite α) V z T := by
  let P := HF.Formula.mem z V
  have i := Force.addContext Γ P
  have a := (un.map i).data
  have u := Decide.CheckRank.memberIn (y:=z) (e:=0) (F.map i) a.high (carry i sm)
    (get List.mem_cons_self)
  have rows : Live.Rows (P::Γ) (targetSite α) z :=
    (h.map i).rows (k.map i).nums.eq (carry i lx.live) (carry i ly.live)
  have n := Live.ofRows a (k.map i).pair (k.map i).unions rows (pad u (by decide))
  exact ⟨pad lo (by decide),pad (n.inlineProof lo) (by decide)⟩

private theorem withDouble (un : Universe Γ α B W M) (k : Decide.Family.Laws Γ)
    (F : Decide.CheckRank.Frame Γ δ V) (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x T) (ly : Inside Γ (targetSite α) V y T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f V) z T →
      PairRows Δ (f x) (f y) z → Pf Δ .bot d) : Pf Γ .bot (max d T+1200) := by
  refine pad (shorten (d:=max d T+1160) lx ?_) (by omega)
  intro Δ i x₀
  refine pad (shorten (d:=d+1150) (ly.map i) ?_) (by omega)
  intro Θ j y₀
  have ij := comp i j
  refine pad (PairRows.withTags (d:=d+96) (k.map ij) x y ?_) (by omega)
  intro m Ξ f r c a b t vac left right outer
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) outer (of_decide_eq_true rfl) ?_
  intro l Λ g s u z part
  have ext := comp r s
  have e := comp ij ext
  have a₀ := x₀.map (comp j ext)
  have b₀ := y₀.map ext
  have rows : PairRows Λ (g (f x)) (g (f y)) z :=
    ⟨g c,g a,g b,carry s vac,carry s left,carry s right,part.both⟩
  have bound := PairRows.below (c:=g c) (F.map e) (k.map e) (carry s vac)
    (pad a₀.low (by decide)) (pad b₀.low (by decide)) (carry s left) (carry s right)
    (carry s outer) part
  exact go e z (certify (un.map e) (k.map e) (F.map e) (carry e sm) a₀ b₀ rows bound) rows

theorem withName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α B W M) (F : Decide.CheckRank.Frame Γ δ V)
    (sm : Pf Γ (.mem δ (α 11)) 24)
    (lx : Inside Γ (targetSite α) V x T) (ly : Inside Γ (targetSite α) V y T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f V) z T →
      Pf Δ (pair (f x) (f y) z) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (20*T)+2^180) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (withDouble (d:=max d T+2800) un k F sm lx lx ?_) (by omega)
  intro m Δ f i u nu left
  refine pad (withDouble (d:=max d T+1500) (un.map i) (k.map i) (F.map i)
    (carry i sm) (lx.map i) (ly.map i) ?_) (by omega)
  intro l Θ g j v nv right
  have ij := comp i j
  refine pad (withDouble (d:=228+d) (un.map ij) (k.map ij) (F.map ij)
    (carry ij sm) (nu.map j) nv ?_) (by omega)
  intro o A h r z nz outer
  have rr := ofThree (left.map (comp j r)) (right.map r) outer
  have step := Force.addContext A (pair (h (g (f x))) (h (g (f y))) z)
  have out := go (comp (comp ij r) step) z (nz.map step) (get List.mem_cons_self)
  exact out.inlineProof rr

private theorem openHit {P : HF.Formula (n+1)} {h : Nat} (p : Hit Γ (ex P) h)
    (go : ∀ {Δ}, Force.extend Fin.succ Γ Δ → Hit Δ P 0 → Pf Δ .bot d) :
    Pf Γ .bot (max h d + 48) :=
  p.elim (p:=.bot) (e:=d) (done (go (Order.added P Γ) p.opened)) (of_decide_eq_true rfl)

private theorem dblDepth (x y z : Fin n) : depth (dbl x y z) ≤ 430 := by
  change depth (rename (three x y z) (dbl 0 1 2)) ≤ 430
  rw [GraphKit.depth_rename]
  decide +kernel

private theorem readDbl (r : Pf Γ (dbl x y z) 48)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      PairRows Δ (f x) (f y) (f z) → Pf Δ .bot d) : Pf Γ .bot (d+400) := by
  have start := Hit.mk r (dblDepth ..)
  refine pad (openHit (d:=d+330) start ?_) (by omega)
  intro Δ i t
  refine pad (openHit (d:=d+275) t ?_) (by omega)
  intro Θ j u
  refine pad (openHit (d:=d+216) u ?_) (by omega)
  intro Ξ k h
  let P := empty (2 : Fin (n+3))
  let Q := op x.succ.succ.succ 2 1
  let R := op y.succ.succ.succ 2 0
  let S := doubleton 1 0 z.succ.succ.succ
  have e : Force.extend id Ξ (S::R::Q::P::Ξ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ (.tail _ m)))
  have ans := go (comp (comp i j) (comp k e)) ⟨2,1,0,
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self),
    get List.mem_cons_self⟩
  have hl := h.left.pf
  have q := h.right.left.pf
  have a := h.right.right.left.pf
  have b := h.right.right.right.pf
  exact pad ((((ans.inlineProof (Order.extra R (Order.extra Q (Order.extra P b)))).inlineProof
    (Order.extra Q (Order.extra P a))).inlineProof (Order.extra P q)).inlineProof hl) (by omega)

private theorem readPair (pr : Pf Γ (pair x y z) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u v, PairRows Δ (f x) (f x) u → PairRows Δ (f x) (f y) v →
      PairRows Δ u v (f z) → Pf Δ .bot d) : Pf Γ .bot (max d T + 1300) := by
  have start := Hit.mk pr ((pairDepth ..).trans (by decide))
  refine pad (openHit (d:=d+1248) start ?_) (by omega)
  intro Δ i t
  refine pad (openHit (d:=d+1200) t ?_) (by omega)
  intro Θ j h
  have a := h.left.pf
  have c := h.right.left.pf
  have r := h.right.right.pf
  refine readDbl (d:=d+800) (x:=x.succ.succ) (y:=x.succ.succ) (z:=1) (pad a (by decide)) ?_
  intro m Ξ f k left
  have q := carry k c
  rw [renDbl] at q
  refine readDbl (d:=d+400) q ?_
  intro l Λ g w right
  have u := comp k w
  have s := carry u r
  rw [renDbl] at s
  refine readDbl (d:=d) s ?_
  intro o A e b outer
  exact go (comp (comp i j) (comp u b)) (e (g (f 1))) (e (g (f 0)))
    (left.map (comp w b)) (right.map b) outer

open Measure (Pr take)
attribute [local irreducible] Force.tr

/-- The pointwise argument of the rank pairing proof is valid for
every live argument, including a name outside the original listing. -/
theorem unguarded (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (r : PairRows Γ x y z) :
    Pf Γ (tr w p (three x y z) (doubleton 0 1 2)) (9*T) := by
  unfold doubleton
  refine pad (Decide.forallI (d:=2^247+9110) (by decide) ?_) (by decide)
  intro m Δ f i a _
  have D := A.map i
  have v := carryValid i vp
  have left := Force.ap (D.here.refl (f p) (f x)) v
  have right := Force.ap (D.here.refl (f p) (f y)) v
  let σ : Fin 5 → Fin m := Fin.cases a (Fin.cases (f z) (three (f y) (f x) (f x)))
  have h := PairRows.point D (E.map i) σ (r.map i) v
    (pad left (by decide)) (pad right (by decide))
  unfold tr at h ⊢
  exact h

private def equations : List (HF.Formula 5) :=
  [doubleton 2 2 1, doubleton 2 3 0, doubleton 1 0 4]

private theorem assemble : Pr equations (op 2 3 4) 72 := by
  have l : Pr equations (doubleton 2 2 1) 0 := take List.mem_cons_self
  have r : Pr equations (doubleton 2 3 0) 0 := take (.tail _ List.mem_cons_self)
  have k : Pr equations (doubleton 1 0 4) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have h : Pr equations (ex (andF (doubleton 3 3 2)
      (andF (doubleton 3 4 0) (doubleton 2 0 5)))) 60 :=
    Deriv.exI 0 (l.andI (r.andI k (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  exact Deriv.exI 1 h (by decide +kernel)

private theorem sizes : ∀ u ∈ equations, depth u ≤ 2^220 := by
  simp only [equations,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem atThree (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (nz : Pf Γ (named w z) T) (nu : Pf Γ (named w u) T) (nv : Pf Γ (named w v) T)
    (left : PairRows Γ x x u) (right : PairRows Γ x y v) (outer : PairRows Γ u v z) :
    Pf Γ (tr w p (three x y z) (op 0 1 2)) (10*T) := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases u (three x y z))
  have r : Bundle.Ready Γ w p σ equations (9*T) := by
    refine ⟨⟨fun q h => ?_⟩,pad vp (by decide),Fin.cases nv (Fin.cases nu
      (Fin.cases nx (Fin.cases ny (fun _ => nz))))⟩
    simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · rw [show doubleton (2 : Fin 5) 2 1 =
        rename (three 2 2 1) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp left
    · rw [show doubleton (2 : Fin 5) 3 0 =
        rename (three 2 3 0) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp right
    · rw [show doubleton (1 : Fin 5) 0 4 =
        rename (three 1 0 4) (doubleton 0 1 2) from rfl,Force.trRename,SetArithmetic.three_map]
      exact unguarded A E vp outer
  have t := r.force assemble le_rfl sizes A.order (by decide)
  rw [show op (2 : Fin 5) 3 4 = rename (three 2 3 4) (op 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at t
  exact pad t (by decide)

private theorem deny (A : Foundation.Data Γ w) (E : Order.EqEnv Γ) (C : Decide.NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T) (nz : Pf Γ (named w z) 512)
    (left : PairRows Γ x x u) (right : PairRows Γ x y v) (outer : PairRows Γ u v z)
    (no : Pf Γ ((tr w p (three x y z) (op 0 1 2)).imp .bot) 0) :
    Pf Γ .bot (11*T) := by
  have same : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  obtain ⟨l,r⟩ := outer.both E w p
  have lu := C same p z u vp nz l
  have lv := C same p z v vp nz r
  let P := named w u
  let Q := named w v
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have yes := atThree (A.map i) (E.map i) (carryValid i vp) (carry i nx) (carry i ny)
    (pad (carry i nz) (by decide)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (left.map i) (right.map i) (outer.map i)
  have bad := Force.ap (Order.extra Q (Order.extra P no)) yes
  apply (lu.cut ((Order.extra P lv).cut bad)).enlarge _ (by decide)
  simp only [price,K,Force.named,depth]
  omega

theorem force (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α B W M) (vp : Pf Γ (Force.valid (targetSite α) p) T)
    (nx : Pf Γ (named (targetSite α) x) T) (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T) (pr : Pf Γ (pair x y z) T) :
    Pf Γ (tr (targetSite α) p (three x y z) (op 0 1 2)) (15*T) := by
  let Q := tr (targetSite α) p (three x y z) (op 0 1 2)
  let P := Q.imp .bot
  let N := named (targetSite α) z
  let V := Force.valid (targetSite α) p
  let Δ := V::N::P::Γ
  have i : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ m))
  have no : Pf Δ P 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have live : Pf Δ N 512 := get (.tail _ List.mem_cons_self)
  have valid : Pf Δ V 512 := get List.mem_cons_self
  have bad : Pf Δ .bot (max (11*T) T+1300) := by
    refine readPair (d:=11*T) (x:=x) (y:=y) (z:=z) (Order.extra V
      (Order.extra N (Order.extra P pr))) ?_
    intro m Θ f j u v left right outer
    have k := comp i j
    have g := un.map k
    have neg := carry j no
    unfold P Q at neg
    rw [rename,tr,Line.Ground.renameTranslate,SetArithmetic.three_map] at neg
    exact deny (Listing.basis (comp e k)) g.data.low.ground.equality g.closure
      (carryValid j valid) (carry k nx) (carry k ny) (carry j live) left right outer
      (by unfold tr; exact neg)
  have out := (bad.inlineProof (Order.extra N (Order.extra P vp))).inlineProof (Order.extra P nz)
  apply out.impI.classical.enlarge _ (by decide)
  have bound := lowTr (a:=op 0 1 2) (targetSite α) p (three x y z) (by decide)
  simp only [Q,P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairName

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBase
section


/-! # Selection predicates for binary intersections, relative complements and cones -/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Slices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Measure.Seed

def test (z : Slice) : HF.Formula 5 := literal z 0 1

def filters : List (HF.Formula 5) := [test .meet, test .complement, test .cone]

theorem small : ∀ q ∈ filters, depth q ≤ 210 := by
  simp only [filters,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem funded (z : Slice) : test z ∈ filters := by
  cases z <;> simp [filters]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Slices
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberBase
section


/-! # The separation predicate for a fiber of a graph

Select x from a using the graph g and index i as the two parameters.
-/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Fiber
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)

def test : HF.Formula 5 := entry 1 0 2

theorem small : depth test ≤ 210 := by decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Fiber
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberBase
