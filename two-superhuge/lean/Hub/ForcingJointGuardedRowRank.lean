import Hub.CodeSiteChooseRows
import Hub.CodeJointReverseRows
import Hub.ForcingJointSub
import Hub.CodeJointMember
import Hub.ForcingHierarchyGuard
import Hub.CodeSearchAdjoinPatch
import Hub.ForcingJointSetup
import Hub.CodeFamilyCleanValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank
section


/-! # The union of two arbitrary elements of a regular level

Read a bound on all the members of each guard from its level
certificate. These are also bounds on the rows in that level,
so the rank part of the support calculation supplies a common bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF dep_step dep_con)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (unionF rowF consistentF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (join Unions makeSet)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g p i τ δ T V : Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open private Ordinals.allRows from Hub.ForcingJointSetup
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem cutHere {P : HF.Formula n} (h : Pf Γ P d) (s : depth P ≤ 430)
    (t : depth Q ≤ 430) (q : Pf (P :: Γ) Q e) : Pf Γ Q (max d e + 3) := by
  apply (h.cut q).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem sizeRanks (x s : Fin n) : depth (ranks x s) ≤ 430 := by
  have a := dep_in (0 : Fin (n+2)) s.succ.succ
  have b := dep_in (0 : Fin (n+2)) (Fin.succ 0)
  simp only [ranks,rank,depth_ex,depth_and,depth]
  omega

private theorem restrictBound (v : Hit Γ (bounded x t) 24) (s : Fin n) :
    Goal Γ (rank x s t) 35 := by
  let p := HF.Formula.mem 0 x.succ
  have h := ((v.fresh.under p).ap (get (d:=0) List.mem_cons_self)).under (inLevelF 0 s.succ)
  exact (done h.pf).imp.imp.all

private theorem rootRanks (k : Ground Γ) (reg : Pf Γ (regularF s) 24)
    (h : Pf Γ (inLevelF x s) 0) : Pf Γ (ranks x s) (2^101) := by
  have l := Hit.mk (lowerOfIn (k.uniformAt (ordOfReg reg)) h) (small (lowerDepth x s))
  apply pad (d:=max (2^100+131) 71+48) _ (by decide)
  refine l.elim (e:=71) ?_ (sizeRanks x s)
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  refine Goal.witness (d:=59) 0 ?_
  rw [Line.rename_and,renRank]
  exact (done l.opened.left.pf).leftRight (restrictBound l.opened.right s.succ)

private theorem joinedRanks (k : Ordinals.Inputs Γ) (reg : Pf Γ (regularF s) 24)
    (ax : Pf Γ (inLevelF x s) 0) (ay : Pf Γ (inLevelF y s) 0)
    (cv : Pf Γ (cover x y z) 256) : Hit Γ (ranks z s) (2^111) := by
  let P := ranks x s
  let Q := ranks y s
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Force.comp (push Γ P) (push _ Q)
  have u : Pf Ξ (ranks z s) (2^110+170) := Ordinals.combineRank (k.map i)
    (extra _ (extra _ cv)) (ordOfReg (extra _ (extra _ reg)))
    ⟨get (.tail _ List.mem_cons_self),sizeRanks ..⟩ ⟨get List.mem_cons_self,sizeRanks ..⟩
    (sizeRanks ..)
  have a := cutHere (extra P (rootRanks k.ground reg ay)) (sizeRanks ..) (sizeRanks ..) u
  exact ⟨pad (cutHere (rootRanks k.ground reg ax) (sizeRanks ..) (sizeRanks ..) a)
    (by decide),sizeRanks ..⟩

theorem inside (k : Ordinals.Inputs Γ) (reg : Pf Γ (regularF s) 24)
    (ax : Pf Γ (inLevelF x s) 0) (ay : Pf Γ (inLevelF y s) 0)
    (cv : Pf Γ (cover x y z) 256) : Pf Γ (inLevelF z s) (2^112) := by
  have o := ordOfReg reg
  have h := joinedRanks k reg ax ay cv
  let P := andF (.mem 0 s.succ) (rank z.succ s.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := Ordinals.allRows (u:=0) (z:=z.succ) (k.ground.map i) ord
    (Rank.carryIn i (pad ax (by decide)))
    (Rank.carryIn i (pad ay (by decide))) (carry i cv) h.opened.right
  have l := lowerOfBound h.opened.left.pf u
  have low : Pf Γ (lowerBound z s) (2^111+48) := by
    refine h.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact pad (fromLower k.ground o (Decide.NameChild.existsLevel ax) low) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow
section



/-! # Constructing a row with a strengthened guard

First install the union and its level certificate. Form the three
ordered pairs in that context. The row is in the larger regular level
even though the two guards need only belong to the smaller level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF dep_step dep_con)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (unionF rowF consistentF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (join Unions makeSet)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g p i τ δ T V : Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open private Joint.regularRow from Hub.ForcingJointLift
open Greatest.Permutation.Total (assembleRow)

private theorem witness {P : HF.Formula (n+1)}
    (h : Pf Γ (ex P) d) (s : depth (ex P) ≤ 430) (sq : depth Q ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ P 0 → Pf Ξ (rename Fin.succ Q) e) : Pf Γ Q (max d e+48) :=
  (Hit.mk h s).elim (done (body (added P Γ) (get List.mem_cons_self))) sq

private theorem put {P : HF.Formula n}
    (h : Pf Γ P d) (s : depth P ≤ 430) (sq : depth Q ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ → Pf Ξ P 0 → Pf Ξ Q e) :
    Pf Γ Q (max d e+3) :=
  cutHere h s sq (body (push Γ P) (get List.mem_cons_self))

theorem withUnion (laws : Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (un : Unions Γ) (reg : Pf Γ (regularF τ) 24)
    (na : Pf Γ (inLevelF a τ) 0) (np : Pf Γ (inLevelF p τ) 0)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (unionF (f a) (f p) b) 0 →
      Pf Δ (inLevelF b (f τ)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^120) := by
  apply pad (d:=max 4 (max 2 (max 300 (max (2^112) d+3)+3)+48)+48) _ (by omega)
  refine witness (makeSet pair a p) (of_decide_eq_true rfl) sz ?_
  intro Ξ i dbl
  have sz₁ := (depth_rename Fin.succ Q).le.trans sz
  refine witness ((un.map i).give 0) (of_decide_eq_true rfl) sz₁ ?_
  intro Θ j h
  let f := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have u : Force.extend f Γ Θ := Force.comp i j
  have E := (laws.map u).ground.equality
  have c : Pf Θ (doubleton (f a) (f p) 1) 0 := carry j dbl
  have cv : Pf Θ (cover (f a) (f p) 0) 256 :=
    pad (Ordinals.coverJoin E c h) (by decide)
  have l := Ordinals.subJoin (E.leftMem (pad c (by decide))) h
  have r := Ordinals.subJoin (E.rightMem (pad c (by decide))) h
  have reg' := carry u reg
  rw [renReg] at reg'
  have rank := inside (laws.map u) reg' (Rank.carryIn u na) (Rank.carryIn u np) cv
  rw [Line.rename_comp]
  have q : depth (rename f Q) ≤ 430 := (depth_rename f Q).le.trans sz
  refine put (joined cv l r) (of_decide_eq_true rfl) q ?_
  intro Λ k join
  refine put (Rank.carryIn k rank) (small (dep_in ..)) q ?_
  intro Ψ l loc
  have link := Force.comp u (Force.comp k l)
  have j' : Pf Ψ (unionF (f a) (f p) 0) 0 := carry l join
  have out := body link 0 j' loc
  exact out

private theorem withRow (pair : pairLaw n ∈ Γ) (τ i x b : Fin n)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ w, Pf Δ (rowF w (f τ) (f i) (f x) (f b)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+600) := by
  apply pad (d:=max 228 (max 228 (max 228 (max 96 d+3)+48)+48)+48) _ (by omega)
  refine witness (makePairs pair τ i) (of_decide_eq_true rfl) sz ?_
  intro Ξ j l
  have sz₁ := (depth_rename Fin.succ Q).le.trans sz
  refine witness (makePairs (Decide.Graph.carryPair j pair) x.succ b.succ)
    (of_decide_eq_true rfl) sz₁ ?_
  intro Θ k r
  have sz₂ := (depth_rename Fin.succ _).le.trans sz₁
  refine witness (makePairs (Decide.Graph.carryPair (Force.comp j k) pair) 1 0)
    (of_decide_eq_true rfl) sz₂ ?_
  intro Λ h w
  let f := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have g : Force.extend f Γ Λ := Force.comp (Force.comp j k) h
  have c : Pf Λ (ordered (f τ) (f i) 2) 24 :=
    pad (carry (Force.comp k h) l) (by decide)
  have a : Pf Λ (ordered (f x) (f b) 1) 24 := pad (carry h r) (by decide)
  have y : Pf Λ (ordered 2 1 0) 24 := pad w (by decide)
  rw [Line.rename_comp,Line.rename_comp]
  refine put (assembleRow c a y) (of_decide_eq_true rfl)
    ((depth_rename f Q).le.trans sz) ?_
  intro Ψ u row
  have link := Force.comp g u
  have out := body link 0 row
  exact out

theorem withGuardedRow (laws : Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ b w, Pf Δ (unionF (g a) (g p) b) 0 →
      Pf Δ (inLevelF b (g τ)) 0 → Pf Δ (rowF w (g τ) (g i) (g x) b) 0 →
      Pf Δ (.mem w (g V)) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d + 2^180) := by
  apply pad (d:=d+2^150+600+2^120) _ (by omega)
  refine withUnion (d:=d+2^150+600) laws pair un K.reg na np sz ?_
  intro m Δ f j b joined member
  refine withRow (d:=d+2^150) (Decide.Graph.carryPair j pair) (f τ) (f i) (f x) b
    ((depth_rename f Q).le.trans sz) ?_
  intro l Ξ g h w row
  have u := Force.comp j h
  have t := W.map u
  have lt' := carry u lt
  have ix' := carry u ix
  have nx' := Rank.carryIn u nx
  have na' := Rank.carryIn h member
  have bound := Joint.regularRow t lt'
    (w:=w) (j:=g (f i)) (y:=g (f x)) (a:=g b) ⟨row,of_decide_eq_true rfl⟩
    ix' nx' na'
  have mem := memOfIn (t.ground.uniformAt (ordOfReg t.reg)) t.lev bound
  rw [Line.rename_comp]
  apply pad (d:=max (2^148+130) d+3) _ (by omega)
  refine put mem (of_decide_eq_true rfl) ((depth_rename (g ∘ f) Q).le.trans sz) ?_
  intro Ψ a' live
  have o : Pf Ξ (unionF (g (f a)) (g (f p)) (g b)) 0 := carry h joined
  have link := Force.comp u a'
  have nb := Rank.carryIn a' na'
  have joined' : Pf Ψ (unionF (g (f a)) (g (f p)) (g b)) 0 := carry a' o
  have row' : Pf Ψ (rowF w (g (f τ)) (g (f i)) (g (f x)) (g b)) 0 := carry a' row
  have out := body link (g b) w joined' nb row' live
  exact out

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTrigger
section



/-! # Firing the mixed guard

The later source row and the selector determine a strengthened row
of the mixed set. A common refinement of the two guard conditions
fires that exact row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

theorem withInserted (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ b w, Pf Δ (unionF (j a) (j p) b) 0 →
      Pf Δ (inLevelF b (j τ)) 0 → Pf Δ (rowF w (j τ) (j i) (j x) b) 0 →
      Pf Δ (.mem w (j M)) 255 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^180) := by
  refine Joint.GuardRow.withGuardedRow laws pair un K W lt ix nx na np sz ?_
  intro m Δ j ext b w union ib row vw
  have o := carry ext h
  rw [specMap] at o
  have r : Guard Δ (j B) (j D) (j η) (j e) w (j p) (j y) (j τ) (j i) (j x) (j a) b 0 :=
    ⟨carry ext hp,carry ext hy,carry ext link,carry ext later,carry ext src,union,row⟩
  exact body ext b w union ib row (insert o vw r)

theorem contain (live : Pf Γ (.mem w M) d) (row : Pf Γ (rowF w τ i x b) 0) :
    Pf Γ (hasF M τ i x b) (d+36) := by
  refine Goal.witness (P:=andF (.mem 0 M.succ) (rowF 0 τ.succ i.succ x.succ b.succ))
    (d:=d+24) w ?_ (of_decide_eq_true rfl)
  rw [Line.rename_and,rename,renRow]
  exact ((done live).leftRight (done row)).raise (by omega)

theorem withTrigger (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ b, Pf Δ (unionF (j a) (j p) b) 0 →
      Pf Δ (inLevelF b (j τ)) 0 → Pf Δ (hasF (j M) (j τ) (j i) (j x) b) 0 →
      Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^181) := by
  apply pad (d:=291+d+2^180) _ (by omega)
  refine withInserted laws pair un K W lt ix nx na np h hp hy link later src sz ?_
  intro m Δ j ext b w union ib row live
  let P := hasF (j M) (j τ) (j i) (j x) b
  have n := body (Force.comp ext (Joint.push Δ P)) b (extra P union) (extra P ib)
    (get List.mem_cons_self)
  exact n.inlineProof (contain live row)

theorem fireGuard (hist : Pf Γ (Order.history g δ) 0) (lt : Pf Γ (.mem τ δ) 0)
    (tp : Pf Γ (stepF g τ t p) 0) (ta : Pf Γ (stepF g τ t a) 0)
    (union : Pf Γ (unionF a p b) 0) (ib : Pf Γ (inLevelF b τ) 0)
    (live : Pf Γ (hasF M τ i x b) d) : Pf Γ (fires g M τ t i x) (max d (2^170+1)+36) := by
  have low := Joint.GuardRow.below (Joint.GuardRow.covered union) ib ta tp
  have triple := ((Joint.historyRow hist lt t b).right.ap low).pf
  refine Goal.witness (P:=andF (hasF M.succ τ.succ i.succ x.succ 0)
      (tripleF g.succ τ.succ t.succ 0)) (d:=max d (2^170+1)+24) b ?_
    (Order.Compose.small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done live).leftRight (done triple)

theorem fireTail (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (hist : Pf Γ (Order.history g δ) 0) (tp : Pf Γ (stepF g τ t p) 0)
    (ta : Pf Γ (stepF g τ t a) 0) : Pf Γ (fires g M τ t i x) (2^182) := by
  apply pad (d:=max 0 (2^170+1)+36+2^181) _ (by decide)
  refine withTrigger laws pair un K W lt ix nx na np h hp hy link later src
    (Order.Compose.small (dep_fire ..)) ?_
  intro m Δ j ext b union ib live
  have u := carry ext hist
  rw [renameHistory] at u
  rw [renFire]
  exact fireGuard u (carry ext lt) (stepCarry ext tp) (stepCarry ext ta) union ib live

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTrigger

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
section





/-! If an extension fires a mixed row, it extends each half of the guard.
Both are subsets of the guard and inherit its rank bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}

open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

theorem subGuard (u : Pf Γ (unionF a p b) 0) : Pf Γ (sub a b) 57 ∧ Pf Γ (sub p b) 57 := by
  have z := (Hit.mk u (of_decide_eq_true rfl)).fresh.right
  let L := HF.Formula.mem 0 a.succ
  let R := HF.Formula.mem 0 p.succ
  have sm : depth (orF L R) ≤ 430 := of_decide_eq_true rfl
  have v := (z.under L).ap
    (Greatest.Permutation.Switch.left (get (d:=0) List.mem_cons_self) sm)
  have w := (z.under R).ap
    (Greatest.Permutation.Switch.right (get (d:=0) List.mem_cons_self) sm)
  exact ⟨pad ((done v.pf).imp.all (of_decide_eq_true rfl)) (by decide),
    pad ((done w.pf).imp.all (of_decide_eq_true rfl)) (by decide)⟩

private theorem guardRank (k : Ground Γ) (o : Pf Γ (ordinalFormula τ) 640)
    (ib : Pf Γ (inLevelF b τ) 112) (inc : Pf Γ (sub p b) 57) :
    Pf Γ (inLevelF p τ) (2^120) := by
  have h := lowerOfIn (k.uniformAt o) ib
  let P := andF (.mem 0 τ.succ) (bounded b.succ 0)
  have j := Hit.mk h (Order.Compose.small (lowerDepth ..))
  have subp : Pf (P :: Γ.map (rename Fin.succ)) (sub p.succ b.succ) 57 :=
    carry (added P Γ) inc
  have l := Search.Reflection.Operation.Forward.Joint.Live.subBound j.opened.right.pf subp
  have r : Pf Γ (lowerBound p τ) (2^110) := by
    apply pad (d:=max (max (max (2^100+2) 640+1) 112+128) 103+48) _ (by decide)
    refine j.elim (e:=103) ?_ (Order.Compose.small (lowerDepth ..))
    rw [renLower]
    exact done (lowerOfBound j.opened.left.pf l)
  exact pad (fromLower k o (Decide.NameChild.existsLevel ib) r) (by decide)

theorem Stage.splitGuard (z : Stage Γ g δ V) (lt : Pf Γ (.mem τ δ) 0)
    (h : Pf Γ (tripleF g τ t b) 24) (u : Pf Γ (unionF a p b) 0) :
    Pf Γ (stepF g τ t a) (2^120+86) ∧ Pf Γ (stepF g τ t p) (2^120+86) := by
  have o := ordinalDown (PinBuild.ordinal (t:=δ) (pad z.regular (by decide))) lt
  have q : Pf Γ (stepF g τ t b) 64 := pad ((Joint.historyRow z.history lt t b).left.ap h).pf
    (by decide)
  have v := (unpack q).right.left.pf
  obtain ⟨l,r⟩ := subGuard u
  exact ⟨Joint.shrink q (pad l (by decide)) (guardRank z.ground o v l),
    Joint.shrink q (pad r (by decide)) (guardRank z.ground o v r)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginActive
section



/-! A firing of the first mix is witnessed by a selector below the
active refinement and an actual firing on its graph image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}

structure Active (Γ : List (HF.Formula n)) (g B D η e τ t i x p y : Fin n) : Prop where
  selector : Pf Γ (.mem p B) 12500
  image : Pf Γ (.mem y D) 12500
  linked : Pf Γ (entry e p y) 12500
  later : Pf Γ (.mem η τ) 12500
  below : Pf Γ (stepF g τ t p) (2^121)
  firing : Pf Γ (fires g y τ t i x) (2^121)

theorem Active.map {j : Fin n → Fin m} (u : Active Γ g B D η e τ t i x p y)
    (v : Force.extend j Γ Δ) :
    Active Δ (j g) (j B) (j D) (j η) (j e) (j τ) (j t) (j i) (j x) (j p) (j y) :=
  ⟨carry v u.selector, carry v u.image, carry v u.linked, carry v u.later,
    stepCarry v u.below, carry v u.firing⟩

theorem Guard.active (z : Stage Γ g δ V) (lt : Pf Γ (.mem τ δ) 0)
    (r : Pf Γ (tripleF g τ t b) 24) (u : Guard Γ B D η e w p y τ i x a b 12500) :
    Active Γ g B D η e τ t i x p y := by
  let P := unionF a p b
  have j := Joint.push Γ P
  have k := (z.map j).splitGuard (extra P lt) (extra P r)
    (a:=a) (p:=p) (get List.mem_cons_self)
  have l : Pf Γ (stepF g τ t a) (12500+(2^120+86)) := k.1.inlineProof u.united
  have h := ((Joint.historyRow z.history lt t a).right.ap l).pf
  refine ⟨u.selector,u.image,u.linked,u.later,pad (k.2.inlineProof u.united) (by decide),?_⟩
  refine pad (d:=12500+(2^120+86)+1+24+12) ?_ (by decide)
  refine Goal.witness (P:=andF (hasF y.succ τ.succ i.succ x.succ 0)
      (tripleF g.succ τ.succ t.succ 0)) (d:=12500+(2^120+86)+1+24) a ?_
    (Order.Compose.small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done u.source).leftRight (done h)

variable {u : Fin n}

theorem First.openActive (z : First Γ f g X U V h u) (E : EqEnv Γ)
    (lt : Pf Γ (.mem τ (f 15)) 0)
    (hit : Pf Γ (fires g u τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ p y,
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) (j i) (j x) p y →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ j v w b hw row r
  have a := z.map v
  have sm : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine firstRow (E.map v) a.spec a.vacant hw row sm ?_
  intro m' Δ' j' v' p y a' k
  rw [Line.rename_comp]
  have l := Force.comp v v'
  exact use l p y (k.active ((z.map l).chain.middle) (carry l lt) (carry v' r))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginActive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginJoint
section


/-! Compare two active images at a single lower test. Once a common
image passes that test, both refinement clauses can be read there.
Constructing a union with the test condition is unnecessary. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {u y' p' : Fin n}

structure MeetTest (Γ : List (HF.Formula n)) (g δ τ t y y' z : Fin n) : Prop where
  left : Pf Γ (stepF g δ z y) (2^245)
  right : Pf Γ (stepF g δ z y') (2^245)
  test : Pf Γ (Order.Compose.test g z τ t) (2^245)

theorem MeetTest.same (m : MeetTest Γ g δ τ t y y' z)
    (lt : Pf Γ (.mem τ δ) 0) (coord : Pf Γ (coordinateF τ) 0)
    (l : Active Γ g B D η e τ t i x p y)
    (r : Active Γ g B D η e τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140) := by
  have a := evalAt m.left lt coord m.test
  have b := evalAt m.right lt coord m.test
  have u := Joint.retain a l.firing
  have v := Joint.retain b r.firing
  have w := ((Hit.mk a (Order.Compose.small (dep_con ..))).atSlot i).atSlot x
  exact pad (((w.left.ap u).atSlot x').ap v).pf (by decide)

/-- The only local obligation for uniqueness. The higher-rank steps
are read on graph images. The unverified mixed condition is used only
in the lower test. -/
def Meeting (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g u τ t : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ i x x' p y p' y',
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) i x p y →
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) i x' p' y' →
      Pf Δ (Order.Compose.test (j g) (j u) (j τ) (j t)) 0 →
      (∀ {v} {Ξ : List (HF.Formula v)} {a : Fin m → Fin v}, Force.extend a Δ Ξ →
        ∀ z, MeetTest Ξ (a (j g)) (a (j (f 15))) (a (j τ)) (a (j t)) (a y) (a y') z →
          Pf Ξ (.eq (a x) (a x')) (2^245+140)) →
      Pf Δ (.eq x x') (2^247)

theorem First.same (z : First Γ f g X U V h u)
    (lt : Pf Γ (.mem τ (f 15)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (h₀ : Pf Γ (Order.Compose.test g u τ t) 0) (meet : Meeting Γ f g u τ t)
    (l : Pf Γ (fires g u τ t i x) 0) (r : Pf Γ (fires g u τ t i x') 0) :
    Pf Γ (.eq x x') (2^247+1088) := by
  have E := z.chain.middle.ground.equality
  refine z.openActive (d:=2^247+544) E lt l (of_decide_eq_true rfl) ?_
  intro m Δ j v p y a
  rw [rename]
  refine (z.map v).openActive (d:=2^247) (E.map v) (carry v lt)
    (i:=j i) (t:=j t) (x:=j x') (carry v r) (of_decide_eq_true rfl) ?_
  intro m' Δ' j' v' p' y' b
  have vv := Force.comp v v'
  have test := carry vv h₀
  rw [renTest] at test
  refine meet vv (j' (j i)) (j' (j x)) (j' (j x')) (j' p) (j' y) p' y' (a.map v') b test ?_
  intro m'' Δ'' j'' v'' Y h
  have ext := Force.comp vv v''
  have c := carry ext coord
  rw [renCoord] at c
  exact h.same (carry ext lt) c (a.map (Force.comp v' v'')) (b.map v'')

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginJoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginCons
section


/-! Consistency for the first mix follows from a common-image test
at each pair of active selectors. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Hub.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {u : Fin n}

theorem Meeting.map {j : Fin n → Fin m} (l : Meeting Γ f g u τ t)
    (v : Force.extend j Γ Δ) : Meeting Δ (j ∘ f) (j g) (j u) (j τ) (j t) :=
  fun k => l (Force.comp v k)

theorem First.consistent (z : First Γ f g X U V h u)
    (lt : Pf Γ (.mem τ (f 15)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (h₀ : Pf Γ (Order.Compose.test g u τ t) 0) (meet : Meeting Γ f g u τ t) :
    Pf Γ (consistentF g u u τ t) (2^248) := by
  let P := fires g.succ.succ u.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ u.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have v := Force.comp (up Γ) (up _)
  have k := Force.comp (Force.comp v (Joint.push Θ P)) (added R (P :: Θ))
  have c := carry k coord
  have a := carry k h₀
  rw [renCoord] at c
  rw [renTest] at a
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := (z.map k).same (carry k lt) c a (meet.map k)
    (i:=2) (x:=1) (x':=0) (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g u u τ t))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginCons

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase
section



/-! # Parameters and common bounds of the mixed support

A common bound is used only at a regular stage θ. Its use for an
image requires η ∈ θ. This lets the same assertion apply when the
new rows are above θ and no image can contribute there.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

open PinBuild
variable {θ α β : Fin n}

structure SupportData (Γ : List (HF.Formula n)) (B D s η δ : Fin n) : Prop where
  laws : Joint.Ordinals.Inputs Γ
  source : Pf Γ (Pin.carrier B s) 48
  target : Pf Γ (Pin.carrier D δ) 48
  /-- An image selector is at the previous stage, a history selector at the cut itself. -/
  small : Pf Γ (.mem s η) 566 ∨ s = η

theorem SupportData.map {j : Fin n → Fin m}
    (h : SupportData Γ B D s η δ) (u : Force.extend j Γ Δ) :
    SupportData Δ (j B) (j D) (j s) (j η) (j δ) :=
  ⟨h.laws.map u,carryCarrier u h.source,carryCarrier u h.target,h.small.imp (fun p => by
    have q := carry u p
    exact q) (congrArg j)⟩

/-- In either case a new row lies strictly above the selector stage. -/
theorem SupportData.below {l : Nat} (h : SupportData Γ B D s η δ)
    (ord : Pf Γ (ordinalFormula θ) d) (later : Pf Γ (.mem η θ) l) :
    Pf Γ (.mem s θ) (max (max d l) 566 + 30) := by
  rcases h.small with lt | rfl
  · exact Order.Compose.trans ord later lt
  · exact pad later (by omega)

def supportAt (index : Bool) (y θ β : Fin n) :=
  if index then idx y θ β else rank y θ β

def stageTest (index : Bool) (θ : Fin n) :=
  if index then coordinateF θ else regularF θ

/-- Only the coordinates above the retained head need the image bound. -/
def Covers (Γ : List (HF.Formula n)) (index : Bool) (B D η e θ β : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ p y, Pf Δ (.mem (j η) (j θ)) 0 → Pf Δ (.mem p (j B)) 144 →
      Pf Δ (.mem y (j D)) 144 → Pf Δ (entry (j e) p y) 144 →
      Hit Δ (supportAt index y (j θ) (j β)) (2^234)

theorem Covers.map {j : Fin n → Fin m} {index : Bool}
    (h : Covers Γ index B D η e θ β) (u : Force.extend j Γ Δ) :
    Covers Δ index (j B) (j D) (j η) (j e) (j θ) (j β) :=
  fun r => h (Force.comp u r)

/-- Choose a common support bound, strictly above a prior bound for the head.
The two applications use the rank and the index parts of raw support. -/
def Common (Γ : List (HF.Formula n)) (B D η e : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ (index : Bool) (θ α : Fin m), Pf Δ (stageTest index θ) 0 → Pf Δ (.mem α θ) 24 →
      ∀ {Q : HF.Formula m} {d : Nat}, depth Q ≤ 430 →
        (∀ {v} {Ξ : List (HF.Formula v)} {f : Fin m → Fin v}, Force.extend f Δ Ξ →
          ∀ β, Pf Ξ (.mem β (f θ)) 24 → Pf Ξ (.mem (f α) β) 24 →
            Covers Ξ index (f (j B)) (f (j D)) (f (j η)) (f (j e)) (f θ) β →
            Pf Ξ (rename f Q) d) → Pf Δ Q (d+2^239)

theorem Common.map {j : Fin n → Fin m}
    (h : Common Γ B D η e) (u : Force.extend j Γ Δ) :
    Common Δ (j B) (j D) (j η) (j e) :=
  fun r => h (Force.comp u r)

theorem renSupported (j : Fin n → Fin m) (index : Bool) :
    rename j (supportAt index y θ β) = supportAt index (j y) (j θ) (j β) := by
  cases index
  · exact renRank ..
  · exact renIdx ..

theorem supportSize (index : Bool) (y θ β : Fin n) :
    depth (supportAt index y θ β) ≤ 100 := by
  cases index
  · have l := dep_in (0 : Fin (n+1)) θ.succ
    have r := dep_in (0 : Fin (n+1)) β.succ
    simp only [supportAt,Bool.false_eq_true,if_false,rank,depth]
    omega
  · exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase
section




/-! # Least witnesses below a regular ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

/-- The two distinguished slots are the index and its proposed bound.
The remaining parameters travel together through every extension. -/
def atPair (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (x i : Fin n) :=
  rename (Fin.cases x (Fin.cases i σ)) R

def least (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  andF (.mem i θ) (andF (atPair R σ x i) (.all (.imp (.mem 0 i.succ)
    (.imp (atPair R (Fin.succ ∘ σ) x.succ 0) .bot))))

def below (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (β x : Fin n) :=
  ex (andF (.mem 0 β.succ) (atPair R (Fin.succ ∘ σ) x.succ 0))

theorem renPair (f : Fin n → Fin m) :
    rename f (atPair R σ x i) = atPair R (f ∘ σ) (f x) (f i) := by
  rw [atPair,Line.rename_comp,atPair]
  congr 1
  exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem renLeast (f : Fin n → Fin m) :
    rename f (least R σ θ x i) = least R (f ∘ σ) (f θ) (f x) (f i) := by
  simp only [least,Line.rename_and,rename,renPair]
  rfl

theorem renBelow (f : Fin n → Fin m) :
    rename f (below R σ β x) = below R (f ∘ σ) (f β) (f x) := by
  simp only [below,Line.rename_ex,Line.rename_and,rename,renPair]
  rfl

theorem leastSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ x i : Fin n) :
    depth (least R σ θ x i) ≤ 325 := by
  simp only [least,atPair,depth_and,depth,depth_rename]
  omega

theorem belowSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (β x : Fin n) :
    depth (below R σ β x) ≤ 315 := by
  simp only [below,atPair,depth_and,depth_ex,depth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectPoint
section



/-! # The predicate used when collecting common support bounds

For each selector, quantify over all its images. Functionality means
one actual image and a bound for it prove this predicate. Conversely a
collected witness gives a bound for the requested image directly.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open CollectBounds (atPair below)
variable {index : Bool}

def point (index : Bool) (e θ p i : Fin n) :=
  HF.Formula.all ((entry e.succ p.succ 0).imp (supportAt index 0 θ.succ i.succ))

def predicate (index : Bool) : HF.Formula (2+2) := point index 2 3 0 1

theorem renPoint (f : Fin n → Fin m) :
    rename f (point index e θ p i) = point index (f e) (f θ) (f p) (f i) := by
  simp only [point,rename,Order.renameEntry,renSupported]
  rfl

theorem atPoint (index : Bool) (e θ p i : Fin n) :
    atPair (predicate index) (two e θ) p i = point index e θ p i := by
  rw [atPair,predicate,renPoint]
  rfl

theorem pointSize (index : Bool) (e θ p i : Fin n) :
    depth (point index e θ p i) ≤ 300 := by
  have z := supportSize index (0 : Fin (n+1)) θ.succ i.succ
  simp only [point,depth,AddSeed.entryDepth]
  omega

theorem size (index : Bool) : depth (predicate index) ≤ 300 := pointSize ..

private theorem atKey (fn : Pf Γ (functional e) 168)
    (l : Pf Γ (entry e p y) 144) (r : Pf Γ (entry e p x) 0) :
    Pf Γ (.eq y x) 176 := by
  have t : Hit Γ (functional e) 168 := ⟨fn,by rw [AddSeed.functionalDepth]; decide⟩
  have a : Hit Γ ((entry e p y).imp ((entry e p x).imp (.eq y x))) 174 :=
    ((t.atSlot p).atSlot y).atSlot x
  exact ((a.ap l).ap r).pf

theorem produce (E : EqEnv Γ) (fn : Pf Γ (functional e) 168)
    (link : Pf Γ (entry e p y) 144) (low : Hit Γ (supportAt index y θ i) 24) :
    Pf Γ (atPair (predicate index) (two e θ) p i) 2000 := by
  let P := entry e.succ p.succ 0
  let g := added P Γ
  have u := E.map g
  have a := atKey (e:=e.succ) (p:=p.succ) (y:=y.succ) (x:=0)
    (carry g fn) (carry g link) (get List.mem_cons_self)
  have eq : ∀ j, Pf (P :: Γ.map (rename Fin.succ))
      (.eq (three y.succ θ.succ i.succ j) (three 0 θ.succ i.succ j)) 176 :=
    Fin.cases a (Fin.cases (pad (u.refl _) (by decide))
      (Fin.cases (pad (u.refl _) (by decide)) fun j => j.elim0))
  have z := supportSize index (0 : Fin 3) 1 2
  have r := u.substitute _ (z.trans (by decide))
    (three y.succ θ.succ i.succ) (three 0 θ.succ i.succ) eq
  have v := low.map g
  rw [renSupported,renSupported] at r
  rw [renSupported] at v
  have h : Pf (P :: Γ.map (rename Fin.succ)) (supportAt index 0 θ.succ i.succ) 1994 :=
    pad (ap r v.pf) (by omega)
  rw [atPoint]
  exact (done h).imp.all (Order.Compose.small (pointSize ..))

private theorem liftRank (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (h : Hit Γ (rank y θ i) 146) : Pf Γ (rank y θ β) (2^101) := by
  let P := HF.Formula.mem 0 y.succ
  let Q := inLevelF 0 θ.succ
  let u := Force.comp (added P Γ) (Joint.push _ Q)
  have l := a.map u
  have k := h.fresh.start.start
  have z := Order.Compose.mono l.ground l.ordinal l.existsLevel (carry u lt) k.pf
  exact pad ((done z).imp.imp.all (Order.Compose.small (supportSize false y θ β))) (by decide)

private theorem liftIndex (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (h : Hit Γ (idx y θ i) 146) : Pf Γ (idx y θ β) (2^101) := by
  let P := hasF y.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have z := Order.Compose.trans (a.map u).ordinal (carry u lt) h.fresh.fresh.fresh.start.pf
  exact pad ((done z).imp.all.all.all (Order.Compose.small (supportSize true y θ β))) (by decide)

theorem usePoint (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (link : Pf Γ (entry e p y) 144) (h : Pf Γ (atPair (predicate index) (two e θ) p i) 24) :
    Pf Γ (supportAt index y θ β) (2^101) := by
  rw [atPoint] at h
  have v := (Hit.mk h (Order.Compose.small (pointSize ..))).atSlot y
  simp only [rename,Order.renameEntry,renSupported] at v
  have z : Hit Γ (supportAt index y θ i) 146 := (v.ap link).pad (by decide)
  cases index
  · exact liftRank a lt z
  · exact liftIndex a lt z

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectPoint

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsGraph
section


/-! # Separate the partial graph of least witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

def chosen (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ w : Fin n) :=
  ex (ex (andF (ordered 1 0 w.succ.succ)
    (least R (fun a => (σ a).succ.succ) θ.succ.succ 1 0)))

def spec (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ g V : Fin n) :=
  HF.Formula.all (iffF (.mem 0 g.succ)
    (andF (.mem 0 V.succ) (chosen R (Fin.succ ∘ σ) θ.succ 0)))

def test (R : HF.Formula (k+2)) : HF.Formula (k+2) :=
  chosen R (fun a => a.succ.succ) 1 0

theorem renChosen (f : Fin n → Fin m) :
    rename f (chosen R σ θ w) = chosen R (f ∘ σ) (f θ) (f w) := by
  simp only [chosen,Line.rename_ex,Line.rename_and,renameOrdered,renLeast]
  rfl

theorem renSpec (f : Fin n → Fin m) :
    rename f (spec R σ θ g V) = spec R (f ∘ σ) (f θ) (f g) (f V) := by
  simp only [spec,iffF,Line.rename_and,rename,renChosen]
  rfl

theorem chosenSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ w : Fin n) :
    depth (chosen R σ θ w) ≤ 350 := by
  have a := leastSize size (fun a => (σ a).succ.succ) θ.succ.succ 1 0
  have b := Graph.ordDepth 1 0 w.succ.succ
  simp only [chosen,depth_ex,depth_and]
  omega

theorem specSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ g V : Fin n) :
    depth (spec R σ θ g V) ≤ 380 := by
  have a := chosenSize size (Fin.succ ∘ σ) θ.succ 0
  simp only [spec,iffF,depth_and,depth]
  omega

def graphRule (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) :=
  GroundRules.Rule.separate (test R) (Nat.succ_le_succ count) ((chosenSize size _ _ _).trans (by decide))

theorem separate (paid : Order.closed n (graphRule R count size).sentence ∈ Γ)
    (σ : Fin k → Fin n) (θ V : Fin n) :
    Hit Γ (ex (spec R (Fin.succ ∘ σ) θ.succ 0 V.succ)) 20 := by
  have h := PathSeparate.reopen (test R) (by omega)
    ((chosenSize size _ _ _).trans (by decide)) V (Fin.cases θ σ) paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,test,renChosen] at h
  refine ⟨pad h (by omega),?_⟩
  have r := specSize size (Fin.succ ∘ σ) θ.succ 0 V.succ
  rw [depth_ex]; omega

theorem row (size : depth R ≤ 300) (h : Pf Γ (spec R σ θ g V) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w g) (andF (.mem w V) (chosen R σ θ w))) 2 := by
  have z := (Hit.mk h (Order.Compose.small (specSize size ..))).atSlot w
  simp only [iffF,Line.rename_and,rename,renChosen] at z
  exact z

theorem write (size : depth R ≤ 300) (h : Pf Γ (spec R σ θ g V) 0)
    (m : Pf Γ (.mem w V) (2^220)) (o : Pf Γ (ordered x i w) 0)
    (r : Pf Γ (least R σ θ x i) 0) : Pf Γ (entry g x i) (2^221) := by
  have a : Goal Γ (chosen R σ θ w) 48 := by
    unfold chosen
    refine Goal.witness x ?_
    rw [Line.rename_ex]
    refine Goal.witness i ?_
    simp only [Line.rename_and,renameOrdered,renLeast]
    exact (done o).leftRight (done r)
  have p := (row size h w).right
  have z := ap p.pf (((done m).leftRight a) p.assume.size)
  exact pad (Graph.entryIntro o z) (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsRead
section


/-! # Read the least witness at the actual pair of arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

private theorem inject (E : EqEnv Γ)
    (a : Pf Γ (ordered x i w) 24) (b : Pf Γ (ordered y j w) 24) :
    Pf Γ (.eq x y) 544 ∧ Pf Γ (.eq i j) 544 := by
  let P := ordered x i w
  let Q := ordered y j w
  have u := ((E.push P).push Q).injective (x:=x) (y:=i) (u:=y) (v:=j) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (Order.extra _ b)).inlineProof a,
    (u.2.inlineProof (Order.extra _ b)).inlineProof a⟩

private theorem changeSlots (E : EqEnv Γ) (size : depth R ≤ 300) (p : Pf Γ (.eq x y) 544)
    (q : Pf Γ (.eq i j) 544) (a : Pf Γ (least R σ θ x i) 24) :
    Pf Γ (least R σ θ y j) 6000 := by
  let μ : Fin (k+1) → Fin n := Fin.cases θ σ
  let u : Fin (k+3) → Fin n := Fin.cases x (Fin.cases i μ)
  let v : Fin (k+3) → Fin n := Fin.cases y (Fin.cases j μ)
  let ν : Fin k → Fin (k+3) := fun b => b.succ.succ.succ
  have eq : ∀ b, Pf Γ (.eq (u b) (v b)) 544 :=
    Fin.cases p (Fin.cases q fun b => pad (E.refl (μ b)) (by decide))
  have z := leastSize size ν 2 0 1
  have s := E.substitute _ (z.trans (by decide)) u v eq
  rw [renLeast,renLeast] at s
  exact pad (ap s a) (by omega)

theorem readAt (E : EqEnv Γ) (size : depth R ≤ 300) (o : Pf Γ (ordered x i w) 24)
    (h : Pf Γ (chosen R σ θ w) 100) : Pf Γ (least R σ θ x i) 6400 := by
  let T := andF (ordered 1 0 w.succ.succ)
    (least R (fun a => (σ a).succ.succ) θ.succ.succ 1 0)
  let f := Force.comp (added (ex T) Γ) (added T (ex T :: Γ.map (rename Fin.succ)))
  have a : Hit Γ (ex (ex T)) 100 := ⟨h,Order.Compose.small (chosenSize size ..)⟩
  have b := a.opened.opened
  have w' : Pf _ (ordered x.succ.succ i.succ.succ w.succ.succ) 24 := carry f o
  obtain ⟨p,q⟩ := inject (E.map f) b.left.pf w'
  have r := changeSlots (E.map f) size p q b.right.pf
  refine pad (a.elim (p:=least R σ θ x i) (e:=6048) ?_
    (Order.Compose.small (leastSize size ..))) (by decide)
  refine a.opened.elim (p:=rename Fin.succ (least R σ θ x i)) (e:=6000) ?_
  rw [renLeast,renLeast]
  exact done r

theorem read (E : EqEnv Γ) (size : depth R ≤ 300) (tab : Pf Γ (spec R σ θ g V) 0)
    (h : Pf Γ (entry g x i) 0) : Pf Γ (least R σ θ x i) 16000 := by
  let T := andF (ordered x.succ i.succ 0) (.mem 0 g.succ)
  let f := added T Γ
  have a : Hit Γ (ex T) 0 := ⟨h,of_decide_eq_true rfl⟩
  have t := carry f tab
  rw [renSpec] at t
  have z := (row size t 0).left.ap a.opened.right.pf
  have p := readAt (E.map f) size a.opened.left.pf (pad z.right.pf (by decide))
  refine pad (a.elim (p:=least R σ θ x i) (e:=6400) ?_
    (Order.Compose.small (leastSize size ..))) (by decide)
  rw [renLeast]
  exact done p

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUnique
section


/-! # Uniqueness of the least witness in the collected graph

Two entries with the same key cannot be strictly ordered, because each
one satisfies the property excluded by the other's minimality clause.
The ordinal comparison theorem then identifies their values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf K get carry pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (regularF)
variable {n k : Nat} {Γ : List (HF.Formula n)}
    {θ g x i j : Fin n} {R : HF.Formula (k+2)} {σ : Fin k → Fin n}

private theorem excludes (a : Hit Γ (least R σ θ x i) 0)
    (b : Hit Γ (least R σ θ x j) 0) : Pf Γ ((HF.Formula.mem j i).imp .bot) 54 := by
  have h := a.right.right.atSlot j
  rw [rename,rename,rename,renPair] at h
  have v : Hit Γ ((HF.Formula.mem j i).imp ((atPair R σ x j).imp .bot)) 50 := h
  have no := v.start.ap (extra _ b.right.left.pf)
  exact (done no.pf).imp (of_decide_eq_true rfl)

private theorem uniqueValues (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (size : depth R ≤ 300)
    (l : Pf Γ (least R σ θ x i) 0) (r : Pf Γ (least R σ θ x j) 0) :
    Pf Γ (.eq i j) (2^110+56) := by
  have a := Hit.mk l (small (leastSize size σ θ x i))
  have b := Hit.mk r (small (leastSize size σ θ x j))
  have o := ordOfReg reg
  have h := laws.compare (pad (ordinalDown o a.left.pf) (by decide))
    (pad (ordinalDown o b.left.pf) (by decide))
  exact ap (ap h (excludes b a)) (excludes a b)

theorem functionalOf (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (size : depth R ≤ 300)
    (read : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x i, Pf Δ (entry (f g) x i) 0 → Pf Δ (least R (f ∘ σ) (f θ) x i) 16000) :
    Pf Γ (functional g) (2^211) := by
  let P := entry g.succ.succ.succ 2 1
  let Q := entry g.succ.succ.succ 2 0
  let Δ := Q :: P :: ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  have r : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) Δ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have e := Force.comp (up Γ) (Force.comp (up _) r)
  have l := read e 2 1 (get (.tail _ List.mem_cons_self))
  have u := read e 2 0 (get List.mem_cons_self)
  let ρ := (Fin.succ ∘ Fin.succ ∘ Fin.succ) ∘ σ
  let A := least R ρ θ.succ.succ.succ 2 1
  let B := least R ρ θ.succ.succ.succ 2 0
  have t := carry e reg
  rw [renReg] at t
  have w := Force.comp (Joint.push Δ A) (Joint.push (A :: Δ) B)
  have h := uniqueValues (σ:=ρ) (i:=1) (j:=0) (x:=2) (laws.map (Force.comp e w))
    (extra B (extra A t)) size (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := (h.inlineProof (extra A u)).inlineProof l
  apply c.impI.impI.allI.allI.allI.enlarge _ (by decide)
  simp only [price,P,Q,depth,AddSeed.entryDepth,K]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsLeast
section


/-! # Pick the least ordinal with the prescribed property

Assume no least witness exists. Induct on membership to exclude every
witness below θ. At a trial ordinal, each smaller ordinal is still
below θ, so any witness here would immediately be a least witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open Q5Bounds.Theory (ordinalFormula)
open Line.Ground (inductionF progressiveF beforeF)
open GroundRules (Ready Rule)

private def avoid (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  HF.Formula.imp (.mem i θ) ((atPair R σ x i).imp .bot)

private def prior (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))

private def statement (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x : Fin n) :=
  ex (least R (Fin.succ ∘ σ) θ.succ x.succ 0)

private theorem renAvoid :
    rename f (avoid R σ θ x i) = avoid R (f ∘ σ) (f θ) (f x) (f i) := by
  simp only [avoid,rename,renPair]

private def minTest (R : HF.Formula (k+2)) : HF.Formula (k+3) :=
  avoid R (fun i => i.succ.succ.succ) 2 1 0

private theorem minDepth (s : depth R ≤ 300) : depth (minTest R) ≤ 2^251 := by
  simp only [minTest,avoid,atPair,depth,depth_rename]
  omega

def minRules (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) : List Rule :=
  [Rule.induct (minTest R) ((Nat.add_le_add_right count 2).trans (by decide)) (minDepth size)]

private theorem leastChosen (s : depth R ≤ 300)
    (o : Pf Γ (ordinalFormula θ) 48)
    (h : Pf Γ (.mem i θ) 0) (v : Pf Γ (atPair R σ x i) 0)
    (ih : Pf Γ (prior R σ θ x i) 0) :
    Pf Γ (statement R σ θ x) 145 := by
  let a := HF.Formula.mem 0 i.succ
  have j := added a Γ
  have inside : Pf _ (.mem 0 θ.succ) 78 :=
    Order.Compose.trans (s:=θ.succ) (t:=i.succ) (x:=0)
      (carry j o) (carry j h) (get (d:=0) List.mem_cons_self)
  have pre : Hit Γ (prior R σ θ x i) 0 := ⟨ih,by
    simp only [prior,avoid,atPair,depth,depth_rename]; omega⟩
  have h₁ := (pre.fresh.under a).ap (get (d:=0) List.mem_cons_self)
  have h₂ := h₁.ap inside
  have r : Goal Γ (least R σ θ x i) 133 :=
    (done h).leftRight ((done v).leftRight (done h₂.pf).imp.all)
  apply Deriv.exI (p:=least R (Fin.succ ∘ σ) θ.succ x.succ 0) (d:=133) i
  · rw [renLeast]
    exact r (small (leastSize s ..))
  · exact fits (by rw [depth_ex]; have := leastSize s (Fin.succ ∘ σ) θ.succ x.succ 0; omega)

private def progress (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x : Fin n) :=
  HF.Formula.all ((prior R (Fin.succ ∘ σ) θ.succ x.succ 0).imp
    (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))

private theorem advance (s : depth R ≤ 300) (o : Pf Γ (ordinalFormula θ) 48)
    (no : Pf Γ ((statement R σ θ x).imp .bot) 0) :
    Pf Γ (progress R σ θ x) 156 := by
  let Δ := atPair R (Fin.succ ∘ σ) x.succ 0 :: HF.Formula.mem 0 θ.succ ::
    prior R (Fin.succ ∘ σ) θ.succ x.succ 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have yes := leastChosen (Γ:=Δ) (σ:=Fin.succ ∘ σ) (x:=x.succ) (θ:=θ.succ) (i:=0)
    s (carry j o) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (get (.tail _ (.tail _ List.mem_cons_self)))
  have a := carry j no
  rw [rename,statement,Line.rename_ex,renLeast] at a
  have bad : Pf Δ .bot 146 := ap a yes
  have proof : Goal Γ (progress R σ θ x) 156 := (done bad).imp.imp.imp.all
  exact proof (by simp only [progress,prior,avoid,atPair,depth,depth_rename]; omega)

theorem minimum {count : k ≤ 8} {size : depth R ≤ 300} (law : Ready Γ (minRules R count size))
    (reg : Pf Γ (regularF θ) 24) (h : Pf Γ (.mem i θ) 24) (p : Pf Γ (atPair R σ x i) 24) :
    Pf Γ (ex (least R (Fin.succ ∘ σ) θ.succ x.succ 0)) (2^210) := by
  let P := (statement R σ θ x).imp .bot
  have ind := law.induct (P:=minTest R) (a:=by omega) (s:=minDepth size)
    List.mem_cons_self (Fin.cases x (Fin.cases θ σ))
  simp only [inductionF,progressiveF,beforeF,minTest,rename,renAvoid] at ind
  have step : Pf Γ ((progress R σ θ x).imp
      (.all (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))) (2*(k+2)) := ind
  have q := advance (Γ:=P :: Γ) (σ:=σ) (x:=x) size (extra P (ordOfReg reg))
    (get List.mem_cons_self)
  have z := ap (extra P step) q
  have allNo := (Hit.mk z (by simp only [avoid,atPair,depth,depth_rename]; omega)).atSlot i
  rw [renAvoid] at allNo
  have bad := ap (ap allNo.pf (extra P h)) (extra P p)
  have d : depth (statement R σ θ x) ≤ 328 := by
    rw [statement,depth_ex]; have := leastSize size (Fin.succ ∘ σ) θ.succ x.succ 0; omega
  change Pf Γ (statement R σ θ x) (2^210)
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [P,price,depth,Force.K]
  omega

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsLeast

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsPair
section



/-! # Coding a bounded graph inside a regular level

For x in V_s and i below θ, choose a single t strictly between both
s,i and θ. Thus x and i already belong to V_t. One more intermediate
level gives the two rank increases for their ordered pair. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (added EqEnv)
open Order.Compose (Goal Hit done ordOfReg memOfIn)
open Order.Compose.Joint.Ordinals (Rise chooseBound)
open GraphKit.Orders (inLevelF)
open Decide.CheckRank (Frame)
open Q5Bounds.Theory (ordinalFormula)
open private renameId from Hub.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)}
  {θ V x s i w t j : Fin n}

private theorem belowNext (E : EqEnv Γ) (h : Rise Γ s j)
    (o : Pf Γ (ordinalFormula t) 152) (l : Pf Γ (.mem j t) 24) :
    Pf Γ (.mem s t) 182 := by
  cases h with
  | same => exact pad l (by decide)
  | strict a => exact Order.Compose.trans o l a
  | equal a => exact pad (ap (E.mem (E.symm a) (E.refl t)) l) (by decide)

def above (s i θ : Fin n) :=
  ex (andF (.mem 0 θ.succ) (andF (.mem s.succ 0) (.mem i.succ 0)))

theorem common (laws : Order.Compose.Joint.Ordinals.Inputs Γ) (top : Frame Γ θ V)
    (lt : Pf Γ (.mem s θ) 24) (r : Pf Γ (.mem i θ) 24) :
    Pf Γ (above s i θ) (2^110+74) := by
  refine chooseBound laws (ordOfReg top.reg) lt r (of_decide_eq_true rfl) ?_
  intro Ξ grow j left right jθ _
  have ext : Force.extend id Γ Ξ := fun p h => by rw [renameId]; exact grow p h
  let P := andF (.mem j.succ 0) (.mem 0 θ.succ)
  have f := added P Ξ
  have a := (top.map ext).limit jθ
  have b := (top.map (Force.comp ext f)).below a.opened.right.pf
  have o := Order.Compose.ordinalDown (ordOfReg (top.map (Force.comp ext f)).reg)
    a.opened.right.pf
  have u := belowNext b.ground.equality (left.map f) o a.opened.left.pf
  have v := belowNext b.ground.equality (right.map f) o a.opened.left.pf
  refine pad (a.elim (p:=above s i θ) (e:=242) ?_ (of_decide_eq_true rfl)) (by decide)
  refine Goal.witness 0 ?_
  exact (done a.opened.right.pf).leftRight ((done u).leftRight (done v))

private theorem promoted (top : Frame Γ θ V) (tθ : Pf Γ (.mem t θ) 24)
    (st : Pf Γ (.mem s t) 48) (it : Pf Γ (.mem i t) 48)
    (l : Pf Γ (inLevelF x s) (2^200)) (o : Pf Γ (ordered x i w) 0) :
    Pf Γ (.mem w V) (2^210) := by
  let P := andF (.mem t.succ 0) (.mem 0 θ.succ)
  have f := added P Γ
  have j := top.limit tθ
  have low := top.below tθ
  have mid := (top.map f).below j.opened.right.pf
  have a := Order.Compose.mono low.ground low.ordinal low.existsLevel st l
  have b := low.contains it
  have k : Hit Γ (ordered x i w) 48 := ⟨pad o (by decide),of_decide_eq_true rfl⟩
  have rank := Order.Compose.Rank.pairRank (low.map f) mid (top.map f).layer
    j.opened.left.pf j.opened.right.pf (k.map f)
    (Order.Compose.Rank.carryIn f a) (pad (Order.Compose.Rank.carryIn f b) (by decide))
  have result := memOfIn (top.map f).layer.unif (top.map f).lev rank
  refine pad (j.elim (p:=HF.Formula.mem w V) (e:=2^209) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (done result).raise (by decide)

theorem pairRoom (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (top : Decide.CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (l : Pf Γ (inLevelF x s) (2^200)) (r : Pf Γ (.mem i θ) 24)
    (o : Pf Γ (ordered x i w) 0) : Pf Γ (.mem w V) (2^220) := by
  let P := andF (.mem 0 θ.succ) (andF (.mem s.succ 0) (.mem i.succ 0))
  let f := added P Γ
  have a : Hit Γ (ex P) (2^110+74) := ⟨common laws top lt r,of_decide_eq_true rfl⟩
  have y := a.opened
  have u := promoted (x:=x.succ) (w:=w.succ) (top.map f) y.left.pf
    y.right.left.pf y.right.right.pf (Order.Compose.Rank.carryIn f l) (carry f o)
  exact pad (a.elim (p:=HF.Formula.mem w V) (e:=2^210)
    (done u) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUse
section





/-! # Apply the graph bound to a witness supplied later -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

/-- Exactly two instance registrations, for Separation and membership induction. -/
def rules (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) :=
  graphRule R count size :: minRules R count size

/-- A common bound may be used after extending the context. The input need
only have some solution in θ, possibly distinct from the least solution. -/
def Collected (Γ : List (HF.Formula n)) (R : HF.Formula (k+2)) (σ : Fin k → Fin n)
    (s θ β : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x i, Pf Δ (inLevelF x (f s)) (2^200) → Pf Δ (.mem i (f θ)) 24 →
      Pf Δ (atPair R (f ∘ σ) x i) 24 → Pf Δ (below R (f ∘ σ) (f β) x) (2^230)

theorem Collected.map (a : Collected Γ R σ s θ β) (u : Force.extend f Γ Δ) :
    Collected Δ R (f ∘ σ) (f s) (f θ) (f β) := by
  intro v Ξ j ext y h l r p
  exact a (f:=j ∘ f) (Force.comp u ext) y h l r p

theorem graphFunctional (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (size : depth R ≤ 300)
    (reg : Pf Γ (regularF θ) 24) (h : Pf Γ (spec R σ θ g V) 0) :
    Pf Γ (VonNeumannArithmetic.functional g) (2^211) := by
  refine functionalOf (σ:=σ) laws reg size ?_
  intro m Δ f u x i e
  have r := carry u h
  rw [renSpec] at r
  exact read (E.map u) size r e

theorem putLeast (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (size : depth R ≤ 300) (tab : Pf Γ (spec R σ θ g V) 0)
    (l : Pf Γ (inLevelF x s) (2^200)) (z : Pf Γ (least R σ θ x i) 0) :
    Pf Γ (entry g x i) (2^222) := by
  let T := ordered x.succ i.succ 0
  let f := added T Γ
  have a : Hit Γ (ex T) 228 := ⟨makePairs pair x i,of_decide_eq_true rfl⟩
  have v := carry f z
  have h := carry f tab
  rw [renSpec] at h
  rw [renLeast] at v
  have r := (Hit.mk v (Order.Compose.small (leastSize size ..))).left
  have m := pairRoom (laws.map f) (top.map f) (carry f lt) (Rank.carryIn f l)
    r.pf (w:=0) a.opened.pf
  refine pad (a.elim (p:=entry g x i) (e:=2^221) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [renameEntry]
  exact done (write size h m a.opened.pf v)

theorem renClause (f : Fin n → Fin m) :
    rename f (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ β) = Search.Reflection.Operation.Forward.Joint.Live.clause (f g) (f u) (f θ) (f β) := by
  simp only [Search.Reflection.Operation.Forward.Joint.Live.clause,rename,renameEntry]
  rfl

theorem useLeast (size : depth R ≤ 300)
    (lt : Pf Γ (.mem s θ) 24) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) (top : CheckRank.Frame Γ θ V)
    (l : Pf Γ (inLevelF x s) (2^200)) (z : Pf Γ (least R σ θ x i) 0)
    (e : Pf Γ (entry g x i) (2^222)) : Pf Γ (below R σ β x) (2^224) := by
  have row := Hit.mk z (Order.Compose.small (leastSize size ..))
  have eq := memOfIn (top.below lt).unif lev l
  have p := (((Hit.mk a (of_decide_eq_true rfl)).atSlot x).atSlot i).ap eq
  have v := ((p.ap row.left.pf).ap e).pf
  have r := trans (ordinalDown (ordOfReg top.reg) t) b v
  refine Goal.raise (d:=2^223+12) ?_ (by decide) (Order.Compose.small (belowSize size ..))
  refine Goal.witness i ?_
  rw [Line.rename_and,rename,renPair]
  exact ((done r).leftRight (done row.right.left.pf)).raise (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUse

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectRead
section



/-! # Reading a common support bound at an actual selector -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open CollectBounds (atPair below Collected)
open PinBuild
open private Five.inRank from Hub.CodeSiteChooseFire
open private renameId from Hub.CodeSetBlock
variable {index : Bool}

def someBound (index : Bool) (y θ : Fin n) :=
  ex (andF (.mem 0 θ.succ) (supportAt index y.succ θ.succ 0))

theorem someSize (index : Bool) (y θ : Fin n) : depth (someBound index y θ) ≤ 430 := by
  have z := supportSize index y.succ θ.succ 0
  simp only [someBound,depth_ex,depth_and,depth]
  omega

theorem carryStage {j : Fin n → Fin m} (u : Force.extend j Γ Δ)
    (h : Pf Γ (stageTest index θ) 0) : Pf Δ (stageTest index (j θ)) 0 := by
  cases index
  · have z := carry u h
    change Pf Δ (rename j (regularF θ)) 0 at z
    rw [renReg] at z
    exact z
  · have z := carry u h
    change Pf Δ (rename j (coordinateF θ)) 0 at z
    rw [renCoord] at z
    exact z

theorem regularOf (h : Pf Γ (stageTest index θ) 0) : Pf Γ (regularF θ) 24 := by
  cases index
  · exact pad h (by decide)
  · exact regularAt h

theorem imageBound (k : SupportData Γ B D s η δ)
    (test : Pf Γ (stageTest index θ) 0) (hy : Pf Γ (.mem y D) 144) :
    Hit Γ (someBound index y θ) 500 := by
  let P := HF.Formula.mem y D
  have h := (rawOfMember (extra P k.target) (p:=y) (get List.mem_cons_self)).pf.inlineProof hy
  have z := Hit.mk h (Order.Compose.small (depthRaw y))
  cases index
  · exact (z.ranksAt (regularOf test)).pad (by decide)
  · have a := z.fields.right.right.atSlot θ
    simp only [rename,renCoord,Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx] at a
    exact (a.ap test).pad (by decide)

private theorem solveAt (E : EqEnv Γ) (fn : Pf Γ (functional e) 168)
    (link : Pf Γ (entry e p y) 144) (low : Pf Γ (inLevelF p s) (2^200))
    (z : Hit Γ (someBound index y θ) 500)
    (c : Collected Γ (predicate index) (two e θ) s θ β) :
    Pf Γ (below (predicate index) (two e θ) β p) (2^231) := by
  let P := andF (.mem 0 θ.succ) (supportAt index y.succ θ.succ 0)
  let i := added P Γ
  let A := atPair (predicate index) (two e.succ θ.succ) p.succ 0
  let j := Joint.push (P :: Γ.map (rename Fin.succ)) A
  have v := produce (E.map i) (e:=e.succ) (p:=p.succ) (y:=y.succ)
    (carry i fn) (carry i link) z.opened.right
  have d := c (Force.comp i j) p.succ 0 (extra A (Rank.carryIn i low)) (extra A z.opened.left.pf)
  rw [SetArithmetic.two_map] at d
  have r := (d (get List.mem_cons_self)).inlineProof v
  refine pad (z.elim (p:=below (predicate index) (two e θ) β p) (e:=2000+2^230)
    ?_ (Order.Compose.small (CollectBounds.belowSize (size index) ..))) (by decide)
  rw [CollectBounds.renBelow,SetArithmetic.two_map]
  exact done r

private theorem transfer (layer : Rank.Layer Γ β)
    (link : Pf Γ (entry e p y) 144)
    (z : Pf Γ (below (predicate index) (two e θ) β p) (2^231)) :
    Hit Γ (supportAt index y θ β) (2^234) := by
  let Q := andF (.mem 0 β.succ) (atPair (predicate index) (Fin.succ ∘ two e θ) p.succ 0)
  let i := added Q Γ
  have h : Hit Γ (ex Q) (2^231) :=
    ⟨z,Order.Compose.small (CollectBounds.belowSize (size index) (two e θ) β p)⟩
  have t := h.opened.right.pf
  rw [SetArithmetic.two_map] at t
  have v := usePoint (layer.map i) h.opened.left.pf
    (e:=e.succ) (p:=p.succ) (y:=y.succ) (carry i link) t
  have sz := Order.Compose.small (supportSize index y θ β)
  refine ⟨pad (h.elim (p:=supportAt index y θ β) (e:=2^101) ?_ sz) (by decide),sz⟩
  rw [renSupported]
  exact done v

theorem covered (k : SupportData Γ B D s η δ) (fn : Pf Γ (functional e) 168)
    (test : Pf Γ (stageTest index θ) 0) (layer : Rank.Layer Γ β)
    (c : Collected Γ (predicate index) (two e θ) s θ β) :
    Covers Γ index B D η e θ β := by
  intro m Δ f i p y _ hp hy link
  let P := HF.Formula.mem p (f B)
  have z := k.map i
  have low := (Five.inRank (extra P z.source) (y:=p) (get List.mem_cons_self)).inlineProof hp
  have t : Collected Δ (predicate index) (f ∘ two e θ) (f s) (f θ) (f β) := c.map i
  rw [SetArithmetic.two_map] at t
  have r := solveAt z.laws.ground.equality (e:=f e) (carry i fn) link
    (pad low (by decide)) (imageBound z (carryStage i test) hy) t
  exact transfer (layer.map i) link r

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportLayers
section



/-! # Four levels above a common support bound

The regularity test supplies all levels strictly below θ even when the
caller has not supplied a set coding Vθ. Four successive enlargements
put an entire ordered-pair row into one common level still below θ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open private renameId from Hub.CodeSetBlock
open private Rank.atLayers from Hub.CodeComposeCut

theorem supportLimit (reg : Pf Γ (regularF θ) 24) (lt : Pf Γ (.mem β θ) 24) :
    Hit Γ (ex (andF (.mem β.succ 0) (.mem 0 θ.succ))) 99 := by
  have r := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 θ.succ)
      (ex (andF (.mem 1 0) (.mem 0 θ.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot β).ap lt

theorem supportLayer (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (lt : Pf Γ (.mem β θ) 24) : Rank.Layer Γ β := by
  have r := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot β
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  have v : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.request β θ) 99 := p.ap lt
  have s : depth (ex (level β.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have d := levelDepth β.succ 0
    omega
  refine ⟨k,pad (ordinalDown (ordOfReg reg) lt) (by decide),?_,s⟩
  refine pad (v.elim (p:=ex (level β.succ 0)) (e:=36) ?_ s) (by decide)
  rw [Line.rename_ex,renLevel]
  apply Goal.witness 0
  rw [renLevel]
  exact done v.opened.left.pf

private theorem moreLevels {l : Nat} (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (prev : Rank.Steps Γ β r l) (lt : Pf Γ (.mem r θ) 24)
    (nxt : Nat) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {u : Fin n → Fin m}, Force.extend u Γ Δ →
      ∀ z, Rank.Steps Δ (u β) z (l+nxt) → Pf Δ (.mem z (u θ)) 24 → Pf Δ (rename u Q) d) :
    Pf Γ Q (d+147*nxt) := by
  induction nxt generalizing n l with
  | zero =>
    have i : Force.extend id Γ Γ := by intro p h; rwa [renameId]
    have h := body i r prev lt
    rw [renameId] at h
    exact h
  | succ nxt ih =>
    let P := andF (.mem r.succ 0) (.mem 0 θ.succ)
    let i := added P Γ
    have h := supportLimit reg lt
    have g := carry i reg
    rw [renReg] at g
    have step := (prev.map i).next h.opened.left.pf (supportLayer (k.map i) g h.opened.right.pf)
    refine pad (h.elim (p:=Q) (e:=d+147*nxt) ?_ sz) (by omega)
    apply done
    refine ih (k.map i) g step h.opened.right.pf ((depth_rename ..).le.trans sz) ?_
    intro m Δ u j z st inside
    rw [show l+1+nxt = l+nxt.succ by omega] at st
    rw [Line.rename_comp]
    exact body (Force.comp i j) z st inside

theorem fourLevels (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (lt : Pf Γ (.mem β θ) 24) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {u : Fin n → Fin m}, Force.extend u Γ Δ →
      ∀ z, Rank.Steps Δ (u β) z 4 → Pf Δ (.mem z (u θ)) 24 → Pf Δ (rename u Q) d) :
    Pf Γ Q (d+588) :=
  moreLevels k reg Rank.Steps.nil lt 4 sz body

theorem retainRank (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r d)
    (low : Pf Γ (inLevelF w α) 28) (lt : Pf Γ (.mem α β) 24) :
    Pf Γ (inLevelF w r) (2^100+1024*(d+1)) := by
  induction steps with
  | nil => exact Order.Compose.mono layer.ground layer.ordinal layer.existsLevel lt low
  | next _ j a ih =>
    exact pad (Order.Compose.mono a.ground a.ordinal a.existsLevel j ih) (by omega)

theorem buildRank (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4)
    (lt : Pf Γ (.mem τ β) 24) (row : Hit Γ (rowF w τ i x a) 0)
    (ix : Pf Γ (.mem i τ) 0) (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0) :
    Pf Γ (inLevelF w r) (2^120) := by
  cases steps with
  | next three i₄ d₄ =>
    cases three with
    | next two i₃ d₃ =>
      cases two with
      | next one i₂ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact Rank.atLayers layer d₁ d₂ d₃ d₄ lt first i₂ i₃ i₄ row ix nx na

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportLayers
