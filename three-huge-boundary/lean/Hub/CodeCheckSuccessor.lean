import Hub.CodeFamilyCheckFirst
import Hub.CodeFamilyCleanValue
import Hub.CodeDecideChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessor
section




/-! # The successor of a checked input

An output extended by one tag of the old check contains every tag of
that check by uniqueness of tags. The two row rules now apply in the
larger graph. No uniqueness of the old graph or of checks is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Hub.ClassCost

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

open Atoms.Equation (Unions)
variable {q : Fin n}

theorem contributesAdjoined (s : GroundNaturals Γ) (tp : Pf Γ (tag y p) d)
    (ay : Pf Γ (adjoin y p z) d) : Pf Γ (contributes y z) (d+8300) := by
  have i := Order.added (tag y.succ 0) Γ
  have r := s.map i
  have p' := carry i tp
  rw [tagMap] at p'
  have u := tagUnique (t:=0) r (get List.mem_cons_self) p'
  have w := newMember r.eq (mapAdjoin i ay)
  have l := ap (r.eq.mem (r.eq.symm u) (r.eq.refl z.succ)) w
  have g : Goal Γ (contributes y z) (max (max (d+8192+5) 2+10) (d+27)+1+2+4) :=
    (done l).imp.all
  exact pad (g ((contributesDepth ..).trans (by decide))) (by omega)

theorem successorRows (s : GroundNaturals Γ) (old : Pf Γ (good g) d)
    (ent : Pf Γ (entry g x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) (ag : Pf Γ (adjoin g q h) d) :
    Pf Γ (rows h a z) (d+16384) := by
  have u := subsetOfAdjoin ag
  have o := rowsMono u (rowsAt old ent)
  have r := entryMono u ent
  have c := contributesAdjoined s tp ay
  exact pad (growRows (d:=d+8300) s.eq (pad o (by omega)) (pad r (by omega))
    (pad ax (by omega)) (pad tp (by omega)) (pad ay (by omega)) c) (by omega)

private theorem successorInGraph (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (old : Pf Γ (good g) d) (ent : Pf Γ (entry g x y) d)
    (ax : Pf Γ (adjoin x x a) d) (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Pf Γ (Force.checkAt z a) (d+21000) := by
  refine pad (checkByExtension (e:=d+16384) s.eq pair union a z old ?_) (by omega)
  intro m Δ f i q h ag
  have u := carry i old
  have v := carry i ent
  have w := carry i tp
  rw [goodMap] at u
  rw [entryEq] at v
  rw [tagMap] at w
  exact successorRows (s.map i) u v (mapAdjoin i ax) w (mapAdjoin i ay) (pad ag (by omega))

/-- A check of x and a tag of its value determine a check of x ∪ {x}. -/
theorem successorCheck (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (ck : Pf Γ (Force.checkAt y x) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d) :
    Pf Γ (Force.checkAt z a) (d+24000) := by
  have o := Hit.mk ck (checkDepth ..)
  rw [checkEq] at o
  let P := andF (good 0) (entry 0 x.succ y.succ)
  have i := Order.added P Γ
  have w := carry i tp
  rw [tagMap] at w
  have t := successorInGraph (g:=0) (d:=d+24) (s.map i) (i _ pair) (union.map i)
    (pad o.opened.left.pf (by omega)) (pad o.opened.right.pf (by omega))
    (pad (mapAdjoin i ax) (by omega)) (pad w (by omega)) (pad (mapAdjoin i ay) (by omega))
  apply pad (d:=max d (d+24+21000)+48) _ (by omega)
  refine o.elim (e:=d+24+21000) ?_ (checkDepth ..)
  rw [renCheck]
  exact done t

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyDomain
section




/-! # Closing the separated domain of checks under successors -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open CheckSeparation
open Order.Compose (Goal Hit done)
open private Line.rename_number from Hub.ClassCost
variable {W L D κ : Fin n}

namespace Family
attribute [local irreducible] checkAt

private theorem hasDepth (L x : Fin n) : depth (hasCheck L x) ≤ 430 := by
  rw [hasCheck,depth_ex,depth_and,depth,checkHeight]; decide

private theorem afterTag (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (m : Pf Γ (.mem y L) 24) (check : Pf Γ (checkAt y x) 24)
    (step : Pf Γ (successor x a) 24) (tag : Pf Γ (Graph.tag y t) 24) :
    Pf Γ (hasCheck L a) (2^121) := by
  let P := Graph.adjoin y.succ t.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have e := Graph.adjoinExists k.nums.eq k.pair k.unions y t
  have l := k.map i
  have A := F.map i
  have u : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have g := carry i tag
  rw [Graph.tagMap] at g
  have lev := CheckRank.adjoinIn A.ground A.reg A.lev (carry i m) g u
  have name := Graph.successorCheck l.nums l.pair l.unions (carryCheck i check)
    (a:=a.succ) (carrySucc i step) g u
  have cap := hasDepth L a
  rw [hasCheck,depth_ex] at cap
  have b := lev.andI name (by unfold price K; omega)
  exact pad (e.exE (q:=hasCheck L a)
    (b.exFresh ((Nat.le_add_right _ 64).trans (Order.room (hasDepth L a))))
    (of_decide_eq_true rfl) (Order.room (hasDepth ..))) (by decide)

private theorem stepName (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (m : Pf Γ (.mem y L) 24) (check : Pf Γ (checkAt y x) 24)
    (step : Pf Γ (successor x a) 24) : Pf Γ (hasCheck L a) (2^122) := by
  have e := Graph.tagExists k.nums k.pair y
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=Graph.tag y.succ 0)
  have b := afterTag (t:=0) (k.map i) (F.map i) (carry i m)
    (carryCheck i check) (carrySucc i step) (get List.mem_cons_self)
  apply pad (e.exE (q:=hasCheck L a) (e:=2^121) ?_ (of_decide_eq_true rfl)
    (Order.room (hasDepth ..))) (by decide)
  rw [renHasCheck]
  exact b

theorem advance (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (cx : Pf Γ (hasCheck L x) 120) (step : Pf Γ (successor x a) 24) :
    Pf Γ (hasCheck L a) (2^220) := by
  let P := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have u := (Hit.mk cx (hasDepth L x)).opened
  have b := stepName (y:=0) (k.map i) (F.map i) u.left.pf u.right.pf (carrySucc i step)
  apply pad (cx.exE (q:=hasCheck L a) (e:=2^122) ?_ (Order.room (hasDepth ..))
    (Order.room (hasDepth ..))) (by decide)
  rw [renHasCheck]
  exact b

private theorem extendMember (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0)
    (xD : Pf Γ (.mem x D) 0) (step : Pf Γ (successor x a) 24) :
    Pf Γ (.mem a D) (2^243+203) := by
  have xw := takeBound u xD
  have nx := pad (ap (testNumber h x).1 xw) (by decide : _ ≤ 512)
  have na := k.nums.isSuccNumber nx step
  have cx := checkInLevel (W:=W) (L:=L) (x:=x) (d:=51) (takeTest u xD)
  have ca := advance k F (pad cx (by decide)) step
  have i := addContext Γ (number a)
  have v := (k.map i).member (x:=a) (Order.extra _ h) (get List.mem_cons_self)
    (Order.extra _ ca) (Order.extra _ u)
  exact (na.cut v).enlarge (max_le (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
    (by decide)

private theorem nextMember (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0)
    (xD : Pf Γ (.mem x D) 0) :
    Pf Γ (NumberCases.nextAt D x) (2^243+287) := by
  have nx := ap (testNumber h x).1 (takeBound u xD)
  have e := NumberCases.obtainSucc k.nums.seed (pad nx (by decide))
  let P := successor x.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have v := extendMember (k.map i) (F.map i) (carryNumbers i h) (carryDescription i u)
    (x:=x.succ) (a:=0) (carry i xD) p
  have a := p.andI v (of_decide_eq_true rfl)
  exact e.exE (a.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

theorem inductiveDomain (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0) :
    Pf Γ (NumberCases.induct D) (2^243+536) := by
  have b := CheckEmpty.base k F h u
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=HF.Formula.mem 0 D.succ)
  have a := nextMember (x:=0) (k.map i) (F.map i) (carryNumbers i h)
    (carryDescription i u) (get List.mem_cons_self)
  have s : Pf Γ (NumberCases.closedAt D) (2^243+293) :=
    a.impI.allI.enlarge
      (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) le_rfl
  exact b.andI s (of_decide_eq_true rfl)

/-- No uniqueness or bounded graph hypothesis remains after this induction. -/
theorem coverage {Ω : List (HF.Formula 1)} (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (s : Inputs Ω) (c : Atoms.Equation.Closed Γ Ω) :
    Pf Γ (covered W L) (2^243+2^225) := by
  let P := describe .domain W.succ W.succ L.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have a := inductiveDomain (D:=0) (k.map i) (F.map i) (carryNumbers i h)
    (get List.mem_cons_self)
  exact pad (s.coverage c a) (by decide)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyDomain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckFamily
section



/-! # Numerical checks from the checked number set

Instantiate the four unused slots by the current number and open the
witnesses W and U in the extended site. The number belongs to W, so
U supplies a check by its second graph row. Any given check of that
number is active in U at every condition, by the empty alternative of
the tag formula. Child closure at the site then makes this check live.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Prepared (telescope telescopeDepth openBlock shiftSlots)
open Order.Compose (Ground Inputs)
open private Atoms.extension from Hub.CodeOwnerNames
open private NameChild.activeAt from Hub.CodeFamilyCleanValue
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {a y U W : Fin n} {Ω : List (HF.Formula 1)}

namespace Family

private def pair (w : Site n) : HF.Formula (n+2) :=
  andF (named (w.map (shiftSlots n 2)) 0) (andF (numbers 1) (checkAt 0 1))

private theorem renNumbers (f : Fin n → Fin m) (W : Fin n) :
    rename f (numbers W) = numbers (f W) := by
  simp only [numbers,rename,Line.rename_and,Line.rename_number]
  rfl

private theorem renFamily (f : Fin 16 → Fin n) :
    rename f family = telescope n 2 (pair (Atoms.site.map f)) := by
  simp only [family,telescope,Line.rename_ex,checked,Line.rename_and,renNumbers,renCheck,pair]
  rfl

private theorem atNumber {f : Fin 12 → Fin n}
    (F : Pf (Atoms.context Ω) family T) (i : Force.extend f (atSite Ω) Γ) (a : Fin n) :
    Pf Γ (telescope n 2 (pair (progressSite.map f))) T := by
  have h := carry (Atoms.extension i a a a a) F
  rw [renFamily] at h
  exact h

private theorem bound (w : Site n) : depth (telescope n 2 (pair w)) ≤ 1100 := by
  have m := numbersDepth (1 : Fin (n+2))
  have c := checkDepth (0 : Fin (n+2)) 1
  simp only [telescopeDepth,pair,depth_and,named,depth]
  omega

/-- The number premise has height 512. Inline its membership consequence
before applying a graph rule whose own membership input also has height 512. -/
private theorem useAt {q : HF.Formula n} (h : Pf Γ (telescope n 2 (pair w)) T)
    (na : Pf Γ (number a) 512) (sm : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U W, Pf Δ (named (w.map f) U) 512 → Pf Δ (checkAt U W) 512 →
        Pf Δ (.mem (f a) W) 512 → Pf Δ (rename f q) (T+2^120)) :
    Pf Γ q J := by
  let s := shiftSlots n 2
  let A := pair w :: Γ.map (rename s)
  have i : Force.extend s Γ A := fun _ u => .tail _ (List.mem_map_of_mem u)
  have r := bound w
  have size : price (telescope n 2 (pair w)) + 64 ≤ K := by unfold price K; omega
  rw [telescopeDepth] at r
  have cap : price (pair w) ≤ K := by unfold price K; omega
  have inside : price (andF (numbers (1 : Fin (n+2))) (checkAt 0 1)) ≤ K := by
    rw [pair,depth_and] at r
    unfold price K
    omega
  have given : Pf A (pair w) 0 := get List.mem_cons_self
  have right := given.right cap
  have num := carry i na
  rw [Line.rename_number] at num
  have mem := ap (testNumber (right.left inside) (s a)).2 num
  let t := HF.Formula.mem (s a) 1
  have j : Force.extend s Γ (t :: A) := fun u hu => .tail _ (i u hu)
  have live := Order.extra t (given.left cap)
  have chk := Order.extra t (right.right inside)
  have b := body j 0 1 (pad live (by decide)) (pad chk (by decide)) (get List.mem_cons_self)
  exact pad (openBlock (m:=2) (u:=pair w) (v:=q) h (b.inlineProof mem) size sm) (by decide)

/-- Use the active child of the family at the slot a itself. No validity
assumption is necessary for the empty tag or for reading a child. -/
private theorem liveChild (k : Ground Γ) (site : Pf Γ (Prepared.siteAt w) 0)
    (pairing : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : CheckUnique.Small Γ) (live : Pf Γ (named w U) 512)
    (parent : Pf Γ (checkAt U W) 512) (mem : Pf Γ (.mem a W) 512)
    (ck : Pf Γ (checkAt y a) 512) : Pf Γ (named w y) (T+2^120) := by
  let t := child w a y U
  have act : Pf Γ t (T+1289) := Graph.realiseAt w a k.equality pairing zero uq parent mem ck
  have b := NameChild.activeAt (w:=w) (p:=a) (y:=y) (x:=U)
    (k.push t) (Order.extra t site) (Order.extra t live) (get List.mem_cons_self)
  exact pad (b.inlineProof act) (by decide)

end Family

theorem totalOfFamily (F : Pf (Atoms.context Ω) family T) : Total (atSite Ω) := by
  intro n Γ f i a na
  have sm : price (ex (checkAt 0 a.succ)) + 64 ≤ K := by
    have c := checkDepth 0 a.succ
    rw [price,depth_ex]
    unfold K
    omega
  refine Family.useAt (Family.atNumber F i a) na sm ?_
  intro m Δ g j U W _ parent mem
  rw [Line.rename_ex,renCheck]
  exact pad (familyChild parent mem) (by decide)

theorem liveOfFamily (F : Pf (Atoms.context Ω) family T) (h : Inputs Ω)
    (pair : Order.pairLaw 12 ∈ atSite Ω)
    (zero : Pf (atSite Ω) (ex (empty 0)) 512)
    (uq : CheckUnique.Small (atSite Ω)) : Live (atSite Ω) progressSite := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,Order.Compose.source h.meet,
      Order.Compose.levelsOf (Order.Compose.source h.levels)⟩
  have original : Pf (atSite Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  intro n Γ f i a y na ck
  refine Family.useAt (Family.atNumber F i a) na (of_decide_eq_true rfl) ?_
  intro m Δ g j U W live parent mem
  have r := comp i j
  have site := carry r original
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at site
  have e : Pf Δ (ex (empty 0)) 512 := carry r zero
  exact Family.liveChild (w:=progressSite.map (g ∘ f)) ((k.push Prepare.site).map r)
    site (Graph.carryPair r pair) e (uq.map r) live parent mem (carryCheck j ck)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckFamily

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyChoose
section








/-! # Forming the auxiliary sets in one context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

namespace Family
open CheckSeparation
open private Line.rename_comp Line.rename_and from Hub.ClassCost


variable {Ω : List (HF.Formula 1)} {W L κ M G S : Fin n}
attribute [local irreducible] checkAt

theorem smallFamily (g : Fin 16 → Fin n) : price (rename g family) + 64 ≤ K := by
  rw [price,depth_rename]
  have h := familyDepth
  unfold K; omega

theorem pack (g : Fin 16 → Fin n) (num : Pf Γ (numbers W) 48)
    (ck : Pf Γ (checkAt U W) (2^243+2^230))
    (live : Pf Γ (named (Atoms.site.map g) U) (2^243+2^232)) :
    Pf Γ (rename g family) (2^243+2^233) := by
  let τ : Fin 18 → Fin n := Fin.cases U (Fin.cases W g)
  have r : price (andF (numbers W) (checkAt U W)) ≤ K ∧
      price (andF (named (Atoms.site.map g) U) (andF (numbers W) (checkAt U W))) ≤ K := by
    have l := numbersDepth W
    have m := checkDepth U W
    simp only [price,depth_and,named,depth,K]; omega
  have b : Pf Γ (rename τ checked) (2^243+2^232+24) := by
    rw [checked,Line.rename_and,Line.rename_and,renNumbers,renCheck]
    exact live.andI (num.andI ck r.1) r.2
  have c : price family ≤ K := by
    have h := familyDepth
    unfold price K; omega
  exact pad (Prepared.closeBlock (m:=2) (r:=16) b c) (by decide)

/-- Open the range, graph, and tags in that order. Compute coverage in
    the final context so all four deductions use the same parameters. -/
theorem choose (g : Fin 16 → Fin n) (k : Laws Γ)
    (a : FamilySite.Data Γ (Atoms.site.map g) W κ L t M)
    (s : Inputs Ω) (c : Atoms.Equation.Closed Γ Ω) :
    Pf Γ (rename g family) (2^244-65536) := by
  refine pad (useFilter (e:=2^243+2^233+96) (s.valuesAt c L W) (smallFamily g) ?_)
    (by decide)
  intro _ i values
  rw [Line.rename_comp]
  refine useFilter (e:=2^243+2^233+48) (s.graphAt (c.map i) M.succ W.succ L.succ)
    (smallFamily _) ?_
  intro _ j graph
  rw [Line.rename_comp]
  refine useFilter (e:=2^243+2^233) (s.tagsAt (c.map (comp i j)) L.succ.succ 1)
    (smallFamily _) ?_
  intro _ l tags
  rw [Line.rename_comp]
  have m := comp (comp i j) l
  have A := a.map m
  have K' := k.map m
  have v := carryDescription (comp j l) values
  have u := carryDescription l graph
  have cov := coverage K' A.low A.nums s (c.map m)
  have bound : FamilyGraph.PairBound _ M.succ.succ.succ W.succ.succ.succ L.succ.succ.succ :=
    CheckRank.atFamily A
  have good := FamilyGraph.build K'.nums.eq K'.pair bound u (pad A.nums (by decide)) cov
  have ck := check K' A.low A.nums cov v tags good bound u
  exact pack (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ g) A.nums ck (live K' A cov v tags)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyChoose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectOpen
section


/-! # The four witnesses hidden in a checked matrix -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Search.checkedBound from Hub.CodeRowTheory

variable {U : HF.Formula 3} {A : HF.Formula (n+1)}

private structure Cell (Γ : List (HF.Formula n)) (P : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ P d
  size : depth P ≤ 2^253

private theorem cap (h : depth P ≤ 2^253) : price P+64 ≤ K := by
  unfold price K
  omega

private theorem Cell.left (a : Cell Γ (andF P Q) d) : Cell Γ P (d+24) := by
  have r := a.size
  refine ⟨a.pf.left ((Nat.le_add_right _ 64).trans (cap r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Cell.right (a : Cell Γ (andF P Q) d) : Cell Γ Q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right ((Nat.le_add_right _ 64).trans (cap r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Cell.opened (a : Cell Γ (ex A) d) :
    Cell (A :: Γ.map (rename Fin.succ)) A 0 := by
  have r := a.size
  rw [depth_ex] at r
  exact ⟨get List.mem_cons_self,by omega⟩

private theorem Cell.leave (a : Cell Γ (ex A) 0)
    (b : Pf (A :: Γ.map (rename Fin.succ)) (rename Fin.succ P) d)
    (h : depth P ≤ 2^253) : Pf Γ P (d+48) :=
  pad (a.pf.exE b (cap a.size) (cap h)) (by omega)

def fixed : Site 10 := ⟨6,7,8⟩

def block (U : HF.Formula 3) : HF.Formula 10 :=
  andF (Force.valid fixed 0) <|
    andF (checkAt 1 4) <| andF (checkAt 2 5) <| andF (checkAt 3 9) <|
    andF (named fixed 1) <| andF (named fixed 2) <| andF (named fixed 3)
      (tr fixed 0 (three 1 2 3) U)

theorem checkedEq (U : HF.Formula 3) : checked U = ex (ex (ex (ex (block U)))) := by
  rw [checked,Restricted.test,Line.Ground.renameTranslate]
  let f : Fin 7 → Fin 10 :=
    Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))
  have e : f ∘ Restricted.slots = three 1 2 3 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun b => b.elim0))) i
  rw [show (Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))) = f
    from rfl,e]
  unfold block tr
  rfl

private theorem underBlock {Δ : List (HF.Formula 10)}
    (s : Agrees Δ fixed U) (small : depth U ≤ 2^244)
    (m : Pf Δ (number 4) T) (n : Pf Δ (number 5) T) (z : Pf Δ (number 9) T)
    (h : Cell Δ (block U) 0) :
    Pf Δ (rename (three 4 5 9) U) (cost U+1) := by
  have checks := h.right
  have names := checks.right.right.right
  have a : Args Δ fixed (three 4 5 9) (three 1 2 3) := by
    constructor
    · intro i
      exact Fin.cases m (Fin.cases n (Fin.cases z (fun i => i.elim0))) i
    · intro i
      exact Fin.cases (pad names.left.pf (by decide)) (Fin.cases
        (pad names.right.left.pf (by decide)) (Fin.cases
          (pad names.right.right.left.pf (by decide)) (fun i => i.elim0))) i
    · intro i
      exact Fin.cases (pad checks.left.pf (by decide)) (Fin.cases
        (pad checks.right.left.pf (by decide)) (Fin.cases
          (pad checks.right.right.left.pf (by decide)) (fun i => i.elim0))) i
  have result := (s.use small (p:=0) (pad h.left.pf (by decide)) a).down
  exact pad (ap result names.right.right.right.pf) (by unfold cost; omega)

def groundSite : Site 6 := ⟨2,3,4⟩

theorem applyPoint {Γ : List (HF.Formula 6)}
    (s : Agrees Γ groundSite U) (small : depth U ≤ 2^244)
    (m : Pf Γ (number 0) T) (n : Pf Γ (number 1) T) (z : Pf Γ (number 5) T)
    (h : Pf Γ (checked U) 0) :
    Pf Γ (rename (three 0 1 5) U) (cost U+193) := by
  have b : depth (checked U) ≤ 2^253 :=
    (Search.checkedBound (small.trans (by decide : 2^244 ≤ 2^250))).trans (by decide)
  rw [checkedEq] at b h
  have a := Cell.mk h b
  let A := block U
  have f := Force.comp (Force.comp (Force.comp (Order.added (ex (ex (ex A))) Γ)
    (Order.added (ex (ex A)) _)) (Order.added (ex A) _)) (Order.added A _)
  have s₁ := carry f m
  have s₂ := carry f n
  have s₃ := carry f z
  rw [Line.rename_number] at s₁ s₂ s₃
  have r := underBlock (s.map f) small s₁ s₂ s₃ a.opened.opened.opened.opened
  let P := rename (three (0 : Fin 6) 1 5) U
  let L := rename Fin.succ P
  let M := rename Fin.succ L
  let R := rename Fin.succ M
  have c : depth P ≤ 2^253 := by rw [show P = rename (three 0 1 5) U from rfl,depth_rename]; omega
  have d : depth L ≤ 2^253 := (depth_rename _ _).le.trans c
  have e : depth M ≤ 2^253 := (depth_rename _ _).le.trans d
  have g : depth R ≤ 2^253 := (depth_rename _ _).le.trans e
  have eq : rename Fin.succ R = rename (three 4 5 9) U := by
    simp only [R,M,L,P,Line.rename_comp,SetArithmetic.three_map]
    rfl
  rw [← eq] at r
  exact a.leave (a.opened.leave (a.opened.opened.leave
    (a.opened.opened.opened.leave r g) e) d) c

variable {Ω : List (HF.Formula 1)}
open CodeInduction.ForcedFinish

def siteSlots (i : Fin 12) : Fin 6 :=
  if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 4 else 5

def atOrder (Ω : List (HF.Formula 1)) :=
  rename (three (0 : Fin 4) 1 2) Link.orderF ::
    ((Ω.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

def atFirst (Ω : List (HF.Formula 1)) :=
  number 0 :: (number 3 :: atOrder Ω).map (rename Fin.succ)

def atPoint (Ω : List (HF.Formula 1)) (U : HF.Formula 3) :=
  checked U :: number 0 :: (atFirst Ω).map (rename Fin.succ)

private theorem raisedAt (u : HF.Formula 1) (i : u ∈ Ω) :
    rename (fun _ => Fin.last 3) u ∈ atOrder Ω := by
  have a := List.mem_map_of_mem (f:=rename Fin.succ) i
  have b := List.mem_map_of_mem (f:=rename Fin.succ) a
  have c := List.mem_map_of_mem (f:=rename Fin.succ) b
  rw [Line.rename_comp,Line.rename_comp] at c
  have e : (Fin.succ ∘ Fin.succ) ∘ (Fin.succ : Fin 1 → Fin 2) =
      fun _ => Fin.last 3 := funext (Fin.cases rfl fun i => i.elim0)
  rw [e] at c
  exact .tail _ c

theorem intoPoint (Ω : List (HF.Formula 1)) (U : HF.Formula 3) :
    Force.extend siteSlots (atSite Ω) (atPoint Ω U) := by
  intro u i
  have f : Force.extend Fin.succ (atOrder Ω) (atFirst Ω) :=
    fun p j => .tail _ (List.mem_map_of_mem (.tail _ j))
  have g : Force.extend Fin.succ (atFirst Ω) (atPoint Ω U) :=
    fun p j => .tail _ (.tail _ (List.mem_map_of_mem j))
  rcases List.mem_cons.mp i with rfl | r
  · have a := (Force.comp f g) _ (show rename (three 0 1 2) Link.orderF ∈ atOrder Ω
      from List.mem_cons_self)
    rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
    rw [Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · obtain ⟨u,j,rfl⟩ := List.mem_map.mp r
    have a := (Force.comp f g) _ (raisedAt u j)
    rw [Line.rename_comp] at a ⊢
    exact a

theorem verdict (s : Agrees (atSite Ω) progressSite U) (small : depth U ≤ 2^244) :
    Pf (atPoint Ω U) (rename (three 0 1 5) U) (cost U+193) := by
  have f : Force.extend Fin.succ (atFirst Ω) (atPoint Ω U) :=
    fun p j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have n := carry f (get (u:=number 0) (d:=T) List.mem_cons_self)
  have z : Pf (atFirst Ω) (rename Fin.succ (number 3)) T :=
    get (.tail _ (List.mem_map_of_mem List.mem_cons_self))
  rw [Line.rename_number] at n z
  have t := carry f z
  rw [Line.rename_number] at t
  exact applyPoint (s.map (intoPoint Ω U)) small
    (get (.tail _ List.mem_cons_self)) n t (get List.mem_cons_self)

private theorem bindAll {A B : HF.Formula 4} {C : HF.Formula 5}
    {D E G : HF.Formula 6}
    (z : depth (A.imp (B.imp (.all (C.imp (.all (D.imp (E.imp G))))))) ≤ 2^253)
    (h : Pf (E :: D :: (C :: (B :: A ::
      ((Ω.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map
        (rename Fin.succ)).map (rename Fin.succ)) G d) :
    Pf Ω (.all (.all (.all (A.imp (B.imp (.all (C.imp (.all (D.imp (E.imp G)))))))))) (d+30) := by
  apply h.impI.impI.allI.impI.allI.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K] at z ⊢
  omega

theorem reflect (s : Agrees (atSite Ω) progressSite U) (small : depth U ≤ 2^244) :
    Pf Ω (.all (.all (.all (reflectBody U)))) (cost U+223) := by
  have h := verdict s small
  have z := reflectDepth (small.trans (by decide : 2^244 ≤ 2^250))
  unfold reflectBody pointwise at z
  exact bindAll z h

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectOpen

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectDown
section


/-! # Implication and the two directions for numerical quantifiers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open private Search.numDepth from Hub.CodeRowTheory

def guarded (u : HF.Formula (r+1)) := (number 0).imp u

def every (u : HF.Formula (r+1)) := HF.Formula.all (guarded u)

theorem repDepth (w : Site n) (p x y : Fin n) :
    depth (representative w p x y) ≤ 2^249 := by
  have g := Search.numDepth (0 : Fin 1)
  have f := lowTr w p (fun _ : Fin 1 => y) (g.trans (by decide : 1000 ≤ 2^244))
  have a := GraphKit.Checks.small
  unfold representative checkAt
  simp only [depth_and,depth_rename,named,depth]
  omega

theorem splitRep (h : Pf Γ (representative w p x y) 0) :
    Pf Γ (checkAt y x) T ∧ Pf Γ (named w y) T ∧
    Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) T := by
  have a := repDepth w p x y
  have b : price (representative w p x y) ≤ K := by unfold price K; omega
  unfold representative at a b h
  have i := h.right b
  have c : price (andF (named w y) (tr w p (fun _ : Fin 1 => y) (number 0))) ≤ K := by
    rw [depth_and] at a
    unfold price K
    omega
  exact ⟨pad (h.left b) (by decide),pad (i.left c) (by decide),pad (i.right c) (by decide)⟩

theorem atGround (h : Pf Γ (rename σ (every u)) d) (i : Pf Γ (number x) T)
    (small : depth (every u) ≤ 2^244) :
    Pf Γ (rename (Fin.cases x σ) u) (max (d+2) T+1) := by
  have f := h.specialise x (by unfold every at small; unfold price K; omega)
  rw [guarded,rename,Line.rename_number] at f
  exact ap f i

theorem numeric (w : Site n) (p x : Fin n) (τ : Fin r → Fin n) :
    tr w p (Fin.cases x τ) (number 0) = tr w p (fun _ : Fin 1 => x) (number 0) := by
  have e := Line.Ground.translateRename (number (0 : Fin 1))
    (fun _ => (0 : Fin (r+1))) p w.carrier w.order w.names (Fin.cases x τ)
  rw [Line.rename_number] at e
  unfold tr
  exact e

theorem atForced (s : SiteRules Γ w) (h : Pf Γ (tr w p τ (every u)) T)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w y) T)
    (i : Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) T)
    (small : depth (every u) ≤ 2^244) :
    Pf Γ (tr w p (Fin.cases y τ) u) (T+8) := by
  have f := Force.allE (small.trans (by decide : 2^244 ≤ B+4)) h l
  rw [← numeric w p y τ] at i
  have b : depth (guarded u) ≤ B+4 := by rw [every,depth] at small; unfold B; omega
  exact Force.mp b f (pad v (by decide)) (self s.laws v) (pad i (by decide))

private theorem useRep (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) (i : Pf Γ (number x) T)
    (h : Pf Γ (tr w p τ (every u)) T) (a : Pf Γ (representative w p x y) 0) :
    Pf Γ (rename (Fin.cases x σ) u) (cost u+1) := by
  obtain ⟨c,l,b⟩ := splitRep a
  have e := atForced s h v l b small
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  exact pad (ap (ih.use su v (j.bind i l c)).down e) (by unfold T cost; omega)

theorem useNumber (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) (i : Pf Γ (number x) T)
    (h : Pf Γ (tr w p τ (every u)) T) :
    Pf Γ (rename (Fin.cases x σ) u) (cost u+49) := by
  let R := representative (w.map Fin.succ) p.succ x.succ 0
  have k := s.numbers (sameContext Γ) p x v i
  have f := Order.added R Γ
  have n := carry f i
  rw [Line.rename_number] at n
  have z := useRep (s.map f) (j.map f) small (ih.map f) (carryValid f v)
    n (carryTr f h) (y:=0) (get List.mem_cons_self)
  have e : Fin.succ ∘ Fin.cases x σ = Fin.cases x.succ (Fin.succ ∘ σ) :=
    funext (Fin.cases rfl fun i => rfl)
  have a : Pf (R :: Γ.map (rename Fin.succ)) (rename Fin.succ (rename (Fin.cases x σ) u))
      (cost u+1) := by rw [Line.rename_comp,e]; exact z
  have b : price (cover w p x) + 64 ≤ K := by
    have h := repDepth (w.map Fin.succ) p.succ x.succ 0
    rw [price,cover,depth_ex]
    unfold K
    omega
  have d : price (rename (Fin.cases x σ) u) + 64 ≤ K := by
    simp only [every,guarded,depth] at small
    rw [price,depth_rename]
    unfold K
    omega
  exact pad (k.exE a b d) (by unfold cost; omega)

theorem Agrees.imp (s : SiteRules Γ w) (ha : Agrees Γ w a) (hb : Agrees Γ w b) :
    Agrees Γ w (.imp a b) := by
  intro z m Δ f j p σ τ v i
  have za : depth a ≤ 2^244 := by rw [depth] at z; omega
  have zb : depth b ≤ 2^244 := by rw [depth] at z; omega
  have lim := z.trans (by decide : 2^244 ≤ B+4)
  have lt := lowTr (w.map f) p τ z
  have lg := lowRename σ z
  constructor
  · let P := rename σ (a.imp b)
    let D := P :: Δ
    have l := intoBelow D (w.map f) p τ a
    have h := Force.comp (addContext Δ P) l
    have x := topValid D (w.map f) p τ a
    have ua := (ha.map j) za h x (i.map h)
    have ub := (hb.map j) zb h x (i.map h)
    have a' := ap ua.down (topForced D (w.map f) p τ a)
    have e := carry l (get (Γ:=D) (u:=P) (d:=0) List.mem_cons_self)
    rw [show P = rename σ (a.imp b) from rfl,Line.rename_comp,rename] at e
    have b' := ap ub.up (ap e a')
    have c := Force.impI (w:=w.map f) (σ:=τ) (p:=p) (Γ:=D) lim b'
    exact pad (introPf c lg lt) (by simp only [cost,depth,T]; omega)
  · have ua := ha za j v i
    have ub := hb zb j v i
    let P := tr (w.map f) p τ (.imp a b)
    let Q := rename σ a
    let D := Q :: P :: Δ
    have l := Force.comp (addContext Δ P) (addContext _ Q)
    have t := ap (Order.extra Q (Order.extra P ua.up)) (get (u:=Q) (d:=0) (Γ:=D) List.mem_cons_self)
    have u : Pf D P 0 := get (.tail _ List.mem_cons_self)
    have va := carryValid l v
    have e := Force.self (Laws.map s.laws j) v
    have y := Force.mp lim u (pad va (by unfold cost T; omega)) (pad (carryEdge l e)
      (by unfold cost T; omega)) t
    have r := ap (Order.extra Q (Order.extra P ub.down)) y
    have g := introPf r (lowRename σ za) (lowRename σ zb)
    exact pad (introPf g lt lg) (by simp only [cost,depth]; omega)

theorem downAll (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) :
    Pf Γ ((tr w p τ (every u)).imp (rename σ (every u))) (cost (every u)) := by
  let H := tr w p τ (every u)
  let D := H :: Γ
  let R := number (0 : Fin (n+1))
  have e := Order.added R D
  have f := Force.comp (addContext Γ H) e
  have h := carryTr e (get (Γ:=D) (u:=H) (d:=T) List.mem_cons_self)
  have a := useNumber (s.map f) (j.map f) small (ih.map f)
    (carryValid f v) (x:=0) (get List.mem_cons_self) h
  have m := lowRename σ small
  have i : Pf D (rename σ (every u)) (cost u+55) := by
    simp only [every,guarded,rename,Line.rename_number] at m ⊢
    apply a.impI.allI.enlarge _ le_rfl
    simp only [R,price,depth,K,depth_rename] at m ⊢
    have hn := Search.numDepth (0 : Fin (n+1))
    omega
  exact pad (introPf i (lowTr w p τ small) m) (by simp only [cost,every,guarded,depth]; omega)

open Atoms.EqLogic (eqAt)
open private Search.numDepth from Hub.CodeRowTheory

private theorem flipHead (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (v : Pf Γ (Force.valid w t) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (e : Pf Γ (eqAt w t x y) T) (small : depth u ≤ 2^244) :
    Pf Γ ((tr w t (Fin.cases y τ) u).imp (tr w t (Fin.cases x τ) u)) (2^251) := by
  have h := pad v (Nat.le_add_right T 64)
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x τ i)) (T+64) :=
    Fin.cases (pad nx (by decide)) (fun i => pad (j.live i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y τ i)) (T+64) :=
    Fin.cases (pad ny (by decide)) (fun i => pad (j.live i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w t (Fin.cases x τ i) (Fin.cases y τ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl s.eqs h (pad (j.live i) (by decide)))
  have a := Congruence.relate s.eqs h l₀ l₁ e'
  exact pad (a.flip.transfer s.laws s.eqs le_rfl h (small.trans (by decide))) (by omega)

private theorem clash (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (number z) T) (cy : Pf Γ (checkAt y z) T) (ny : Pf Γ (named w y) T)
    (v : Pf Γ (Force.valid w t) T) (l : Pf Γ (edge w t q) T)
    (e : Pf Γ (tr w t (two x y) (.eq 0 1)) T) :
    Pf Γ .bot (cost u+7) := by
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  have nn : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have g := atGround h num small
  have m := (ih.use su v (j.bind num ny cy)).up
  have s₁ := ap m g
  have a := ap (flipHead s j v nx ny e su) s₁
  have k : T ≤ max (2^251) (max (cost u) (max (T+2) T+1)+1)+1 := by unfold T; omega
  have b := Force.mp nn no (pad v k) (pad l k) a
  unfold tr at b
  exact pad b (by unfold cost T; omega)

private theorem picked (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (pick : Pf Γ (decision w q x) (2^248+3)) :
    Pf Γ .bot (cost u+151) := by
  have low : 2^248+3 ≤ cost u+7 := by unfold cost; omega
  apply pad (d:=max (cost u+7) (2^248+3)+144) _ (by omega)
  apply openDecision (goal:=.bot) (d:=cost u+7) (of_decide_eq_true rfl) pick
  intro m Δ f ext z y t v l num cy ny e
  have h' := carry ext h
  rw [Line.rename_comp] at h'
  have no' := carryTr ext no
  rw [show f ∘ Fin.cases x τ = Fin.cases (f x) (f ∘ τ)
    from funext (Fin.cases rfl fun _ => rfl)] at no'
  have c := carry ext nx
  have r := clash (s.map ext) (j.map ext) small (ih.map ext) h' no' c num cy ny v l e
  exact r

private theorem chooseAt (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (v : Pf Γ (Force.valid w p) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) T)
    (a : Pf Γ (Force.valid w q) T) (l : Pf Γ (edge w q p) T) :
    Pf Γ .bot (cost u+151) := by
  have low := (Search.numDepth (0 : Fin (r+1))).trans (by decide : 1000 ≤ 2^244)
  have b := decisionDown s.laws low (pad v (by decide)) a l (pad num (by decide))
  rw [numeric] at b
  have law := s.decide (sameContext Γ) q x
  have y := ap (ap (ap law a) nx) b
  exact picked s j small ih h no nx y

theorem forceAt (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (v : Pf Γ (Force.valid w p) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) T) :
    Pf Γ (tr w p (Fin.cases x τ) u) (cost u+164) := by
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  have vu := su.trans (by decide : 2^244 ≤ B)
  have nn : depth (N (N u)) ≤ B+4 := by simp only [depth]; omega
  have f := intoBelow Γ w p (Fin.cases x τ) (N u)
  have x₀ := topValid Γ w p (Fin.cases x τ) (N u)
  have e := topEdge Γ w p (Fin.cases x τ) (N u)
  have no := topForced Γ w p (Fin.cases x τ) (N u)
  have h' := carry f h
  rw [Line.rename_comp] at h'
  have m := carryTr f num
  have l : Fin.succ ∘ Fin.cases x τ = Fin.cases x.succ (Fin.succ ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [l] at m no
  have z := chooseAt (s.map f) (j.map f) small (ih.map f) h' no (carry f nx)
    (carryValid f v) m x₀ e
  have n : Pf Γ (tr w p (Fin.cases x τ) (N (N u))) (cost u+161) := by
    apply Force.impI nn
    unfold tr
    exact z
  have a := feed (a:=u) (σ:=Fin.cases x τ) (d:=T+80*depth u+80)
    s.laws v nn (by omega) n (fun l v t => stable l v vu t)
  exact pad a (by unfold cost T; omega)

theorem upAll (s : SiteRules Γ w) (j : Args Γ w σ τ) (small : depth (every u) ≤ 2^244)
    (ih : Agrees Γ w u) (_v : Pf Γ (Force.valid w p) T) :
    Pf Γ ((rename σ (every u)).imp (tr w p τ (every u))) (cost (every u)) := by
  let H := rename σ (every u)
  let D := H :: Γ
  let τ'  : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ τ)
  let w' := w.map Fin.succ
  let A := binder D w
  have l := intoBinder D w
  have k := intoBelow A w' p.succ τ' (number 0)
  have f := Force.comp l k
  have i := Force.comp (addContext Γ H) f
  have q := topValid A w' p.succ τ' (number 0)
  have a := topForced A w' p.succ τ' (number 0)
  have g := carry f (get (Γ:=D) (u:=H) (d:=T) List.mem_cons_self)
  rw [show H = rename σ (every u) from rfl,Line.rename_comp] at g
  have x := carry k (topName D w)
  have e : Fin.succ ∘ τ' = Fin.cases 1 ((Fin.succ ∘ Fin.succ) ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e] at a
  have b := forceAt (s.map i) (j.map i) small (ih.map i) g q (x:=1) x a
  have t : depth (guarded u) ≤ B+4 := by rw [every,depth] at small; unfold B; omega
  have m := Force.impI (Γ:=A) (w:=w') (p:=p.succ) (σ:=τ') t
    (d:=cost u+164) (by rw [e]; exact b)
  have y := Force.allI (Γ:=D) (w:=w) (p:=p) (σ:=τ)
    (small.trans (by decide : 2^244 ≤ B+4)) m
  exact pad (introPf y (lowRename σ small) (lowTr w p τ small))
    (by simp only [cost,every,guarded,depth]; omega)

theorem Agrees.every (s : SiteRules Γ w) (ih : Agrees Γ w u) :
    Agrees Γ w (Reflection.every u) := by
  intro z m Δ f ext p σ τ v i
  exact ⟨upAll (s.map ext) i z (ih.map ext) v,downAll (s.map ext) i z (ih.map ext) v⟩

private theorem addTwo (s : SiteRules Γ w)
    (v : Pf Γ (Force.valid w p) T) (z : depth a ≤ 2^244)
    (h : Pf Γ (tr w p τ a) (T+3)) :
    Pf Γ (tr w p τ (N (N a))) (2^249) := by
  have nn : depth (N (N a)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have f := intoBelow Γ w p τ (N a)
  have u := topValid Γ w p τ (N a)
  have e := topEdge Γ w p τ (N a)
  have m := topForced Γ w p τ (N a)
  have k : Laws (Force.below Γ w p τ (N a)) (w.map Fin.succ) := Laws.map s.laws f
  have q := Force.down k (z.trans (by decide : 2^244 ≤ B+3))
    (carryValid f v) u (pad e (by decide)) (carryTr f h)
  have y := Force.self k u
  have bound : depth (N a) ≤ B+4 := by simp only [depth]; unfold B; omega
  have x := Force.mp bound m (pad u (by omega)) (pad y (by omega)) q
  exact pad (Force.impI nn x) (by unfold T; omega)

private theorem removeTwo (s : SiteRules Γ w)
    (v : Pf Γ (Force.valid w p) T) (z : depth a ≤ 2^244)
    (h : Pf Γ (tr w p τ (N (N a))) (T+3)) :
    Pf Γ (tr w p τ a) (2^252) := by
  have n : depth (N (N a)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have y := feed (a:=a) (σ:=τ) (d:=T+80*depth a+80) s.laws v n
    (z.trans (by decide)) h (fun l v t => stable l v (z.trans (by decide)) t)
  exact pad y (by unfold T; omega)

private theorem trDouble (s : SiteRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (z : depth u ≤ 2^244) (τ : Fin r → Fin n) :
    Pf Γ ((tr w p τ (.all u)).imp (tr w p τ (.all (N (N u))))) (2^252+8) ∧
    Pf Γ ((tr w p τ (.all (N (N u)))).imp (tr w p τ (.all u))) (2^252+8) := by
  have b : depth (.all u) ≤ B+4 := by rw [depth]; unfold B; omega
  have c : depth (.all (N (N u))) ≤ B+4 := by simp only [depth]; unfold B; omega
  have i : depth (.all (N (N u))) ≤ 2^244 + 3 := by simp only [depth]; omega
  have l : depth (tr w p τ (.all u)) ≤ 2^248 := by
    have d : depth (tr w p τ (.all u)) ≤ 86+4*depth (.all u) := by
      unfold tr
      exact Line.Ground.depth_bound ..
    rw [depth] at d
    omega
  have k : depth (tr w p τ (.all (N (N u)))) ≤ 2^248 := by
    have d : depth (tr w p τ (.all (N (N u)))) ≤ 86+4*depth (.all (N (N u))) := by
      unfold tr
      exact Line.Ground.depth_bound ..
    omega
  constructor
  · let a := tr w p τ (.all u)
    let D := a :: Γ
    have j := intoBinder D w
    have f := Force.comp (addContext Γ a) j
    have h := Force.allE b (carryTr j (get (Γ:=D) (d:=T) (u:=a) List.mem_cons_self))
      (topName D w)
    have e := addTwo (s.map f) (carryValid f v) z h
    have g := Force.allI (w:=w) (p:=p) (σ:=τ) c e
    exact pad (introPf g l k) (by decide)
  · let a := tr w p τ (.all (N (N u)))
    let D := a :: Γ
    have j := intoBinder D w
    have f := Force.comp (addContext Γ a) j
    have h := Force.allE c (carryTr j (get (Γ:=D) (d:=T) (u:=a) List.mem_cons_self))
      (topName D w)
    have e := removeTwo (s.map f) (carryValid f v) z h
    have g := Force.allI (w:=w) (p:=p) (σ:=τ) b e
    exact introPf g k l

private theorem groundDouble (z : depth u ≤ 2^244) (σ : Fin r → Fin n) :
    Pf Γ ((rename σ (.all u)).imp (rename σ (.all (N (N u))))) 20 ∧
    Pf Γ ((rename σ (.all (N (N u)))).imp (rename σ (.all u))) 20 := by
  let U := rename (Fin.cases 0 (Fin.succ ∘ σ)) u
  have k : depth U ≤ 2^244 := (depth_rename _ _).le.trans z
  change Pf Γ ((HF.Formula.all U).imp (.all (N (N U)))) 20 ∧
    Pf Γ ((HF.Formula.all (N (N U))).imp (.all U)) 20
  constructor
  · have a := (get (u:=HF.Formula.all U) (Γ:=HF.Formula.all U :: Γ)
      (d:=0) List.mem_cons_self).fresh
    have b := ap (get (u:=N U) (d:=0) List.mem_cons_self)
      ((a.enlarge (k:=max K (price (.all U))) (show max K (price (.all U)) ≤ K from by
        simp only [price,depth,K]; omega) le_rfl).weaken fun _ i => .tail (N U) i)
    apply b.impI.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K]
    omega
  · have a := (get (u:=HF.Formula.all (N (N U))) (Γ:=HF.Formula.all (N (N U)) :: Γ)
      (d:=0) List.mem_cons_self).fresh
    apply a.classical.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K]
    omega

private theorem chain (h : Pf Γ (P.imp Q) d) {R : HF.Formula n}
    (f : Pf Γ (Q.imp R) e) (l : depth P ≤ 2^248) (k : depth R ≤ 2^248) :
    Pf Γ (P.imp R) (max d e+4) := by
  have x := ap (Order.extra P h) (get (d:=0) List.mem_cons_self)
  exact pad (introPf (ap (Order.extra P f) x) l k) (by omega)

theorem Agrees.double (s : SiteRules Γ w) (h : Agrees Γ w (.all u)) :
    Agrees Γ w (.all (N (N u))) := by
  intro z m Δ f j p σ τ v i
  have k : depth (.all u) ≤ 2^244 := by simp only [depth] at z ⊢; omega
  have t : depth u ≤ 2^244 := by rw [depth] at k; omega
  have b := h k j v i
  obtain ⟨a,c⟩ := trDouble (s.map j) v t τ
  obtain ⟨d,e⟩ := groundDouble (Γ:=Δ) t σ
  have g := lowRename σ z
  have l := lowTr (w.map f) p τ z
  constructor
  · have r := chain e b.up g (lowTr (w.map f) p τ k)
    exact pad (chain r a g l) (by simp only [cost,depth]; omega)
  · have r := chain c b.down l (lowRename σ k)
    exact pad (chain r d l g) (by simp only [cost,depth]; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectDown

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFormula
section


/-! # The canonical arithmetic translation on check names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def Equations (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a b : Arg B),
    Agrees Γ w (SetArithmetic.formula ArithmeticPath.canonical s (.equal a b))

theorem Equations.map (h : Equations Γ w) (i : Force.extend f Γ Δ) :
    Equations Δ (w.map f) := by
  intro B r s a b
  exact (h s a b).map i

theorem Agrees.neg (s : SiteRules Γ w) (h : Agrees Γ w a) : Agrees Γ w (N a) :=
  Agrees.imp s h bot

theorem Agrees.and (s : SiteRules Γ w) (h : Agrees Γ w a) (k : Agrees Γ w b) :
    Agrees Γ w (andF a b) :=
  Agrees.neg s (Agrees.imp s h (Agrees.neg s k))

theorem Agrees.some (s : SiteRules Γ w) (h : Agrees Γ w u) :
    Agrees Γ w (someNat u) :=
  Agrees.neg s (Agrees.double s (Agrees.every s (Agrees.neg s h)))

theorem formula (h : SiteRules Γ w) (q : Equations Γ w)
    {r : Nat} {B F : SortContext sig} (f : F = []) (s : Slots B F r) :
    (a : Formula sig B F) →
      Agrees Γ w (SetArithmetic.formula ArithmeticPath.canonical s a)
  | .falsum => by rw [SetArithmetic.formula]; exact bot
  | .truth => by rw [SetArithmetic.formula]; exact Agrees.imp h bot bot
  | .rel _ _ => by rw [SetArithmetic.formula]; exact bot
  | .equal (sort:=.set) _ _ => by rw [SetArithmetic.formula]; exact bot
  | .equal (sort:=.num) a b => by subst F; exact q s a b
  | .neg a => by rw [SetArithmetic.formula]; exact Agrees.neg h (formula h q f s a)
  | .imp a b => by
    rw [SetArithmetic.formula]
    exact Agrees.imp h (formula h q f s a) (formula h q f s b)
  | .disj a b => by
    rw [SetArithmetic.formula]
    exact Agrees.imp h (Agrees.neg h (formula h q f s a)) (formula h q f s b)
  | .conj a b => by
    rw [SetArithmetic.formula]
    exact Agrees.and h (formula h q f s a) (formula h q f s b)
  | .iff a b => by
    rw [SetArithmetic.formula]
    exact Agrees.and h (Agrees.imp h (formula h q f s a) (formula h q f s b))
      (Agrees.imp h (formula h q f s b) (formula h q f s a))
  | .forallE .num a => by
    rw [SetArithmetic.formula]
    exact Agrees.every h (formula h q f s.bind a)
  | .existsE .num a => by
    rw [SetArithmetic.formula]
    exact Agrees.some h (formula h q f s.bind a)
  | .forallE .set _ => by rw [SetArithmetic.formula]; exact bot
  | .existsE .set _ => by rw [SetArithmetic.formula]; exact bot
termination_by structural a => a

theorem numerical (h : SiteRules Γ w) (q : Equations Γ w)
    (P : MatrixEval.P) : Agrees Γ w (matrix P) :=
  formula h q rfl LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers P)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFormula

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFinish
section



/-! # Two derived reflection sentences and their raw price -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open CodeInduction.ForcedFinish
open Source (Deduction)
variable {Ω : List (HF.Formula 1)} {R : MatrixEval.P}

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  site : SiteInfo Ω
  decision : DecisionInput Ω
  names : Coverage (atSite Ω) progressSite
  equations : Equations (atSite Ω) progressSite

theorem Inputs.rules (h : Inputs Ω) : SiteRules (atSite Ω) progressSite :=
  ⟨h.site.data.order,h.site.data.congruence,DecisionInput.expand h.decision,h.names⟩

theorem derive (h : Inputs Ω) (z : depth (matrix R) ≤ 2^244) :
    Pf Ω (reflectF R) (2^253) :=
  pad (reflect (numerical h.rules h.equations R) z) (by unfold cost; omega)

theorem check (h : Inputs Ω) : Pf Ω (reflectF MatrixEval.check) (2^253) :=
  derive h (matrixDepth.trans (by decide))

theorem reject (h : Inputs Ω) : Pf Ω (reflectF MatrixEval.reject) (2^253) :=
  derive h ((Nat.le_add_right _ _).trans Prepared.RejectSize.last)

/-- Transport charges the supplied background once, independently of
the number of occurrences of a background formula in the search. -/
theorem raw (h : Inputs Ω) (z : depth (matrix R) ≤ 2^244)
    (data : ∀ u ∈ Ω, Deduction start (Line.read u Link.input) K (2^253)) :
    Deduction start (Line.read (reflectF R) Link.input) K (2^254) := by
  have s : Supply start Link.input Ω K (2^253) :=
    ⟨fun _ => (Deduction.hyp Link.Accept.valid).enlarge (by decide) (by decide),data⟩
  exact ((derive h z).transport le_rfl s).enlarge le_rfl (by decide)

def augment (Ω : List (HF.Formula 1)) :=
  reflectF MatrixEval.check :: reflectF MatrixEval.reject :: Ω

theorem background (h : Inputs Ω)
    (data : ∀ u ∈ Ω, Deduction start (Line.read u Link.input) K (2^253)) :
    Background (augment Ω) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact raw h (matrixDepth.trans (by decide)) data
  rcases List.mem_cons.mp hu with rfl | hu
  · exact raw h ((Nat.le_add_right _ _).trans Prepared.RejectSize.last) data
  exact (data u hu).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSetupReflection
section


/-! # Discharging both local reflection hypotheses in the set calculus

The input theory stays fixed. A temporary reflection sentence is added
only on the branch that uses it. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open private Search.outputAux from Hub.CodeSetExtractInput
variable {Ω : List (HF.Formula 1)}

/-- Reflection is a derived rule. Its proof is charged only once. -/
theorem Inputs.output (s : Inputs Ω) :
    Pf (returning ++ raised Ω) outputF (2^254) := by
  let B := reflectF MatrixEval.check
  let Γ := B :: Ω
  have i : Force.extend id (atSite Ω) (Prepare.site :: context Γ) := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append.mpr (.inr (.tail _ h)))
  have inc : ∀ v ∈ context Γ, v ∈ Prepare.site :: context Γ := fun _ h => .tail _ h
  have b := s.site.data.map i
  have a := Search.outputAux inc (s.site.order.map i) b.order b.congruence
    (Force.Decisions.map (Force.DecisionInput.expand s.decision) i) List.mem_cons_self
  have site : Pf (context Γ) Prepare.site 24 := (data Γ).1
  have move : ∀ u ∈ context Γ, u ∈ last B :: context Ω := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact .tail _ (List.mem_append.mpr (.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append.mpr (.inr h))
  have j : Force.extend (fun _ => Fin.last 11) Ω (context Ω) :=
    fun _ h => List.mem_append.mpr (.inr (List.mem_map_of_mem h))
  exact pad (((a.inlineProof site).weaken move).inlineProof (carry j (check s))) (by decide)

open Prepared (chosen localAt checkSlots location)

private theorem rejectSmall : depth (matrix MatrixEval.reject) ≤ 2^244 :=
  (Nat.le_add_right _ _).trans Prepared.RejectSize.last

private theorem localRule {R : MatrixEval.P} (s : Inputs Ω) (z : depth (matrix R) ≤ 2^244) :
    Pf Ω (reflectF R) (2^253-2048) :=
  pad (reflect (numerical s.rules s.equations R) z) (by unfold cost; omega)

private theorem formulaSmall {R : MatrixEval.P} (small : depth (matrix R) ≤ 2^244) :
    depth (reflectF R) ≤ 2^253 + 3 := by
  have z := reflectDepth (small.trans (by decide : 2^244 ≤ 2^250))
  simp only [reflectF,depth]
  omega

private theorem priceInitial : price Prepared.initial + 64 ≤ K := by
  rw [Prepared.initial]
  exact Prepared.initialPrice

private theorem room {p q : HF.Formula 1} (ok : depth p ≤ 2^253 + 3)
    (r : price q + 64 ≤ K) : max (max K (price (.imp p q))) K ≤ K := by
  simp only [price,depth,K] at r ⊢
  omega

/-- Introduce the negative test locally, then discharge it by a cut
    outside the five existential eliminations. -/
private theorem initialAux (s : Inputs Ω) {B : HF.Formula 1}
    {Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}
    (stages : Prepared.Stages Δ G)
    (small : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight)
    (eqn : reflectF MatrixEval.reject = B)
    (law : Pf Ω B (2^253-2048))
    (ok : depth B ≤ 2^253 + 3) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  let Γ := B :: Ω
  have i : Force.extend id (atSite Ω) (atSite Γ) := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have j : ∀ u ∈ Line.acceptable :: Ω, u ∈ Line.acceptable :: Γ := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have k : ∀ u ∈ localAt Ω R, u ∈ localAt Γ R := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact .tail _ List.mem_cons_self
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact .tail _ (.tail _ (List.mem_map_of_mem (j v hv)))
  have a := s.site.data.map i
  have mem : reflectF MatrixEval.reject ∈ Γ := List.mem_cons.mpr (.inl eqn)
  have screen := Prepared.screenAt (s.site.order.map i) a
    (Force.Decisions.map (Force.DecisionInput.expand s.decision) i)
    small mem (live.weaken k)
  have step := stages.initialTight a small (start.weaken j) bound screen
    (fun u h => (facts u h).weaken k)
  have reorder : ∀ u ∈ Line.acceptable :: Γ, u ∈ B :: Line.acceptable :: Ω := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact .tail _ List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have law' : Pf (Line.acceptable :: Ω) B (2^253-2048) :=
    law.weaken fun _ h => .tail _ h
  exact (law'.cut (step.weaken reorder)).enlarge (room ok priceInitial)
    (by decide)

theorem Inputs.initial (s : Inputs Ω)
    {Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}
    (stages : Prepared.Stages Δ G)
    (small : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) :=
  initialAux s stages small start bound live facts rfl (localRule s rejectSmall)
    (formulaSmall rejectSmall)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSetupReflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectExist
section


/-! # Removing an implicit numerical guard

A graph witness is an unrestricted set variable. On the ground side,
its graph implies the numeral test. On the forcing side, a stronger
condition can decide the witness once the same test has been forced.
This permits the ordinary existential binder in the term graph without
altering the syntax of the compiler. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open Atoms.EqLogic (eqAt)
private theorem moveHead (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (v : Pf Γ (Force.valid w t) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (e : Pf Γ (eqAt w t x y) T) (small : depth u ≤ 2^244) :
    Pf Γ ((tr w t (Fin.cases x τ) u).imp (tr w t (Fin.cases y τ) u)) (2^251) := by
  have h := pad v (Nat.le_add_right T 64)
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x τ i)) (T+64) :=
    Fin.cases (pad nx (by decide)) (fun i => pad (j.live i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y τ i)) (T+64) :=
    Fin.cases (pad ny (by decide)) (fun i => pad (j.live i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w t (Fin.cases x τ i) (Fin.cases y τ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl s.eqs h (pad (j.live i) (by decide)))
  have a := Congruence.relate s.eqs h l₀ l₁ e'
  exact pad (a.transfer s.laws s.eqs le_rfl h (small.trans (by decide))) (by omega)

def Out (Γ : List (HF.Formula n)) (w : Site n) (u : HF.Formula (r+1)) : Prop :=
  depth u ≤ T →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
  ∀ {σ τ : Fin r → Fin m}, Args Δ (w.map f) σ τ →
  (∀ x, Pf Δ (rename (Fin.cases x σ) u) T → Pf Δ (number x) (2^251)) ∧
  (∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (named (w.map f) x) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) u) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) (number 0)) (2^251))

theorem Out.map (h : Out Γ w u) (i : Force.extend f Γ Δ) : Out Δ (w.map f) u := by
  intro z m Δ f j
  exact h z (Force.comp i j)

private theorem decideWitness (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth u ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) (2^251))
    (h : Pf Γ (tr w p (Fin.cases x τ) u) T) :
    Pf Γ (rename σ (ex u)) (cost u+159) := by
  rw [numeric] at num
  have law := s.decide (sameContext Γ) p x
  have pick := ap (ap (ap law v) nx) num
  have room : price (rename σ (ex u))+64 ≤ K := by
    rw [price,depth_rename,depth_ex]
    unfold K
    unfold T at sm
    omega
  apply pad (d:=max (cost u+15) (2^251+1)+144) _ (by unfold cost; omega)
  apply openDecision (d:=cost u+15) room pick
  intro m Δ f ext z y t vt l a b c eq
  have h' := carryTr ext h
  have e : f ∘ Fin.cases x τ = Fin.cases (f x) (f ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e] at h'
  have k := decisionDown (Laws.map s.laws ext) sm (pad (carryValid ext v) (by decide))
    vt l (pad h' (by decide))
  have r := (j.map ext).bind a c b
  have flip := moveHead (s.map ext) (j.map ext) vt (carry ext nx) c
    (x:=f x) (y:=y) eq sm
  have ans := ap (ih sm ext vt r).down (ap flip k)
  rw [Line.rename_comp,Line.rename_ex]
  apply pad (d:=cost u+2+12) _ (by omega)
  refine Deriv.exI z ?_ (by rw [price,depth_ex,depth_rename]; unfold K; unfold T at sm; omega)
  rw [Line.rename_comp,show atSlot z ∘ Fin.cases 0 (Fin.succ ∘ (f ∘ σ)) = Fin.cases z (f ∘ σ)
    from funext (Fin.cases rfl fun _ => rfl)]
  exact pad ans (by unfold cost; omega)

private theorem forceWitness (s : SiteRules Γ w) (sm : depth (ex u) ≤ T)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w y) T)
    (h : Pf Γ (tr w p (Fin.cases y τ) u) (cost u+1)) :
    Pf Γ (tr w p τ (ex u)) (cost u+22) := by
  let A := HF.Formula.all (N u)
  have k : depth A ≤ B+4 := by
    rw [depth_ex] at sm
    simp only [A,depth]
    unfold T at sm
    unfold B
    omega
  have z : depth u ≤ 2^244 := by rw [depth_ex] at sm; unfold T at sm; omega
  have lim : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have r : Pf Γ (tr w p τ (ex u)) (max (2^248+15) (cost u+1)+3) := by
    apply feed (a:=ex u) (d:=2^248+15) s.laws v (z.trans (by decide))
      (sm.trans (by decide)) h
    intro D laws v h
    have g := intoBelow D w p τ A
    have q := topValid D w p τ A
    have no := topForced D w p τ A
    have e := topEdge D w p τ A
    have a := Force.allE (x:=y.succ) k no (carry (Force.comp (addContext Γ _) g)
      l)
    have h' := carryTr g h
    have map : Fin.succ ∘ Fin.cases y τ = Fin.cases y.succ (Fin.succ ∘ τ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [map] at h'
    have j := decisionDown (Laws.map laws g) z (pad (carryValid g v) (by decide)) q e
      (pad h' (by decide))
    have clash := Force.mp lim a (pad q (by decide))
      (pad (Force.self (Laws.map laws g) q) (by decide)) j
    exact Force.impI (a:=A) (b:=.bot) (sm.trans (by decide)) (by unfold tr at clash ⊢; exact clash)
  exact pad r (by unfold cost; omega)

private theorem supplyWitness (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (rename (Fin.cases x σ) u) T) (i : Pf Γ (number x) T) :
    Pf Γ (tr w p τ (ex u)) (cost u+70) := by
  let R := representative (w.map Fin.succ) p.succ x.succ 0
  have f := Order.added R Γ
  have k := s.numbers (sameContext Γ) p x v i
  have low : depth u ≤ T := by rw [depth_ex] at sm; omega
  obtain ⟨c,l,_⟩ := splitRep (w:=w.map Fin.succ) (p:=p.succ) (x:=x.succ) (y:=0)
    (get (u:=R) (Γ:=R :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  have a := carry f i
  rw [Line.rename_number] at a
  have m := carry f h
  rw [Line.rename_comp,show Fin.succ ∘ Fin.cases x σ = Fin.cases x.succ (Fin.succ ∘ σ)
    from funext (Fin.cases rfl fun _ => rfl)] at m
  have b := ap (ih low f (carryValid f v) ((j.map f).bind a l c)).up m
  have d := forceWitness (s.map f) sm (carryValid f v) l
    (τ:=Fin.succ ∘ τ) (pad b (by unfold T cost; omega))
  have e : price (cover w p x)+64 ≤ K := by
    have u₀ := repDepth (w.map Fin.succ) p.succ x.succ 0
    rw [price,cover,depth_ex]
    unfold K
    omega
  have r : price (tr w p τ (ex u))+64 ≤ K := by
    have u₀ := lowTr w p τ sm
    unfold price K
    omega
  apply pad (d:=max (2^252) (cost u+22)+48) _ (by unfold cost; omega)
  refine k.exE ?_ e r
  rw [tr,Line.Ground.renameTranslate]
  unfold tr at d
  exact d

private theorem putExists (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (t : Out Γ w u) (h : Pf Γ (rename σ (ex u)) 0) :
    Pf Γ (tr w p τ (ex u)) (cost u+121) := by
  let U := rename (Fin.cases 0 (Fin.succ ∘ σ)) u
  let D := U :: Γ.map (rename Fin.succ)
  have f := Order.added U Γ
  have z : depth u ≤ T := by rw [depth_ex] at sm; omega
  have m := (t z f (j.map f)).1 0 (get (u:=U) List.mem_cons_self)
  have g := Force.comp f (addContext D (number 0))
  have x := supplyWitness (s.map g) (j.map g) sm (ih.map g) (carryValid g v)
    (x:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (rename Fin.succ (tr w p τ (ex u))) (cost u+73) := by
    have b := lowTr (w.map Fin.succ) p.succ (Fin.succ ∘ τ) sm
    have c := introPf x (of_decide_eq_true rfl) b
    rw [tr,Line.Ground.renameTranslate]
    unfold tr at c
    exact pad (ap c m) (by unfold cost; omega)
  have e := lowTr w p τ sm
  rw [Line.rename_ex] at h
  exact pad (h.exE a (by rw [price,depth_ex,depth_rename]; unfold K; unfold T at sm z; omega)
    (by unfold price K; omega)) (by omega)

private theorem readExists (s : SiteRules Γ w) (o : Force.Preorder Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (t : Out Γ w u) (h : Pf Γ (tr w p τ (ex u)) 0) :
    Pf Γ (rename σ (ex u)) (cost u+192) := by
  let G := rename σ (ex u)
  let D := N G :: Γ
  have no : Pf D (N G) 0 := get List.mem_cons_self
  have z : depth u ≤ T := by rw [depth_ex] at sm; omega
  have i := addContext Γ (N G)
  have bad : Pf D .bot (cost u+182) := by
    apply pad (d:=max (max 0 (cost u+160)) T+22) _ (by unfold cost T; omega)
    apply refuteEx (d:=cost u+160) (o.map i) (carryValid i v)
      (sm.trans (by decide)) (carryTr i h)
    intro m Δ f l y q ny vq _ fact
    have e := Force.comp i l
    have num := (t z e (j.map e)).2 q y vq ny fact
    have hit := decideWitness (s.map e) (j.map e) z (ih.map e) vq ny num fact
    have deny := carry l no
    rw [N,rename,show G = rename σ (ex u) from rfl,Line.rename_comp] at deny
    exact pad (ap deny hit) (by omega)
  apply bad.impI.classical.enlarge _ le_rfl
  have a := lowRename σ sm
  simp only [price,depth,K,G]
  omega

theorem Agrees.unrestricted (s : SiteRules Γ w) (o : Force.Preorder Γ w)
    (t : Out Γ w u) (ih : Agrees Γ w u) : Agrees Γ w (ex u) := by
  intro sm m Δ f ext p σ τ v j
  have a := lowRename σ sm
  have b := lowTr (w.map f) p τ sm
  constructor
  · have i := addContext Δ (rename σ (ex u))
    have l := Force.comp ext i
    have z := putExists (p:=p) (s.map l) (j.map i) sm (ih.map l) (Order.extra _ v)
      (t.map l) (get List.mem_cons_self)
    exact pad (introPf z a b) (by simp only [cost,depth_ex]; omega)
  · have i := addContext Δ (tr (w.map f) p τ (ex u))
    have l := Force.comp ext i
    have z := readExists (p:=p) (s.map l) (o.map l) (j.map i) sm (ih.map l)
      (Order.extra _ v) (t.map l) (get List.mem_cons_self)
    exact pad (introPf z b a) (by simp only [cost,depth_ex]; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectExist

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTerm
section


/-! # Structural comparison of arbitrary numerical equations

A graph is compared only on numerical inputs and outputs. The three
occurrences of an unrestricted binder require extra evidence of the
bound slot's numerical type. In particular, the outer binder of a
binary operation is handled without assuming the inner slot is numeric.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp from Hub.ClassCost
open private Force.trRename from Hub.CodeSiteTagRank
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a : HF.Formula r}

theorem Agrees.reindex (h : Agrees Γ w a) (ι : Fin r → Fin m) :
    Agrees Γ w (rename ι a) := by
  intro z j Δ f e p σ τ v x
  rw [depth_rename] at z
  have y : Args Δ (w.map f) (σ ∘ ι) (τ ∘ ι) :=
    ⟨fun i => x.num (ι i), fun i => x.live (ι i), fun i => x.check (ι i)⟩
  obtain ⟨l,r⟩ := h z e v y
  constructor <;> rw [Line.rename_comp,Force.trRename,cost,depth_rename]
  · exact l
  · exact r

/-- Five comparisons on check names. No bound on the number of
    bound variables in the surrounding formula enters this list. -/
structure SymbolTests (Γ : List (HF.Formula n)) (w : Force.Site n) : Prop where
  same : Agrees Γ w (HF.Formula.eq (0 : Fin 2) 1)
  zero : Agrees Γ w ArithmeticPath.canonical.zero
  succ : Agrees Γ w ArithmeticPath.canonical.succ
  add : Agrees Γ w ArithmeticPath.canonical.add
  mul : Agrees Γ w ArithmeticPath.canonical.mul

abbrev valueAt (s : Slots B [] r) (i : Fin r) (a : Arg B) :=
  SetArithmetic.graph ArithmeticPath.canonical s i a

structure Outputs (Γ : List (HF.Formula n)) (w : Force.Site n) : Prop where
  left {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (Q : HF.Formula (r+1)) :
    Out Γ w (andF (valueAt s.up 0 a) Q)
  right {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (P Q : HF.Formula (r+1)) :
    Out Γ w (andF P (andF (valueAt s.up 0 a) Q))
  outer {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (Q : HF.Formula (r+2)) :
    Out Γ w (ex (andF (valueAt s.up.up 1 a) Q))

variable (site : SiteRules Γ w) (ord : Force.Preorder Γ w)
    (types : Outputs Γ w) (tests : SymbolTests Γ w)

theorem SymbolTests.binary (s : Slots B [] r) (z : Fin r) (a b : Arg B)
    {F : HF.Formula 3} (op : Agrees Γ w F)
    (l : Agrees Γ w (valueAt s.up.up 1 a)) (r : Agrees Γ w (valueAt s.up.up 0 b))
    (site : SiteRules Γ w) (ord : Force.Preorder Γ w) (types : Outputs Γ w) :
    Agrees Γ w (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) (rename (three 1 0 z.succ.succ) F))))) :=
  Agrees.unrestricted site ord (types.outer s a _)
    (Agrees.unrestricted site ord (types.right s.up b _ _)
      (Agrees.and site l (Agrees.and site r (op.reindex _))))

include site ord types tests in
theorem compareTerm {r : Nat} (s : Slots B [] r) (z : Fin r) :
    (t : Arg B) → Agrees Γ w (valueAt s z t)
  | .bvar i => by
    rw [valueAt, SetArithmetic.graph]
    exact tests.same.reindex (two z (s.bound i))
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [valueAt, SetArithmetic.graph]
    exact tests.zero.reindex _
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt, SetArithmetic.graph]
    exact Agrees.unrestricted site ord (types.left s a _)
      (Agrees.and site (compareTerm s.up 0 a) (tests.succ.reindex (two 0 z.succ)))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt, SetArithmetic.graph]
    exact SymbolTests.binary s z a b tests.add (compareTerm s.up.up 1 a)
      (compareTerm s.up.up 0 b) site ord types
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt, SetArithmetic.graph]
    exact SymbolTests.binary s z a b tests.mul (compareTerm s.up.up 1 a)
      (compareTerm s.up.up 0 b) site ord types
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

include site ord types tests in
theorem equationsOfSymbols : Equations Γ w := by
  intro B r s a b
  rw [SetArithmetic.formula]
  exact Agrees.unrestricted site ord (types.left s a _)
    (Agrees.and site (compareTerm site ord types tests s.up 0 a)
      (compareTerm site ord types tests s.up 0 b))

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTerm

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
section


/-! # Dropping the unused inner operand of a binary operation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

private def reindex (s : Slots B [] n) (f : Fin n → Fin m) : Slots B [] m :=
  ⟨f ∘ s.bound, f ∘ s.free⟩

private theorem liftSlots (s : Slots B [] n) (f : Fin n → Fin m) :
    reindex s.up (Fin.cases 0 (Fin.succ ∘ f)) = (reindex s f).up := rfl

private theorem move {n m : Nat} (s : Slots B [] n) (z : Fin n) (f : Fin n → Fin m) :
    (t : Arg B) → rename f (valueAt s z t) = valueAt (reindex s f) (f z) t
  | .bvar i => by simp only [valueAt,SetArithmetic.graph]; rfl
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    simp only [valueAt,SetArithmetic.graph,Line.rename_comp]
    rfl
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (andF (valueAt s.up 0 a) _)) = ex (andF _ _)
    rw [Line.rename_ex,Line.rename_and,move,liftSlots,Line.rename_comp,SetArithmetic.two_map]
    rfl
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) _)))) = ex (ex (andF _ (andF _ _)))
    rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,move,move,
      liftSlots,liftSlots,Line.rename_comp,SetArithmetic.three_map]
    rfl
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) _)))) = ex (ex (andF _ (andF _ _)))
    rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,move,move,
      liftSlots,liftSlots,Line.rename_comp,SetArithmetic.three_map]
    rfl
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem earlierValue (s : Slots B [] n) (a : Arg B) :
    valueAt s.up.up 1 a = rename Fin.succ (valueAt s.up 0 a) := by
  rw [move]
  rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
