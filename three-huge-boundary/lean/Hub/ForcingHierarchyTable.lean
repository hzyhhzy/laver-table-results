import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDC
import Hub.CodeUnionQuotient
import Hub.CodeComposeCut
import Hub.ForcingGraphGapHead
import Hub.ForcingGraphIndexStatement
import Hub.CodeOwnerBinary
import Hub.ForcingGraphEarlyPack

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTable
section




/-! # Bounding the pure carrier and introducing its order table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open GraphKit.Orders (setF carrierF edgeF relationF dep_relation inLevelF dep_in)
open SetArithmetic (rename two three)
open Line.Ground (inductionF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra closed)
open Order.Compose (level uniform Hit memOfIn)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n d e : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 2} {s x y L : Fin n}

private theorem simplifyAt {p q r : HF.Formula n}
    (m : depth p ≤ 420) (t : depth q ≤ 420) (u : depth r ≤ 420)
    (h : Pf Γ (Order.Compose.iffF p (andF q r)) 2)
    (b : Pf Γ (r.imp q) d) :
    Pf Γ (Order.Compose.iffF p r) (d+108) := by
  have sm := fits (p:=andF q r) (by rw [depth_and]; omega)
  have z := fits (p:=Order.Compose.iffF p (andF q r))
    (by simp only [Order.Compose.iffF,depth_and,depth]; omega)
  have i : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have j : Pf (r :: Γ) r 0 := get List.mem_cons_self
  have a := (ap (extra p (h.left z)) i).right sm
  have c := ap (extra r (h.right z)) ((ap (extra r b) j).andI j sm)
  have l := a.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  have v := c.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  exact pad (l.andI v (fits (by simp only [depth_and,depth]; omega))) (by omega)

/-- The bounding set is independent of the stage. -/
def boundedBySet (P : HF.Formula 2) (s L : Fin n) : HF.Formula n :=
  .all ((rename (two 0 s.succ) P).imp (.mem 0 L.succ))

def table (P : HF.Formula 2) (s : Fin n) := rename (fun _ => s) (ex (setF P))

private def spec (P : HF.Formula 2) (s B : Fin n) : HF.Formula n :=
  .all (Order.Compose.iffF (.mem 0 B.succ) (rename (two 0 s.succ) P))

private def sep (P : HF.Formula 2) (s L B : Fin n) : HF.Formula n :=
  .all (Order.Compose.iffF (.mem 0 B.succ)
    (andF (.mem 0 L.succ) (rename (two 0 s.succ) P)))

private theorem tableEq (P : HF.Formula 2) (s : Fin n) :
    table P s = ex (spec P s.succ 0) := by
  simp only [table,setF,spec,Order.Compose.iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem sepEq (P : HF.Formula 2) (s L : Fin n) :
    rename (Fin.cases L (fun _ : Fin 1 => s)) (PathSeparate.schema P) =
      ex (sep P s.succ L.succ 0) := by
  simp only [PathSeparate.schema,sep,Order.Compose.iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (fun _ : Fin 1 => s))) : Fin 4 → Fin (n+2)) ∘
      PathSeparate.indices 1 = two 0 s.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e]
  rfl

private theorem exactTable {B : Fin n} (sm : depth P ≤ 420)
    (b : Pf Γ (boundedBySet P s L) d) (h : Pf Γ (sep P s L B) 0) :
    Pf Γ (spec P s B) (d+114) := by
  have t := b.fresh.enlarge
    (max_le le_rfl (fits (by simp only [depth,depth_rename]; omega))) le_rfl
  have k := h.fresh.enlarge (max_le le_rfl
    (fits (by simp only [Order.Compose.iffF,depth,depth_and,depth_rename]; omega))) le_rfl
  have a := simplifyAt (of_decide_eq_true rfl) (of_decide_eq_true rfl) ((depth_rename _ _).le.trans sm) k t
  apply a.allI.enlarge (max_le le_rfl (fits ?_)) le_rfl
  simp only [Order.Compose.iffF,depth,depth_and,depth_rename]
  omega

theorem tableOfBound (sm : depth P ≤ 420)
    (schema : closed n (PathSeparate.sepF P) ∈ Γ)
    (b : Pf Γ (boundedBySet P s L) d) :
    Pf Γ (table P s) (d+174) := by
  have r := PathSeparate.reopen P (by decide) (sm.trans (by decide)) L (fun _ => s) schema
  rw [sepEq] at r
  let q := sep P s.succ L.succ 0
  have a : Pf (q :: Γ.map (rename Fin.succ)) (boundedBySet P s.succ L.succ) d := by
    have u := b.subst Fin.succ
    rw [boundedBySet,rename,rename,Line.rename_comp,SetArithmetic.two_map] at u
    exact extra _ u
  have h := exactTable (B:=0) sm a (get List.mem_cons_self)
  have u := room (p:=ex (spec P s.succ 0))
    (by simp only [spec,Order.Compose.iffF,depth_ex,depth,depth_and,depth_rename]; omega)
  have v := room (p:=ex q)
    (by simp only [q,sep,Order.Compose.iffF,depth_ex,depth,depth_and,depth_rename]; omega)
  rw [tableEq]
  exact pad (r.exE (h.exFresh ((Nat.le_add_right _ 64).trans u)) v u) (by omega)

theorem inFirst (h : Pf Γ (relationF s x y) d) :
    Pf Γ (inLevelF x s) (max d 48 + 48) := by
  have t : Hit Γ (ex (Order.witness s x y)) d :=
    ⟨h,(dep_relation ..).trans (by decide)⟩
  have u := (Order.Compose.unpack t.opened.right.pf).left.pf
  exact t.elim (p:=inLevelF x s) (e:=48)
    (by rw [Order.Compose.renIn]; exact Order.Compose.done u)
    ((dep_in ..).trans (by decide))

def hierarchyLaw := inductionF Order.Compose.Q

theorem levelUniform (ind : closed n hierarchyLaw ∈ Γ) (o : Pf Γ (ordinalFormula s) 0) :
    Hit Γ (uniform s) (2^100+3) := by
  have h := Order.Compose.levelsOf (Γ:=Γ) ind
  have z := Order.Compose.levelAtDepth (0 : Fin (n+1))
  have m := (Hit.mk h (by rw [depth]; omega)).atSlot s
  rw [Order.Compose.renLevelAt] at m
  exact m.ap o

theorem carrierBound (ind : closed n hierarchyLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (boundedBySet carrierF s L) (2^100+139) := by
  let p := rename (two 0 s.succ) carrierF
  let Δ := p :: Γ.map (rename Fin.succ)
  have u := (levelUniform ind o).push p
  rw [Order.Compose.renUniform] at u
  have a := Force.carry (Order.added p Γ) l
  rw [Order.Compose.renLevel] at a
  have h : Pf Δ p 0 := get List.mem_cons_self
  rw [show p = relationF s.succ 0 0 from Order.renameCarrier _ _] at h
  have m := memOfIn u a (inFirst h)
  apply m.impI.allI.enlarge _ (by decide)
  have q : depth p ≤ 380 := (depth_rename _ _).le.trans (dep_relation ..)
  simp only [K,price,depth]
  omega

theorem carrierExists (ind : closed n hierarchyLaw ∈ Γ)
    (schema : closed n (PathSeparate.sepF carrierF) ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (table carrierF s) (2^100+313) :=
  tableOfBound ((dep_relation ..).trans (by decide)) schema (carrierBound ind o l)

def carrierSentence : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table carrierF 0))))

private theorem closedTwice (p : HF.Formula 0) :
    rename (Fin.succ : Fin 1 → Fin 2) (rename Fin.succ p) = closed 2 p := by
  rw [Line.rename_comp,closed,
    show (Fin.succ : Fin 1 → Fin 2) ∘ (Fin.succ : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0]

private theorem gen {a b : HF.Formula 0} {u v w : HF.Formula 2}
    (x : depth u ≤ 40) (y : depth v ≤ 47) (z : depth w ≤ 433)
    (body : ∀ {Δ : List (HF.Formula 2)}, closed 2 a ∈ Δ → closed 2 b ∈ Δ →
      Pf Δ u 0 → Pf Δ v 0 → Pf Δ w (2^100+313)) :
    Pf [a,b] (.all (.all (u.imp (v.imp w)))) (2^100+325) := by
  let Δ := v :: u :: ([a,b].map (rename Fin.succ)).map (rename Fin.succ)
  have i : closed 2 a ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (.head _))
  have j : closed 2 b ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (.tail _ (.head _)))
  have h := body i j (get (.tail _ (.head _))) (get (.head _))
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

private theorem introduceTable :
    Pf [hierarchyLaw,PathSeparate.sepF carrierF] carrierSentence (2^100+325) := by
  have s : depth (table carrierF (0 : Fin 2)) ≤ 433 := by
    rw [table,depth_rename,depth_ex]
    exact Nat.add_le_add_right (Orders.dep_set _ ((dep_relation ..).trans (by decide))) _
  exact gen (Order.Compose.ordDepth (0 : Fin 2)) (Order.Compose.levelDepth 0 1) s
    (fun i j a b => carrierExists i j a b)

open Source.Forcing.Realize.Critical (context)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

theorem carrierGround :
    Deduction context (ambient carrierSentence Fin.elim0) K (2^253 + 4636 + (2^100+325)) := by
  have supply : Supply context Fin.elim0 [hierarchyLaw,PathSeparate.sepF carrierF] K
      (2^253 + 4636) := by
    refine ⟨fun i => i.elim0,?_⟩
    intro p hp
    rw [Line.read_ambient]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (inductionGround Order.Compose.Q
        (Order.Compose.Qdepth.trans (by decide))).enlarge (by decide) le_rfl
    · obtain rfl := List.mem_singleton.mp hp
      exact (PathSeparate.sepGround carrierF (by decide)
        ((dep_relation ..).trans (by decide))).enlarge (by decide) (by decide)
  have h := introduceTable.transport le_rfl supply
  rw [Line.read_ambient] at h
  exact h

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
section



/-! # The order relation is bounded by the second power of the level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open GraphKit.Orders (setF carrierF edgeF relationF dep_relation inLevelF dep_in)
open SetArithmetic (rename two three)
open Line.Ground (inductionF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra closed)
open Order.Compose (level uniform Hit memOfIn)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {n d e : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 2} {s x y L : Fin n}

open Order.Compose (iffF sub)
variable {A B z : Fin n}

def pow (A B : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 B.succ) (sub 0 A.succ))

private theorem doubleMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow A B) 0) (h : Pf Γ (doubleton x y z) 48)
    (i : Pf Γ (.mem x A) d) (j : Pf Γ (.mem y A) d) :
    Pf Γ (.mem z B) (max d 80 + 41) := by
  have u := Order.Compose.Rank.subsetDouble E h i j
  have f : Hit Γ (iffF (.mem z B) (sub z A)) 2 :=
    (Hit.mk a (of_decide_eq_true rfl)).atSlot z
  exact pad (ap f.right.pf u) (by omega)

private theorem pairMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0)
    (h : Hit Γ (ordered x y z) 24)
    (i : Pf Γ (.mem x L) d) (j : Pf Γ (.mem y L) d) :
    Pf Γ (.mem z B) (max d 80 + 178) := by
  let q := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have t : Hit Γ (ex (ex q)) 24 := h
  have k := Force.comp (Order.added (ex q) Γ) (Order.added q _)
  have u := t.opened.opened
  have ea := E.map k
  have l := Force.carry k a
  have r := Force.carry k b
  have f := Force.carry k i
  have g := Force.carry k j
  have left := doubleMem (A:=L.succ.succ) (B:=A.succ.succ)
    (x:=x.succ.succ) (y:=x.succ.succ) (z:=1) ea l (pad u.left.pf (by decide)) f f
  have right := doubleMem (A:=L.succ.succ) (B:=A.succ.succ)
    (x:=x.succ.succ) (y:=y.succ.succ) (z:=0) ea l u.right.left.pf f g
  have hit := doubleMem (A:=A.succ.succ) (B:=B.succ.succ) ea r u.right.right.pf left right
  have e := t.opened.pf.exE (q:=.mem z.succ B.succ) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem z B) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem edgeMem (E : Order.EqEnv Γ)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0)
    (u : Hit Γ (uniform s) (2^100+3)) (l : Pf Γ (level s L) 0)
    (p : Pf Γ (rename (two z s) edgeF) 0) :
    Pf Γ (.mem z B) (2^100+407) := by
  rw [Order.renameEdge] at p
  let q := Order.body s z
  have t := Hit.mk p (Order.bodyDepth s z |>.trans (by decide : 420 ≤ 430))
  have k := Force.comp (Order.added (ex q) Γ) (Order.added q _)
  have v := t.opened.opened
  have e := u.map k
  have m := Force.carry k l
  rw [Order.Compose.renUniform] at e
  rw [Order.Compose.renLevel] at m
  have i := memOfIn e m (inFirst v.right.left.pf)
  have j := memOfIn e m (inFirst v.right.right.pf)
  have h := pairMem (L:=L.succ.succ) (A:=A.succ.succ) (B:=B.succ.succ) (E.map k)
    (Force.carry k a) (Force.carry k b) v.left i j
  have f := t.opened.pf.exE (q:=.mem z.succ B.succ) h
    (Order.room t.opened.size) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem z B) f (Order.room t.size) (of_decide_eq_true rfl)) (by decide)

theorem edgeExists (E : Order.EqEnv Γ)
    (ind : closed n hierarchyLaw ∈ Γ) (schema : closed n (PathSeparate.sepF edgeF) ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0)
    (a : Pf Γ (pow L A) 0) (b : Pf Γ (pow A B) 0) :
    Pf Γ (table edgeF s) (2^100+587) := by
  let p := rename (two 0 s.succ) edgeF
  have i := Order.added p Γ
  have u := (levelUniform ind o).map i
  have v := Force.carry i l
  rw [Order.Compose.renUniform] at u
  rw [Order.Compose.renLevel] at v
  have m := edgeMem (s:=s.succ) (L:=L.succ) (z:=0) (A:=A.succ) (B:=B.succ) (E.map i)
    (Force.carry i a) (Force.carry i b) u v (get (.head _))
  have t : Pf Γ (boundedBySet edgeF s B) (2^100+413) := by
    apply m.impI.allI.enlarge _ le_rfl
    have h : depth p ≤ 420 := (depth_rename _ _).le.trans Orders.dep_edge
    simp only [K,price,depth]
    omega
  exact tableOfBound Orders.dep_edge schema t

def powerLaw := PureZFCore.sentence .powerSet

private theorem makePower (h : closed n powerLaw ∈ Γ) (x : Fin n) :
    Pf Γ (ex (pow x.succ 0)) 2 := by
  have g : Pf Γ (.all (ex (pow 1 0))) 0 := get h
  exact (g.allE x).enlarge (of_decide_eq_true rfl) le_rfl

private theorem keepClosed {m : Nat} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} (h : Force.extend f Γ Δ) {p : HF.Formula 0}
    (i : closed n p ∈ Γ) : closed m p ∈ Δ := by
  have q := h _ i
  rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext fun i => i.elim0] at q
  exact q

theorem edgeOfPower (E : Order.EqEnv Γ)
    (ind : closed n hierarchyLaw ∈ Γ) (schema : closed n (PathSeparate.sepF edgeF) ∈ Γ)
    (p : closed n powerLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (table edgeF s) (2^100+683) := by
  let f := pow L.succ 0
  let j := Order.added f Γ
  let q := pow (1 : Fin (n+2)) 0
  let k := Force.comp j (Order.added q _)
  have h := makePower p L
  have z := makePower (keepClosed j p) 0
  have y := Force.carry k l
  rw [Order.Compose.renLevel] at y
  have a : Pf (q :: (f :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (pow L.succ.succ 1) 0 :=
    get (.tail _ (.head _))
  have b := edgeExists (s:=s.succ.succ) (L:=L.succ.succ) (B:=0) (E.map k)
    (keepClosed k ind) (keepClosed k schema) (Force.carry k o) y a (get (.head _))
  have eq (i : Fin n) : rename Fin.succ (table edgeF i) = table edgeF i.succ := by
    rw [table,Line.rename_comp]
    rfl
  have eq' : rename Fin.succ (table edgeF s.succ) = table edgeF s.succ.succ := by
    rw [table,Line.rename_comp]
    rfl
  have small {m : Nat} (i : Fin m) : price (table edgeF i) + 64 ≤ K := by
    apply room
    rw [table,depth_rename,depth_ex]
    have r := Orders.dep_set edgeF Orders.dep_edge
    omega
  have t := z.exE (q:=table edgeF s.succ) (e:=2^100+587)
    (by rw [eq']; exact b) (of_decide_eq_true rfl) (small _)
  exact h.exE (q:=table edgeF s) (e:=2^100+635) (by rw [eq]; exact t)
    (of_decide_eq_true rfl) (small _)



def edgeSentence : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table edgeF 0))))

private def edgeInputs :=
  hierarchyLaw :: PathSeparate.sepF edgeF :: powerLaw :: RawSeparate.laws

private theorem genEdge {u v w : HF.Formula 2}
    (x : depth u ≤ 40) (y : depth v ≤ 47) (z : depth w ≤ 433)
    (body : ∀ {Δ : List (HF.Formula 2)}, Order.EqEnv Δ →
      closed 2 hierarchyLaw ∈ Δ → closed 2 (PathSeparate.sepF edgeF) ∈ Δ →
      closed 2 powerLaw ∈ Δ → Pf Δ u 0 → Pf Δ v 0 → Pf Δ w (2^100+683)) :
    Pf edgeInputs (.all (.all (u.imp (v.imp w)))) (2^100+695) := by
  let Δ := v :: u :: (edgeInputs.map (rename Fin.succ)).map (rename Fin.succ)
  have r (p) (i : p ∈ edgeInputs) : closed 2 p ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem i)))
  have b (p) (i : p ∈ RawSeparate.laws) := r p (.tail _ (.tail _ (.tail _ i)))
  have eq : Order.EqEnv Δ :=
    ⟨b _ (.head _), b _ (.tail _ (.head _)), b _ (.tail _ (.tail _ (.head _))),
      b _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have h := body eq (r _ (.head _)) (r _ (.tail _ (.head _)))
    (r _ (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _))) (get (.head _))
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

private theorem introduceEdge : Pf edgeInputs edgeSentence (2^100+695) := by
  have s : depth (table edgeF (0 : Fin 2)) ≤ 433 := by
    rw [table,depth_rename,depth_ex]
    exact Nat.add_le_add_right (Orders.dep_set _ Orders.dep_edge) _
  exact genEdge (Order.Compose.ordDepth (0 : Fin 2)) (Order.Compose.levelDepth 0 1) s
    (fun h i j p a b => edgeOfPower h i j p a b)

open Source.Forcing.Realize.Critical (context)

theorem edgeGround :
    Deduction context (ambient edgeSentence Fin.elim0) K (2^253 + 4636 + (2^100+695)) := by
  have supply : Supply context Fin.elim0 edgeInputs K (2^253 + 4636) := by
    refine ⟨fun i => i.elim0,?_⟩
    intro p hp
    rw [Line.read_ambient]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (inductionGround Order.Compose.Q
        (Order.Compose.Qdepth.trans (by decide))).enlarge (by decide) le_rfl
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (PathSeparate.sepGround edgeF (by decide)
        (Orders.dep_edge.trans (by decide))).enlarge (by decide) (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Power.ground.enlarge (by decide) (by decide)
    exact (RawSeparate.startLaws p hp).enlarge (by decide) (by decide)
  have h := introduceEdge.transport le_rfl supply
  rw [Line.read_ambient] at h
  exact h

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
section



/-! Obtaining both forcing tables in the rank-witness scope. No order
witnesses are assumed. Their defining predicates and the actual level
at the first rank are used to produce the two tables. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
namespace DC

private theorem fresh {p : Form (.raw :: F)} {q : HF.Formula 0}
    (i : D Γ (ambient q Fin.elim0) d) :
    D (p :: liftHyps .raw Γ) (ambient q Fin.elim0) (d+2) := by
  have t := i.lift .raw
  rw [shift,show (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 from funext fun i => i.elim0] at t
  exact t.weaken _

theorem atRanks {q : HF.Formula 0}
    (i : D context (ambient q Fin.elim0) d) :
    D scope (ambient q Fin.elim0) (d+14) :=
  fresh (fresh (fresh (fresh (fresh (fresh (fresh i))))))

def Law (P : HF.Formula 2) : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table P 0))))

def required (P : HF.Formula 2) : List (HF.Formula 2) :=
  [Order.closed 2 (Law P), level 0 1, rename (fun _ => 0) GraphKit.Orders.both]

private theorem orderSmall : depth GraphKit.Orders.both ≤ 571 := by
  have h := stageTight
  rw [dcStage,depth_and] at h
  omega

private theorem theOrdinal {P : HF.Formula 2} :
    Pf (required P) (ordinalFormula 0) 128 := by
  have t : Pf (required P) (rename (fun _ => 0) GraphKit.Orders.both) 0 :=
    get (.tail _ (.tail _ (.head _)))
  have h := (depth_rename (fun _ => (0 : Fin 2)) _).le.trans orderSmall
  rw [GraphKit.Orders.both,Line.rename_and] at t h
  have s := t.left (capGap (h.trans (by decide)))
  rw [depth_and] at h
  rw [GraphKit.stage,Line.rename_and] at s h
  have r := s.left (capGap (by omega))
  rw [Order.Compose.renOrd] at r
  exact Force.pad r (by decide)

theorem hasTable (P : HF.Formula 2) (small : depth (setF P) ≤ 430) :
    Pf (required P) (table P 0) 130 := by
  let g := (ordinalFormula (0 : Fin 2)).imp ((level 0 1).imp (table P 0))
  have q : depth g ≤ 2^252 := by
    have a := Order.Compose.ordDepth (0 : Fin 2)
    have b := Order.Compose.levelDepth (0 : Fin 2) 1
    simp only [g,table,depth,depth_rename,depth_ex]
    omega
  have f := Foundation.reopen (p:=g) q (by decide)
    (show Order.closed 2 (Law P) ∈ required P from .head _)
  have l : Pf (required P) (level 0 1) 0 := get (.tail _ (.head _))
  exact Force.ap (Force.ap f theOrdinal) l

abbrev OrderProof := D scope (atGraph kappa GraphKit.Orders.both) ceiling
abbrev LevelProof := D scope (levelLaw (arrive L) kappa) ceiling

theorem tableAt (o : OrderProof) (l : LevelProof) (P : HF.Formula 2)
    (small : depth (setF P) ≤ 430) (h : D scope (ambient (Law P) Fin.elim0) ceiling) :
    D scope (atGraph kappa (ex (setF P))) (ceiling+130) := by
  let σ := two kappa (arrive L)
  have i : Stored.S scope σ (required P) ceiling := by
    have v : ∀ j, H scope (σ j) ceiling := Fin.cases hK fun _ => hL
    refine ⟨v,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [required,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 from funext fun i => i.elim0]
      exact h
    · rw [level,Local.ambientRename,SetArithmetic.two_map]
      exact l
    · rw [Local.ambientRename]
      exact o
  have u := (hasTable P small).transport le_rfl i
  rw [Line.read_ambient,table,Local.ambientRename] at u
  exact u

theorem carrierAt (o : OrderProof) (l : LevelProof) :
    D scope (atGraph kappa (ex (setF carrierF))) (ceiling+130) :=
  tableAt o l _ (GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation ..).trans (by decide)))
    (Stored.grow (atRanks Hierarchy.FirstHead.carrierGround))
theorem edgeAt (o : OrderProof) (l : LevelProof) :
    D scope (atGraph kappa (ex (setF edgeF))) (ceiling+130) :=
  tableAt o l _ (GraphKit.Orders.dep_set _ (GraphKit.Orders.dep_edge.trans (by decide)))
    (Stored.grow (atRanks Hierarchy.FirstHead.edgeGround))

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTight
section


/-! A small margin on the rank uniqueness law leaves room to combine it with
a rank computation on one member. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

def Tight : Prop := D scope (ambient (univalent rankFormula) Fin.elim0) (ceiling-2000)

theorem Tight.unique (u : Tight) : Unique := Stored.grow u

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTight

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique
section




/-! # Rank uniqueness in the raw witness scope

Transport a closed rank calculation with no free representatives. Its
four equality rules hold in the current scope. The two additional
hypotheses come from ground proofs carried through the seven binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient rankFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

private def rankLaws : List (HF.Formula 0) :=
  Order.closed 0 (inductionF Order.Compose.Rho.Q) ::
  Order.closed 0 (PureZFCore.sentence .extensionality) :: Stored.theory 0

private theorem rankEnv : Order.EqEnv rankLaws :=
  ((Stored.env 0).push _).push _

private theorem rankInputs : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
    rankLaws (2^253+4650) := by
  have a : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
      (Stored.theory 0) (2^253+4650) :=
    Stored.init eqLaws (by decide) _ (fun i => i.elim0)
  refine ⟨a.live, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient]
    have d := Hierarchy.inductionGround Order.Compose.Rho.Q
      ((Order.Compose.Rho.holdDepth (0 : Fin 1)).trans (by decide))
    rw [show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact DC.atRanks (d.enlarge (by decide) le_rfl)
  rcases List.mem_cons.mp h with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (DC.atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  exact a.facts p h

private theorem tightFrom
    (h : Force.Pf rankLaws (rename Fin.elim0 (univalent rankFormula)) 1500) :
    Tight := by
  have v := h.transport le_rfl rankInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

theorem tightOf (inc : Order.Compose.Rho.Inclusion) : Tight :=
  tightFrom (Order.Compose.Rho.unique inc rankEnv (.tail _ (.head _)) (.head _))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankOrdinal
section



/-! # All ranks are ordinals in the seven-slot graph scope

Reuse the proof of uniqueness before its final height padding. The
two induction instances are supplied in parallel. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient rankFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Hub.ForcingGraphEntrySet

open Order.Compose.Rho


private def valueLaws : List (HF.Formula 0) :=
  Order.closed 0 (inductionF (Order.Compose.Rho.value 0)) :: rankLaws

private theorem valueInputs : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
    valueLaws (2^253+4650) := by
  refine ⟨rankInputs.live, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient]
    have d := Hierarchy.inductionGround (Order.Compose.Rho.value 0)
      ((valueSize (0 : Fin 1)).trans (by decide))
    rw [show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact DC.atRanks (d.enlarge (by decide) le_rfl)
  exact rankInputs.facts p h

private theorem values : Force.Pf valueLaws (.all (Order.Compose.Rho.value 0)) 3000 := by
  have u := Order.Compose.Rho.unique inclusion rankEnv (.tail _ (.head _)) (.head _)
  change Force.Pf rankLaws (rename Fin.elim0 (.all (holds 0))) 1500 at u
  rw [rename,renHolds] at u
  let p := HF.Formula.all (holds (0 : Fin 1))
  have E : Order.EqEnv (p::valueLaws) := (rankEnv.push _).push _
  have t := ordinalValues E (Force.get List.mem_cons_self) (.tail _ (.head _))
  exact t.inlineProof (Order.extra _ u)

/-- A law available at both rank rows, before either order axiom is used. -/
theorem rankOrdinal : D scope (ambient (.all (Order.Compose.Rho.value 0)) Fin.elim0) (2^253+7650) := by
  have v := values.transport le_rfl valueInputs
  rw [Line.read_ambient, show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) = Fin.elim0
    from funext fun i => i.elim0] at v
  exact v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankOrdinal

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
section



/-! Open the order and then its carrier at the two slots expected by
FirstHead. The two tables are chosen before any length or check name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Hub.ForcingGraphEntrySet
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Hub.ForcingGraphDownBase
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Hub.ClassCost
namespace DC
private theorem carryClosed {p : Form (.raw :: F)} {q : HF.Formula 0}
    (i : D Γ (ambient q Fin.elim0) d) :
    D (p :: liftHyps .raw Γ) (ambient q Fin.elim0) (d+2) := by
  have t := i.lift .raw
  rw [shift,show (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 from funext fun i => i.elim0] at t
  exact t.weaken _

open ForcedFinish.Link (quantified)
open private Stored.downNew from Hub.ForcingGraphDownBase
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def recordAt (P : HF.Formula 2) (x : Idx F) : Form (.raw :: F) :=
  (guard top).conj (ambient (setF P) (two top (nm (up x))))

theorem recordPrice {P : HF.Formula 2} (p : depth (setF P) ≤ 430) (x : Idx F) :
    formulaRank (recordAt P x) ≤ 3000 := by
  exact max_le ((guardRank _).le.trans (by decide))
    ((ambientCost _ _).trans (by omega))

private theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 3000)
    (u : D Γ (quantified p) (ceiling+130)) :
    D Γ (((guard top).conj p).existsFreeTop Kind.raw) (ceiling+132) := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]; omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]; omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p)
    (by decide) rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank,K]
  omega

private theorem obtainAt {P : HF.Formula 2} (p : depth (setF P) ≤ 430)
    (u : D scope (atGraph kappa (ex (setF P))) (ceiling+130)) :
    D scope ((recordAt P kappa).existsFreeTop Kind.raw) (ceiling+132) := by
  change D scope (ambient (ex (setF P)) (nm ∘ (fun _ => kappa))) _ at u
  rw [Stored.readExists] at u
  have a := expose ((ambientCost _ _).trans (by omega)) u
  have e : nm ∘ Stored.downNew (fun _ : Fin 1 => kappa) = two top (nm (up kappa)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e] at a
  exact a

abbrev firstTable := recordAt edgeF kappa :: liftHyps .raw scope
abbrev tables := recordAt carrierF (up kappa) :: liftHyps .raw firstTable
abbrev positioned := SetArithmetic.three (nm (.here : Idx (.raw :: .raw :: frame)))
  (nm (up .here)) (nm (up (up kappa)))

theorem smallC : depth (setF carrierF) ≤ 430 :=
  GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation ..).trans (by decide))
theorem smallR : depth (setF edgeF) ≤ 430 :=
  GraphKit.Orders.dep_set _ GraphKit.Orders.dep_edge

private theorem closeChoice {P : Form (.raw :: F)} {Q : HF.Formula 1} {x : Idx F}
    (s : formulaRank P ≤ 3000) (t : depth Q ≤ 600)
    (e : D Γ (P.existsFreeTop Kind.raw) d)
    (a : D (P :: liftHyps .raw Γ) (atGraph (up x) Q) h) :
    D Γ (atGraph x Q) (max d (h+3)+1) := by
  have r := (ambientCost Q (fun _ => nm x)).trans (show _ ≤ 3000 by omega)
  refine (e.exE (q:=atGraph x Q) (e:=h) (r:=K) ?_).enlarge ?_ le_rfl
  · rw [Compose.weaken,renameAtGraph]; exact a
  · unfold K atGraph; omega

private theorem carrierInside (o : OrderProof) (l : LevelProof) :
    D firstTable ((recordAt carrierF (up kappa)).existsFreeTop Kind.raw)
      (ceiling+134) := by
  have m := (obtainAt smallC (carrierAt o l)).lift .raw
  rw [Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,recordAt,
    Compose.rConj,binaryMap] at m
  exact m.weaken _

theorem choose (o : OrderProof) (l : LevelProof)
    (h : D tables (atGraph (up (up kappa)) goodHead) (ceiling+512)) :
    D scope (atGraph kappa goodHead) (ceiling+1024) := by
  have e := obtainAt smallR (edgeAt o l)
  have t : depth goodHead ≤ 600 := goodHeadDepth.trans (by decide)
  have g := closeChoice (x:=up kappa) (recordPrice smallC (up kappa)) t (carrierInside o l) h
  exact Stored.grow (closeChoice (x:=kappa) (recordPrice smallR kappa) t e g)

open Hierarchy.FirstHead (readHead checks locate bad)

private theorem firstLimit (o : OrderProof) :
    D scope (atGraph kappa GraphKit.Orders.limitStage) (ceiling+24) := by
  have p : Pf [GraphKit.Orders.both] GraphKit.Orders.both 0 := get List.mem_cons_self
  have s := stageTight
  rw [dcStage,depth_and,GraphKit.Orders.both] at s
  have w := p.right (capGap (by omega))
  have i : Stored.S scope (fun _ => kappa) [GraphKit.Orders.both] ceiling := by
    refine ⟨fun _ => hK,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    rw [Line.read_ambient]
    exact o
  have j := w.transport le_rfl i
  rw [Line.read_ambient] at j
  exact j

private theorem recordFacts {P : HF.Formula 2} (s : depth (setF P) ≤ 430)
    {x : Idx F} :
    H (recordAt P x :: liftHyps .raw Γ) .here 8 ∧
    D (recordAt P x :: liftHyps .raw Γ) (ambient (setF P) (two top (nm (up x)))) 8 := by
  have h : Deduction (recordAt P x :: liftHyps .raw Γ) (recordAt P x) 0 0 := .hyp .here
  have r := recordPrice s x
  rw [recordAt,formulaRank] at r
  constructor
  · apply h.left.enlarge _ (by decide)
    simp only [formulaRank,K]; omega
  · apply h.right.enlarge _ (by decide)
    simp only [formulaRank,K]; omega

structure Challenges : Prop where
  check : D tables (ambient checks positioned) ceiling
  locateFailure : D tables (ambient locate positioned) ceiling
  noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling

theorem firstHead (o : OrderProof) (l : LevelProof) (t : Challenges) :
    D scope (atGraph kappa goodHead) (ceiling+1024) := by
  apply choose o l
  have q := recordFacts (Γ:=scope) (x:=kappa) smallR
  have p := recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have e : H tables (up .here) 10 := (q.1.lift .raw).weaken _
  have k : H tables (up (up kappa)) (ceiling+4) :=
    ((((hK.lift .raw).weaken (recordAt edgeF kappa)).lift .raw).weaken _)
  have live : ∀ i, D tables (guard (positioned i)) (ceiling+32) :=
    Fin.cases (Stored.grow p.1) (Fin.cases (Stored.grow e)
      (Fin.cases (Stored.grow k) fun i => i.elim0))
  have i : D tables (ambient Hierarchy.FirstHead.law Fin.elim0) (ceiling+32) :=
    Stored.grow (carryClosed (carryClosed (atRanks (Hierarchy.FirstHead.inductionAtSetup.enlarge (by decide) le_rfl))))
  have u := (liftAtGraph ((liftAtGraph (firstLimit o)).weaken (recordAt edgeF kappa))).weaken
    (recordAt carrierF (up kappa))
  have a : D tables (ambient Hierarchy.FirstHead.limit positioned) (ceiling+32) := by
    rw [Hierarchy.FirstHead.limit,Local.ambientRename]
    exact Stored.grow u
  have c : D tables (ambient Hierarchy.FirstHead.carrier positioned) (ceiling+32) := by
    rw [Hierarchy.FirstHead.carrier,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow p.2
  have r : D tables (ambient Hierarchy.FirstHead.relation positioned) (ceiling+32) := by
    have t' := (q.2.lift .raw).weaken (recordAt carrierF (up kappa))
    rw [Compose.weaken,binaryMap] at t'
    rw [Hierarchy.FirstHead.relation,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow t'
  exact Stored.grow (readHead live i a c r (Stored.grow t.check)
    (Stored.grow t.locateFailure) (Stored.grow t.noContainer))

structure Needs : Prop where
  compare : D scope (Stored.axisLaw frame) ceiling
  existence : Existence
  unique : Unique
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  level : LevelProof
  infinity : D scope (atGraph kappa aboveOmega) ceiling
  orders : OrderProof
  smaller : D scope (mem kappa lambda) ceiling
  fixedBelow : D scope (fixedLaw (arrive E) kappa) ceiling
  challenges : Challenges

theorem ranksOf (r : Needs) : Ranks :=
  ranks ⟨⟨r.orders,firstHead r.orders r.level r.challenges,r.smaller,r.fixedBelow⟩,
    r.compare,r.existence,r.unique,r.cut,r.level,r.infinity⟩

theorem remainingOf (r : Needs) : Local.GraphDomain.remaining :=
  remaining (ranksOf r)

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
