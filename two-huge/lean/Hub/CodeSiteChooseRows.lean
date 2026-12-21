import Hub.CodeSiteSeedImage
import Q5Bounds.Choice.TermCut
import Hub.CodeForceCongruence
import Hub.CodeFamilyCleanValue
import Hub.CodeJointGraphCheck
import Hub.ForcingHierarchyGuard
import Hub.CodePermutationStep
import Hub.CodeComposeCut
import Hub.ForcingJointSetup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows
section



/-! # The mixed row set in the bounded frontend

A source selector p and its image y contribute a row above the head
when its guard is enlarged by p. The old rows are retained literally.
The upper level V bounds Separation, independently of the graph. -/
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

def row (B D η e w p y τ i x a b : Fin n) :=
  andF (.mem p B) <| andF (.mem y D) <| andF (entry e p y) <|
  andF (.mem η τ) <| andF (hasF y τ i x a) <|
  andF (unionF a p b) (rowF w τ i x b)

def fresh (B D η e w : Fin n) :=
  let j := shiftSlots n 7
  telescope n 7 (row (j B) (j D) (j η) (j e) (j w) 6 5 4 3 2 1 0)

def selected (H B D η e w : Fin n) := orF (.mem w H) (fresh B D η e w)

def spec (M V H B D η e : Fin n) :=
  HF.Formula.all (iffF (.mem 0 M.succ)
    (andF (.mem 0 V.succ) (selected H.succ B.succ D.succ η.succ e.succ 0)))

def test : HF.Formula 6 := selected 1 2 3 4 5 0

def law := PathSeparate.sepF test

theorem rowMap (j : Fin n → Fin m) :
    rename j (row B D η e w p y τ i x a b) =
      row (j B) (j D) (j η) (j e) (j w) (j p) (j y) (j τ) (j i) (j x) (j a) (j b) := by
  simp only [row,Line.rename_and,rename,Order.renameEntry,renRow,renHas]
  rfl

theorem freshMap (j : Fin n → Fin m) :
    rename j (fresh B D η e w) = fresh (j B) (j D) (j η) (j e) (j w) := by
  simp only [fresh,telescope,Line.rename_ex,rowMap]
  rfl

theorem specMap (j : Fin n → Fin m) :
    rename j (spec M V H B D η e) = spec (j M) (j V) (j H) (j B) (j D) (j η) (j e) := by
  simp only [spec,iffF,selected,orF,Line.rename_and,rename,freshMap]
  rfl

theorem rowSize (B D η e w p y τ i x a b : Fin n) :
    depth (row B D η e w p y τ i x a b) ≤ 100 := by
  simp only [row,depth_and,depth,hasF,rowF,depth_ex,
    Greatest.Permutation.Table.ordDepth,Greatest.Permutation.Table.depEntry,unionF,orF]
  exact of_decide_eq_true rfl

theorem freshSize (B D η e w : Fin n) : depth (fresh B D η e w) ≤ 125 := by
  have h := rowSize (shiftSlots n 7 B) (shiftSlots n 7 D) (shiftSlots n 7 η)
    (shiftSlots n 7 e) (shiftSlots n 7 w) 6 5 4 3 2 1 0
  simp only [fresh,telescopeDepth]; omega

theorem selectedSize (H B D η e w : Fin n) : depth (selected H B D η e w) ≤ 130 := by
  have h := freshSize B D η e w
  simp only [selected,Greatest.Permutation.Switch.orDepth,depth]; omega

theorem specSize (M V H B D η e : Fin n) : depth (spec M V H B D η e) ≤ 150 := by
  have h := selectedSize H.succ B.succ D.succ η.succ e.succ 0
  simp only [spec,iffF,depth,depth_and]; omega

theorem background (h : Background Ω) : Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup test (by decide)
    ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans (by decide))) (by decide) (by decide)

theorem separate (paid : Order.closed n law ∈ Γ) (V H B D η e : Fin n) :
    Pf Γ (ex (spec 0 V.succ H.succ B.succ D.succ η.succ e.succ)) 12 := by
  let j : Fin 5 → Fin n := Fin.cases H (Fin.cases B (three D η e))
  have z := PathSeparate.reopen test (by decide) ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans
    (by decide)) V j paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp,
    test,selected,orF,freshMap] at z
  exact z

structure Guard (Γ : List (HF.Formula n)) (B D η e w p y τ i x a b : Fin n)
    (d : Nat) : Prop where
  selector : Pf Γ (.mem p B) d
  image : Pf Γ (.mem y D) d
  linked : Pf Γ (entry e p y) d
  later : Pf Γ (.mem η τ) d
  source : Pf Γ (hasF y τ i x a) d
  united : Pf Γ (unionF a p b) d
  target : Pf Γ (rowF w τ i x b) d

theorem Guard.map {j : Fin n → Fin m} (h : Guard Γ B D η e w p y τ i x a b d)
    (v : Force.extend j Γ Δ) :
    Guard Δ (j B) (j D) (j η) (j e) (j w) (j p) (j y) (j τ) (j i) (j x) (j a) (j b) d :=
  ⟨carry v h.selector, carry v h.image, carry v h.linked, carry v h.later,
    carry v h.source, carry v h.united, carry v h.target⟩

theorem Guard.build (h : Guard Γ B D η e w p y τ i x a b d) :
    Pf Γ (fresh B D η e w) (d+228) := by
  have k : Goal Γ (row B D η e w p y τ i x a b) (d+144) :=
    ((done h.selector).leftRight ((done h.image).leftRight ((done h.linked).leftRight
      ((done h.later).leftRight ((done h.source).leftRight
        ((done h.united).leftRight (done h.target))))))).raise (by omega)
  let j : Fin (n+7) → Fin n := Fin.cases b (Fin.cases a (Fin.cases x
    (Fin.cases i (Fin.cases τ (Fin.cases y (Fin.cases p id))))))
  let z := shiftSlots n 7
  let Q := row (z B) (z D) (z η) (z e) (z w) 6 5 4 3 2 1 0
  have r : Pf Γ (rename j Q) (d+144) := by
    unfold Q
    rw [rowMap]
    exact k (Order.Compose.small (rowSize ..))
  have z₀ := closeBlock (r:=n) (m:=7) (u:=Q) (f:=j) r
    (fits (Order.Compose.small (freshSize B D η e w)))
  change Pf Γ (rename (j ∘ z) (fresh B D η e w)) _ at z₀
  rw [freshMap] at z₀
  exact z₀

private theorem guardOf (h : Pf Γ (row B D η e w p y τ i x a b) 0) :
    Guard Γ B D η e w p y τ i x a b 144 := by
  have z := Hit.mk h (Order.Compose.small (rowSize ..))
  unfold row at z
  exact ⟨pad z.left.pf (by decide), pad z.right.left.pf (by decide),
    pad z.right.right.left.pf (by decide), pad z.right.right.right.left.pf (by decide),
    pad z.right.right.right.right.left.pf (by decide),
    z.right.right.right.right.right.left.pf, z.right.right.right.right.right.right.pf⟩

theorem withFresh {Q : HF.Formula n} (h : Pf Γ (fresh B D η e w) 0)
    (sm : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y τ i x a b, Guard Δ (j B) (j D) (j η) (j e) (j w) p y τ i x a b 144 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+339) := by
  let j := shiftSlots n 7
  let P := row (j B) (j D) (j η) (j e) (j w) 6 5 4 3 2 1 0
  have z : Force.extend j Γ (P :: Γ.map (rename j)) :=
    fun _ p => .tail _ (List.mem_map_of_mem p)
  have u := use z 6 5 4 3 2 1 0 (guardOf (get List.mem_cons_self))
  exact pad (openBlock (n:=n) (m:=7) (u:=P) (v:=Q) h u
    (Order.room (Order.Compose.small (freshSize B D η e w))) (Order.room sm)) (by omega)

theorem atRow (h : Pf Γ (spec M V H B D η e) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w M) (andF (.mem w V) (selected H B D η e w))) 2 :=
  by
    have z := (Hit.mk h (Order.Compose.small (specSize ..))).atSlot w
    simp only [iffF,Line.rename_and,rename,selected,orF,freshMap] at z
    exact z

theorem read (h : Pf Γ (spec M V H B D η e) 0) (v : Pf Γ (.mem w M) d) :
    Hit Γ (selected H B D η e w) (max 26 d + 25) :=
  ((atRow h w).left.ap v).right

theorem retain (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w V) d) (z : Pf Γ (.mem w H) d) :
    Pf Γ (.mem w M) (d+41) := by
  have r : Pf Γ (selected H B D η e w) (d+16) :=
    Greatest.Permutation.Switch.left (B:=fresh B D η e w) z (Order.Compose.small (selectedSize H B D η e w))
  exact pad (ap (atRow h w).right.pf
    ((done v).leftRight (done r) (by
      have s := selectedSize H B D η e w
      simp only [depth_and,depth]; omega))) (by omega)

theorem insert (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w V) d) (z : Guard Γ B D η e w p y τ i x a b d) :
    Pf Γ (.mem w M) (d+255) := by
  have r : Pf Γ (selected H B D η e w) (d+230) :=
    Greatest.Permutation.Switch.right (A:=.mem w H) z.build (Order.Compose.small (selectedSize H B D η e w))
  exact pad (ap (atRow h w).right.pf
    ((done v).leftRight (done r) (by
      have s := selectedSize H B D η e w
      simp only [depth_and,depth]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHead
section


/-! # The actual mixed set restricts to its original head

A new row at τ has η∈τ. If it were below η then its coordinate and
η itself would also be below η, contradicting ordinal irreflexivity. -/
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
open private renameId from Hub.CodeSetBlock

open private Order.Compose.readRow from Hub.CodeComposeCut
open private Decide.NameChild.first from Hub.CodeFamilyCheckFirst

/-- A coded row lies above its coordinate in the membership hierarchy. -/
private theorem coordinateLow (k : Ground Γ)
    (o : Pf Γ (ordinalFormula η) 48)
    (low : Pf Γ (inLevelF w η) 24)
    (rw : Pf Γ (rowF w τ i x b) 24) : Pf Γ (inLevelF τ η) (2^130+120) := by
  apply Order.Compose.readRow (d:=2^130) ⟨rw,of_decide_eq_true rfl⟩ (Order.Compose.small (dep_in ..))
  intro m Δ f ext l r left outer
  let P := ordered l r (f w)
  have h := k.map ext
  have j := Force.carry ext o
  rw [renOrd] at j
  have q := Decide.NameChild.first (y:=l) (z:=f w) (a:=r)
    (h.push P) (extra P j) (extra P (Rank.carryIn ext low))
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have r₀ := Decide.NameChild.first (y:=f τ) (a:=f i) h j (q.inlineProof outer)
    ⟨left,of_decide_eq_true rfl⟩
  rw [renIn]
  exact pad r₀ (by decide)

theorem Guard.high (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48)
    (low : Pf Γ (inLevelF w η) 24)
    (z : Guard Γ B D η e w p y τ i x a b 144) : Pf Γ .bot (2^156) := by
  let P := rowF w τ i x b
  have j := (coordinateLow (τ:=τ) (i:=i) (x:=x) (b:=b)
    (k.ground.push P) (extra P o) (extra P low) (get List.mem_cons_self)).inlineProof z.target
  have l := Decide.NameChild.down k.ground o j z.later
  have r := k.reverse (pad o (by decide)) (f:=id)
    (fun _ h => by rw [renameId]; exact h) η o (pad l (by decide))
  exact pad (ap (k.atOrdinal (pad o (by decide))).left.pf r) (by decide)

private theorem oldMember (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48) (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w M) 24) (low : Pf Γ (inLevelF w η) 24) :
    Pf Γ (.mem w H) (2^157) := by
  let P := fresh B D η e w
  have no : Pf (P :: Γ) .bot (2^156+339) := by
    apply withFresh (Q:=.bot) (d:=2^156) (B:=B) (D:=D) (η:=η) (e:=e) (w:=w)
      (get List.mem_cons_self) (of_decide_eq_true rfl)
    intro m Δ g j p y τ i x a b data
    have z := Force.comp (Joint.push Γ P) j
    have o' := carry z o
    rw [renOrd] at o'
    exact data.high (k.map z) o' (Rank.carryIn z low)
  have u : Hit Γ (orF (.mem w H) P) (max 26 24+25) := read h v
  exact pad (Decide.Graph.casesOr u (R:=.mem w H) (of_decide_eq_true rfl)
    (get (d:=0) List.mem_cons_self) (Greatest.Permutation.Switch.fromFalse no
      (of_decide_eq_true rfl))) (by decide)

open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

private theorem headMember (k : Ground Γ) (o : Pf Γ (ordinalFormula η) 48)
    (outer : Pf Γ (ordinalFormula b) 48) (lt : Pf Γ (.mem η b) 566)
    (lev : Pf Γ (level b V) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (rank : Pf Γ (inLevelF H η) 203) (v : Pf Γ (.mem w H) 0) :
    Goal Γ (Order.Compose.belongs w M η) (2^110) := by
  have u := Decide.NameChild.down k o rank v
  have layer : Hit Γ (ex (level b.succ 0)) 12 := by
    have z : depth (ex (level b.succ 0)) ≤ 430 := by
      rw [depth_ex]
      have l := levelDepth b.succ 0
      omega
    refine ⟨Goal.witness (P:=level b.succ 0) V ?_ z,z⟩
    rw [renLevel]
    exact done lev
  have wv := memOfIn (k.uniformAt outer) lev (Order.Compose.mono k outer layer lt u)
  have m := retain h wv (pad v (Nat.zero_le _))
  exact ((done m).leftRight (done u)).raise (by decide)

theorem headCut (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48) (outer : Pf Γ (ordinalFormula b) 48)
    (lt : Pf Γ (.mem η b) 566) (lev : Pf Γ (level b V) 0)
    (h : Pf Γ (spec M V H B D η e) 0)
    (rank : Pf Γ (inLevelF H η) 203) :
    Pf Γ (cutF M η H) (2^157+30) := by
  let P := HF.Formula.mem 0 H.succ
  let Q := Order.Compose.belongs 0 M.succ η.succ
  have j := added P Γ
  have l := added Q Γ
  have r := carry j o
  have u := carry l o
  have v := carry j outer
  have e₀ := carry j lev
  have i := carry j h
  have y := carry l h
  rw [renOrd] at r u v
  rw [renLevel] at e₀
  rw [specMap] at i y
  have left := headMember (w:=0) (k.ground.map j) r v (carry j lt) e₀ i
    (Rank.carryIn j rank) (get List.mem_cons_self)
  have t : Hit (Q :: Γ.map (rename Fin.succ)) Q 0 :=
    ⟨get List.mem_cons_self,by
      have a := dep_in 0 η.succ
      simp only [Q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have right := oldMember (w:=0) (k.map l) u y t.left.pf t.right.pf
  exact (left.imp.leftRight (done right).imp).all (Order.Compose.small (dep_cut ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTable
section




/-! # Separation of the recursive comparison table

The table at b is separated from V_b by testing its candidate triples.
Each entry at τ < b is selected by the *existential* history definition
of comparison at τ. This definition is made before any induction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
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
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

def components (w τ k x y : Fin n) :=
  andF (ordered τ k w) (andF (ordered x y k) (relationF τ x y))

def chosen (w : Fin n) :=
  telescope n 4 (components (shiftSlots n 4 w) 3 2 1 0)

def spec (g V : Fin n) :=
  HF.Formula.all (iffF (.mem 0 g.succ) (andF (.mem 0 V.succ) (chosen 0)))

def test : HF.Formula 1 := chosen 0

def law := PathSeparate.sepF test

theorem componentsMap (j : Fin n → Fin m) :
    rename j (components w τ k x y) = components (j w) (j τ) (j k) (j x) (j y) := by
  simp only [components,Line.rename_and,renameOrdered,renameRelation]

theorem chosenMap (j : Fin n → Fin m) :
    rename j (chosen w) = chosen (j w) := by
  simp only [chosen,telescope,Line.rename_ex,componentsMap]
  rfl

theorem specMap (j : Fin n → Fin m) : rename j (spec g V) = spec (j g) (j V) := by
  simp only [spec,iffF,Line.rename_and,rename,chosenMap]
  rfl

theorem componentsSize (w τ k x y : Fin n) : depth (components w τ k x y) ≤ 390 := by
  have a := dep_relation τ x y
  have b := Graph.ordDepth τ k w
  have c := Graph.ordDepth x y k
  simp only [components,depth_and]; omega

theorem chosenSize (w : Fin n) : depth (chosen w) ≤ 405 := by
  have a := componentsSize (shiftSlots n 4 w) 3 2 1 0
  simp only [chosen,telescopeDepth]; omega

theorem specSize (g V : Fin n) : depth (spec g V) ≤ 430 := by
  have a := chosenSize (0 : Fin (n+1))
  simp only [spec,iffF,depth_and,depth]; omega

theorem background (h : Background Ω) : Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide))) (by decide) (by decide)

theorem separate (paid : Order.closed n law ∈ Γ) (V : Fin n) :
    Pf Γ (ex (spec 0 V.succ)) 2 := by
  have z := PathSeparate.reopen test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide)) V Fin.elim0 paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,
    test,chosenMap] at z
  exact z

theorem atRow (h : Pf Γ (spec g V) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w g) (andF (.mem w V) (chosen w))) 2 := by
  have z := (Hit.mk h (specSize ..)).atSlot w
  simp only [iffF,Line.rename_and,rename,chosenMap] at z
  exact z

theorem found (outer : Pf Γ (ordered τ k w) 0)
    (inner : Pf Γ (ordered x y k) 0) (r : Pf Γ (relationF τ x y) d) :
    Pf Γ (chosen w) (d+96) := by
  have a : Goal Γ (components w τ k x y) (d+48) :=
    ((done outer).leftRight ((done inner).leftRight (done r))).raise (by omega)
  let j : Fin (n+4) → Fin n := Fin.cases y (Fin.cases x (Fin.cases k (Fin.cases τ id)))
  let Q := components (shiftSlots n 4 w) 3 2 1 0
  have u : Pf Γ (rename j Q) (d+48) := by
    unfold Q
    rw [componentsMap]
    exact a (Order.Compose.small (componentsSize ..))
  have z := closeBlock (r:=n) (m:=4) (u:=Q) (f:=j) u
    (fits (Order.Compose.small (chosenSize w)))
  change Pf Γ (rename (j ∘ shiftSlots n 4) (chosen w)) _ at z
  rw [chosenMap] at z
  exact z

theorem put (h : Pf Γ (spec g V) 0) (m : Pf Γ (.mem w V) d)
    (outer : Pf Γ (ordered τ k w) 0)
    (inner : Pf Γ (ordered x y k) 0) (r : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (d+250) := by
  have k' := (atRow h w).right
  have inTable := ap k'.pf (((done m).leftRight (done (found outer inner r))) k'.assume.size)
  have entry₁ := Graph.entryIntro outer inTable
  have a : Goal Γ (tripleF g τ x y) (d+250) := by
    let P := andF (ordered x.succ y.succ 0) (entry g.succ τ.succ 0)
    apply Goal.raise (d:=max 0 (max 0 (max 26 (max d 96+24)+1)+36)+24+12)
    · refine Goal.witness (P:=P) k ?_
      unfold P
      rw [Line.rename_and,renameOrdered,renameEntry]
      exact (done inner).leftRight (done entry₁)
    · omega
  exact a (Order.Compose.small (dep_triple ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTable

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableRead
section


/-! # The separated table records only true stage comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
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
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

private theorem inject (E : EqEnv Γ)
    (a : Pf Γ (ordered τ k w) 24) (b : Pf Γ (ordered s l w) 24) :
    Pf Γ (.eq τ s) 544 ∧ Pf Γ (.eq k l) 544 := by
  let P := ordered τ k w
  let Q := ordered s l w
  have u := ((E.push P).push Q).injective (x:=τ) (y:=k) (u:=s) (v:=l) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (Order.extra _ b)).inlineProof a,
    (u.2.inlineProof (Order.extra _ b)).inlineProof a⟩

private theorem same (E : EqEnv Γ)
    (i : Pf Γ (.eq τ s) 544) (k : Pf Γ (.eq x u) 1600) (l : Pf Γ (.eq y v) 1600)
    (a : Pf Γ (relationF τ x y) 48) : Pf Γ (relationF s u v) 7000 := by
  have h : ∀ j, Pf Γ (.eq (three τ x y j) (three s u v j)) 1600 :=
    Fin.cases (pad i (by decide)) (Fin.cases k (Fin.cases l (fun i => i.elim0)))
  have z := dep_relation (0 : Fin 3) 1 2
  have e := E.substitute (relationF (0 : Fin 3) 1 2) (z.trans (by decide))
    (three τ x y) (three s u v) h
  rw [renameRelation,renameRelation] at e
  exact pad (ap e a) (by omega)

private theorem decode (E : EqEnv Γ) (o : Pf Γ (ordered s l w) 24)
    (i : Pf Γ (ordered u v l) 24) (z : Pf Γ (components w τ k x y) 0) :
    Pf Γ (relationF s u v) 7000 := by
  have j := Hit.mk z (Order.Compose.small (componentsSize ..))
  unfold components at j
  obtain ⟨eq,h⟩ := inject E j.left.pf o
  let R := ordered x y k
  let P := HF.Formula.eq k l
  have t := ((Graph.changePair (x:=x) (y:=y) (p:=l) (t:=k) ((E.push R).push P)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)).inlineProof
      (Order.extra R h)).inlineProof j.right.left.pf
  let Q := ordered x y l
  obtain ⟨a,b⟩ := inject (τ:=x) (k:=y) (E.push Q)
    (get List.mem_cons_self) (Order.extra Q i)
  exact same E eq (pad (a.inlineProof t) (by decide)) (pad (b.inlineProof t) (by decide))
    j.right.right.pf

private theorem readAt (E : EqEnv Γ) (o : Pf Γ (ordered s l w) 24)
    (i : Pf Γ (ordered u v l) 24) (h : Pf Γ (chosen w) 100) :
    Pf Γ (relationF s u v) 7200 := by
  let j := shiftSlots n 4
  let P := components (j w) 3 2 1 0
  have f : Force.extend j Γ (P :: Γ.map (rename j)) :=
    fun _ x => .tail _ (List.mem_map_of_mem x)
  have b := decode (E.map f) (s:=j s) (l:=j l) (w:=j w)
    (u:=j u) (v:=j v) (τ:=3) (k:=2) (x:=1) (y:=0)
    (carry f o) (carry f i) (get List.mem_cons_self)
  have q : Pf (P :: Γ.map (rename j)) (rename j (relationF s u v)) 7000 :=
    by rw [renameRelation]; exact b
  exact pad (openBlock (n:=n) (m:=4) (u:=P) (v:=relationF s u v) h q
    (Order.room (Order.Compose.small (chosenSize w)))
    (Order.room (Order.Compose.small (dep_relation ..)))) (by decide)

theorem read (E : EqEnv Γ) (h : Pf Γ (spec g V) 0)
    (c : Pf Γ (tripleF g s u v) 0) : Pf Γ (relationF s u v) 7300 := by
  let P := andF (ordered u.succ v.succ 0) (entry g.succ s.succ 0)
  let Q := andF (ordered s.succ.succ 1 0) (.mem 0 g.succ.succ)
  let i := added P Γ
  let j := added Q (P :: Γ.map (rename Fin.succ))
  let f := Force.comp i j
  have z := carry f h
  rw [specMap] at z
  have a : Hit Γ (ex P) 0 := ⟨c,Order.Compose.small (dep_triple ..)⟩
  have b : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) 24 := a.opened.right
  have l := (atRow z 0).left.ap b.opened.right.pf
  have t := readAt (E.map f) b.opened.left.pf
    (u:=u.succ.succ) (v:=v.succ.succ) (carry j a.opened.left.pf) (pad l.right.pf (by decide))
  refine pad (a.elim (p:=relationF s u v) (e:=7248) ?_
    (Order.Compose.small (dep_relation ..))) (by decide)
  refine b.elim (p:=rename Fin.succ (relationF s u v)) (e:=7200) ?_
  rw [renameRelation,renameRelation]
  exact done t

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableWrite
section


/-! # Every comparison has a code in the separated table

The two arguments already lie in V_τ by stepF. Four intermediate
levels give rank room for encoding the triple (τ,(x,y)) in V_b. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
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
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

open Rank

private theorem tripleAt (top : CheckRank.Frame Γ b V)
    (layers : Rank.Steps Γ τ s 4) (lt : Pf Γ (.mem s b) 24)
    (o : Hit Γ (ordered τ k w) 48) (i : Hit Γ (ordered x y k) 48)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72) :
    Pf Γ (.mem w V) (2^120) := by
  cases layers with
  | next three edge₃ d₄ =>
    cases three with
    | next two edge₂ d₃ =>
      cases two with
      | next one edge₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          have l' := Order.Compose.mono d₁.ground d₁.ordinal d₁.existsLevel first l
          have r' := Order.Compose.mono d₁.ground d₁.ordinal d₁.existsLevel first r
          have right := pairRank d₁ d₂ d₃ edge₁ edge₂ i l' r'
          have left := d₃.contains (trans d₃.ordinal edge₂ (trans d₂.ordinal edge₁ first))
          have out := pairRank d₃ d₄ top.layer edge₃ lt o (pad (e:=2^100+1024+1400) left (by decide)) right
          exact pad (memOfIn top.layer.unif top.lev out) (by decide)

private theorem bound (top : CheckRank.Frame Γ b V) (lt : Pf Γ (.mem τ b) 0)
    (o : Pf Γ (ordered τ k w) 0) (i : Pf Γ (ordered x y k) 0)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72) :
    Pf Γ (.mem w V) (2^120+48*4) := by
  apply top.room Rank.Steps.nil (pad lt (by decide)) w 4
  intro m Δ f j h s layers z
  have a : Hit Γ (ordered τ k w) 48 := ⟨pad o (by decide),of_decide_eq_true rfl⟩
  have e : Hit Γ (ordered x y k) 48 := ⟨pad i (by decide),of_decide_eq_true rfl⟩
  exact tripleAt h layers z (k:=f k) (a.map j) (e.map j)
    (carryIn j l) (carryIn j r)

private theorem putRecord (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (l : Pf Γ (inLevelF x τ) 72) (r : Pf Γ (inLevelF y τ) 72)
    (a : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^121) := by
  let P := ordered x.succ y.succ 0
  let Q := ordered τ.succ.succ 1 0
  let i := added P Γ
  let j := added Q (P :: Γ.map (rename Fin.succ))
  let f := Force.comp i j
  have k : Hit Γ (ex P) 228 := ⟨Order.makePairs pair x y,of_decide_eq_true rfl⟩
  have q : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) 228 :=
    ⟨Order.makePairs (i _ pair) τ.succ 0,of_decide_eq_true rfl⟩
  have eq := carry f tab
  have r' := carry f a
  rw [specMap] at eq
  rw [renameRelation] at r'
  have inr : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (ordered x.succ.succ y.succ.succ 1) 0 := carry j k.opened.pf
  have left := carryIn f l
  have right := carryIn f r
  have w := bound (top.map f) (carry f lt) q.opened.pf inr left right
  have u := put eq w q.opened.pf inr r'
  refine pad (k.elim (p:=tripleF g τ x y) (e:=2^120+490) ?_
    (Order.Compose.small (dep_triple ..))) (by decide)
  refine q.elim (p:=rename Fin.succ (tripleF g τ x y)) (e:=2^120+442) ?_
  exact done u

theorem write (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (a : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^121+48) := by
  have z : Hit Γ (ex (Order.witness τ x y)) 0 :=
    ⟨a,Order.Compose.small (dep_relation ..)⟩
  let f := added (Order.witness τ x y) Γ
  let i := z.opened.right
  have t := carry f tab
  have j := carry f a
  rw [specMap] at t
  rw [renameRelation] at j
  have u := putRecord (f _ pair) (top.map f) t (carry f lt)
    (pad i.left.pf (by decide)) i.right.left.pf j
  exact z.elim (p:=tripleF g τ x y) (e:=2^121) (done u) (Order.Compose.small (dep_triple ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableWrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableStep
section




/-! # The comparison table has the next row once the previous rows hold

Forwards, a selected entry is backed by a history witness. Change that
witness to our table at the (possibly singular) ordinal τ. Backwards,
the previous rows are themselves the history required for the entry. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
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
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

open Greatest.Permutation.Mixed (carryLaw)
open private Order.recordFits from Hub.CodeEquationForward

private theorem useOther (a : Order.closed n Order.Change.law ∈ Γ)
    (ord : Pf Γ (ordinalFormula τ) 512) (hist : Pf Γ (Order.history g τ) 512)
    (other : Hit Γ (Order.record h τ x y) 0) :
    Pf Γ (stepF g τ x y) (2^225+4) := by
  let Ω := [closedAtInput Order.Change.law]
  have i : Order.Inputs Ω Γ τ := by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    rw [closedAtInput,Line.rename_comp,
      show (fun _ : Fin 1 => τ) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
        from funext (fun t => t.elim0)]
    exact a
  let σ : Fin 6 → Fin n := Fin.cases τ (Fin.cases g (Fin.cases h
    (Fin.cases x (Fin.cases y (fun _ => τ)))))
  have ij : closedAtInput Order.Change.law ∈ Ω := List.mem_cons_self
  have u := carry (i.fill σ rfl) (Order.Change.changeOrdinal ij)
  simp only [rename,renOrd,renameHistory,renameStep] at u
  exact ap (ap (ap (ap u ord) hist) other.left.pf) other.right.pf

theorem atOrdinal (a : Order.closed n Order.Change.law ∈ Γ)
    (ord : Pf Γ (ordinalFormula τ) 512) (hist : Pf Γ (Order.history g τ) 512)
    (r : Pf Γ (relationF τ x y) 7300) :
    Pf Γ (stepF g τ x y) (2^225+52) := by
  let i := added (Order.witness τ x y) Γ
  have t := carry i ord
  have h := carry i hist
  rw [renOrd] at t
  rw [renameHistory] at h
  have w : Hit Γ (ex (Order.witness τ x y)) 7300 :=
    ⟨r, Order.Compose.small (dep_relation ..)⟩
  refine w.elim (p:=stepF g τ x y) (e:=2^225+4) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done (useOther (h:=0) (carryLaw i a) t h w.opened)

private theorem returnEntry (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) (s : Pf Γ (stepF g τ x y) 0) :
    Pf Γ (tripleF g τ x y) (2^122) := by
  let P := relationF τ x y
  let i := Joint.push Γ P
  have t := write (x:=x) (y:=y) (.tail _ pair) (top.map i)
    (Order.extra P tab) (Order.extra P lt) (get List.mem_cons_self)
  have z := Order.introduce (hist.andI s (Order.recordFits g τ x y))
  exact pad (t.inlineProof z) (by decide)

private theorem cell (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) (x y : Fin n) :
    Goal Γ (equation g τ x y) (2^225+78) := by
  let P := tripleF g τ x y
  let Q := stepF g τ x y
  have o := ordinalDown (ordOfReg top.reg) lt
  have r := read (s:=τ) (u:=x) (v:=y) (top.ground.equality.push P)
    (Order.extra P tab) (get List.mem_cons_self)
  have u := atOrdinal (.tail _ a) (pad (Order.extra P o) (by decide))
    (Order.extra P hist) r
  have v := returnEntry (x:=x) (y:=y) (.tail _ pair) (top.map (Joint.push Γ Q))
    (Order.extra Q tab) (Order.extra Q lt) (Order.extra Q hist) (get List.mem_cons_self)
  exact (done u).imp.leftRight (done v).imp

theorem stage (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ)
    (tab : Pf Γ (spec g V) 0) (lt : Pf Γ (.mem τ b) 0)
    (hist : Pf Γ (Order.history g τ) 512) :
    Goal Γ (rows g τ) (2^225+86) := by
  have j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have q := carry j tab
  have z := carry j hist
  rw [specMap] at q
  rw [renameHistory] at z
  exact (cell (j _ pair) (top.map j) (carryLaw j a) q (carry j lt) z 1 0).all.all

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHistory
section



/-! # Existence of a full comparison history below a regular stage

Ordinary membership induction over τ proves the row law for all τ∈b
at once. No assumption that the stage's order already has a condition
is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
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
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

open GroundRules (Rule Ready)
open Line.Ground (inductionF beforeF progressiveF)
open Greatest.Permutation.Mixed (carryLaw)

def condition : HF.Formula 3 := .imp (.mem 0 2) (rows 1 0)

def previous (g b τ : Fin n) :=
  HF.Formula.all (.imp (.mem 0 τ.succ) (.imp (.mem 0 b.succ) (rows g.succ 0)))

def progress (g b : Fin n) :=
  HF.Formula.all (.imp (previous g.succ b.succ 0) (.imp (.mem 0 b.succ) (rows g.succ 0)))

theorem rowsSize (g τ : Fin n) : depth (rows g τ) ≤ 346 := by
  have z := dep_triple g.succ.succ τ.succ.succ 1 0
  have u := dep_step g.succ.succ τ.succ.succ 1 0
  simp only [Order.Compose.rows,equation,iffF,depth_and,depth]; omega

theorem previousSize (g b τ : Fin n) : depth (previous g b τ) ≤ 350 := by
  have a := rowsSize g.succ 0
  simp only [previous,depth]; omega

theorem progressSize (g b : Fin n) : depth (progress g b) ≤ 355 := by
  have a := previousSize g.succ b.succ 0
  have c := rowsSize g.succ 0
  simp only [progress,depth]; omega

theorem conditionSize : depth condition ≤ 347 := by
  have r := rowsSize (1 : Fin 3) 0
  simp only [condition,depth]; omega

def byInduction := Rule.induct condition (by decide) (conditionSize.trans (by decide))

def filtered := Rule.separate test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide))

def agreement := Rule.induct Order.Change.condition (by decide)
    (Order.Change.conditionDepth.trans (by decide))

def rules : List Rule := [filtered,byInduction,agreement]

private theorem earlier (top : CheckRank.Frame Γ b V)
    (p : Pf Γ (previous g b τ) 0) (lt : Pf Γ (.mem τ b) 0) :
    Pf Γ (Order.history g τ) 512 := by
  let P := HF.Formula.mem 0 τ.succ
  let i := added P Γ
  have o := carry i (ordOfReg top.reg)
  rw [renOrd] at o
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := Order.Compose.trans o (carry i lt) k
  have q := Hit.mk p (Order.Compose.small (previousSize ..))
  unfold previous at q
  have u := ap (ap (Order.extra P q.fresh.pf) k) z
  have r : Goal Γ (Order.history g τ) 512 := (done u).imp.all.raise (by decide)
  exact r (Order.Compose.small (histDepth ..))

private theorem advance (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Order.closed n Order.Change.law ∈ Γ) (tab : Pf Γ (spec g V) 0) :
    Pf Γ (progress g b) (2^225+94) := by
  let P := previous g.succ b.succ 0
  let Q := HF.Formula.mem 0 b.succ
  let i := Force.comp (added P Γ) (Joint.push _ Q)
  have z := carry i tab
  rw [specMap] at z
  have j := top.map i
  have lt : Pf (Q :: P :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have h := earlier (g:=g.succ) j (get (.tail _ List.mem_cons_self)) lt
  have u := stage (i _ pair) j (carryLaw i a) z lt h
  exact u.imp.imp.all (Order.Compose.small (progressSize ..))

theorem derive (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Ready Γ rules) (tab : Pf Γ (spec g V) 0) :
    Pf Γ (Order.history g b) (2^225+95) := by
  have rule : byInduction ∈ rules := .tail _ List.mem_cons_self
  have pre : Order.closed n Order.Change.law ∈ Γ :=
    a agreement (.tail _ (.tail _ List.mem_cons_self))
  have ind := a.induct (P:=condition) (s:=conditionSize.trans (by decide))
    (a:=by decide) rule (two g b)
  simp only [inductionF,progressiveF,beforeF,condition,rename,renRows] at ind
  have z : Pf Γ ((progress g b).imp (Order.history g b)) 4 := ind
  exact ap z (advance pair top pre tab)

theorem existsHistory (pair : pairLaw n ∈ Γ) (top : CheckRank.Frame Γ b V)
    (a : Ready Γ rules) : Pf Γ (ex (Order.history 0 b.succ)) (2^226) := by
  let P := spec 0 V.succ
  let i := added P Γ
  have h : Hit Γ (ex P) 2 := ⟨separate (a filtered List.mem_cons_self) V, by
    have r := chosenSize (0 : Fin (n+2))
    simp only [P,spec,iffF,depth_ex,depth_and,depth]; omega⟩
  have d := derive (i _ pair) (top.map i) (a.map i) h.opened.pf
  have z : Goal (P :: Γ.map (rename Fin.succ)) (rename Fin.succ (ex (Order.history 0 b.succ)))
      (2^225+107) := by
    rw [Line.rename_ex,renameHistory]
    refine Goal.witness 0 ?_
    rw [renameHistory]
    exact done d
  have c := histDepth (0 : Fin (n+1)) b.succ
  exact pad (h.elim z (by rw [depth_ex]; omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHistory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFrames
section


/-! # Regular levels and a single history for both mixes

The table is constructed only once at the highest regular level.
Every lower level uses the restriction of that very same history. -/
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

structure Stage (Γ : List (HF.Formula n)) (g b V : Fin n) : Prop where
  ground : Ground Γ
  regular : Pf Γ (regularF b) 0
  layer : Pf Γ (level b V) 0
  history : Pf Γ (Order.history g b) 0

theorem Stage.frame (s : Stage Γ g b V) : CheckRank.Frame Γ b V :=
  ⟨s.ground,pad s.regular (by decide),pad s.layer (by decide)⟩

theorem Stage.map {j : Fin n → Fin m} (s : Stage Γ g b V)
    (i : Force.extend j Γ Δ) : Stage Δ (j g) (j b) (j V) := by
  have a := carry i s.regular
  have l := carry i s.layer
  have p := carry i s.history
  rw [renReg] at a
  rw [renLevel] at l
  rw [renameHistory] at p
  exact ⟨s.ground.map i,a,l,p⟩

theorem withTop (pair : pairLaw n ∈ Γ) (a : Ready Γ HistoryTable.rules)
    (k : Ground Γ) (r : Pf Γ (regularF b) 512)
    (lev : Hit Γ (ex (level b.succ 0)) 1024) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g V, Stage Δ g (j b) V → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^227) := by
  let P := level b.succ 0
  let R := regularF b.succ
  let H := Order.history 0 b.succ.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let i := added P Γ
  let j := Joint.push Δ R
  let f := Force.comp i j
  have u : Stage (H :: (R :: Δ).map (rename Fin.succ)) 0 b.succ.succ 1 := by
    let l := added H (R :: Δ)
    have p := carry l (Order.extra R lev.opened.pf)
    have s := carry l (get (u:=R) (d:=0) List.mem_cons_self)
    rw [show R = regularF b.succ from rfl, renReg] at s
    rw [renLevel] at p
    exact ⟨(k.map f).map l,s,p,get List.mem_cons_self⟩
  have j₀ : CheckRank.Frame (R :: Δ) b.succ 0 :=
    ⟨k.map f,get List.mem_cons_self,Order.extra R (pad lev.opened.pf (by decide))⟩
  have h := HistoryTable.existsHistory (f _ pair) j₀ (a.map f)
  have h' : Hit (R :: Δ) (ex H) (2^226) :=
    ⟨h,by have s := histDepth (0 : Fin (n+2)) b.succ.succ
          rw [depth_ex]; unfold H; omega⟩
  have v := use (Force.comp f (added H (R :: Δ))) 0 1 u
  have z := carry i r
  rw [renReg] at z
  refine pad (lev.elim (p:=Q) (e:=512+(max (2^226) d+48)) ?_ sz) (by omega)
  intro sm
  refine Deriv.inlineProof (v:=R) ?_ z
  refine h'.elim (e:=d) ?_ sm
  rw [Line.rename_comp]
  exact done v

theorem Stage.lower (stage : Stage Γ g b V)
    (r : Pf Γ (regularF η) 512) (lt : Pf Γ (.mem η b) 566)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ U, Stage Δ (j g) (j η) U → Pf Δ (.mem (j η) (j b)) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+4000) := by
  let P := level η.succ 0
  let R := regularF η.succ
  let L := HF.Formula.mem η.succ b.succ
  let A := Order.history g.succ η.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let i := added P Γ
  let j := Force.comp (Joint.push Δ R) (Joint.push _ L)
  let f := Force.comp i j
  let v := Joint.push (L :: R :: Δ) A
  have sp := stage.map f
  have l : Pf (L :: R :: Δ) L 0 := get List.mem_cons_self
  have h := historyCut (t:=η.succ) (pad sp.regular (by decide)) l (pad sp.history (by decide))
  have u : Stage (A :: L :: R :: Δ) g.succ η.succ 0 :=
    ⟨sp.ground.push A,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get List.mem_cons_self⟩
  have final := use (Force.comp f v) 0 u (Order.extra A l)
  have s := carry i r
  rw [renReg] at s
  have b₀ := ((final.inlineProof h).inlineProof (Order.extra R (carry i lt))).inlineProof s
  have lev : Hit Γ (ex P) (max 0 566+224) :=
    ⟨levelBelow stage.layer lt, by have z := levelDepth η.succ 0; rw [depth_ex]; unfold P; omega⟩
  exact pad (lev.elim (p:=Q) (done b₀) sz) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFrames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCandidate
section


/-! # Building the mixed candidate and identifying its actual cut -/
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

open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)

def mixRule := Rule.separate test (by decide)
    ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans (by decide))

def emptyRule : Rule :=
  ⟨0,emptySet,by decide,by decide,5961,145,groundEmpty,by decide,by decide⟩

def rules : List Rule := mixRule :: emptyRule :: HistoryTable.rules

theorem vacant (a : Ready Γ rules) : Pf Γ (ex (empty 0)) 0 :=
  get (a emptyRule (.tail _ List.mem_cons_self))

theorem Stage.vacantRank (lo : Stage Γ g η U) (v : Pf Γ (empty H) 0) :
    Pf Γ (inLevelF H η) (2^130) :=
  pad (inOfMem lo.layer (lo.frame.emptyMember (pad v (by decide)))) (by decide)

theorem Stage.mix (lo : Stage Γ g η U) (hi : Stage Γ g b V)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (a : Ready Γ rules) (lt : Pf Γ (.mem η b) 0)
    (old : Pf Γ (inLevelF H η) (2^130)) (B D e : Fin n)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ M, Pf Δ (spec M (j V) (j H) (j B) (j D) (j η) (j e)) 0 →
      Pf Δ (cutF M (j η) (j H)) 0 → Pf Δ (rename j Q) d) : Pf Γ Q (d+2^158) := by
  let P := spec 0 V.succ H.succ B.succ D.succ η.succ e.succ
  let A := cutF 0 η.succ H.succ
  let R := inLevelF H.succ η.succ
  let i := added P Γ
  let j := Joint.push (P :: Γ.map (rename Fin.succ)) R
  let h := Force.comp i j
  have m := separate (a mixRule List.mem_cons_self) V H B D η e
  have z : Hit Γ (ex P) 12 := ⟨m,by
    rw [depth_ex]
    have t : depth P ≤ 150 := specSize ..
    omega⟩
  have c := headCut (M:=0) (H:=H.succ) (k.map h)
    (ordOfReg (lo.map h).frame.reg) (ordOfReg (hi.map h).frame.reg)
    (pad (carry h lt) (by decide)) (hi.map h).layer
    (Order.extra R z.opened.pf) (get List.mem_cons_self)
  have v := c.inlineProof (Rank.carryIn i old)
  let l := Force.comp i (Joint.push _ A)
  have y := use l 0 (Order.extra A z.opened.pf) (get List.mem_cons_self)
  refine pad (z.elim (p:=Q) (e:=2^130+(2^157+30)+d) ?_ sz) (by omega)
  exact done (y.inlineProof v)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCandidate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain
section


/-! # The three levels accompanying the two actual mixes

Both lower frames are obtained by restricting V_b along the chain of
the retained graph. They share the history constructed at the top. -/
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

open private currentPair from Hub.CodeSiteChooseFire

structure Chain (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V : Fin n) : Prop where
  head : Stage Γ g (f 13) X
  middle : Stage Γ g (f 15) U
  top : Stage Γ g (f 16) V
  first : Pf Γ (.mem (f 13) (f 15)) 0
  last : Pf Γ (.mem (f 15) (f 16)) 0

theorem Chain.map {j : Fin n → Fin m} (z : Chain Γ f g X U V)
    (i : Force.extend j Γ Δ) : Chain Δ (j ∘ f) (j g) (j X) (j U) (j V) :=
  ⟨z.head.map i,z.middle.map i,z.top.map i,carry i z.first,carry i z.last⟩

theorem withChain (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Ready Γ rules) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g X U V, Chain Δ (j ∘ f) g X U V →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^228) := by
  have k := (groundAt Ω).map i
  have z := (graphFacts i).1
  obtain ⟨_,mid,last⟩ := threeCuts k z (tables i)
  have h : Ready Γ HistoryTable.rules := fun r hr => a r (.tail _ (.tail _ hr))
  apply pad (d:=d+4000+4000+2^227) _ (by omega)
  refine withTop (d:=d+4000+4000) (currentPair i) h k last.big
    (NameLevel.ofAnchor (a:=graphMap f) z) sz ?_
  intro m Δ j ix g V top
  have e := last.map ix
  refine top.lower (d:=d+4000) e.reg e.lt ((depth_rename ..).le.trans sz) ?_
  intro l Θ k iy U med upper
  have j₀ := Force.comp ix iy
  have e₀ := mid.map j₀
  refine med.lower (d:=d) e₀.reg e₀.lt ?_ ?_
  · rw [depth_rename,depth_rename]; exact sz
  intro r Λ z iz X head lower
  have j₁ := Force.comp j₀ iz
  rw [Line.rename_comp,Line.rename_comp]
  exact use j₁ (z (k g)) X (z U) (z (k V))
    ⟨head,med.map iz,top.map (Force.comp iy iz),lower,carry iz upper⟩

open private inRank from Hub.CodeSiteChooseFire
variable {h u q : Fin n}

structure First (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V h u : Fin n) :
    Prop where
  chain : Chain Γ f g X U V
  vacant : Pf Γ (empty h) 0
  spec : Pf Γ (Mixing.spec u U h (f 8) (f 2) (f 13) (f 10)) 0
  cut : Pf Γ (cutF u (f 13) h) 0

theorem First.map {j : Fin n → Fin m} (z : First Γ f g X U V h u)
    (i : Force.extend j Γ Δ) :
    First Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) := by
  have s := carry i z.spec
  have t := carry i z.cut
  rw [specMap] at s
  rw [renCut] at t
  exact ⟨z.chain.map i,carry i z.vacant,s,t⟩

structure Second (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V h u q : Fin n) :
    Prop extends First Γ f g X U V h u where
  valid : Pf Γ (.mem u (f 2)) 0
  next : Pf Γ (Mixing.spec q V u (f 4) (f 0) (f 15) (f 10)) 0
  last : Pf Γ (cutF q (f 15) u) 0

theorem Second.map {j : Fin n → Fin m} (z : Second Γ f g X U V h u q)
    (i : Force.extend j Γ Δ) :
    Second Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) (j q) := by
  have s := carry i z.next
  have t := carry i z.last
  rw [specMap] at s
  rw [renCut] at t
  exact ⟨z.toFirst.map i,carry i z.valid,s,t⟩

theorem firstMix (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ) (a : Ready Γ rules)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g X U V h u, First Δ (j ∘ f) g X U V h u →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^229) := by
  apply pad (d:=d+2^158+48+2^228) _ (by omega)
  refine withChain (d:=d+2^158+48) i a sz ?_
  intro m Δ j ix g X U V chain
  let P := empty (0 : Fin (m+1))
  let l := added P Δ
  have v : Hit Δ (ex P) 0 := ⟨vacant (a.map ix),of_decide_eq_true rfl⟩
  have h := chain.map l
  let z := Fin.succ ∘ j ∘ f
  have p := h.head.vacantRank v.opened.pf
  apply pad (d:=max 0 (d+2^158)+48) _ (by omega)
  refine v.elim (p:=rename j Q) (e:=d+2^158) ?_ ((depth_rename ..).le.trans sz)
  intro sm
  refine h.head.mix (d:=d) h.middle ((k.map ix).map l) ((a.map ix).map l)
    h.first p (z 8) (z 2) (z 10) sm ?_
  intro r Λ t iy u z' cut
  have e := Force.comp ix (Force.comp l iy)
  rw [Line.rename_comp,Line.rename_comp]
  exact use e (t g.succ) (t X.succ) (t U.succ) (t V.succ) (t 0) u
    ⟨h.map iy,carry iy v.opened.pf,z',cut⟩

theorem First.second (z : First Γ f g X U V h u)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ) (a : Ready Γ rules)
    (valid : Pf Γ (.mem u (f 2)) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ q,
      Second Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) q →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^158) := by
  have r := inRank (tables i).v.carrier valid
  refine z.chain.middle.mix z.chain.top k a z.chain.last (pad r (by decide))
    (f 4) (f 0) (f 10) sz ?_
  intro m Δ j ix q spec' cut
  exact use ix q ⟨z.map ix,carry ix valid,spec',cut⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseBuild
section


/-! # Paying for both mixtures inside the actual nineteen-slot scope

The first comparison makes the middle set a member of P_v. The second
comparison makes the last set a member of P_b. Projection to v is
proved by the construction itself and has no independent premise. -/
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

open private Order.recordFits from Hub.CodeEquationForward

variable {h u q : Fin n}

def slots (f : Fin 19 → Fin n) (u q : Fin n) : Fin 21 → Fin n :=
  Fin.cases q (Fin.cases u f)

theorem Stage.valid (top : Stage Γ g b V)
    (a : Pf Γ (Pin.carrier D b) 48)
    (h : Pf Γ (stepF g b u u) (2^249)) :
    Pf Γ (.mem u D) (2^249+37) := by
  have u₀ := Order.introduce (top.history.andI h (Order.recordFits g b u u))
  exact ap (readCarrier a u).2 u₀

def target (f : Fin 19 → Fin n) := rename f (telescope 19 2 Four)

theorem targetDepth (f : Fin 19 → Fin n) : depth (target f) ≤ 430 := by
  have l := fourDepth
  rw [target,depth_rename,telescopeDepth]
  omega

def answered (f : Fin 19 → Fin n) (u q : Fin n) :=
  andF (rename (slots f u q ∘ middle) Saved.triggerF)
    (rename (slots f u q ∘ lastMix) Saved.triggerF)

def FirstValid (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules →
    ∀ g X U V h u, First Γ f g X U V h u → Pf Γ (stepF g (f 15) u u) (2^249)

def SecondValid (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q →
      Pf Γ (stepF g (f 16) q q) (2^249) ∧ Pf Γ (answered f u q) (2^249)


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTypedParts
section



/-! # Recover all typed arguments of the observed row

The typing witness for a member of a raw condition need not use the
particular four entries seen in a trigger. Injectivity of all three pairs
transports the four bounds to those entries at once.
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
open Greatest.Permutation (Row openRow)

def typedParts (τ i x a : Fin n) :=
  andF (coordinateF τ) (andF (.mem i τ) (andF (inLevelF x τ) (inLevelF a τ)))

theorem renParts (σ : Fin n → Fin m) (τ i x a : Fin n) :
    rename σ (typedParts τ i x a) = typedParts (σ τ) (σ i) (σ x) (σ a) := by
  simp only [typedParts,Line.rename_and,renCoord,renIn,rename]

theorem partsSize (τ i x a : Fin n) : depth (typedParts τ i x a) ≤ 430 := by
  have c := dep_coord τ
  have l := dep_in x τ
  have r := dep_in a τ
  simp only [typedParts,depth_and,depth]
  omega

theorem typedSize (w τ i x a : Fin n) : depth (typed w τ i x a) ≤ 430 := by
  have c := dep_coord τ
  have l := dep_in x τ
  have r := dep_in a τ
  have z : depth (rowF w τ i x a) ≤ 64 := of_decide_eq_true rfl
  simp only [typed,depth_and,depth]
  omega

variable {τ' i' x' a' j k j' k' : Fin n}

theorem atParts (E : EqEnv Γ) (l : Row Γ w τ' i' x' a' j k)
    (r : Row Γ w τ i x a j' k') (p : Pf Γ (typedParts τ' i' x' a') 24) :
    Pf Γ (typedParts τ i x a) 12000 := by
  obtain ⟨et,ei,ex',ea⟩ := l.compare r E
  let src : Fin 4 → Fin n := Fin.cases τ' (three i' x' a')
  let dst : Fin 4 → Fin n := Fin.cases τ (three i x a)
  have h : ∀ j, Pf Γ (.eq (src j) (dst j)) 2048 :=
    Fin.cases et (Fin.cases ei (Fin.cases ex' (Fin.cases ea (fun k => k.elim0))))
  have z := partsSize (0 : Fin 4) 1 2 3
  have u := E.substitute _ (z.trans (by decide)) src dst h
  rw [renParts,renParts] at u
  exact pad (ap u p) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTypedParts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTyped
section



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
open Greatest.Permutation (Row openRow)
open private Order.Compose.readType from Hub.CodeComposeCut

variable {τ' i' x' a' : Fin n}

private theorem otherParts (E : EqEnv Γ) (h : Hit Γ (typed w τ' i' x' a') 0)
    (row : Pf Γ (rowF w τ i x a) 24) : Pf Γ (typedParts τ i x a) 12192 := by
  refine openRow (Q:=typedParts τ i x a) (e:=12096) h.left.pf
    ((partsSize ..).trans (by decide)) ?_
  intro m Δ f u j k l
  rw [renParts]
  have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f a)) 24 := carry u row
  refine openRow (Q:=typedParts (f τ) (f i) (f x) (f a)) (e:=12000) r
    ((partsSize ..).trans (by decide)) ?_
  intro m' Δ' g v j' k' r'
  rw [renParts]
  have i := Force.comp u v
  have p : Pf Γ (typedParts τ' i' x' a') 24 := h.right.pf
  have z := carry i p
  rw [renParts] at z
  exact atParts (E.map i) (l.map v) r' z

theorem typeAtRow (E : EqEnv Γ) (h : Hit Γ (raw y) 72)
    (m : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24) :
    Hit Γ (typed w τ i x a) 20000 := by
  refine ⟨pad (Order.Compose.readType (d:=15000) (h.typeAt m) (typedSize ..) ?_)
    (by decide),typedSize ..⟩
  intro m Δ f u τ' i' x' a' c
  have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f a)) 24 := carry u row
  have p := otherParts (E.map u) c r
  change Pf Δ (rename f (andF (rowF w τ i x a) (typedParts τ i x a))) _
  rw [Line.rename_and,renRow,renParts]
  exact pad ((done r).leftRight (done p) (typedSize ..)) (by decide)

theorem typeAtHas (E : EqEnv Γ) (h : Hit Γ (raw y) 72)
    (k : Pf Γ (hasF y τ i x a) 0) : Hit Γ (typedParts τ i x a) 21000 := by
  let P := andF (.mem 0 y.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  have u := added P Γ
  have t : Hit Γ (ex P) 0 := ⟨k,of_decide_eq_true rfl⟩
  have r := typeAtRow (w:=0) (E.map u) (h.shiftRaw u) t.opened.left.pf t.opened.right.pf
  refine ⟨pad (t.elim (p:=typedParts τ i x a) (e:=20024) ?_ (partsSize ..))
    (by decide),partsSize ..⟩
  rw [renParts]
  exact done r.right.pf

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTyped

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRank
section


/-! # Applying the support of a mixed set at its own upper level

Separation already placed every member in the upper level. Applying
the raw rank clause there gives one lower level for all members, as
required by the hierarchy equation for the set itself.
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

private theorem membersLow (levelAt : Pf Γ (level δ V) 0)
    (h : Pf Γ (spec M V H B D η e) 0) (u : Hit Γ (rank M δ r) 24) :
    Pf Γ (bounded M r) 96 := by
  let P := HF.Formula.mem 0 M.succ
  have j := added P Γ
  have v := carry j levelAt
  have g := carry j h
  rw [renLevel] at v
  rw [specMap] at g
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := inOfMem v (((atRow g 0).left.ap w).left.pf)
  have q := ((u.fresh.under P).ap w).ap l
  exact pad ((done q.pf).imp.all (Order.Compose.small (boundedDepth ..))) (by decide)

theorem mixedRank (k : Ground Γ) (reg : Pf Γ (regularF δ) 0)
    (levelAt : Pf Γ (level δ V) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (r : Pf Γ (raw M) d) : Pf Γ (inLevelF M δ) (max d (2^100)+512) := by
  have lev : Hit Γ (ex (level δ.succ 0)) 12 := by
    have z : depth (ex (level δ.succ 0)) ≤ 430 := by
      rw [depth_ex]
      have l := levelDepth δ.succ 0
      omega
    refine ⟨Goal.witness (P:=level δ.succ 0) V ?_ z,z⟩
    rw [renLevel]
    exact done levelAt
  have a := (Hit.mk r (Order.Compose.small (depthRaw ..))).ranksAt reg
  let P := andF (.mem 0 δ.succ) (rank M.succ δ.succ 0)
  let i := added P Γ
  have v := carry i levelAt
  have g := carry i h
  rw [renLevel] at v
  rw [specMap] at g
  have b := lowerOfBound a.opened.left.pf (membersLow (r:=0) v g a.opened.right)
  have l : Pf Γ (lowerBound M δ) (max (max (d+50) 0+1) 132+48) := by
    refine a.elim (e:=132) ?_ (Order.Compose.small (lowerDepth ..))
    rw [renLower]
    exact done b
  exact pad (fromLower k (ordOfReg (pad reg (by decide))) lev l) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOrigin
section




/-! Any fresh row has a source with the very indices at which it is read.
Comparing ordered quadruples first keeps the selector, member and
original guard fixed in the substitution. -/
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

private def grant (η p y a τ i x b : Fin n) :=
  andF (.mem η τ) (andF (hasF y τ i x a) (unionF a p b))

private theorem renGrant (σ : Fin n → Fin m) (η p y a τ i x b : Fin n) :
    rename σ (grant η p y a τ i x b) = grant (σ η) (σ p) (σ y) (σ a) (σ τ) (σ i) (σ x) (σ b) := by
  simp only [grant,Line.rename_and,rename,renHas]
  rfl

private theorem grantSize (η p y a τ i x b : Fin n) :
    depth (grant η p y a τ i x b) ≤ 430 := of_decide_eq_true rfl

private theorem atGrant (E : EqEnv Γ) (L : Row Γ w τ' i' x' b' j k')
    (R : Row Γ w τ i x b l h) (u : Pf Γ (grant η p y a τ' i' x' b') 192) :
    Pf Γ (grant η p y a τ i x b) 12000 := by
  obtain ⟨et,ei,ex',eb⟩ := L.compare R E
  let tail : Fin 4 → Fin n := Fin.cases η (three p y a)
  let src : Fin 8 → Fin n := Fin.cases τ' (Fin.cases i' (Fin.cases x' (Fin.cases b' tail)))
  let dst : Fin 8 → Fin n := Fin.cases τ (Fin.cases i (Fin.cases x (Fin.cases b tail)))
  have h : ∀ j, Pf Γ (.eq (src j) (dst j)) 2048 :=
    Fin.cases et (Fin.cases ei (Fin.cases ex' (Fin.cases eb
      (fun j => pad (E.refl (tail j)) (by decide)))))
  have z := grantSize (4 : Fin 8) 5 6 7 0 1 2 3
  have r := E.substitute _ (z.trans (by decide)) src dst h
  rw [renGrant,renGrant] at r
  exact pad (ap r u) (by omega)

/-- Inspecting the mixed condition at a second quadruple still recovers
the source at the actual firing coordinate, index, value and guard. -/
theorem Guard.atTrigger (E : EqEnv Γ) (u : Guard Γ B D η e w p y τ' i' x' a b' 144)
    (R : Pf Γ (rowF w τ i x b) 24) : Guard Γ B D η e w p y τ i x a b 12500 := by
  have z : Pf Γ (grant η p y a τ i x b) 12192 := by
    refine openRow (Q:=grant η p y a τ i x b) (e:=12096) u.target
      ((grantSize ..).trans (by decide)) ?_
    intro m Δ f v j k L
    rw [renGrant]
    have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f b)) 24 := carry v R
    refine openRow (Q:=grant (f η) (f p) (f y) (f a) (f τ) (f i) (f x) (f b))
      (e:=12000) r ((grantSize ..).trans (by decide)) ?_
    intro m' Δ' g v' j' k' r'
    rw [renGrant]
    have t := Force.comp v v'
    have h := u.map t
    exact atGrant (E.map t) (L.map v') r'
      (((done h.later).leftRight ((done h.source).leftRight (done h.united))) (grantSize ..))
  have h := Hit.mk z (grantSize ..)
  unfold grant at h
  exact ⟨pad u.selector (by decide),pad u.image (by decide),pad u.linked (by decide),
    pad h.left.pf (by decide),pad h.right.left.pf (by decide),pad h.right.right.pf (by decide),
    pad R (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOrigin

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginRead
section


/-! Resolve an active row in the first mix, where the old head is empty. -/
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

/-- Open a firing to its row and actual active guard. -/
theorem openFiring (h : Pf Γ (fires g M τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ w b, Pf Δ (.mem w (j M)) 24 → Pf Δ (rowF w (j τ) (j i) (j x) b) 24 →
      Pf Δ (tripleF (j g) (j τ) (j t) b) 24 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+144) := by
  let P := andF (hasF M.succ τ.succ i.succ x.succ 0) (tripleF g.succ τ.succ t.succ 0)
  let R := andF (.mem 0 M.succ.succ) (rowF 0 τ.succ.succ i.succ.succ x.succ.succ 1)
  have u : Hit Γ (ex P) 0 := ⟨h,Order.Compose.small (dep_fire ..)⟩
  have v : Hit (P :: Γ.map (rename Fin.succ)) (ex R) 24 := u.opened.left
  have a := added P Γ
  have r := added R (P :: Γ.map (rename Fin.succ))
  have z := use (Force.comp a r) 0 1 v.opened.left.pf v.opened.right.pf (carry r u.opened.right.pf)
  apply pad (d:=max 0 (max 24 d + 48)+48) _ (by omega)
  refine u.elim (e:=max 24 d+48) ?_ sz
  refine v.elim (e:=d) ?_
  rw [Line.rename_comp]
  exact done z

theorem firstRow (E : EqEnv Γ) (h : Pf Γ (spec M V H B D η e) 0)
    (o : Pf Γ (empty H) 0) (w₀ : Pf Γ (.mem w M) 24) (r : Pf Γ (rowF w τ i x b) 24)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y a, Guard Δ (j B) (j D) (j η) (j e) (j w) p y (j τ) (j i) (j x) a (j b) 12500 →
        Pf Δ (rename j Q) d) : Pf Γ Q (d+400) := by
  let P := fresh B D η e w
  have v : Hit Γ (.all (Force.N (.mem 0 H.succ))) 0 := ⟨o,of_decide_eq_true rfl⟩
  have no : Pf (.mem w H :: Γ) .bot 3 := ap (extra _ (v.atSlot w).pf)
    (get (d:=0) List.mem_cons_self)
  have new : Pf (P :: Γ) Q (d+339) := by
    refine withFresh (B:=B) (D:=D) (η:=η) (e:=e) (w:=w)
      (get List.mem_cons_self) sz ?_
    intro m Δ f v p y τ' i' x' a b' data
    have j := Force.comp (Joint.push Γ P) v
    exact use j p y a (data.atTrigger (E.map j) (carry j r))
  have u : Hit Γ (orF (.mem w H) P) (max 26 24+25) := read h w₀
  exact pad (Graph.casesOr u sz (Greatest.Permutation.Switch.fromFalse no sz) new)
    (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowBase
section



/-! # A common refinement refines the union of two guards

Every firing of the union uses an old row. The firing passes to the
common refinement along the corresponding original step. Uniqueness
is an assertion about the common refinement alone.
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

theorem covered (h : Pf Γ (unionF x y z) 0) : Pf Γ (cover x y z) 256 := by
  have u := (Hit.mk h (of_decide_eq_true rfl)).fresh.left
  exact pad ((done u.pf).all (of_decide_eq_true rfl)) (by decide)

theorem joined (cv : Pf Γ (cover x y z) 256)
    (l : Pf Γ (sub x z) 123) (r : Pf Γ (sub y z) 123) :
    Pf Γ (unionF x y z) 300 := by
  let P := orF (.mem 0 x.succ) (.mem 0 y.succ)
  let A := HF.Formula.mem 0 x.succ
  let B := HF.Formula.mem 0 y.succ
  have u := (Hit.mk cv (of_decide_eq_true rfl)).fresh
  have i := ((Hit.mk l (of_decide_eq_true rfl)).fresh.under P).under A
  have j := ((Hit.mk r (of_decide_eq_true rfl)).fresh.under P).under B
  have k : Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have a := Decide.Graph.casesOr k (R:=.mem 0 z.succ) (of_decide_eq_true rfl)
    (i.ap (get (d:=0) List.mem_cons_self)).pf (j.ap (get (d:=0) List.mem_cons_self)).pf
  exact pad (((done u.pf).leftRight (done a).imp).all (of_decide_eq_true rfl)) (by decide)

private theorem sendsOf (h : Pf Γ (consistentF g v x t r) 80) :
    Sends Γ g t r x v H := by
  intro m Δ f j i u k
  have l := carry j h
  rw [renCons] at l
  exact pad (retain l k) (by decide)

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

private theorem keep (h : Pf Γ (consistentF g v x t r) 80)
    (z₀ : Sends Γ g t r z v (H+136)) :
    Pf Γ (consistentF g v z t r) (2^169) := by
  have j := (Hit.mk h (small (dep_con ..))).fresh.fresh
  let P := Q5Bounds.Choice.SetForcing.Term.fireF g.succ.succ z.succ.succ t.succ.succ r.succ.succ 1 0
  have u := z₀ (Force.comp (Force.comp (up Γ) (up _)) (push _ P))
    1 0 (get List.mem_cons_self)
  exact pad (((done j.left.pf).leftRight (done u).imp).all.all
    (small (dep_con g v z t r))) (by decide)

theorem below (cv : Pf Γ (cover x y z) 256) (iz : Pf Γ (inLevelF z s) 0)
    (l : Pf Γ (stepF g s v x) 0) (r : Pf Γ (stepF g s v y) 0) :
    Pf Γ (stepF g s v z) (2^170) := by
  apply pad (d:=2^169+86) _ (by decide)
  refine build (d:=2^169) (pad (unpack l).left.pf (by decide)) (pad iz (by decide))
    (pad (unpack l).right.right.left.pf (by decide)) ?_
  intro m Δ f j t u lt coord act
  have a := evalAt (stepCarry j l) lt coord act
  have b := evalAt (stepCarry j r) lt coord act
  exact keep a (Sends.union (x:=f x) (y:=f y) (carry j cv) (sendsOf a) (sendsOf b))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowBase
