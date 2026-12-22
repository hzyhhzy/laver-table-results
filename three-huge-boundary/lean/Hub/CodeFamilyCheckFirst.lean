import Hub.CodeNumericCheck
import Hub.CodeComposeCut
import Hub.CodeDecideChecks
import Hub.CodeChainActive
import Hub.CodeOwnerNames
import Hub.CodeUnionQuotient
import Hub.CodeGroundUniversal
import Hub.CodeSetOrderPairs
import Hub.CodeForceCongruence

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckFirst
section



/-! # Each member of the family is explained by the separated graph

Open the two filters in order. The tag filter gives a member of S
and the value filter gives a number checked by that member. Both
witnesses may now be reused in the first rule of the check graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp checkAt)
open Order.Compose (Hit Goal done)
open CheckSeparation
open private Line.rename_and from Hub.ClassCost
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L W S G M U x y p : Fin n}

/-- Inserting a bounded check in the separated graph, under extensions. -/
def Lookup (Γ : List (HF.Formula n)) (G W L : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (.mem x (f W)) 512 → Pf Δ (.mem y (f L)) 512 → Pf Δ (checkAt y x) 512 →
      Pf Δ (entry (f G) x y) (2^221)

theorem Lookup.map (insert : Lookup Γ G W L) (i : Force.extend f Γ Δ) :
    Lookup Δ (f G) (f W) (f L) := fun j => insert (comp i j)

private theorem reasonSmall (G W p : Fin n) : depth (Graph.reason G W p) ≤ 430 := by
  have h := depth_rename (SetArithmetic.three G W p) (Graph.reason 0 1 2)
  rw [Graph.reasonMap] at h
  exact h.le.trans (by decide +kernel)

private theorem reasonFromValue (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (m : Pf Γ (.mem y S) 24) (t : Pf Γ (Graph.tag y p) 24) :
    Pf Γ (Graph.reason G W p) (2^221+120) := by
  let P := andF (HF.Formula.mem 0 W.succ) (checkAt y.succ 0)
  have u : Hit Γ (ex P) 51 := ⟨takeTest values m,(valueDepth W y).le.trans (by decide)⟩
  have i := Order.added P Γ
  have ent := insert i 0 y.succ (pad u.opened.left.pf (by decide))
    (pad (carry i (takeBound values m)) (by decide)) (pad u.opened.right.pf (by decide))
  have a := carry i t
  rw [Graph.tagMap] at a
  have r := Graph.reasonIntro (a:=W.succ) u.opened.left.pf ent a
  apply pad (d:=max 51 (max 24 (max (2^221) 24+36)+36)+48) _ (by decide)
  refine u.elim (e:=max 24 (max (2^221) 24+36)+36) ?_ (reasonSmall ..)
  rw [Graph.reasonMap]
  exact done r

theorem reasonFromTag (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (tags : Pf Γ (describe .tags L S S U) 0) (m : Pf Γ (.mem p U) 0) :
    Pf Γ (Graph.reason G W p) (2^221+168) := by
  let P := andF (HF.Formula.mem 0 S.succ) (Graph.tag 0 p.succ)
  have u : Hit Γ (ex P) 51 := ⟨takeTest tags m,(taggedDepth S p).le.trans (by decide)⟩
  have i := Order.added P Γ
  have r := reasonFromValue (y:=0) (p:=p.succ) (insert.map i) (carryDescription i values)
    u.opened.left.pf u.opened.right.pf
  apply pad (d:=max 51 (2^221+120)+48) _ (by decide)
  refine u.elim (e:=2^221+120) ?_ (reasonSmall ..)
  rw [Graph.reasonMap]
  exact done r

theorem familyFirst (insert : Lookup Γ G W L)
    (values : Pf Γ (describe .values L W W S) 0)
    (tags : Pf Γ (describe .tags L S S U) 0) :
    Goal Γ (Graph.firstRow G W U) (2^221+174) := by
  have i := Order.added (.mem 0 U.succ) Γ
  have r := reasonFromTag (p:=0) (insert.map i) (carryDescription i values)
    (carryDescription i tags) (get List.mem_cons_self)
  exact (done r).imp.all

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckFirst

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorSecond
section


/-! # The second rule for an extended check row

Each old input retains its previous value and the inclusion of all its
tags. The one new input uses a separate proof that its value contributes
all tags to the enlarged output.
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

variable {q u v : Fin n}
open private sameWitness from Hub.CodeNumericCheck

def provided (h b z : Fin n) := ex (andF (entry h.succ b.succ 0) (contributes 0 z.succ))

theorem providedMap (f : Fin n → Fin m) (h b z : Fin n) :
    rename f (provided h b z) = provided (f h) (f b) (f z) := rfl

theorem providedSmall (h b z : Fin n) : depth (provided h b z) ≤ 430 := by
  have l := entDepth h.succ b.succ 0
  have r := contributesDepth 0 z.succ
  rw [provided,depth_ex,depth_and]
  omega

theorem providedIntro (v : Pf Γ (entry h b y) d) (w : Pf Γ (contributes y z) e) :
    Pf Γ (provided h b z) (max d e+36) := by
  have u : Goal Γ (provided h b z) (max d e+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,contributesMap]
    exact (done v).leftRight (done w)
  exact u (providedSmall ..)

private theorem includeContributions (ay : Pf Γ (adjoin y p z) d)
    (w : Hit Γ (contributes u y) e) : Goal Γ (contributes u z) (max d e+40) := by
  have i := Order.added (tag u.succ 0) Γ
  have r := oldMember (t:=0) (mapAdjoin i ay) w.fresh.start.pf
  exact Goal.raise (done r).imp.all (by omega)

private theorem includeProvided (ay : Pf Γ (adjoin y p z) d)
    (r : Hit Γ (provided h b y) e) : Pf Γ (provided h b z) (max d e+160) := by
  have v : Goal Γ (provided h b z) (max d e+160) := by
    apply Goal.raise (sameWitness (e:=max d 24+64) r ?_) (by omega)
    intro Δ i l
    have t' := includeContributions (u:=0) (mapAdjoin i ay) l.right
    exact Goal.raise ((done l.left.pf).leftRight t') (by omega)
  exact v (providedSmall ..)

private theorem replaceInput (E : Order.EqEnv Γ)
    (eq : Pf Γ (.eq b x) 0) (v : Pf Γ (entry h x y) d) : Pf Γ (entry h b y) (d+512) := by
  have k : ∀ i, Pf Γ (.eq (three h x y i) (three h b y i)) 5 :=
    Fin.cases (pad (E.refl h) (by decide)) (Fin.cases (E.symm eq)
      (Fin.cases (pad (E.refl y) (by decide)) (fun i => i.elim0)))
  have s := E.substitute (entry (0 : Fin 3) 1 2) (by decide +kernel) (three h x y) (three h b y) k
  rw [entryEq,entryEq] at s
  have w : Pf Γ ((entry h x y).imp (entry h b y)) 500 := pad s (by decide +kernel)
  exact pad (ap w v) (by omega)

private theorem secondCase (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (ay : Pf Γ (adjoin y p z) d) (con : Pf Γ (contributes y z) d)
    (m : Pf Γ (.mem b a) 0) : Pf Γ (provided h b z) (d+760) := by
  have split := (atAdjoin ax b).left.ap m
  have l : Pf (.mem b x :: Γ) (provided h b z) (d+200) := by
    have w : Hit Γ ((HF.Formula.mem b x).imp (provided h b y)) (d+26) :=
      (Hit.mk o (rowsDepth ..)).right.atSlot b
    exact pad (includeProvided (Order.extra _ ay) w.start) (by omega)
  have r : Pf (.eq b x :: Γ) (provided h b z) (d+640) := by
    let k := HF.Formula.eq b x
    have w := replaceInput (b:=b) (E.push k) (get List.mem_cons_self) (Order.extra k ent)
    exact pad (providedIntro w (Order.extra k con)) (by omega)
  exact pad (casesOr split (providedSmall ..) l r) (by omega)

theorem successorSecond (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (ay : Pf Γ (adjoin y p z) d) (con : Pf Γ (contributes y z) d) :
    Goal Γ (secondRow h a z) (d+766) := by
  have j := Order.added (.mem 0 a.succ) Γ
  have l := carry j o
  have r := carry j ent
  have w := carry j con
  rw [rowsMap] at l
  rw [entryEq] at r
  rw [contributesMap] at w
  have u := secondCase (b:=0) (E.map j) l r (mapAdjoin j ax) (mapAdjoin j ay) w
    (get List.mem_cons_self)
  exact (done u).imp.all

theorem growRows (E : Order.EqEnv Γ) (o : Pf Γ (rows h x y) d)
    (ent : Pf Γ (entry h x y) d) (ax : Pf Γ (adjoin x x a) d)
    (tp : Pf Γ (tag y p) d) (ay : Pf Γ (adjoin y p z) d)
    (con : Pf Γ (contributes y z) d) : Pf Γ (rows h a z) (d+790) := by
  exact pad ((successorFirst E o ent ax tp ay).leftRight
    (successorSecond E o ent ax ay con) (rowsDepth ..)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorSecond

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
section


/-! # Descending from a name to the first component of an entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.NameChild
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
variable {n m d e r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w : Fin n}

private theorem existsLevel (i : Pf Γ (inLevelF x t) e) :
    Hit Γ (ex (level t.succ 0)) (max e 36+48) := by
  have h := Hit.mk i (small (dep_in ..))
  have size : depth (ex (level t.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have a := levelDepth t.succ 0
    omega
  refine ⟨h.elim (e:=36) ?_ size,size⟩
  rw [Line.rename_ex,renLevel]
  apply Goal.witness (P:=level t.succ.succ 0) 0
  rw [renLevel]
  exact done h.opened.left.pf

/-- A parent in the level supplies the level computation needed for monotonicity. -/
theorem down (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF x t) e) (j : Pf Γ (.mem y x) r) :
    Pf Γ (inLevelF y t) (max (max d e) (max r (2^100)) + 1200) := by
  let P := andF (.mem 0 t.succ) (bounded x.succ 0)
  have low := Hit.mk (lowerOfIn (k.uniformAt o) i) (small (lowerDepth ..))
  have f := added P Γ
  have v := low.opened.right.atSlot y.succ
  rw [rename,renIn] at v
  have member : Pf (P :: Γ.map (rename Fin.succ)) (.mem y.succ x.succ) r :=
    Force.carry f j
  have ord := Force.carry f o
  rw [renOrd] at ord
  have inside := mono (k.next P) ord ((existsLevel i).shiftExists f)
    low.opened.left.pf (v.ap member).pf
  apply pad (d:=max (max (max (2^100+2) d+1) e+128)
      (max (max d e) (max r (2^100)) + 1120)+48) _ (by omega)
  refine low.elim (e:=max (max d e) (max r (2^100)) + 1120) ?_ (small (dep_in ..))
  rw [renIn]
  exact (done inside).raise (by omega)

private theorem first (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF z t) e) (h : Hit Γ (ordered y a z) 24) :
    Pf Γ (inLevelF y t) (max (max d e) (2^100)+2500) := by
  let P := andF (doubleton y.succ.succ y.succ.succ 1)
    (andF (doubleton y.succ.succ a.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := Force.comp (added (ex P) Γ) (added P _)
  have k' := k.map f
  have ord := Force.carry f o
  rw [renOrd] at ord
  have parts := hit.opened.opened
  have outer := k'.equality.leftMem parts.right.right.pf
  have inner := k'.equality.leftMem (pad parts.left.pf (by decide))
  have a := down k' ord (Rank.carryIn f i) outer
  have b := down k' ord a inner
  apply pad (d:=max 24 (max (max d e) (2^100)+2448)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+2448) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (max (max d e) (2^100)+2400)+48) _ (by omega)
  refine hit.opened.elim (e:=max (max d e) (2^100)+2400) ?_
  rw [renIn]
  exact (done b).raise (by omega)

theorem entryRank (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF x t) e) (j : Pf Γ (entry x y c) r) :
    Pf Γ (inLevelF y t) (max (max d e) (max r (2^100)) + 3800) := by
  let P := andF (ordered y.succ c.succ 0) (.mem 0 x.succ)
  have hit : Hit Γ (ex P) r := ⟨j,of_decide_eq_true rfl⟩
  have f := added P Γ
  have ord := Force.carry f o
  rw [renOrd] at ord
  have step := down (k.next P) ord (Rank.carryIn f i) hit.opened.right.pf
  have out := first (k.next P) ord step hit.opened.left
  apply pad (d:=max r (max (max d e) (2^100)+3700)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+3700) ?_ (small (dep_in ..))
  rw [renIn]
  exact (done out).raise (by omega)

end Q5Bounds.Frontend.SetProof.Decide.NameChild
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels
section




/-! # Three intermediate levels below the regular stage

Use the actual level L at κ to obtain a bound b in κ for the members
of y in L. The limit clause of regularity gives b ∈ r ∈ s ∈ h ∈ κ.
Each intermediate level exists by restricting the given computation,
and its index is an ordinal by downward closure. The bound b places
both y and an empty set in the level at r. Pairing raises the bound
twice, so the tag belongs to the level at h. The old members of y
are there as well. Thus h bounds every member after adjoining the tag.

The argument uses neither a name domain nor a condition. The level
witness is a separate hypothesis from regularity. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

structure Frame (Γ : List (HF.Formula n)) (κ L : Fin n) : Prop where
  ground : Ground Γ
  reg : Pf Γ (regularF κ) 24
  lev : Pf Γ (level κ L) 24

theorem Frame.map (a : Frame Γ κ L) (i : Force.extend f Γ Δ) :
    Frame Δ (f κ) (f L) := by
  have r := carry i a.reg
  have l := carry i a.lev
  rw [renReg] at r
  rw [renLevel] at l
  exact ⟨a.ground.map i,r,l⟩

theorem Frame.below (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24) : Rank.Layer Γ b := by
  have o := ordinalDown (ordOfReg a.reg) i
  have l := levelBelow a.lev i
  have s := levelDepth b.succ 0
  exact ⟨a.ground,pad o (by decide),pad l (by decide),by rw [depth_ex]; omega⟩

theorem Frame.limit (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24) :
    Hit Γ (ex (andF (.mem b.succ 0) (.mem 0 κ.succ))) 99 := by
  have r := Hit.mk a.reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 κ.succ)
      (ex (andF (.mem 1 0) (.mem 0 κ.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot b).ap i

theorem Frame.values (a : Frame Γ κ L) : Hit Γ (levelLaw κ L) (2^100+6) :=
  (a.ground.uniformAt (ordOfReg a.reg)).values a.lev

theorem Frame.bound (a : Frame Γ κ L) (i : Pf Γ (.mem y L) 24) :
    Hit Γ (lowerBound y κ) (2^100+57) :=
  (a.values.character y).left.ap i

theorem Frame.into (a : Frame Γ κ L) (i : Pf Γ (.mem b κ) 24)
    (j : Pf Γ (bounded y b) d) : Pf Γ (.mem y L) (max d (2^100)+128) := by
  have m := (a.values.character y).right.ap (lowerOfBound i j)
  exact pad m.pf (by omega)

open private renameId from Hub.CodeSetBlock

theorem Frame.room {k : Nat} (a : Frame Γ κ L) (steps : Rank.Steps Γ b r k)
    (i : Pf Γ (.mem r κ) 24) (z : Fin n) (l : Nat)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Frame Δ (f κ) (f L) → ∀ h, Rank.Steps Δ (f b) h (k+l) →
      Pf Δ (.mem h (f κ)) 24 → Pf Δ (.mem (f z) (f L)) (2^120)) :
    Pf Γ (.mem z L) (2^120+48*l) := by
  induction l generalizing n k with
  | zero =>
    have self : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact body self a r steps i
  | succ l ih =>
    let P := andF (.mem r.succ 0) (.mem 0 κ.succ)
    have u := a.limit i
    have f := added P Γ
    have top := a.map f
    have st := (steps.map f).next u.opened.left.pf (top.below u.opened.right.pf)
    apply pad (d:=max 99 (2^120+48*l)+48) _ (by omega)
    refine u.elim (e:=2^120+48*l) ?_ (of_decide_eq_true rfl)
    apply done
    apply ih (n:=n+1) (k:=k+1) (z:=z.succ) top st u.opened.right.pf
    intro m Δ g j t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact body (f:=g ∘ Fin.succ) (comp f j) t' r b p

theorem emptyBound (h : Pf Γ (empty y) 24) (b : Fin n) : Pf Γ (bounded y b) 48 := by
  let p := HF.Formula.mem 0 y.succ
  have a : Hit Γ (.all (N p)) 24 := ⟨h,of_decide_eq_true rfl⟩
  let q := inLevelF (0 : Fin (n+1)) b.succ
  have bad : Pf (p :: Γ.map (rename Fin.succ)) .bot 27 := a.fresh.start.pf
  have out : Pf (p :: Γ.map (rename Fin.succ)) q 37 := by
    apply (extra (N q) bad).impI.classical.enlarge _ le_rfl
    have low : depth q ≤ 430 := small (dep_in ..)
    simp only [price,depth,K]; omega
  exact pad ((done out).imp.all (small (boundedDepth ..))) (by decide)

theorem Frame.emptyMember (a : Frame Γ κ L) (e : Pf Γ (empty y) 24) :
    Pf Γ (.mem y L) (2^100+176) := by
  have r := Hit.mk a.reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (ex (.mem 0 κ.succ)) 72 := r.right.left
  have i := added (.mem 0 κ.succ) Γ
  have h := (a.map i).into (pad p.opened.pf (by decide))
    (emptyBound (y:=y.succ) (carry i e) 0)
  refine p.elim (p:=HF.Formula.mem y L) (e:=2^100+128) ?_ (of_decide_eq_true rfl)
  exact done h

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckRankTag
section




/-! # The ordered tag and the adjunction inside an intermediate level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

theorem tagAt (lo : Rank.Layer Γ r) (md : Rank.Layer Γ s) (hi : Rank.Layer Γ h)
    (f : Pf Γ (.mem b r) 24) (g : Pf Γ (.mem r s) 24) (j : Pf Γ (.mem s h) 24)
    (low : Pf Γ (bounded y b) 24) (p : Pf Γ (Graph.tag y t) 24) :
    Pf Γ (inLevelF y r) (2^100+256) ∧ Pf Γ (inLevelF t h) (2^100+1704) := by
  let P := andF (empty (0 : Fin (n+1))) (ordered y.succ 0 t.succ)
  have tag : Hit Γ (ex P) 24 := ⟨p,of_decide_eq_true rfl⟩
  have v : Pf Γ (inLevelF y r) (2^100+256) :=
    fromLower lo.ground lo.ordinal lo.existsLevel (lowerOfBound f low)
  have i := added P Γ
  have e := emptyBound tag.opened.left.pf b.succ
  have u := lo.map i
  have z : Pf (P :: Γ.map (rename Fin.succ)) (inLevelF 0 r.succ) (2^100+256) :=
    fromLower u.ground u.ordinal u.existsLevel (lowerOfBound (carry i f) e)
  have a := Rank.pairRank u (md.map i) (hi.map i) (carry i g) (carry i j)
    (tag.opened.right.pad (by decide)) (Rank.carryIn i v) z
  refine ⟨v,?_⟩
  refine tag.elim (e:=2^100+1656) ?_ (small (dep_in ..))
  rw [renIn]
  exact done a

theorem move (E : EqEnv Γ) (p : Pf Γ (inLevelF t h) d) :
    Pf (HF.Formula.eq x t :: Γ) (inLevelF x h) (max d 6000+1) := by
  let A := HF.Formula.eq x t
  have k := E.push A
  have q : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have b : ∀ i, Pf (A :: Γ) (.eq (two t h i) (two x h i)) 5 :=
    Fin.cases (k.symm q) (Fin.cases (pad (k.refl h) (by decide)) (fun i => i.elim0))
  have r := small (dep_in (0 : Fin 2) 1)
  have u := k.substitute (inLevelF (0 : Fin 2) 1) (r.trans (by decide))
    (two t h) (two x h) b
  rw [renIn,renIn] at u
  exact pad (ap u (extra A p)) (by omega)

theorem adjoinBound (hi : Rank.Layer Γ h) (p : Pf Γ (inLevelF t h) d)
    (u : Pf Γ (inLevelF y h) e) (j : Pf Γ (Graph.adjoin y t z) 24) :
    Pf Γ (bounded z h) (max (max d e) (2^100)+1300) := by
  let a := HF.Formula.mem 0 z.succ
  have i := added a Γ
  have hi' := hi.map i
  have q := Graph.mapAdjoin i j
  have m : Pf (a :: Γ.map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have split := (Graph.atAdjoin q 0).left.ap m
  let l := HF.Formula.mem 0 y.succ
  have s := NameChild.down (hi'.ground.push l) (extra l hi'.ordinal)
    (extra l (Rank.carryIn i u)) (y:=0) (get (d:=0) List.mem_cons_self)
  have v := move (x:=0) hi'.ground.equality (Rank.carryIn i p)
  have k := Graph.casesOr split (small (dep_in ..)) s v
  exact pad ((done k).imp.all (small (boundedDepth ..))) (by omega)

/-- In the family construction the tag itself is collected. In the
    successor construction it is adjoined to the old name. -/
def Target (Γ : List (HF.Formula n)) (y t z : Fin n) : Prop :=
  z = t ∨ Pf Γ (Graph.adjoin y t z) 24

theorem Target.map (q : Target Γ y t z) (i : Force.extend f Γ Δ) :
    Target Δ (f y) (f t) (f z) :=
  q.imp (congrArg f) (Graph.mapAdjoin i)

theorem finish (a : Frame Γ κ L) (steps : Rank.Steps Γ b h 3)
    (i : Pf Γ (.mem h κ) 24) (low : Pf Γ (bounded y b) 24)
    (p : Pf Γ (Graph.tag y t) 24) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (2^120) := by
  cases steps with
  | next two j hi =>
    cases two with
    | next one g md =>
      cases one with
      | next zero f lo =>
        cases zero
        obtain ⟨u,v⟩ := tagAt lo md hi f g j low p
        rcases q with rfl | aj
        · have l := liftBound (ordOfReg a.reg) i (lowerOfIn hi.unif v)
          exact pad (ap (a.values.character _).right.pf l) (by decide)
        · have s := mono md.ground md.ordinal md.existsLevel g u
          have r := mono hi.ground hi.ordinal hi.existsLevel j s
          exact pad (a.into i (adjoinBound hi v r aj)) (by decide)

theorem Frame.close (a : Frame Γ κ L) (mem : Pf Γ (.mem y L) 24)
    (p : Pf Γ (Graph.tag y t) 24) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (2^120+192) := by
  let P := andF (.mem 0 κ.succ) (bounded y.succ 0)
  have hit := a.bound mem
  have i := added P Γ
  apply pad (d:=max (2^100+57) (2^120+48*3)+48) _ (by decide)
  refine hit.elim (p:=HF.Formula.mem z L) (e:=2^120+48*3) ?_ (of_decide_eq_true rfl)
  apply done
  apply (a.map i).room Rank.Steps.nil hit.opened.left.pf z.succ 3
  intro m Δ f j k r steps h
  have b := carry j hit.opened.right.pf
  rw [renBounded] at b
  have c := carry (comp i j) p
  rw [Graph.tagMap] at c
  exact finish k steps h b c (q.map (comp i j))

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckRankTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckSecond
section





/-! # Every member of W supplies a value and all its tags

Coverage supplies a bounded check y of x. Insert that check into the
graph and the value filter. For each tag of y, the three intermediate
levels place the tag in L, so it belongs to the tag filter as well.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp checkAt)
open Order.Compose (Hit Goal done)
open CheckSeparation
open private Line.rename_and from Hub.ClassCost
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L W S G M U x y p : Fin n}

theorem filterValue (values : Pf Γ (describe .values L W W S) 0)
    (xw : Pf Γ (.mem x W) 0) (yl : Pf Γ (.mem y L) 24) (ck : Pf Γ (checkAt y x) 24) :
    Pf Γ (.mem y S) 85 := by
  have c : Goal Γ (childAt y W) (max 0 24+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renCheck]
    exact (done xw).leftRight (done ck)
  exact CheckSeparation.put values yl (c ((valueDepth W y).le.trans (by decide)))

theorem filterTag (lo : CheckRank.Frame Γ κ L) (tags : Pf Γ (describe .tags L S S U) 0)
    (yl : Pf Γ (.mem y L) 24) (ys : Pf Γ (.mem y S) 85)
    (t : Pf Γ (Graph.tag y p) 24) : Pf Γ (.mem p U) (2^120+217) := by
  have c : Goal Γ (tagged S p) (max 85 24+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,Graph.tagMap]
    exact (done ys).leftRight (done t)
  have b := lo.close (z:=p) yl t (Or.inl rfl)
  exact pad (CheckSeparation.put tags b (c ((taggedDepth S p).le.trans (by decide)))) (by decide)

theorem allTags (lo : CheckRank.Frame Γ κ L) (tags : Pf Γ (describe .tags L S S U) 0)
    (yl : Pf Γ (.mem y L) 24) (ys : Pf Γ (.mem y S) 85) :
    Pf Γ (Graph.contributes y U) (2^120+223) := by
  have i := Order.added (Graph.tag y.succ 0) Γ
  have a := filterTag (y:=y.succ) (p:=0) (lo.map i) (carryDescription i tags)
    (carry i yl) (carry i ys) (get List.mem_cons_self)
  exact (done a).imp.all ((Graph.contributesDepth ..).trans (by decide))

private theorem supply (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (xw : Pf Γ (.mem x W) 0) (yl : Pf Γ (.mem y L) 24) (ck : Pf Γ (checkAt y x) 24) :
    Pf Γ (Graph.provided G x U) (2^221+36) := by
  have ys := filterValue values xw yl ck
  have u := allTags lo tags yl ys
  have i : Force.extend id Γ Γ := Atoms.EqLogic.keep (fun _ h => h)
  have ent := insert i x y (pad xw (by decide)) (pad yl (by decide)) (pad ck (by decide))
  exact pad (Graph.providedIntro ent u) (by decide)

theorem provideFromCoverage (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (xw : Pf Γ (.mem x W) 0) : Pf Γ (Graph.provided G x U) (2^243+2^225+128) := by
  have num := ap (testNumber nums x).1 xw
  have a := checkInLevel (applyCoverage cov (pad num (by decide)))
  let P := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  have r : Hit Γ (ex P) (2^243+2^225+51) := by
    refine ⟨pad a (by decide),?_⟩
    simp only [P,depth_ex,depth_and,depth,checkHeight]
    decide
  have i := Order.added P Γ
  have b := supply (x:=x.succ) (y:=0) (insert.map i) (lo.map i)
    (carryDescription i values) (carryDescription i tags) (carry i xw)
    r.opened.left.pf r.opened.right.pf
  apply pad (d:=max (2^243+2^225+51) (2^221+36)+48) _ (by decide)
  refine r.elim (e:=2^221+36) ?_ (Graph.providedSmall ..)
  rw [Graph.providedMap]
  exact done b

theorem familySecond (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0) :
    Goal Γ (Graph.secondRow G W U) (2^243+2^225+134) := by
  have i := Order.added (.mem 0 W.succ) Γ
  have v := carry i cov
  rw [renCovered] at v
  have r := provideFromCoverage (x:=0) (insert.map i) (lo.map i)
    (carryNumbers i nums) v (carryDescription i values) (carryDescription i tags)
    (get List.mem_cons_self)
  exact (done r).imp.all

theorem familyRows (insert : Lookup Γ G W L) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0) :
    Pf Γ (Graph.rows G W U) (2^243+2^225+158) := by
  have l := familyFirst insert values tags
  have r := familySecond insert lo nums cov values tags
  exact pad (l.leftRight r (Graph.rowsDepth ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckSecond

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueBase
section


/-! # Uniqueness of check names by ordinary membership induction

Induct on the ground set a. The predicate compares every pair of checks
of a, allowing distinct graphs as witnesses. For each member of the first
check, its row gives a child b of a and a check of b. The second graph
has a check of this same b. The induction hypothesis identifies the
two, so this tagged member belongs to the second check. Reversing the
argument and using ground extensionality identifies the outputs.

The local step can open witnesses in arbitrary extensions. Its recursive
calls only compare checks at strict members of the original set. A
specialization of the induction hypothesis costs at most 1024. A local
step of height 2^243 leaves room for the quantifier introductions and
specializations below the 2^245 budget of Decide.Unique. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

def Earlier (Γ : List (HF.Formula n)) (a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b y z, Pf Δ (.mem b (f a)) 512 → Pf Δ (checkAt y b) 512 →
      Pf Δ (checkAt z b) 512 → Pf Δ (.eq y z) 1024

theorem Earlier.map (h : Earlier Γ a) (i : Force.extend f Γ Δ) : Earlier Δ (f a) :=
  fun j => h (comp i j)

def Step (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a y z, Earlier Δ a → Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) (2^243)

def Small (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a y z, Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) (2^244)

theorem Small.map (h : Small Γ) (i : Force.extend f Γ Δ) : Small Δ :=
  fun j => h (comp i j)

theorem Small.unique (h : Small Γ) : Unique Γ := by
  intro m Δ f i a y z b c
  exact pad (h i a y z b c) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueInduction
section




/-! # Ordinary membership induction comparing two arbitrary check graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

open Line.Ground (inductionF progressiveF beforeF)
open private Line.rename_comp from Hub.ClassCost

def same (a y z : Fin n) : HF.Formula n :=
  (checkAt y a).imp ((checkAt z a).imp (.eq y z))

def against (a y : Fin n) : HF.Formula n := .all (same a.succ y.succ 0)

def claim (a : Fin n) : HF.Formula n := .all (against a.succ 0)

def earlier (a : Fin n) : HF.Formula n := .all (.imp (.mem 0 a.succ) (claim 0))

def stage (n : Nat) : HF.Formula n := .all (.imp (earlier 0) (claim 0))

def predicate : HF.Formula 1 := claim 0

def ax : HF.Formula 0 := inductionF predicate

theorem renSame (f : Fin n → Fin m) (a y z : Fin n) :
    rename f (same a y z) = same (f a) (f y) (f z) := by
  rw [same,rename,renCheck,rename,renCheck]; rfl

theorem renAgainst (f : Fin n → Fin m) (a y : Fin n) :
    rename f (against a y) = against (f a) (f y) := by
  rw [against,rename,renSame]; rfl

theorem renClaim (f : Fin n → Fin m) (a : Fin n) :
    rename f (claim a) = claim (f a) := by
  rw [claim,rename,renAgainst]; rfl

theorem renEarlier (f : Fin n → Fin m) (a : Fin n) :
    rename f (earlier a) = earlier (f a) := by
  rw [earlier,rename,rename,renClaim]; rfl

theorem sameDepth (a y z : Fin n) : depth (same a y z) ≤ 432 := by
  have u := checkDepth y a
  have v := checkDepth z a
  simp only [same,depth]
  omega

theorem againstDepth (a y : Fin n) : depth (against a y) ≤ 433 :=
  Nat.add_le_add_right (sameDepth a.succ y.succ 0) 1

theorem claimDepth (a : Fin n) : depth (claim a) ≤ 434 :=
  Nat.add_le_add_right (againstDepth a.succ 0) 1

private theorem room {P : HF.Formula n} (h : depth P ≤ 500) : price P ≤ K := by
  unfold price K
  omega

variable {Ω : List (HF.Formula 1)}

/-- Both premises are closed sentences. The induction predicate needs only
    its subject slot. Extensionality applies to the two graph outputs. -/
def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput ax :: closedAtInput (PureZFCore.sentence .extensionality) :: Ω

theorem insert (h : Background Ω) : Background (augment Ω) := by
  have s := h.consClosed GroundMatrix.Equality.extensionality (by decide) (by decide)
  exact s.consClosed (Foundation.ordinary predicate (by decide)
    ((claimDepth 0).trans (by decide))) le_rfl le_rfl

theorem useClaim (c : Pf Γ (claim a) d)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf Γ (.eq y z) (max d 512+6) := by
  have i := (c.allE y).enlarge (max_le le_rfl (room ((claimDepth a).trans (by decide)))) le_rfl
  rw [renAgainst] at i
  change Pf Γ (against a y) (d+2) at i
  have j := (i.allE z).enlarge (max_le le_rfl (room ((againstDepth a y).trans (by decide)))) le_rfl
  rw [renSame] at j
  change Pf Γ (same a y z) (d+4) at j
  exact pad (ap (ap j u) v) (by omega)

theorem useEarlier (h : Pf Γ (earlier a) 512) : Earlier Γ a := by
  intro m Δ f i b y z mem u v
  have t := carry i h
  rw [renEarlier] at t
  have s := claimDepth (0 : Fin (m+1))
  have p := (t.allE b).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at p
  exact pad (useClaim (ap p mem) u v) (by decide)

theorem progress (s : Step Γ) : Pf Γ (stage n) (2^243+18) := by
  let D := earlier (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let Q := checkAt 0 (2 : Fin (n+3)) :: checkAt 1 2 :: R.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (List.mem_map_of_mem h)
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R Q := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have old : Earlier D 0 := useEarlier (get List.mem_cons_self)
  have h : Pf Q (.eq 1 0) (2^243) := s (comp i (comp j k)) 2 1 0
    (old.map (comp j k)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have g : Pf D (claim 0) (2^243+12) := by
    apply h.impI.impI.allI.allI.enlarge _ le_rfl
    have l := checkDepth (1 : Fin (n+3)) 2
    have r := checkDepth (0 : Fin (n+3)) 2
    simp only [price,depth,K]
    omega
  apply g.impI.allI.enlarge _ le_rfl
  have l := claimDepth (0 : Fin (n+1))
  have r := claimDepth (0 : Fin (n+2))
  simp only [price,earlier,depth,K]
  omega

theorem run (s : Step Γ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (.all (claim 0)) (2^243+19) := by
  have h : Pf Γ (rename Fin.elim0 (inductionF predicate)) 0 := get law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have i : Pf Γ ((stage n).imp (.all (claim 0))) 0 := h
  exact ap i (progress s)

theorem ofStep (s : Step Γ) (law : Order.closed n ax ∈ Γ) : Small Γ := by
  have h := run s law
  intro m Δ f i a y z u v
  have g := carry i h
  rw [rename,renClaim] at g
  have l := claimDepth (0 : Fin (m+1))
  change Pf Δ (.all (claim 0)) (2^243+19) at g
  have t := (g.allE a).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at t
  exact pad (useClaim t u v) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAgree
section




/-! # The membership induction step for uniqueness of checks

For a member t of y, open the graph witnessing y and use its first row
to read a child b and a checked value u with tag t. The second graph
supplies a value v of b all of whose tags belong to z. The only call
to Earlier compares u and v at this strict member b. The five existential
eliminations cost 240 on top of 2049 for the comparison and tag transfer.
Apply this argument in both directions under a fresh t, then specialize
Extensionality to y and z. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force Graph
open private Graph.reasonDepth Graph.valDepth from Hub.CodeDecideChecks

variable {n d e : Nat} {Γ : List (HF.Formula n)} {g a y z b u t : Fin n}

private theorem openPair {l r : HF.Formula (n+1)}
    (h : Pf Γ (ex (andF l r)) d) (size : depth (ex (andF l r)) ≤ 500)
    (body : let Δ := andF l r :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ l 24 → Pf Δ r 24 → Pf Δ (.mem t.succ z.succ) e) :
    Pf Γ (.mem t z) (max d e + 48) := by
  have k : price (andF l r) ≤ K := by
    rw [depth_ex] at size
    unfold K price; omega
  have a : Pf (andF l r :: Γ.map (rename Fin.succ)) (andF l r) 0 := get List.mem_cons_self
  exact h.exE (body Atoms.Mem.bind (a.left k) (a.right k))
    (by unfold K price; omega) (of_decide_eq_true rfl)

private theorem fromSecondRow (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (good' : Pf Γ (good g) 24) (row : Pf Γ (entry g a z) 24)
    (child : Pf Γ (.mem b a) 512) (chk : Pf Γ (checkAt u b) 512)
    (tagged : Pf Γ (tag u t) 24) : Pf Γ (.mem t z) 2097 := by
  have pair := supplies (pad good' (by decide)) (pad row (by decide)) child
  have size : depth (ex (andF (entry g.succ b.succ 0) (contributes 0 z.succ))) ≤ 500 := by
    have e := entDepth g.succ b.succ 0
    have f := contributesDepth 0 z.succ
    rw [depth_ex,depth_and]
    omega
  apply openPair (e:=2049) pair size
  intro Δ i r c
  have g' := carry i good'
  rw [goodMap] at g'
  have eq := h i b.succ u.succ 0 (carry i child) (carryCheck i chk) (childCheck g' r)
  have t' := carry i tagged
  rw [tagMap] at t'
  exact actTag (pad c (by decide)) (moveTag (E.map i) eq t')

private theorem fromCheckedChild (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (child : Pf Γ (.mem b a) 512)
    (chk : Pf Γ (checkAt u b) 512) (tagged : Pf Γ (tag u t) 24) :
    Pf Γ (.mem t z) 2145 := by
  rw [checkEq] at v
  apply openPair (e:=2097) v ((checkDepth z a).trans (by decide))
  intro Δ i g' r
  have t' := carry i tagged
  rw [tagMap] at t'
  exact fromSecondRow (E.map i) (h.map i) g' r (carry i child) (carryCheck i chk) t'

private theorem fromValue (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (good' : Pf Γ (good g) 24)
    (child : Pf Γ (.mem b a) 24) (val : Pf Γ (value g b t) 24) :
    Pf Γ (.mem t z) 2193 := by
  apply openPair (e:=2145) val ((Graph.valDepth g b t).trans (by decide))
  intro Δ i r tagged
  have g' := carry i good'
  rw [goodMap] at g'
  exact fromCheckedChild (E.map i) (h.map i) (carryCheck i v)
    (pad (carry i child) (by decide)) (childCheck g' r) tagged

private theorem fromReason (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (good' : Pf Γ (good g) 24)
    (why : Pf Γ (reason g a t) 550) : Pf Γ (.mem t z) 2241 := by
  apply openPair (e:=2193) why ((Graph.reasonDepth g a t).trans (by decide))
  intro Δ i child val
  have g' := carry i good'
  rw [goodMap] at g'
  exact fromValue (E.map i) (h.map i) (carryCheck i v) g' child val

theorem inclusion (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem t y) 512) : Pf Γ (.mem t z) 2289 := by
  rw [checkEq] at u
  apply openPair (e:=2241) u ((checkDepth y a).trans (by decide))
  intro Δ i g' r
  exact fromReason (E.map i) (h.map i) (carryCheck i v) g'
    (justify (pad g' (by decide)) (pad r (by decide)) (carry i m))

private theorem inclusionAtFresh (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 z.succ)) 2291 := by
  let Δ := HF.Formula.mem 0 y.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have m : Pf Δ (.mem 0 y.succ) 512 := get List.mem_cons_self
  have l := inclusion (E.map i) (h.map i) (carryCheck i u) (carryCheck i v) m
  exact l.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem advance (E : Order.EqEnv Γ)
    (ext : Pf Γ (rename Fin.elim0 (PureZFCore.sentence .extensionality)) (2^240))
    (h : Earlier Γ a) (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf Γ (.eq y z) (2^243) := by
  have l := inclusionAtFresh E h u v
  have r := inclusionAtFresh E h v u
  have both := l.andI r (of_decide_eq_true rfl)
  have same := (Deriv.allI (Δ:=Γ) both).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact pad (ap (extAt ext y z) same) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAgree

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckUnique
section





/-! # Uniqueness of the check of a ground set at the site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

open private Line.rename_comp from Hub.ClassCost

theorem derive (E : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (law : Order.closed n ax ∈ Γ) : Small Γ := by
  refine ofStep ?_ law
  intro m Δ f i a y z old u v
  have c := i _ ext
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at c
  exact advance (E.map i) (get c) old u v

variable {Ω : List (HF.Formula 1)}

theorem deriveAt (E : Order.Equality Ω)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Ω)
    (law : closedAtInput ax ∈ Ω) : Small (atSite Ω) :=
  derive ((E.atBase 11).push _)
    (.tail _ (Order.Compose.source (k:=11) ext)) (.tail _ (Order.Compose.source (k:=11) law))

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
section




/-! # A check row with an empty tag is active at every condition

Use Pairing to build a tagged pair for the requested child. The graph
will supply its membership in the parent. The empty alternative in
the active-child formula then makes the condition irrelevant.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open Order.Compose (Hit Goal done)
open private CodeInduction.Line.rename_and from Hub.ClassCost
open Force
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p c y z t : Fin n} {f : Fin n → Fin m}

private theorem emptyAlternative {v : HF.Formula n} (e : Pf Γ (empty c) 0)
    (sm : depth v ≤ 100) : Pf Γ (orF (empty c) v) 16 := by
  let a := N (empty c)
  have bad : Pf (a :: Γ) .bot 1 := ap (get (d:=0) List.mem_cons_self) (Order.extra a e)
  apply (Order.extra (N v) bad).impI.classical.impI.enlarge
  · have l : depth (empty c) = 2 := rfl
    simp only [price,a,depth,K]
    omega
  · omega

private def singleton (w : Site n) (p c : Fin n) : HF.Formula n :=
  ex (andF (doubleton 0 0 c.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF p.succ 0 w.carrier.succ w.order.succ)))

private theorem activeEntry (w : Site n) (p : Fin n)
    (e : Pf Γ (empty c) 0) (h : Pf Γ (entry z y c) d) :
    Pf Γ (child w p y z) (max d 16 + 36) := by
  have a : Pf Γ (orF (empty c) (singleton w p c)) 16 :=
    emptyAlternative e (of_decide_eq_true rfl)
  have out : Goal Γ (child w p y z) (max d 16 + 36) := by
    refine Goal.witness c ?_
    rw [CodeInduction.Line.rename_and,entryEq]
    exact (done h).leftRight (done a)
  exact out ((Atoms.EqLogic.activeDepth ..).trans (by decide))

private theorem activatePair (w : Site n) (p : Fin n)
    (e : Pf Γ (empty c) 0) (a : Pf Γ (ordered y c t) 0)
    (l : Pf Γ (.mem t z) d) : Pf Γ (child w p y z) (d+72) := by
  exact pad (activeEntry w p e (entryIntro a l)) (by omega)

private theorem givenTag (e : Pf Γ (empty c) 0) (o : Pf Γ (ordered y c t) 0) :
    Pf Γ (tag y t) 36 := by
  have out : Goal Γ (tag y t) 36 := by
    refine Goal.witness c ?_
    rw [CodeInduction.Line.rename_and,orderedEq]
    exact (done e).leftRight (done o)
  exact out (of_decide_eq_true rfl)

private theorem pairPrice (y c : Fin n) : price (Order.pairs y c) + 64 ≤ K := by
  have w := ordDepth y.succ c.succ 0
  rw [price,Order.pairs,depth_ex]
  unfold K
  omega

private theorem activePrice (w : Site n) (p y z : Fin n) :
    price (child w p y z) + 64 ≤ K :=
  Order.room ((Atoms.EqLogic.activeDepth w p y z).trans (by decide))

theorem carryPair (i : Force.extend f Γ Δ) (pair : Order.pairLaw n ∈ Γ) :
    Order.pairLaw m ∈ Δ := i (Order.pairLaw n) pair

/-- To prove activity it suffices that any pair tagged by the empty
set belongs to the parent. Both witnesses remain local to this proof. -/
theorem fromTags (w : Site n) (p y z : Fin n) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (tag (f y) t) 512 → Pf Δ (.mem t (f z)) d) :
    Pf Γ (child w p y z) (max d 512 + 168) := by
  let A := empty (0 : Fin (n+1))
  let Δ := A :: Γ.map (rename Fin.succ)
  let B := ordered y.succ.succ 1 0
  let Θ := B :: Δ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=B)
  have e : Pf Θ (empty 1) 0 := carry j (get (u:=A) List.mem_cons_self)
  have o : Pf Θ B 0 := get List.mem_cons_self
  have h := givenTag (y:=y.succ.succ) (t:=0) e o
  have l : Pf Θ (.mem 0 z.succ.succ) d := give (comp i j) 0 (pad h (by decide))
  have ac := activatePair (y:=y.succ.succ) (z:=z.succ.succ) (t:=0) ((w.map Fin.succ).map Fin.succ) p.succ.succ e o l
  have r := (Order.makePairs (carryPair i pair) y.succ 0).exE
    (q:=child (w.map Fin.succ) p.succ y.succ z.succ) ac
    (pairPrice _ _) (activePrice _ _ _ _)
  exact pad (zero.exE (q:=child w p y z) r (of_decide_eq_true rfl)
    (activePrice _ _ _ _)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
section





/-! # Ground members give active children in every check name

Use the second row of the parent's check graph at the prescribed
member. Its child need not be the supplied check syntactically.
Uniqueness identifies the two checks before introducing an empty tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force
open Order.Compose (Hit)
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_ex
  from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {w : Site n} {p g b u y a z : Fin n}

namespace Graph

/-- The height 2^244 left by uniqueness covers arbitrary ground checks.
No liveness or validity hypothesis is needed to activate this row. -/
private theorem activate (w : Site n) (p : Fin n)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (same : Pf Γ (.eq y u) (2^244)) (c : Pf Γ (contributes u z) 512) :
    Pf Γ (child w p y z) (2^244+1193) := by
  apply pad (fromTags (d:=2^244+1025) w p y z pair zero ?_) (by decide)
  intro m Δ f i t h
  have s : Pf Δ (.eq (f y) (f u)) (2^244) := carry i same
  have r := carry i c
  rw [contributesMap] at r
  exact actTag r (moveTag (E.map i) s h)

/-- Open the parent's graph and the contribution for the specified member.
The two witnesses disappear when the continuation is discharged. -/
theorem withContribution {q : HF.Formula n} (parent : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem b a) 512) (room : price q + 64 ≤ K)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {f : Fin n → Fin l}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (checkAt u (f b)) 512 → Pf Δ (contributes u (f z)) 512 →
        Pf Δ (rename f q) d) : Pf Γ q (max 550 d + 96) := by
  let s := andF (good 0) (entry 0 a.succ z.succ)
  let D := s :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=s)
  have cap := checkDepth z a
  rw [checkEq] at parent cap
  have k := (Hit.mk parent cap).opened
  have h : Pf D (good 0) 24 := k.left.pf
  have r : Pf D (entry 0 a.succ z.succ) 24 := k.right.pf
  have mb : Pf D (.mem b.succ a.succ) 512 := carry i m
  have v := supplies (pad h (by decide)) (pad r (by decide)) mb
  let l := andF (entry 1 b.succ.succ 0) (contributes 0 z.succ.succ)
  have j := Atoms.Mem.bind (Γ:=D) (a:=l)
  have cost : depth (ex l) ≤ 430 := by
    have e := entDepth 1 b.succ.succ 0
    have t := contributesDepth 0 z.succ.succ
    unfold l
    rw [depth_ex,depth_and]
    omega
  have row := (Hit.mk v cost).opened
  have ht := carry j h
  rw [goodMap] at ht
  have u := childCheck ht row.left.pf
  have q' : price (rename Fin.succ q) + 64 ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact room
  apply pad (parent.exE (q:=q) (e:=max 550 d+48) ?_ (Order.room cap) room) (by omega)
  refine v.exE (q:=rename Fin.succ q) (e:=d) ?_ (Order.room cost) q'
  rw [CodeInduction.Line.rename_comp]
  exact body (comp i j) 0 u (pad row.right.pf (by decide))

theorem realiseAt (w : Site n) (p : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : CheckUnique.Small Γ) (parent : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem b a) 512) (ck : Pf Γ (checkAt y b) 512) :
    Pf Γ (child w p y z) (2^244+1289) := by
  refine withContribution (d:=2^244+1193) parent m
    (Order.room ((Atoms.EqLogic.activeDepth ..).trans (by decide))) ?_
  intro l Δ f i u childCheck c
  have e : Pf Δ (ex (empty 0)) 512 := carry i zero
  have same := uq i (f b) (f y) u (carryCheck i ck) childCheck
  exact activate (w.map f) (f p) (E.map i) (carryPair i pair) e same c

end Graph

/-- A check graph for a set already contains a check for each member. -/
theorem familyChild (h : Pf Γ (checkAt z a) 512) (m : Pf Γ (.mem b a) 512) :
    Pf Γ (ex (checkAt 0 b.succ)) (2^200) := by
  have cost : price (ex (checkAt 0 b.succ)) + 64 ≤ K := by
    have t := checkDepth 0 b.succ
    rw [price,depth_ex]
    unfold K
    omega
  apply pad (Graph.withContribution (d:=524) h m cost ?_) (by decide)
  intro l Δ f i u c _
  have small : price (rename f (ex (checkAt 0 b.succ))) ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact (Nat.le_add_right _ 64).trans cost
  rw [CodeInduction.Line.rename_ex] at small ⊢
  refine Deriv.exI (d:=512) u ?_ small
  rw [renCheck,renCheck]
  exact c

theorem realise (w : Site n) (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uq : CheckUnique.Small Γ) : Realise Γ w := by
  intro m Δ f i p z a b y _ h mem ck
  have e : Pf Δ (ex (empty 0)) 512 := carry i zero
  exact pad (Graph.realiseAt (w.map f) p (E.map i) (Graph.carryPair i pair)
    e (uq.map i) h mem ck) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists
section



/-! # Adjoining a single entry using Pairing and Union -/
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

open Atoms.Equation (joinIn join Unions joinIntro makeSet openOne)
open private Order.orLeft Order.orRight from Hub.CodeGroundUniversal

variable {S T v : Fin n}

private theorem extract (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48)
    (inside : Pf Γ (.mem v T) 24) (m : Pf Γ (.mem t v) 24) :
    Pf Γ (orF (.mem t g) (.eq t p)) 160 := by
  have l : Pf (.eq v g :: Γ) (orF (.mem t g) (.eq t p)) 97 :=
    Order.orLeft ((E.push _).move (get List.mem_cons_self)
      (pad (Order.extra _ m) (by decide))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have u : Pf (.eq v S :: Γ) (.mem t S) 81 :=
    (E.push _).move (get List.mem_cons_self) (pad (Order.extra _ m) (by decide))
  have r : Pf (.eq v S :: Γ) (orF (.mem t g) (.eq t p)) 122 :=
    Order.orRight (Order.singletonOut (Order.extra _ single) u)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (Order.orCases (Order.doubletonOut both inside) l r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem fromUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48) (un : Pf Γ (join T h) 0)
    (m : Pf Γ (.mem t h) 0) : Pf Γ (orF (.mem t g) (.eq t p)) 208 := by
  have a : Pf Γ (andF ((HF.Formula.mem t h).imp (joinIn T t))
      ((joinIn T t).imp (.mem t h))) 2 :=
    (un.allE t).enlarge (of_decide_eq_true rfl) le_rfl
  have b := ap (a.left (of_decide_eq_true rfl)) m
  refine openOne (e:=160) b (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i s
  exact extract (v:=0) (g:=g.succ) (p:=p.succ) (t:=t.succ) (S:=S.succ) (T:=T.succ)
    (E.map i) (carry i single) (carry i both)
    (s.left (of_decide_eq_true rfl)) (s.right (of_decide_eq_true rfl))

private theorem toUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48) (un : Pf Γ (join T h) 0)
    (w : Pf Γ (orF (.mem t g) (.eq t p)) 0) : Pf Γ (.mem t h) 160 := by
  have l : Pf (.mem t g :: Γ) (.mem t h) 117 :=
    joinIntro (Order.extra _ un) (Order.extra _ (E.leftMem both)) (get (d:=0) List.mem_cons_self)
  have n := joinIntro un (E.rightMem both) (E.leftMem single)
  have r : Pf (.eq t p :: Γ) (.mem t h) 118 :=
    ap ((E.push _).mem ((E.push _).symm (get (d:=0) List.mem_cons_self))
      ((E.push _).refl h)) (Order.extra _ n)
  exact pad (Order.orCases w l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem adjoinOfUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 0)
    (both : Pf Γ (doubleton g S T) 0) (un : Pf Γ (join T h) 0) :
    Pf Γ (adjoin g p h) 300 := by
  have i := Order.added (.mem 0 h.succ) Γ
  have j := Order.added (orF (.mem 0 g.succ) (.eq 0 p.succ)) Γ
  have l := fromUnion (g:=g.succ) (p:=p.succ) (S:=S.succ) (T:=T.succ)
    (h:=h.succ) (t:=0) (E.map i) (pad (carry i single) (by decide))
    (pad (carry i both) (by decide)) (carry i un) (get List.mem_cons_self)
  have r := toUnion (g:=g.succ) (p:=p.succ) (S:=S.succ) (T:=T.succ)
    (h:=h.succ) (t:=0) (E.map j) (pad (carry j single) (by decide))
    (pad (carry j both) (by decide)) (carry j un) (get List.mem_cons_self)
  have step : Goal Γ (adjoin g p h) 238 := ((done l).imp.leftRight (done r).imp).all
  exact pad (step (of_decide_eq_true rfl)) (by decide)

/-- The witnesses are {p}, {g,{p}}, and the union of the latter. -/
theorem adjoinExists (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (g p : Fin n) : Pf Γ (ex (adjoin g.succ p.succ 0)) 600 := by
  refine pad (openOne (q:=ex (adjoin g.succ p.succ 0)) (e:=480) (makeSet pair p p)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i s
  change Pf Δ (ex (adjoin g.succ.succ p.succ.succ 0)) 480
  refine pad (openOne (q:=ex (adjoin g.succ.succ p.succ.succ 0)) (e:=390)
    (makeSet (i _ pair) g.succ 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ j b
  change Pf Λ (ex (adjoin g.succ.succ.succ p.succ.succ.succ 0)) 390
  refine pad (openOne (q:=ex (adjoin g.succ.succ.succ p.succ.succ.succ 0)) (e:=312)
    ((union.map (comp i j)).give 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ k u
  have r := adjoinOfUnion (S:=2) (T:=1) (h:=0) (g:=g.succ.succ.succ) (p:=p.succ.succ.succ)
    (E.map (comp i (comp j k))) (carry (comp j k) s) (carry k b) u
  exact r.exFresh (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase
section






/-! # Common ground laws for constructing the check of the number set -/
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
open private Line.rename_number from Hub.ClassCost
variable {W L D : Fin n}

namespace Family
attribute [local irreducible] checkAt

structure Laws (Γ : List (HF.Formula n)) : Prop where
  nums : GroundNaturals Γ
  sep : NumberCases.Separate Γ
  pair : Order.pairLaw n ∈ Γ
  unions : Atoms.Equation.Unions Γ
  allChecks : Pf Γ (.all (CheckUnique.claim 0)) (2^243 + 19)

theorem Laws.map (k : Laws Γ) (i : Force.extend f Γ Δ) : Laws Δ := by
  have c := carry i k.allChecks
  rw [rename,CheckUnique.renClaim] at c
  exact ⟨k.nums.map i, NumberCases.Separate.map k.sep i, Graph.carryPair i k.pair, k.unions.map i,c⟩

theorem Laws.agree (k : Laws Γ) (x : Fin n) : Pf Γ (uniqueAt x) (2^243+21) := by
  have c := CheckUnique.claimDepth (0 : Fin (n+1))
  have m : price (HF.Formula.all (CheckUnique.claim 0) : HF.Formula n) ≤ K := by
    rw [price,depth]; unfold K; omega
  have t := (k.allChecks.allE x).enlarge (max_le le_rfl m) le_rfl
  rw [CheckUnique.renClaim] at t
  exact t

theorem Laws.below (k : Laws Γ) (x : Fin n) : Pf Γ (uniqueBelow x) (2^243+27) := by
  let p := HF.Formula.mem 0 x.succ
  have l := k.map (Atoms.Mem.bind (a:=p))
  have u := l.agree 0
  apply u.impI.allI.enlarge _ le_rfl
  have m : depth (uniqueAt (0 : Fin (n+1))) ≤ 434 := CheckUnique.claimDepth _
  simp only [price,p,depth,K]; omega

theorem Laws.transitive (k : Laws Γ) (h : Pf Γ (numbers W) 48)
    (v : Pf Γ (number x) 512) : Pf Γ (included x W) 1400 := by
  let p := HF.Formula.mem 0 x.succ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have l := k.map i
  have t := carry i v
  rw [Line.rename_number] at t
  have n := NumberCases.memberNumber l.nums.eq l.sep t (b:=0) (get List.mem_cons_self)
  have g := ap (testNumber (carryNumbers i h) 0).2 n
  exact g.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem Laws.member (k : Laws Γ) (h : Pf Γ (numbers W) 48)
    (v : Pf Γ (number x) 512) (c : Pf Γ (hasCheck L x) (2^220))
    (u : Pf Γ (describe .domain W W L D) 0) :
    Pf Γ (.mem x D) (2^243+200) := by
  have t := domainDepth W L x
  simp only [domain,depth_and] at t
  have p := k.transitive h v
  have r := (k.agree x).andI (k.below x) (by rw [price,depth_and]; unfold K; omega)
  have s := c.andI r (by rw [price,depth_and,depth_and]; unfold K; omega)
  have a : Pf Γ (domain W L x) (2^243+99) :=
    p.andI s (by rw [price,depth_and,depth_and,depth_and]; unfold K; omega)
  exact pad (CheckSeparation.put u (ap (testNumber h x).2 v) a) (by decide)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphBound
section


/-! # The pair bound used to insert entries in the separated check graph

For x in W and y in L, every Kuratowski pair p of x and y belongs to M.
The three inputs can be assumed at height zero. Discharge them before
applying this rule to possibly expensive proofs of membership. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L x y p : Fin n}

def PairBound (Γ : List (HF.Formula n)) (M W L : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y p, Pf Δ (.mem x (f W)) 0 → Pf Δ (.mem y (f L)) 0 →
      Pf Δ (ordered x y p) 0 → Pf Δ (.mem p (f M)) (2^220)

theorem PairBound.map (b : PairBound Γ M W L) (i : Force.extend f Γ Δ) :
    PairBound Δ (f M) (f W) (f L) := fun j => b (comp i j)

open private renameId from Hub.CodeSetBlock

theorem PairBound.atPair (b : PairBound Γ M W L) (x y p : Fin n) :
    Pf Γ (.imp (.mem x W) (.imp (.mem y L) (.imp (ordered x y p) (.mem p M))))
      (2^220+6) := by
  let Θ := ordered x y p :: .mem y L :: .mem x W :: Γ
  have i : Force.extend id Γ Θ := by
    intro u hu
    rw [renameId]
    exact .tail _ (.tail _ (.tail _ hu))
  have q := b i x y p (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact q.impI.impI.impI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphLookup
section




/-! # Entries of the separated graph of checks

For an entry (x,y) open its pair p. The filter on p supplies u in W,
v in L, a check of u by v and another ordered decomposition of p.
Injectivity identifies both coordinates. Transport each membership
and substitute once in the check predicate. The three existential
eliminations add 144 to the local proof, within the 2048 allowance.

In the reverse direction Pairing gives p. Its rank bound puts p in M.
The coordinates themselves witness the filter, so p belongs to the
graph and witnesses the required entry. No functionality of arbitrary
graphs is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open Force CheckSeparation
open Order.Compose (Hit Goal done)
open private Line.rename_and from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L G x y p u v : Fin n}

def facts (W L x y : Fin n) := andF (.mem x W) (andF (.mem y L) (checkAt y x))

theorem renFacts (f : Fin n → Fin m) (W L x y : Fin n) :
    rename f (facts W L x y) = facts (f W) (f L) (f x) (f y) := by
  rw [facts,Line.rename_and,Line.rename_and,renCheck]
  rfl

theorem factsDepth (W L x y : Fin n) : depth (facts W L x y) ≤ 430 := by
  rw [facts,depth_and,depth_and,checkHeight,depth,depth]
  decide

attribute [local irreducible] checkAt

private theorem agreeSlots (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered u v p) 48) (r : Pf Γ (ordered x y p) 24) :
    Pf Γ (.eq u x) 512 ∧ Pf Γ (.eq v y) 512 := by
  let D := ordered x y p :: ordered u v p :: Γ
  have H : Order.EqEnv D := (E.push (ordered u v p)).push (ordered x y p)
  have a := H.components (x:=u) (y:=v) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have k : Pf Γ (andF (.eq u x) (.eq v y)) 488 := by
    refine ((a.impI.impI.mp l).mp r).enlarge ?_ (by decide)
    simp only [price,depth,orderedHeight,depth_and,K]
    omega
  exact ⟨k.left (of_decide_eq_true rfl),k.right (of_decide_eq_true rfl)⟩

private theorem unpack (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (uw : Pf Γ (.mem u W) 24) (vl : Pf Γ (.mem v L) 24)
    (chk : Pf Γ (checkAt v u) 48) (l : Pf Γ (ordered u v p) 48) :
    Pf Γ (facts W L x y) 1400 := by
  obtain ⟨ux,vy⟩ := agreeSlots E l r
  have xw := ap (E.mem ux (E.refl W)) uw
  have yl := ap (E.mem vy (E.refl L)) vl
  have k : ∀ i, Pf Γ (.eq (two v u i) (two y x i)) 512 :=
    Fin.cases vy (Fin.cases ux (fun i => i.elim0))
  have cost := checkHeight (0 : Fin 2) 1
  have q := E.substitute (checkAt (0 : Fin 2) 1) (by rw [cost]; decide)
    (two v u) (two y x) k
  rw [renCheck,renCheck,cost] at q
  have out := (done xw).leftRight ((done yl).leftRight (done (ap q chk)))
  exact pad (out (factsDepth ..)) (by decide)

private theorem fromPairAt (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (uw : Pf Γ (.mem u W) 24) (a : Hit Γ (pairAt L u p) 24) :
    Pf Γ (facts W L x y) 1448 := by
  let P := andF (.mem 0 L.succ) (andF (checkAt 0 u.succ) (ordered u.succ 0 p.succ))
  have i := Order.added P Γ
  have r' := carry i r
  rw [Graph.orderedEq] at r'
  have h := a.opened
  have out := unpack (E.map i) r' (carry i uw) h.left.pf h.right.left.pf h.right.right.pf
  refine a.elim (e:=1400) ?_ (factsDepth ..)
  rw [renFacts]
  exact done out

private theorem fromGraph (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (t : Pf Γ (graph W L p) d) : Pf Γ (facts W L x y) (max d 1448 + 48) := by
  let P := andF (.mem 0 W.succ) (pairAt L.succ 0 p.succ)
  have i := Order.added P Γ
  have r' := carry i r
  rw [Graph.orderedEq] at r'
  have a := Hit.mk t ((graphDepth ..).le.trans (by decide))
  have h := a.opened
  refine a.elim (e:=1448) ?_ (factsDepth ..)
  rw [renFacts]
  exact done (fromPairAt (E.map i) r' h.left.pf h.right)

theorem lookup (E : Order.EqEnv Γ) (desc : Pf Γ (describe .graph M W L G) d)
    (row : Pf Γ (entry G x y) e) : Pf Γ (facts W L x y) (max d e + 2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 G.succ)
  have i := Order.added P Γ
  have a := Hit.mk row ((Graph.entDepth ..).trans (by decide))
  have h := a.opened
  have t := takeTest (carryDescription i desc) h.right.pf
  have out := fromGraph (E.map i) h.left.pf t
  apply pad (d:=max e (max (max (d+26) 24 + 25) 1448 + 48) + 48) _ (by omega)
  refine a.elim ?_ (factsDepth ..)
  rw [renFacts]
  exact done out

private theorem graphIntro (xw : Pf Γ (.mem x W) d) (yl : Pf Γ (.mem y L) d)
    (chk : Pf Γ (checkAt y x) d) (ord : Pf Γ (ordered x y p) 0) :
    Pf Γ (graph W L p) (d+96) := by
  have a : Goal Γ (pairAt L x p) (max d (max d 0+24)+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,Line.rename_and,renCheck,Graph.orderedEq,rename]
    exact (done yl).leftRight ((done chk).leftRight (done ord))
  have b : Goal Γ (graph W L p) (max d (max d (max d 0+24)+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renPairAt,rename]
    exact (done xw).leftRight a
  exact pad (b ((graphDepth ..).le.trans (by decide))) (by omega)

theorem insert (pair : Order.pairLaw n ∈ Γ) (bound : PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) (xw : Pf Γ (.mem x W) d)
    (yl : Pf Γ (.mem y L) d) (chk : Pf Γ (checkAt y x) d) :
    Pf Γ (entry G x y) (max d (2^220)+256) := by
  let P := ordered x.succ y.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have o : Pf Θ P 0 := get List.mem_cons_self
  have m := ap (ap (ap (PairBound.atPair (bound.map i) x.succ y.succ 0)
    (carry i xw)) (carry i yl)) o
  have g := graphIntro (carry i xw) (carry i yl) (carryCheck i chk) o
  have v := put (carryDescription i desc) m g
  have row := Graph.entryIntro o v
  have exPair := Order.makePairs pair x y
  have r := exPair.exE (q:=entry G x y) row (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad r (by omega)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphLookup

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorExtension
section


/-! # Introducing the graph and ordered-pair witnesses of a check

The row proof only has to know the inclusion of the original graph.
Consequently the continuation may use an arbitrary adjoined entry.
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

/-- Construct a check by adjoining one ordered pair to a good graph.
The row proof may also be used with the empty graph or a family graph. -/
theorem checkByExtension (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (a z : Fin n) (old : Pf Γ (good g) d)
    (row : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q h, Pf Δ (adjoin (f g) q h) 0 → Pf Δ (rows h (f a) (f z)) e) :
    Pf Γ (Force.checkAt z a) (max d e+4228) := by
  let P := ordered a.succ z.succ 0
  let Q := adjoin g.succ.succ 1 0
  let Λ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Order.added Q Λ
  have po : Hit Γ (ex P) 228 := ⟨Order.makePairs pair a z,by
    rw [depth_ex]
    have c : depth P ≤ 60 := ordDepth ..
    omega⟩
  have ga : Hit Λ (ex Q) 600 :=
    ⟨adjoinExists (E.map i) (i _ pair) (union.map i) g.succ 0,of_decide_eq_true rfl⟩
  have u := carry (comp i j) old
  have w := carry j po.opened.pf
  rw [goodMap] at u
  unfold P at w
  rw [orderedEq] at w
  have t := row (comp i j) 1 0 ga.opened.pf
  have r := adjoinCheck (d:=max d e) (E.map (comp i j)) (pad u (by omega))
    (pad ga.opened.pf (by omega)) (pad w (by omega)) (pad t (by omega))
  have y : Goal Λ (Force.checkAt z.succ a.succ) (max 600 (max d e+4132)+48) := by
    refine ga.elim ?_
    rw [renCheck]
    exact done r
  apply pad (d:=max 228 (max 600 (max d e+4132)+48)+48) _ (by omega)
  refine po.elim (e:=max 600 (max d e+4132)+48) ?_ (checkDepth ..)
  rw [renCheck]
  exact y

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorExtension

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheck
section





/-! # The set of tags checks the number set

Insert each bounded check in the separated graph. Both rules at (W,U)
already hold in this graph. They persist after adjoining the pair itself,
which gives the required graph witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp checkAt)
open Order.Compose (Hit Goal done)
open CheckSeparation
open private Line.rename_and from Hub.ClassCost
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L W S G M U x y p : Fin n}

theorem lookupOfDescription (k : Laws Γ) (bound : FamilyGraph.PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) : Lookup Γ G W L := by
  intro m Δ f i x y xw yl ck
  exact pad (FamilyGraph.insert (k.map i).pair (bound.map i)
    (carryDescription i desc) xw yl ck) (by decide)

theorem check (k : Laws Γ) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (good : Pf Γ (Graph.good G) (2^243+2^226)) (bound : FamilyGraph.PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) :
    Pf Γ (checkAt U W) (2^243+2^230) := by
  have r := familyRows (lookupOfDescription k bound desc) lo nums cov values tags
  refine pad (Graph.checkByExtension (e:=2^243+2^225+578)
    k.nums.eq k.pair k.unions W U good ?_) (by decide)
  intro m Δ f i q h aj
  have u := carry i r
  rw [Graph.rowsMap] at u
  exact pad (Graph.rowsMono (Graph.subsetOfAdjoin aj) u) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphCoverage
section






/-! # Every checked child of a number occurs in the separated graph

Specialize coverage at x to obtain x ⊆ W. Thus each b in x belongs
to W and has its own domain test by another specialization. That
test gives a check in L and uniqueness at b. Comparing its witness
with the child from an arbitrary good graph proves that this child
is in L. Reinsert the child in the separated graph. The two uses of
coverage are combined by modus ponens, so the leading height cost
is paid only once. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Force CheckSeparation
open Order.Compose (Hit Goal done)
open private Line.rename_number Line.rename_and from Hub.ClassCost
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L G x y b g : Fin n}

abbrev C : Nat := 2^243+2^225

theorem domainOf (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) C)
    (xw : Pf Γ (.mem x W) d) : Hit Γ (domain W L x) (max C d + 8) := by
  have a := Hit.mk nums (show depth (numbers W) ≤ 430 from of_decide_eq_true rfl)
  have t := a.atSlot x
  rw [Line.rename_and,rename,Line.rename_number] at t
  have num := t.left.ap xw
  have v := (Hit.mk cov ((coveredDepth ..).le.trans (by decide))).atSlot x
  rw [rename,Line.rename_number,renDomain] at v
  exact (v.ap num.pf).pad (by unfold C; omega)

theorem childInW (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) C)
    (xw : Pf Γ (.mem x W) 2100) (bx : Pf Γ (.mem b x) 24) :
    Pf Γ (.mem b W) (C+36) := by
  have h := (domainOf nums cov xw).left.atSlot b
  exact pad (ap h.pf bx) (by decide)

theorem inLevelOf (E : Order.EqEnv Γ) (a : Hit Γ (domain W L x) d)
    (chk : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y L) (max d 512 + 140) := by
  let P := andF (.mem 0 L.succ) (checkAt 0 x.succ)
  have i := Order.added P Γ
  have existsCheck := a.right.left
  have claim := carry i a.right.right.left.pf
  rw [renUnique] at claim
  have h := existsCheck.opened
  have eq := CheckUnique.useClaim claim (pad h.right.pf (by decide)) (carryCheck i chk)
  have E' := E.map i
  have m := ap (E'.mem eq (E'.refl L.succ)) h.left.pf
  exact pad (existsCheck.pf.exE (q:=.mem y L) m (Order.room existsCheck.size)
    (of_decide_eq_true rfl)) (by omega)

structure Data (Γ : List (HF.Formula n)) (M W L G : Fin n) : Prop where
  eq : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  bound : PairBound Γ M W L
  desc : Pf Γ (describe .graph M W L G) 0
  nums : Pf Γ (numbers W) 512
  cov : Pf Γ (covered W L) C

theorem Data.map (a : Data Γ M W L G) (i : Force.extend f Γ Δ) :
    Data Δ (f M) (f W) (f L) (f G) := by
  have c := carry i a.cov
  rw [renCovered] at c
  exact ⟨a.eq.map i,i _ a.pair,PairBound.map a.bound i,
    carryDescription i a.desc,carryNumbers i a.nums,c⟩

theorem Data.child (a : Data Γ M W L G) (xw : Pf Γ (.mem x W) 2100)
    (bx : Pf Γ (.mem b x) 24) (o : Pf Γ (Graph.good g) 24)
    (r : Pf Γ (entry g b y) 24) : Pf Γ (entry G b y) (C+512) := by
  have bw := childInW a.nums a.cov xw bx
  have h := domainOf a.nums a.cov bw
  have chk := Graph.childCheck o r
  have yl := inLevelOf a.eq h chk
  exact pad (insert (d:=C+200) a.pair a.bound a.desc (pad bw (by decide))
    (pad yl (by decide)) (pad chk (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphCoverage
