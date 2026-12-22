import Hub.CodeFamilyCheckFirst
import Hub.CodeSetOrderPairs
import Hub.GraphNameSet
import Hub.CodeDecideChecks
import Hub.CodeGroundUniversal
import Hub.CodeForceCongruence
import Hub.ForcingPinnedTest
import Hub.CodeUnionQuotient
import Hub.CodeNumericCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanValue
section



/-! # Every member of a numerical check is a tag in the value filter

Suppose z ∈ S₀ and t ∈ z. By Separation, z checks some x ∈ W.
Open its graph and use the first row at t. This provides b ∈ x, a
graph entry (b,y), and a tag of y equal to t. Transitivity of W gives
b ∈ W. Coverage at b yields a check in L and uniqueness. Compare the
entry's check with this check to conclude y ∈ L. The value filter
therefore contains y and the same tag witnesses the desired property
of t.

Use the graph coverage lemmas with height C = 2^243 + 2^225. Both
uses of coverage are applications, so the input height contributes
only once. Membership of y in the filter costs at most C+224. The
witness introduction and four eliminations fit inside C+512.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c C g p t u v x y z L W U S₀ S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Line.rename_and from Hub.ClassCost
open private Graph.reasonDepth from Hub.CodeDecideChecks
attribute [local irreducible] checkAt

structure CleanValues (Γ : List (HF.Formula n)) (W L S₀ : Fin n) : Prop where
  eq : Order.EqEnv Γ
  nums : Pf Γ (numbers W) 512
  cov : Pf Γ (covered W L) FamilyGraph.C
  values : Pf Γ (describe .values L W W S₀) 0

theorem CleanValues.map (h : CleanValues Γ W L S₀) (i : Force.extend f Γ Δ) :
    CleanValues Δ (f W) (f L) (f S₀) := by
  have c := carry i h.cov
  rw [renCovered] at c
  exact ⟨h.eq.map i,carryNumbers i h.nums,c,carryDescription i h.values⟩

theorem CleanValues.child (h : CleanValues Γ W L S₀)
    (m : Pf Γ (.mem x W) 24) (r : Pf Γ (.mem b x) 24)
    (good : Pf Γ (Graph.good g) 24) (row : Pf Γ (entry g b y) 24) :
    Pf Γ (.mem y S₀) (FamilyGraph.C + 224) := by
  have bw := FamilyGraph.childInW h.nums h.cov (pad m (by decide)) r
  have byDomain := FamilyGraph.domainOf h.nums h.cov bw
  have chk := Graph.childCheck good row
  have yl := FamilyGraph.inLevelOf h.eq byDomain chk
  have cond : Goal Γ (childAt y W) (FamilyGraph.C+72) := by
    refine Goal.witness b ?_
    rw [Line.rename_and,renCheck]
    exact (done bw).leftRight (done chk)
  exact pad (CheckSeparation.put h.values yl (cond ((valueDepth ..).le.trans (by decide))))
    (by decide)

private theorem openPair {P Q : HF.Formula (n+1)}
    (h : Hit Γ (ex (andF P Q)) d)
    (k : let Δ := andF P Q :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Hit Δ P 24 → Hit Δ Q 24 → Pf Δ (tagged S₀.succ t.succ) e) :
    Pf Γ (tagged S₀ t) (max d e+48) := by
  refine h.elim (e:=e) ?_ ((taggedDepth ..).le.trans (by decide))
  rw [renTagged]
  exact done (k (Order.added _ Γ) h.opened.left h.opened.right)

private theorem tagFromRow (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem x W) 24)
    (good : Pf Γ (Graph.good g) 24) (r : Pf Γ (Graph.reason g x t) 550) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 356) := by
  refine openPair (e:=FamilyGraph.C+308)
    (Hit.mk r ((Graph.reasonDepth ..).trans (by decide))) ?_
  intro Δ i b v
  refine openPair (e:=FamilyGraph.C+260) v ?_
  intro Θ j entry' tag
  have k := comp i j
  have g' := carry k good
  rw [Graph.goodMap] at g'
  have z := (h.map k).child (carry k m) (carry j b.pf) g' entry'.pf
  refine Goal.witness 0 ?_ ((taggedDepth ..).le.trans (by decide))
  rw [Line.rename_and,Graph.tagMap]
  exact (done z).leftRight (done tag.pf)

private theorem tagFromCheck (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem x W) 24)
    (chk : Pf Γ (checkAt z x) 24) (inZ : Pf Γ (.mem t z) 24) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 404) := by
  have q := Hit.mk chk ((checkHeight ..).le.trans (by decide))
  rw [Graph.checkEq] at q
  refine openPair (e:=FamilyGraph.C+356) q ?_
  intro Δ i good row
  have why := Graph.justify (pad good.pf (by decide)) (pad row.pf (by decide))
    (t:=t.succ) (pad (carry i inZ) (by decide))
  exact tagFromRow (h.map i) (carry i m) good.pf why

theorem CleanValues.taggedOf (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem z S₀) 0)
    (inZ : Pf Γ (.mem t z) 24) : Pf Γ (tagged S₀ t) (FamilyGraph.C + 452) := by
  have q : Hit Γ (childAt z W) 51 :=
    ⟨takeTest h.values m,(valueDepth ..).le.trans (by decide)⟩
  refine openPair (e:=FamilyGraph.C+404) q ?_
  intro Δ i xw chk
  exact tagFromCheck (h.map i) xw.pf chk.pf (carry i inZ)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanValue

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
section



/-! # The two clauses of cleanliness for a tagged pair

Every pair t in a member z of the enlarged family will be shown to
be a tag of a member u of the value set. For z in the old family this
will follow by reading the first row of the check graph. For z equal
to the new member U the tag filter gives the same fact directly.

Here assume this tag description for t. Given t = ⟨y,c⟩, open the
description and obtain t = ⟨u,e⟩ for an empty e. Pair injectivity
gives u = y and e = c. Thus y is in S. If c were the singleton of d
then d would belong to e, a contradiction. This proves the second
clause for every carrier C. Both coordinate comparisons cost 496
under the two pair hypotheses, and the remaining proof plus the
two witness eliminations fits height 1024 above the tag description.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c C g p t u v x y z L W U S₀ S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

/-- The conclusion required of an entry with coordinates y and c. -/
def entryClauses (C S y c : Fin n) :=
  andF (HF.Formula.mem y S) (.all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ)))

private theorem carrierClause (E : Order.EqEnv Γ) (C : Fin n)
    (h : Pf Γ (empty a) 24) (eq : Pf Γ (.eq a c) 496) :
    Pf Γ (.all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ))) 600 := by
  let P := doubleton 0 0 c.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have F := E.map i
  have e : Pf Δ (.eq a.succ c.succ) 496 := carry i eq
  have m : Pf Δ (.mem 0 c.succ) 80 := F.leftMem (get List.mem_cons_self)
  have r := ap (F.mem (F.refl 0) (F.symm e)) m
  have no : Pf Δ (.imp (.mem 0 a.succ) .bot) 26 :=
    Order.extra P (h.fresh.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
  have bad := ap no r
  exact (Order.extra ((HF.Formula.mem 0 C.succ).imp .bot) bad).impI.classical.impI.allI.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem compareAtPair (E : Order.EqEnv Γ) (C : Fin n)
    (m : Pf Γ (.mem u S) 51) (h : Pf Γ (empty a) 24)
    (l : Pf Γ (ordered u a t) 24) (r : Pf Γ (ordered y c t) 24) :
    Pf Γ (entryClauses C S y c) 672 := by
  let P := ordered u a t
  let Q := ordered y c t
  have F := (E.push P).push Q
  obtain ⟨uy,ac⟩ := F.injective (x:=u) (y:=a) (u:=y) (v:=c) (w:=t)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have old := ap (F.mem uy (F.refl S)) (Order.extra Q (Order.extra P m))
  have cond := carrierClause F C (Order.extra Q (Order.extra P h)) ac
  have both := old.andI cond (of_decide_eq_true rfl)
  exact (both.inlineProof (Order.extra P r)).inlineProof l

private theorem readTag (E : Order.EqEnv Γ) (C : Fin n)
    (m : Pf Γ (.mem u S) 51) (tag : Pf Γ (Graph.tag u t) 24)
    (r : Pf Γ (ordered y c t) 24) : Pf Γ (entryClauses C S y c) 720 := by
  let P := andF (empty 0) (ordered u.succ 0 t.succ)
  have i := Order.added P Γ
  have q := Hit.mk tag ((tagHeight ..).le.trans (by decide))
  have o := carry i r
  rw [Graph.orderedEq] at o
  have p := compareAtPair (E.map i) C.succ (carry i m) q.opened.left.pf q.opened.right.pf o
  exact q.elim (e:=672) (done p) (of_decide_eq_true rfl)

theorem cleanOfTagged (E : Order.EqEnv Γ) (C : Fin n)
    (aj : Pf Γ (Graph.adjoin S₀ U S) 0) (tag : Pf Γ (tagged S₀ t) d)
    (r : Pf Γ (ordered y c t) 24) :
    Pf Γ (entryClauses C S y c) (max d 720 + 48) := by
  let P := andF (HF.Formula.mem 0 S₀.succ) (Graph.tag 0 t.succ)
  have i := Order.added P Γ
  have q := Hit.mk tag ((taggedDepth ..).le.trans (by decide))
  have o := carry i r
  rw [Graph.orderedEq] at o
  have m := Graph.oldMember (Graph.mapAdjoin i aj) q.opened.left.pf
  have p := readTag (E.map i) C.succ m q.opened.right.pf o
  exact q.elim (e:=720) (done p) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNameChild
section




/-! # A child reuses both membership witnesses of the name domain -/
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

open GraphKit

private def clean (C S : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 S.succ) (.all (.all (.imp (entry 2 1 0)
    (andF (.mem 1 S.succ.succ.succ)
      (.all (.imp (doubleton 0 0 1) (.mem 0 C.succ.succ.succ.succ))))))))

private def family (x C : Fin n) :=
  ex (andF (.mem x.succ 0) (clean C.succ 0))

private def carrier (C t : Fin n) :=
  rename (two C t) (Orders.setF Orders.carrierF)

private def certified (x t : Fin n) :=
  ex (andF (carrier 0 t.succ) (family x.succ 0))

private def eligible (x t : Fin n) := andF (inLevelF x t) (certified x t)

private theorem renCarrier (σ : Fin n → Fin m) (C t : Fin n) :
    rename σ (carrier C t) = carrier (σ C) (σ t) := by
  rw [carrier,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem renFamily (σ : Fin n → Fin m) (x C : Fin n) :
    rename σ (family x C) = family (σ x) (σ C) := rfl

private theorem renCertified (σ : Fin n → Fin m) (x t : Fin n) :
    rename σ (certified x t) = certified (σ x) (σ t) := by
  rw [certified,Line.rename_ex,Line.rename_and,renCarrier,renFamily]
  rfl

private theorem readEligible (x t : Fin n) :
    rename (two x t) NameTests.eligible = eligible x t := by
  rw [NameTests.eligible,Line.rename_and,renIn,Line.rename_ex,Line.rename_and,
    Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem smallNames : depth NameTests.nameSet ≤ 430 := by
  have cond : depth Orders.carrierF ≤ 380 := Orders.dep_relation (1 : Fin 2) 0 0
  have decl : depth (Orders.setF Orders.carrierF) ≤ 390 := by
    simp only [Orders.setF,depth,depth_and,depth_rename]
    omega
  apply Orders.dep_set
  have sub : depth (family (Fin.succ (0 : Fin 2)) 0) ≤ 100 := of_decide_eq_true rfl
  have spec := depth_rename (two (0 : Fin 2) 1) NameTests.eligible
  rw [readEligible] at spec
  have rank := Orders.dep_in (0 : Fin 2) 1
  simp only [eligible,certified,carrier,depth_and,depth_ex,depth_rename] at spec
  omega

private theorem atName (h : Pf Γ (rename (two u t) NameTests.nameSet) d) (x : Fin n) :
    Hit Γ (iffF (.mem x u) (eligible x t)) (d+2) := by
  have a := Hit.mk h ((depth_rename _ _).le.trans smallNames)
  simp only [NameTests.nameSet,Orders.setF,rename,Line.rename_and,
    Line.rename_comp,SetArithmetic.two_map] at a
  have i := a.atSlot x
  simp only [Line.rename_and,rename,Line.rename_comp,SetArithmetic.two_map] at i
  rw [← readEligible]
  exact i

private theorem familyDown (h : Hit Γ (family x a) d) (j : Pf Γ (entry x y c) e) :
    Pf Γ (family y a) (max d e+256) := by
  let P := andF (.mem x.succ 0) (clean a.succ 0)
  have r := h.opened.right
  have l := (r.atSlot x.succ).ap h.opened.left.pf
  have i := (l.atSlot y.succ).atSlot c.succ
  have e' : Pf (P :: Γ.map (rename Fin.succ)) (entry x.succ y.succ c.succ) e :=
    Force.carry (added P Γ) j
  have mem := (i.ap e').left.pf
  apply pad (d:=max d (max e 40+80)+48) _ (by omega)
  refine h.elim (e:=max e 40+80) ?_ (of_decide_eq_true rfl)
  rw [renFamily]
  apply Goal.raise (d:=max (max 31 e+1+24) 24+24+12) _ (by omega)
  apply Goal.witness (P:=andF (.mem y.succ.succ 0) (clean a.succ.succ 0)) 0
  rw [Line.rename_and]
  exact (done mem).leftRight (done r.pf)

private theorem certifiedDown (h : Hit Γ (certified x t) d) (j : Pf Γ (entry x y c) e)
    (size : depth (certified y t) ≤ 430) :
    Pf Γ (certified y t) (max d e + 420) := by
  let P := andF (carrier 0 t.succ) (family x.succ 0)
  have i := h.opened.left
  have hit := familyDown h.opened.right (c:=c.succ) (y:=y.succ) (Force.carry (added P Γ) j)
  apply pad (d:=max d (max 24 (max 24 e+256)+24+12)+48) _ (by omega)
  refine h.elim (e:=max 24 (max 24 e+256)+24+12) ?_ size
  rw [renCertified]
  apply Goal.witness (P:=andF (carrier 0 t.succ.succ) (family y.succ.succ 0)) 0
  rw [Line.rename_and,renCarrier,renFamily]
  exact (done i.pf).leftRight (done hit)

/-- A valid tag is unnecessary once we have the entry. -/
theorem ofEntry (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (names : Pf Γ (rename (two u t) NameTests.nameSet) e)
    (i : Pf Γ (.mem x u) 512) (j : Pf Γ (entry x y c) 24) :
    Pf Γ (.mem y u) (max (max d e) (2^100) + 4100) := by
  have given := (atName names x).left.ap i
  have dest := (atName names y).right
  have sz := dest.assume.right.size
  have low := entryRank k o given.left.pf j
  have high := certifiedDown given.right j sz
  exact pad (ap dest.pf (((done low).leftRight (done high)) dest.assume.size)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.NameChild

namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open private Line.rename_comp from Hub.ClassCost
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf Site named pad)
open Atoms.EqLogic (activeDepth)

variable {n d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y t : Fin n}

private theorem underTag {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem NameChild.ofActive (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (domain : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) e)
    (i : Pf Γ (named w x) 512) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (max (max d e) (2^100) + 4200) := by
  have hit := Hit.mk j (small (activeDepth ..))
  apply pad (d:=max 512 (max (max d e) (2^100)+4100)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+4100) ?_ (of_decide_eq_true rfl)
  have f := underTag hit
  have a := Force.carry f domain
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have ord := Force.carry f o
  rw [renOrd] at ord
  exact done (NameChild.ofEntry (k.map f) ord a (Force.carry f i)
    hit.opened.left.pf)

theorem NameClosure.ofNameSet (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (domain : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) e)
    (room : max d e + 5000 ≤ H := by decide) : NameClosure Γ w := by
  intro m Δ f h p x y _ i j
  have a := Force.carry h domain
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have ord := Force.carry h o
  rw [renOrd] at ord
  exact pad (NameChild.ofActive (k.map h) ord a i j) (by unfold H at room ⊢; omega)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNameChild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyClean
section




/-! # A clean family for the check of the number set

For z ∈ S the adjunction law gives two cases. If z ∈ S₀, then each
member of z is a tag of a member of S₀ by the first row of a check
graph and coverage. If z = U, transport membership along this equality
and use the defining tag filter on U. Thus either case supplies the
same tag property. For an entry of z, apply that property to the pair
witness and compare the two descriptions of that pair. This gives both
clauses required by the name test. Generalize over z and the coordinates.

The case split adds 20 to the old-family proof. Reading the tag and
opening the entry add 96 more. The binders cost another 16. Including
the old-family argument the height fits C+584, where C is the coverage
height 2^243 + 2^225.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W L S₀ U S t y z c : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}



theorem CleanValues.atAdjoin (h : CleanValues Γ W L S₀)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) (aj : Pf Γ (Graph.adjoin S₀ U S) 0)
    (m : Pf Γ (.mem z S) 0) (inZ : Pf Γ (.mem t z) 24) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 472) := by
  have split := (Graph.atAdjoin aj z).left.ap m
  have left : Pf (.mem z S₀ :: Γ) (tagged S₀ t) (FamilyGraph.C + 452) := by
    have i : Force.extend id Γ (.mem z S₀ :: Γ) := Atoms.EqLogic.keep (fun _ w => .tail _ w)
    exact (h.map i).taggedOf (get List.mem_cons_self) (Order.extra _ inZ)
  have right : Pf (.eq z U :: Γ) (tagged S₀ t) 106 := by
    have v : Pf (.eq z U :: Γ) (.mem t U) 81 :=
      (h.eq.push _).move (get List.mem_cons_self) (pad (Order.extra _ inZ) (by decide))
    exact takeTest (Order.extra _ tags) v
  exact Graph.casesOr split ((taggedDepth ..).le.trans (by decide)) left right

theorem CleanValues.atEntry (h : CleanValues Γ W L S₀)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) (aj : Pf Γ (Graph.adjoin S₀ U S) 0)
    (m : Pf Γ (.mem z S) 0) (u : Pf Γ (entry z y c) 0) (C : Fin n) :
    Pf Γ (entryClauses C S y c) (FamilyGraph.C + 568) := by
  let P := andF (ordered y.succ c.succ 0) (.mem 0 z.succ)
  have i := Order.added P Γ
  have q := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have j := Graph.mapAdjoin i aj
  have t' := (h.map i).atAdjoin (carryDescription i tags) j (z:=z.succ)
    (carry i m) q.opened.right.pf
  have p := cleanOfTagged (h.eq.map i) C.succ j t' q.opened.left.pf
  exact q.elim (e:=FamilyGraph.C+520) (done p) (of_decide_eq_true rfl)

/-- Adjoining the tag set to the numerical checks gives a clean family. -/
theorem clean (s : Laws Γ) (num : Pf Γ (numbers W) 48)
    (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S₀) 0)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (aj : Pf Γ (Graph.adjoin S₀ U S) 0) (C : Fin n) :
    Pf Γ (NameChild.clean C S) (2^243+2^231) := by
  have h : CleanValues Γ W L S₀ := ⟨s.nums.eq,pad num (by decide),cov,values⟩
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := (h.map f).atEntry (carryDescription f tags) (Graph.mapAdjoin f aj)
    m (y:=1) (c:=0) (get List.mem_cons_self) C.succ.succ.succ
  have goal : Goal Γ (NameChild.clean C S) (FamilyGraph.C+584) :=
    (done p).imp.all.all.imp.all
  exact pad (goal (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyClean

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckRank
section


/-! # Closure of a chosen level under check tags and their adjunction -/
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

/-- Moving the short rank calculation under a proof of a premise
    increases the larger height by at most three. -/
private theorem bind {P : HF.Formula n} (h : Pf Γ P d) (s : depth P ≤ 430)
    (t : Pf (P :: Γ) (.mem z L) e) : Pf Γ (.mem z L) (max d e+3) := by
  apply (h.cut t).enlarge _ (by omega)
  simp only [price,depth,K]
  omega

private theorem closeAt (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (max d (2^120)+208) := by
  let D := Graph.tag y t :: HF.Formula.mem y L :: level κ L :: regularF κ :: Γ
  have i : Force.extend id Γ D :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  have a : Frame D κ L :=
    ⟨k.map i,get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self))⟩
  have g : Pf D (.mem z L) (2^120+192) := a.close (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (q.map i)
  have b := bind (extra _ (extra _ (extra _ p))) (of_decide_eq_true rfl) g
  have c := bind (extra _ (extra _ mem)) (of_decide_eq_true rfl) b
  have h := bind (extra _ lev) (small (levelDepth ..)) c
  exact pad (bind reg (small (regDepth ..)) h) (by omega)

/-- Every empty set belongs to L. Nonemptiness of κ comes from regularity. -/
theorem emptyIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (e : Pf Γ (empty y) d) :
    Pf Γ (.mem y L) (max d (2^120)+1280) := by
  let D := empty y :: level κ L :: regularF κ :: Γ
  have a : Frame D κ L :=
    ⟨((k.push _).push _).push _,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self)⟩
  have g : Pf D (.mem y L) (2^100+176) := a.emptyMember (get List.mem_cons_self)
  have b := bind (extra _ (extra _ e)) (of_decide_eq_true rfl) g
  have c := bind (extra _ lev) (small (levelDepth ..)) b
  exact pad (bind reg (small (regDepth ..)) c) (by omega)

/-- If y lies in L, so does each tagged copy of y. -/
theorem tagIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) : Pf Γ (.mem t L) (max d (2^120)+1280) :=
  pad (closeAt k reg lev mem p (Or.inl rfl)) (by omega)

/-- The check name in the successor construction stays in the same level. -/
theorem adjoinIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) (aj : Pf Γ (Graph.adjoin y t z) d) :
    Pf Γ (.mem z L) (max d (2^120)+1280) := by
  let A := Graph.adjoin y t z
  have q : Target (A :: Γ) y t z := Or.inr (get List.mem_cons_self)
  have h := closeAt (k.push A) (extra A reg) (extra A lev) (extra A mem) (extra A p) q
  exact pad (bind aj (of_decide_eq_true rfl) h) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite
section




/-! # Name closure at the verifier and the prepared condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_ex)
open GraphKit.Orders (carrierF edgeF regularF)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf Site named pad get ap progressSite)
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost
open private Order.split from Hub.CodeSetOrderSyntax
open private Prepare.siteDepth from Hub.CodeOwnerNames
open private Prepared.point from Hub.CodeEquationForward

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n}
    {Ω : List (HF.Formula 1)}

namespace NameChild

private def stage (w : Site n) : HF.Formula (n+1) :=
  andF (Order.atHeight 0) (andF (rename (fun _ => 0) Source.Forcing.Realize.cofinalHeads)
    (andF (Order.describes carrierF w.carrier.succ 0)
      (andF (Order.describes edgeF w.order.succ 0)
        (rename (two w.names.succ 0) GraphKit.NameTests.nameSet))))

private theorem shape (w : Site n) : Prepared.siteAt w = ex (stage w) := by
  simp only [Prepared.siteAt,Link.orderF,Line.rename_ex,Line.rename_and,
    GraphKit.Premise.atIndex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem stageDepth (w : Site n) : depth (ex (stage w)) ≤ 760 := by
  have r := Prepare.siteDepth
  rw [Prepare.site,depth_rename] at r
  rw [←shape,Prepared.siteAt,depth_rename]
  exact r

private theorem fields (w : Site n) (k : Ground (stage w :: Γ.map (rename Fin.succ))) :
    let Δ := stage w :: Γ.map (rename Fin.succ)
    Pf Δ (ordinalFormula 0) 4507 ∧
      Pf Δ (rename (two w.names.succ 0) GraphKit.NameTests.nameSet) 96 := by
  have r := stageDepth w
  rw [depth_ex] at r
  have prf : Pf (stage w :: Γ.map (rename Fin.succ)) (stage w) 0 := get List.mem_cons_self
  obtain ⟨height,u,cap⟩ := Order.split prf ((Nat.le_add_right _ 3).trans r)
  obtain ⟨_,u,cap⟩ := Order.split u cap
  obtain ⟨_,u,cap⟩ := Order.split u cap
  obtain ⟨_,names,_⟩ := Order.split u cap
  have reg := Hit.mk (ap (k.equality.lastRegular 0) height) (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at reg
  exact ⟨reg.left.pf,names⟩

private theorem activeAt (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) d)
    (i : Pf Γ (named w x) 512) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (max d (2^101)+48) := by
  rw [shape] at h
  have f := Order.added (stage w) Γ
  have u := k.next (stage w)
  obtain ⟨ord,names⟩ := fields w u
  have a := ofActive (w:=w.map Fin.succ) (x:=x.succ) (y:=y.succ) u ord names
    (Force.carry f i) (Atoms.EqLogic.carryActive f j)
  have cap : price (ex (stage w)) + 64 ≤ Force.K :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (stageDepth w)) 24) 64).trans
      (by decide)
  exact h.exE (q:=named w y) (pad (e:=2^101) a (by decide)) cap (of_decide_eq_true rfl)

end NameChild

/-- Open the common height and its name set only for the duration of the child proof. -/
theorem NameClosure.ofOrder (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) d)
    (cap : d+48 ≤ H := by decide) : NameClosure Γ w := by
  intro m Δ f a p x y _ i j
  have u := Force.carry a h
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  exact pad (NameChild.activeAt (k.map a) u i j) (by unfold H at cap ⊢; omega)

theorem NameClosure.atSite (h : Inputs Ω) :
    NameClosure (SetProof.atSite Ω) progressSite := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,source h.meet,levelsOf (source h.levels)⟩
  have i : Pf (SetProof.atSite Ω) Prepare.site 0 := get List.mem_cons_self
  intro m Δ f a
  exact NameClosure.ofOrder (Γ:=SetProof.atSite Ω) (w:=progressSite) (d:=0)
    (k.push Prepare.site) i (by decide) a

theorem NameClosure.ofInputs (h : Inputs Ω) : NameClosure (Atoms.context Ω) Atoms.site := by
  have i : Force.extend Atoms.old (SetProof.atSite Ω) (Atoms.context Ω) :=
    fun _ a => List.mem_map_of_mem a
  intro m Δ f a
  exact NameClosure.atSite h (Force.comp i a)

theorem NameClosure.atLocal (h : Inputs Ω) (R : HF.Formula 6) :
    NameClosure (Prepared.localAt Ω R) Prepared.location := by
  have i : Force.extend Prepared.point (SetProof.atSite Ω) (Prepared.localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  intro m Δ f a
  exact NameClosure.atSite h (Force.comp i a)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteData
section




/-! # Names and levels needed by the construction of the check of all numbers

Open the last order witness and keep its own height t throughout. The
eight graph witnesses supply κ, the lower level L and the comparison
κ ∈ t. The first stage gives a level computation M at t. The number
set W is the witness of the graph's above-omega clause. Consume these
witnesses locally with the data below before returning to the site.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

structure Data (Γ : List (HF.Formula n)) (w : Site n) (W κ L t M : Fin n) : Prop where
  low : CheckRank.Frame Γ κ L
  high : CheckRank.Frame Γ t M
  small : Pf Γ (.mem W κ) 24
  rise : Pf Γ (.mem κ t) 24
  nums : Pf Γ (numbers W) 48
  carrier : Pf Γ (Order.describes carrierF w.carrier t) 0
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 0

theorem Data.map (h : Data Γ w W κ L t M) (i : Force.extend f Γ Δ) :
    Data Δ (w.map f) (f W) (f κ) (f L) (f t) (f M) := by
  have c := carry i h.carrier
  have b := carry i h.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.low.map i,h.high.map i,carry i h.small,carry i h.rise,
    carryNumbers i h.nums,c,b⟩

/-- A continuation holds after arbitrary extensions, including identification of slots. -/
def Use (Γ : List (HF.Formula n)) (w : Site n) (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L t M, Data Δ (w.map f) W κ L t M → Pf Δ (rename f q) d

theorem Use.map (h : Use Γ w q d) (i : Force.extend f Γ Δ) :
    Use Δ (w.map f) (rename f q) d := by
  intro l Θ g j W κ L t M a
  rw [Line.rename_comp]
  exact h (comp i j) W κ L t M a

/-- The six fields which precede the choice of W and M. -/
structure Basis (Γ : List (HF.Formula n)) (w : Site n) (κ L t : Fin n) : Prop where
  ground : Ground Γ
  regular : Pf Γ (regularF κ) 8192
  levelAt : Pf Γ (level κ L) 8192
  last : Pf Γ (regularF t) 8192
  rise : Pf Γ (.mem κ t) 8192
  carrier : Pf Γ (Order.describes carrierF w.carrier t) 8192
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 8192

theorem Basis.map (h : Basis Γ w κ L t) (i : Force.extend f Γ Δ) :
    Basis Δ (w.map f) (f κ) (f L) (f t) := by
  have r := carry i h.regular
  have l := carry i h.levelAt
  have a := carry i h.last
  have c := carry i h.carrier
  have b := carry i h.names
  rw [renReg] at r a
  rw [renLevel] at l
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.ground.map i,r,l,a,carry i h.rise,c,b⟩

open private renameId from Hub.CodeSetBlock

/-- Supply the six derived fields simultaneously to the short hypotheses
of the rank calculations. Only the maximum of their heights is charged. -/
theorem Basis.run (h : Basis Γ w κ L t) (l : Pf Γ (level t M) 0)
    (i : Pf Γ (.mem W κ) 24) (num : Pf Γ (numbers W) 24)
    (body : Use Γ w q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF t :: HF.Formula.mem κ t ::
    Order.describes carrierF w.carrier t :: rename (two w.names t) GraphKit.NameTests.nameSet :: Γ
  have incl : ∀ u ∈ Γ, u ∈ A := fun _ r => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ r)))))
  have j := Atoms.EqLogic.keep incl
  have k := h.ground.map j
  have data : Data A w W κ L t M := {
    low := ⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩
    high := ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken incl) (by decide)⟩
    small := i.weaken incl
    rise := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    nums := pad (num.weaken incl) (by decide)
    carrier := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    names := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) }
  have r := body j W κ L t M data
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.regular
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.levelAt
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.last
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.rise
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.carrier
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.names
  exact get hu

def above (κ : Fin n) := ex (andF (.mem 0 κ.succ) (numbers 0))

theorem Basis.withSets (h : Basis Γ w κ L t) (low : Pf Γ (above κ) 8192)
    (high : Pf Γ (ex (level t.succ 0)) 8192) (sm : price q + 64 ≤ K)
    (body : Use Γ w q d) : Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let q' := rename Fin.succ q
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  let A := p :: Γ.map (rename Fin.succ)
  let r := level t.succ.succ 0
  have j := Atoms.Mem.bind (Γ:=A) (a:=r)
  have cap : price (above κ) + 64 ≤ K := by
    have b := numbersDepth (0 : Fin (n+1))
    rw [price,above,depth_ex,depth_and,depth]
    unfold K
    omega
  have a : Pf A p 0 := get List.mem_cons_self
  have b : price p ≤ K := by
    rw [price,above,depth_ex] at cap
    unfold p price
    omega
  have u := ((h.map i).map j).run (M:=0) (W:=1) (get List.mem_cons_self)
    (carry j (a.left b)) (carryNumbers j (a.right b)) (Use.map (Use.map body i) j)
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have g : price (ex r) + 64 ≤ K := by
    have b := levelDepth t.succ.succ 0
    rw [price,depth_ex]
    unfold r K
    omega
  have size : price q' + 64 ≤ K := by
    unfold q'
    rw [price,depth_rename]
    exact sm
  have e := v.exE (q:=q') u g size
  exact pad (low.exE (q:=q) e cap sm) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteData

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds
section




/-! # Rank bounds for the graph and the check of the number set

If W ∈ κ then x ∈ W implies x ∈ κ by transitivity, and hence x ∈ L.
Choose an intermediate r with κ ∈ r ∈ t. A pair of two members of L
therefore belongs to M. For the family itself, every subset of L has
all its elements in the level at κ. Thus κ witnesses the bound at t.
Neither argument uses the description of W as the set of numbers. -/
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

variable {M W U p : Fin n}

theorem Frame.layer (a : Frame Γ κ L) : Rank.Layer Γ κ := by
  have s : depth (ex (level κ.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have u := levelDepth κ.succ 0
    omega
  have v : Pf Γ (ex (level κ.succ 0)) 36 := by
    refine Deriv.exI L ?_ (fits s)
    rw [renLevel]
    exact a.lev
  exact ⟨a.ground,pad (ordOfReg a.reg) (by decide),pad v (by decide),s⟩

theorem memberIn (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (i : Pf Γ (.mem y L) e) : Pf Γ (.mem y M) (max (max d e) (2^120)+1280) := by
  have h := lowerOfIn a.layer.unif (inOfMem a.lev i)
  have g := liftBound (ordOfReg b.reg) j h
  exact pad (ap (b.values.character y).right.pf g) (by omega)

theorem subsetIn (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (s : Pf Γ (sub U L) e) : Pf Γ (.mem U M) (max (max d e) (2^120)+1280) := by
  let q := HF.Formula.mem 0 U.succ
  have h := carry (added q Γ) a.lev
  rw [renLevel] at h
  have z : Hit Γ (sub U L) e := ⟨s,of_decide_eq_true rfl⟩
  have low := inOfMem h z.fresh.start.pf
  have r := (done low).imp.all (small (boundedDepth U κ))
  exact pad (ap (b.values.character U).right.pf (lowerOfBound j r)) (by omega)

private theorem pairAt (a : Frame Γ κ L) (b : Frame Γ t M)
    (j : Pf Γ (.mem κ t) 24) (i : Pf Γ (.mem W κ) 24)
    (m : Pf Γ (.mem x W) 0) (l : Pf Γ (.mem y L) 0) (u : Pf Γ (ordered x y p) 0) :
    Pf Γ (.mem p M) (2^120+48) := by
  have st := b.limit j
  let P := andF (.mem κ.succ 0) (.mem 0 t.succ)
  have f := added P Γ
  have low := a.layer
  have mid := (b.map f).below st.opened.right.pf
  have hi := b.layer.map f
  have x' := low.contains (trans (ordOfReg a.reg) i m)
  have y' := inOfMem a.lev l
  have k := carry f u
  rw [Graph.orderedEq] at k
  have h := Rank.pairRank (low.map f) mid hi st.opened.left.pf st.opened.right.pf
    (Hit.mk (pad k (by decide)) ((Graph.ordDepth ..).trans (by decide)))
    (Rank.carryIn f x') (pad (Rank.carryIn f y') (by decide))
  have out := memOfIn hi.unif (b.map f).lev h
  refine st.elim (p:=HF.Formula.mem p M) (e:=2^120) ?_ (of_decide_eq_true rfl)
  exact (done out).raise (by decide)

theorem pairBound (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (i : Pf Γ (.mem W κ) d) (h : d ≤ 2^219) : FamilyGraph.PairBound Γ M W L := by
  intro m Δ f ext x y p mx my ord
  let D := HF.Formula.mem (f W) (f κ) :: HF.Formula.mem (f κ) (f t) :: Δ
  have k : Force.extend id Δ D := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h' := pairAt (a.map (comp ext k)) (b.map (comp ext k))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra _ (extra _ mx)) (extra _ (extra _ my)) (extra _ (extra _ ord))
  have j' : Pf Δ (.mem (f κ) (f t)) d := carry ext j
  have i' : Pf Δ (.mem (f W) (f κ)) d := carry ext i
  apply ((h'.impI.impI.mp j').mp i').enlarge (of_decide_eq_true rfl)
  omega

theorem atFamily {w : Force.Site n} (a : FamilySite.Data Γ w W κ L t M) :
    FamilyGraph.PairBound Γ M W L :=
  pairBound a.low a.high a.rise a.small (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
section



/-! # Membership of the tag set in the final name domain

The tag separation bounds every member of U by L. Since κ ∈ t,
the lower level L therefore suffices to put U itself in the final
level M. Adjoin U to the value set S₀. Once this enlarged set is
clean for the actual carrier, it witnesses the family clause for U.
The carrier description from the same site supplies the outer witness.
Apply the reverse direction of the name-set description and discharge
the fresh set by existential elimination. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Force (Pf Site named get pad ap carry)
open Order.Compose (Goal done sub inOfMem)
open CheckSeparation

open private Line.rename_and from Hub.ClassCost
variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {W κ L t M S₀ U S : Fin n}

private theorem tagSubset (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) :
    Pf Γ (sub U L) 57 := by
  let i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have e := takeBound (x:=0) (carryDescription i tags) (get (d:=0) List.mem_cons_self)
  exact (done e).imp.all (of_decide_eq_true rfl)

theorem liveFromClean (a : FamilySite.Data Γ w W κ L t M)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (mem : Pf Γ (.mem U S) 27) (cl : Pf Γ (NameChild.clean w.carrier S) d) :
    Pf Γ (named w U) (max d (2^120)+1500) := by
  have i := CheckRank.subsetIn a.low a.high a.rise (tagSubset tags)
  have l := inOfMem a.high.lev i
  have h := (NameChild.atName a.names U).right
  have fam : Goal Γ (NameChild.family U w.carrier) (max 27 d+36) := by
    refine Goal.witness (P:=andF (.mem U.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done mem).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified U t) (max 0 (max 27 d+36)+36) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 t.succ) (NameChild.family U.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.carrier).leftRight fam
  have ok := ((done l).leftRight witness) h.assume.size
  exact pad (ap h.pf ok) (by omega)

theorem liveAtAdjoin (k : Laws Γ) (a : FamilySite.Data Γ w W κ L t M)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (cl : Pf (Graph.adjoin S₀.succ U.succ 0 :: Γ.map (rename Fin.succ))
      (NameChild.clean w.carrier.succ 0) (2^243+2^231)) :
    Pf Γ (named w U) (2^243+2^232) := by
  let P := Graph.adjoin S₀.succ U.succ 0
  let i := Order.added P Γ
  have adj : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := Graph.newMember (k.nums.eq.map i) adj
  have l := liveFromClean (a.map i) (carryDescription i tags) m cl
  have e := Graph.adjoinExists k.nums.eq k.pair k.unions S₀ U
  exact pad (e.exE (q:=named w U) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyLive
section



/-! # The check of the number set belongs to the name domain

Apply cleanliness inside the fresh adjunction branch. The coverage
and both defining separations are stable under this extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site named get carry)
open CheckSeparation
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {W κ L t M S₀ U : Fin n}

theorem live (k : Laws Γ) (a : FamilySite.Data Γ w W κ L t M)
    (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S₀) 0)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) :
    Pf Γ (named w U) (2^243+2^232) := by
  apply liveAtAdjoin k a tags
  let i := Order.added (Graph.adjoin S₀.succ U.succ 0) Γ
  have c := carry i cov
  rw [renCovered] at c
  exact clean (k.map i) (a.map i).nums c (carryDescription i values)
    (carryDescription i tags) (get List.mem_cons_self) w.carrier.succ

end Q5Bounds.Frontend.SetProof.Decide.Family
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyLive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraph
section


/-! # The separated graph of checks is good

For each (x,y) in G, lookup supplies x in W and a check of x by y.
Open its good witness g. Both equations at (x,y) only require entries
in g at children b of x. The child lemma puts precisely those entries
in G, preserving the chosen child output. The first equation retains
the tag of that output and the second retains the implication for
every tag. No containment of the whole witness graph in G is used.

The proof of a child entry costs C+512. Preserving an output adds 88
at most, and preserving the full reason adds another 100. The final
existential elimination, row introductions and abstraction of the
coordinates fit C+1024. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force
open CheckSeparation (describe covered)
open Order.Compose (Hit Goal done)
open private Graph.sameWitness from Hub.CodeNumericCheck
variable {n d : Nat} {Γ : List (HF.Formula n)} {M W L G x y b g t : Fin n}

private theorem transferOutput {P : HF.Formula (n+1)} (a : Data Γ M W L G)
    (xw : Pf Γ (.mem x W) 2100) (bx : Pf Γ (.mem b x) 24) (o : Pf Γ (Graph.good g) 24)
    (r : Hit Γ (ex (andF (entry g.succ b.succ 0) P)) d) :
    Goal Γ (ex (andF (entry G.succ b.succ 0) P)) (max d C+600) := by
  apply Goal.raise (Graph.sameWitness (e:=C+536) r ?_) (by omega)
  intro Δ i l
  have k := carry i o
  rw [Graph.goodMap] at k
  have h := (a.map i).child (carry i xw) (carry i bx) k l.left.pf
  exact Goal.raise ((done h).leftRight (done l.right.pf)) (by decide)

private theorem transferReason (a : Data Γ M W L G)
    (xw : Pf Γ (.mem x W) 2100) (o : Pf Γ (Graph.good g) 24)
    (r : Hit Γ (Graph.reason g x t) d) : Goal Γ (Graph.reason G x t) (max d C+700) := by
  apply Goal.raise (Graph.sameWitness (e:=C+624) r ?_) (by omega)
  intro Δ i l
  have k := carry i o
  rw [Graph.goodMap] at k
  have h := transferOutput (b:=0) (a.map i) (carry i xw) l.left.pf k l.right
  exact Goal.raise ((done l.left.pf).leftRight h) (by decide)

private theorem transferRows (a : Data Γ M W L G) (xw : Pf Γ (.mem x W) 2100)
    (o : Pf Γ (Graph.good g) 24) (row : Pf Γ (entry g x y) 24) :
    Pf Γ (Graph.rows G x y) (C+800) := by
  have r := Hit.mk (Graph.rowsAt o row) (Graph.rowsDepth ..)
  have one : Goal Γ (Graph.firstRow G x y) (C+730) := by
    have i := Order.added (.mem 0 y.succ) Γ
    have k := carry i o
    rw [Graph.goodMap] at k
    have h := transferReason (x:=x.succ) (t:=0) (a.map i) (carry i xw) k r.left.fresh.start
    exact Goal.raise h.imp.all (by decide)
  have two : Goal Γ (Graph.secondRow G x y) (C+730) := by
    have i := Order.added (.mem 0 x.succ) Γ
    have k := carry i o
    rw [Graph.goodMap] at k
    have h := transferOutput (x:=x.succ) (b:=0) (a.map i) (carry i xw)
      (get List.mem_cons_self) k r.right.fresh.start
    exact Goal.raise h.imp.all (by decide)
  exact pad (one.leftRight two (Graph.rowsDepth ..)) (by decide)

theorem Data.row (a : Data Γ M W L G) (r : Pf Γ (entry G x y) 0) :
    Pf Γ (Graph.rows G x y) (C+848) := by
  have h := Hit.mk (lookup a.eq a.desc r) (factsDepth ..)
  have chk := h.right.right
  rw [Graph.checkEq] at chk
  let P := andF (Graph.good 0) (entry 0 x.succ y.succ)
  have i := Order.added P Γ
  have xw : Pf Γ (.mem x W) 2100 := pad h.left.pf (by decide)
  have out := transferRows (a.map i) (carry i xw) chk.opened.left.pf chk.opened.right.pf
  apply pad (d:=max 2096 (C+800)+48) _ (by decide)
  refine chk.elim (e:=C+800) ?_ (Graph.rowsDepth ..)
  rw [Graph.rowsMap]
  exact done out

theorem build (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (bound : PairBound Γ M W L) (desc : Pf Γ (describe .graph M W L G) 0)
    (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) (2^243+2^225)) :
    Pf Γ (Graph.good G) (2^243+2^226) := by
  have a : Data Γ M W L G := ⟨E,pair,bound,desc,nums,cov⟩
  exact pad (Graph.goodOf (d:=C+848) G (fun i _ _ r => (a.map i).row r)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNameLevel
section



/-! # The first stage supplies a level computation at the final ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.NameLevel
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (certificateFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf K get ap pad)
open private Line.rename_ex Line.rename_comp
  from Hub.ClassCost
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.size
  Given.left Given.right Given.split space
  from Hub.CodeEquationForward
open private Prepared.Bearing.anchorDepth from Hub.ForcingPinnedTest
variable {n d : Nat} {Γ : List (HF.Formula n)} {κ t : Fin n}

private theorem size (t : Fin n) : depth (ex (level t.succ 0)) ≤ 430 := by
  rw [depth_ex]
  have a := levelDepth t.succ 0
  omega

private def Extract (p : HF.Formula n) (t : Fin n) (d : Nat) :=
  ∀ {Δ : List (HF.Formula n)}, Given Δ p 0 → Pf Δ (ex (level t.succ 0)) d

private theorem openOne {p : HF.Formula (n+1)} (a : Extract p t.succ d) :
    Extract (ex p) t (d+48) := by
  intro Δ h
  have r := Given.size h
  rw [depth_ex] at r
  have i : Given (p :: Δ.map (rename Fin.succ)) p 0 :=
    Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans r)
  refine pad ((Given.pf h).exE (q:=ex (level t.succ 0)) (e:=d) ?_
    (space (Given.size h)) (Order.room (size t))) (by omega)
  rw [Line.rename_ex,renLevel]
  exact a i

private def body : HF.Formula 7 :=
  andF (ordinalFormula 4) <| andF (level 5 1) <|
    andF (level 4 0) <| andF (rename (three 1 0 3) certificateFormula) <|
    andF (entry 3 6 2) <| andF (.mem 5 2) (.all (.imp (.mem 0 7) (entry 4 0 0)))

private def block := ex (ex (ex (ex (ex body))))

private theorem inner : Extract body 5 60 := by
  intro Δ a
  have p := Given.pf (Given.left (Given.right a))
  refine Deriv.exI 1 ?_ (Order.fits (size _))
  rw [renLevel]
  exact p

open private Link.part from Hub.CodeSearchSite

private theorem stageSize : depth GraphKit.stage ≤ 710 := by
  have h : depth GraphKit.Orders.both ≤ 580 :=
    (Link.part Source.Forcing.Realize.Critical.stageDepth).1
  exact (Link.part h).1.trans (by decide)

private theorem blockSize : depth block ≤ 710 := by
  have h : depth (.all stageCase) ≤ 710 := (Link.part (Link.part stageSize).2).2
  change depth (.all (.imp (ordinalFormula 0) (.imp (.mem 1 0) block))) ≤ 710 at h
  rw [depth,depth,depth] at h
  omega

set_option maxHeartbeats 400000 in
private theorem takeLevel : Pf [block] (ex (level (Fin.succ (0 : Fin 2)) 0)) 300 := by
  have h : Extract block 0 300 := openOne (n:=2) (t:=0) (openOne (n:=3) (t:=1) (openOne (n:=4) (t:=2) (openOne (n:=5) (t:=3) (openOne (n:=6) (t:=4) inner))))
  exact h (Given.mk (get List.mem_cons_self) blockSize)

/-- The first ordinal above the stage in the argument can be any larger ordinal. -/
theorem ofStage (h : Pf Γ (rename (fun _ => κ) GraphKit.stage) d)
    (o : Pf Γ (ordinalFormula t) d) (i : Pf Γ (.mem κ t) d) :
    Hit Γ (ex (level t.succ 0)) (d+352) := by
  have r : depth GraphKit.stage ≤ 710 := stageSize
  have g := Given.mk h ((depth_rename ..).le.trans r)
  have j := Given.right (Given.split (Given.right (Given.split g)))
  have p := (Given.pf j).specialise t (by
    have s := Given.size j
    rw [depth_rename] at s
    exact (Nat.le_add_right _ 64).trans (space s))
  let f : Fin 2 → Fin n := Fin.cases t (fun _ => κ)
  have a : Pf Γ ((ordinalFormula t).imp ((HF.Formula.mem κ t).imp (rename f block))) (d+50) := p
  have c : Pf Γ (rename f block) (d+52) := pad (ap (ap a o) i) (by omega)
  have e := takeLevel.supply (Δ:=Γ) (f:=f) (e:=d+52) le_rfl (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact c)
  rw [Line.rename_ex,renLevel] at e
  exact ⟨e,size t⟩

open Prepared.Bearing (anchor)

/-- Use the stage at κ, the five links and ordinality at b of the very same graph. -/
theorem ofAnchor {a : Fin 8 → Fin n} (h : Pf Γ (rename a anchor) 0) :
    Hit Γ (ex (level (a 6).succ 0)) 1024 := by
  have i := Given.mk h ((depth_rename a anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have s := Given.left (Given.split u)
  have k := Given.left (Given.split s)
  rw [Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 672 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have t := Given.right (Given.split s)
  have v := Given.right (Given.split t)
  have w := Given.right (Given.split v)
  have y := Given.right (Given.split w)
  have b := Given.right (Given.split y)
  rw [Premise.atIndex,Line.rename_comp] at b
  have ord : Pf Γ (ordinalFormula (a 6)) 216 :=
    Given.pf (Given.left (Given.split (Given.left (Given.split b))))
  have c := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) (a 6)) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have v₅ : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  exact ofStage st (pad ord (by decide)) (pad v₁ (by decide))

theorem inGraph (Ω : List (HF.Formula 1)) :
    Hit (Prepared.Bearing.withGraph Ω) (ex (level (Fin.succ (6 : Fin 9)) 0)) 1024 :=
  ofAnchor (a:=Fin.castSucc) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Decide.NameLevel
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNameLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteGraph
section



/-! # Reading the two levels and the numbers from the last-height graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Theory (ordinalFormula)
open private Given Given.mk Given.pf Given.size Given.left Given.right Given.split
  from Hub.CodeEquationForward

structure Head (Γ : List (HF.Formula n)) (w : Site n) (t : Fin n) : Prop where
  ground : Ground Γ
  height : Pf Γ (atHeight t) 24
  carrier : Pf Γ (describes carrierF w.carrier t) 72
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 96

theorem Head.map (h : Head Γ w t) (i : Force.extend f Γ Δ) :
    Head Δ (w.map f) (f t) := by
  have j := carry i h.height
  have c := carry i h.carrier
  have b := carry i h.names
  rw [atHeight,Line.rename_comp] at j
  rw [describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.ground.map i,j,c,b⟩

def graph := GraphKit.Premise.data GraphKit.Orders.both
  (GraphKit.Clause.laws Source.Forcing.Realize.tests.clauses)

def link (a : Fin 8 → Fin n) (t : Fin n) :=
  andF (.eq (a 6) t) (rename a graph)

private theorem omegaField (a : Fin 8 → Fin n) :
    rename a (GraphKit.Premise.atIndex GraphKit.Premise.aboveOmega 1) = above (a 1) := by
  rw [GraphKit.Premise.atIndex,Line.rename_comp]
  rfl

/-- The equality at the front of the graph moves the last link alone.
The site carrier and name set stay at t. -/
theorem Head.fromGraph {a : Fin 8 → Fin n} (h : Head Γ w t)
    (r : Pf Γ (link a t) 0) (size : depth (link a t) ≤ 710)
    (sm : price q + 64 ≤ K) (body : Use Γ w q d) : Pf Γ q (8192+d+96) := by
  have root := Given.mk r size
  have eq : Pf Γ (.eq (a 6) t) 24 := Given.pf (Given.left root)
  have g := Given.right root
  have k := Given.left (Given.split (Given.left (Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 5000 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have reg : Pf Γ (regularF (a 1)) 8192 :=
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split k))))) (by decide)
  have hi := ap (h.ground.equality.lastRegular t) h.height
  have shown := Hit.mk hi (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at shown
  have ord : Pf Γ (ordinalFormula t) 4507 := shown.left.pf
  have tail := Given.right (Given.split g)
  have c := Given.left (Given.split tail)
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) t) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have vb : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₅ := ap (h.ground.equality.mem (h.ground.equality.refl (a 5)) eq) vb
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  have upper := NameLevel.ofStage st (pad ord (by decide)) (pad v₁ (by decide))
  have fixed := Given.right (Given.split (Given.right (Given.split tail)))
  have lev := Given.pf (Given.left (Given.split (Given.left (Given.split fixed))))
  rw [Line.rename_comp,SetArithmetic.two_map] at lev
  have nums := Given.pf (Given.left (Given.split (Given.right (Given.split fixed))))
  rw [omegaField] at nums
  have b : Basis Γ w (a 1) (a 7) t :=
    ⟨h.ground,reg,pad lev (by decide),pad hi (by decide),pad v₁ (by decide),
      pad h.carrier (by decide),pad h.names (by decide)⟩
  exact b.withSets (pad nums (by decide)) (pad upper.pf (by decide)) sm body

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeFamilySite
section


/-! # Producing the live family in the original atomic context

The site contributes one height, then eight graph parameters. Only
the number set and the top level still need to be opened in that graph.
All eleven witnesses are discharged before the family is returned.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

open Prepared (telescope telescopeDepth shiftSlots openBlock)

open private Order.split from Hub.CodeSetOrderSyntax

private def slots (n : Nat) (i : Fin 8) : Fin (n+8) :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left _ _)⟩

private theorem heightShape (t : Fin n) :
    Order.atHeight t = telescope n 8 (link (slots n) (shiftSlots n 8 t)) := by
  simp only [Order.atHeight,Link.lastHeight,telescope,Line.rename_ex,Line.rename_and,
    Line.rename_comp,link]
  iterate 8 apply congrArg ex
  refine congrArg₂ andF rfl ?_
  apply congrArg (fun g => rename g graph)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem Head.run (h : Head Γ w t) (sm : price q + 64 ≤ K)
    (body : Use Γ w q d) : Pf Γ q (8192+d+483) := by
  let s := shiftSlots n 8
  let p := link (slots n) (s t)
  have b : depth (Order.atHeight t) ≤ 710 := by
    rw [Order.atHeight,depth_rename]
    exact Order.lastDepth
  have a := h.height
  rw [heightShape] at a b
  have cap : price (telescope n 8 p) + 64 ≤ K := by
    unfold p s price K
    omega
  rw [telescopeDepth] at b
  have low : depth p ≤ 710 := by unfold p s; omega
  have i : Force.extend s Γ (p :: Γ.map (rename s)) :=
    fun _ u => .tail _ (List.mem_map_of_mem u)
  have sm' : price (rename s q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have e := (h.map i).fromGraph (a:=slots n) (get List.mem_cons_self) low sm' (body.map i)
  exact pad (openBlock (m:=8) (u:=p) (v:=q) a e cap sm) (by omega)

/-- Eliminate the entire order and graph scope for a goal in the original slots. -/
theorem withData (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) 0)
    (sm : price q + 64 ≤ K) (body : Use Γ w q d) : Pf Γ q (8192+d+531) := by
  rw [NameChild.shape] at h
  have r := NameChild.stageDepth w
  have cap : price (ex (NameChild.stage w)) + 64 ≤ K := by
    unfold price K
    omega
  rw [depth_ex] at r
  let A := NameChild.stage w
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  obtain ⟨last,u,c⟩ := Order.split a ((Nat.le_add_right _ 3).trans r)
  obtain ⟨_,u,c⟩ := Order.split u c
  obtain ⟨car,u,c⟩ := Order.split u c
  obtain ⟨_,names,_⟩ := Order.split u c
  have head : Head (A :: Γ.map (rename Fin.succ)) (w.map Fin.succ) 0 :=
    ⟨k.map i,last,car,names⟩
  have sm' : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  exact pad (h.exE (q:=q) (head.run sm' (body.map i)) cap sm) (by omega)

/-- The bound leaves room below 2^244 for the two numerical laws. -/
theorem build {Ω : List (HF.Formula 1)} (h : Inputs Ω)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin 16 → Fin m},
      Force.extend f (Atoms.context Ω) Δ → ∀ W κ L t M,
      Data Δ (Atoms.site.map f) W κ L t M → Pf Δ (rename f family) (2^244-65536)) :
    Pf (Atoms.context Ω) family (2^244) := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,source h.meet,levelsOf (source h.levels)⟩
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ a => List.mem_map_of_mem a
  have original : Pf (atSite Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have site := carry i original
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at site
  have sm : price family + 64 ≤ K := by
    have r := familyDepth
    unfold price K
    omega
  exact pad (withData (w:=Atoms.site) (d:=2^244-65536) ((k.push Prepare.site).map i)
    site sm body) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeFamilySite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckEmpty
section




/-! # A witness graph for the empty check

For an empty set a use Pairing to form p = ⟨a,a⟩ and the singleton
graph g = {p}. The two clauses for the row (a,a) are vacuous because
both start with membership in a. Any entry (x,y) of g has a pair code
t ∈ g. Hence t = p. The ordinary equality rules transport that code
and identify x and y with the respective coordinates of p. Transport
the two row clauses along these equalities. This proves goodness of g,
and its entry (a,a) gives the required check.

The proof uses the graph transport lemmas for adjoining a row. Starting
with an empty proof of height d, budget d+48 for the two clauses,
d+1800 for goodness and d+2048 for the check including both choices.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a g p x y z D L W : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Atoms.Equation (makeSet openOne)

theorem vacuous {t : HF.Formula (n+1)} (h : Pf Γ (empty a) d) :
    Goal Γ (.all (.imp (.mem 0 a.succ) t)) (d+19) := by
  intro size
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  have neg : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) .bot) (d+2) :=
    h.fresh.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have bad : Pf Δ .bot (d+3) := ap (Order.extra _ neg) (get (d:=0) List.mem_cons_self)
  apply (Order.extra (t.imp .bot) bad).impI.classical.impI.allI.enlarge _ (by omega)
  simp only [price,depth,K] at size ⊢
  omega

theorem emptyRows (g : Fin n) (h : Pf Γ (empty a) d) :
    Pf Γ (Graph.rows g a a) (d+48) := by
  have l : Goal Γ (Graph.firstRow g a a) (d+19) := vacuous h
  have r : Goal Γ (Graph.secondRow g a a) (d+19) := vacuous h
  exact pad (l.leftRight r (Graph.rowsDepth ..)) (by omega)

theorem singletonRows (E : Order.EqEnv Γ) (pair : Pf Γ (ordered a a p) 0)
    (s : Pf Γ (doubleton p p g) 0) (row : Pf Γ (Graph.rows g a a) d)
    (u : Pf Γ (entry g x y) 0) :
    Pf Γ (Graph.rows g x y) (d+1700) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 g.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have ent := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have l := carry i pair
  have r := carry i row
  rw [Graph.orderedEq] at l
  rw [Graph.rowsMap] at r
  have b : Pf Δ (doubleton p.succ p.succ g.succ) 48 := pad (carry i s) (by decide)
  have eq := Order.singletonOut b ent.opened.right.pf
  let Q := HF.Formula.eq 0 p.succ
  have v := Graph.changePair ((E.map i).push Q) (Order.extra Q ent.opened.left.pf)
    (get List.mem_cons_self)
  have w : Pf Δ (ordered x.succ y.succ p.succ) 403 := by
    apply (v.impI.mp eq).enlarge _ (by decide)
    have bound := Graph.ordDepth x.succ y.succ p.succ
    simp only [price,K,depth,Q]
    omega
  have z := Graph.relabelRows (E.map i) l w r
  apply pad (d:=max 0 (d+1652)+48) _ (by omega)
  refine ent.elim (e:=d+1652) ?_ (Graph.rowsDepth ..)
  rw [Graph.rowsMap]
  exact done (pad z (by omega))

theorem singletonCheck (E : Order.EqEnv Γ) (h : Pf Γ (empty a) d)
    (pair : Pf Γ (ordered a a p) 0) (s : Pf Γ (doubleton p p g) 0) :
    Pf Γ (checkAt a a) (d+1850) := by
  have good : Pf Γ (Graph.good g) (d+1748+10) := by
    apply Graph.goodOf
    intro m Δ f i x y u
    have l := carry i pair
    rw [Graph.orderedEq] at l
    have r : Pf Δ (empty (f a)) d := carry i h
    exact singletonRows (E.map i) l (carry i s) (emptyRows (f g) r) u
  have entry := Graph.entryIntro pair (E.leftMem (pad s (by decide)))
  exact pad (Graph.checkOfGood good entry) (by omega)

/-- Pairing suffices for the check at an empty set. -/
theorem check (E : Order.EqEnv Γ) (P : Order.pairLaw n ∈ Γ) (h : Pf Γ (empty a) d) :
    Pf Γ (checkAt a a) (d+2048) := by
  have cost := Graph.ordDepth a.succ a.succ 0
  have b : depth (Order.pairs a a) ≤ 256 := by rw [Order.pairs, depth_ex]; omega
  refine pad (openOne (q:=checkAt a a) (e:=d+1900) (Order.makePairs P a a) b
    ((CheckSeparation.checkHeight ..).le.trans (by decide)) ?_) (by omega)
  intro Δ i pair
  rw [renCheck]
  refine pad (openOne (q:=checkAt a.succ a.succ) (e:=d+1850) (makeSet (i _ P) 0 0)
    (of_decide_eq_true rfl) ((CheckSeparation.checkHeight ..).le.trans (by decide)) ?_) (by omega)
  intro Λ j s
  rw [renCheck]
  have o := carry j pair
  rw [Graph.orderedEq] at o
  exact singletonCheck (g:=0) (E.map (comp i j)) (carry (comp i j) h) o s

end Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckEmpty

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckEmptyBase
section




/-! # The empty member of the separated check domain

Choose an empty a from the inductive seed. Extensionality shows that
a is a number, so a ∈ W. The level at the regular stage contains a.
The singleton check graph thus supplies a check in L. The family
membership rule combines this with the inclusion and uniqueness clauses
to place a in D, witnessing the first inductiveness clause.

The membership rule gives height 2^243+200. The existential costs 36
more and the choice of a from the seed costs another 48. These fit the
allowance 2^243+512.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force (Pf pad)
open Order.Compose (Goal done)
open CheckSeparation
open private Line.rename_and from Hub.ClassCost
variable {n : Nat} {Γ : List (HF.Formula n)} {a D L W κ : Fin n}

/-- Witness the check in the same level as the empty set. -/
theorem inLevel (E : Order.EqEnv Γ) (P : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (empty a) 24) (l : Pf Γ (.mem a L) (2^100+176)) :
    Pf Γ (hasCheck L a) (2^220) := by
  have v : Goal Γ (hasCheck L a) (2^100+212) := by
    refine Goal.witness a ?_
    rw [Line.rename_and,renCheck,rename]
    exact (done l).leftRight (done (check E P h))
  apply pad (v ?_) (by decide)
  simp only [hasCheck,depth_ex,depth_and,depth,checkHeight]
  decide

/-- The seed and level laws supply the initial member of D. -/
theorem base (s : Family.Laws Γ) (F : CheckRank.Frame Γ κ L) (num : Pf Γ (numbers W) 48)
    (desc : Pf Γ (describe .domain W W L D) 0) : Pf Γ (NumberCases.baseAt D) (2^243+512) := by
  refine pad (Atoms.Equation.openOne (q:=NumberCases.baseAt D) (e:=2^243+236)
    (NumberCases.obtainZero s.nums.seed) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Δ i z
  have h := pad z (show 0 ≤ 24 by decide)
  have k := s.map i
  have l := inLevel k.nums.eq k.pair h ((F.map i).emptyMember h)
  have m := k.member (carryNumbers i num) (k.nums.isZeroNumber h) l (carryDescription i desc)
  change Pf Δ (NumberCases.baseAt D.succ) (2^243+236)
  refine Goal.witness 0 ?_ (of_decide_eq_true rfl)
  exact (done h).leftRight (done m)

end Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckEmptyBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckTagPairs
section



/-! # Equality of the outputs of two Kuratowski pair constructions

For fixed coordinates the two doubleton predicates give the same
membership test at every fresh argument. Compose their forward and
backward implications and use Extensionality. To compare doubletons
of equal coordinates, first substitute in the predicate on the left.
At height d for the coordinate equalities this costs d + 156 and
Extensionality raises the bound to d + 220.

Opening both Kuratowski pair predicates gives two singleton tests,
two doubleton tests and two outer doubletons. Compare the inner tests
in parallel, then use these equalities on the outer tests. Four witness
eliminations add 192, giving d + 632. The two outer sets can coincide
with other parameters and the inner sets can coincide with one another. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {x y u v w t p a b : Fin n} {f : Fin n → Fin m}

private theorem doubleIncl (l : Pf Γ (doubleton x y t) d)
    (r : Pf Γ (doubleton x y p) e) (w : Fin n) :
    Pf Γ (.imp (.mem w t) (.mem w p)) (max d e + 30) := by
  let q := orF (.eq w x) (.eq w y)
  have atW {s : Fin n} {k : Nat} (h : Pf Γ (doubleton x y s) k) :
      Pf Γ (andF (.imp (.mem w s) q) (.imp q (.mem w s))) (k+2) :=
    (h.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  let M := HF.Formula.mem w t
  have h : Pf (M :: Γ) M 0 := get List.mem_cons_self
  have out := Order.extra M ((atW l).left (of_decide_eq_true rfl))
  have back := Order.extra M ((atW r).right (of_decide_eq_true rfl))
  exact (ap back (ap out h)).impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem sameDouble (s : GroundNaturals Γ) (l : Pf Γ (doubleton x y t) d)
    (r : Pf Γ (doubleton x y p) e) : Pf Γ (.eq t p) (max d e + 64) := by
  have l' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ t.succ) d :=
    l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ p.succ) e :=
    r.subst Fin.succ
  have both := (doubleIncl l' r' 0).andI (doubleIncl r' l' 0) (of_decide_eq_true rfl)
  have ext := CheckUnique.extAt (get (d:=0) s.ext) t p
  exact pad (ap ext ((Deriv.allI (Δ:=Γ) both).enlarge (of_decide_eq_true rfl) le_rfl)) (by omega)

private theorem renDouble (f : Fin n → Fin m) (x y t : Fin n) :
    rename f (doubleton x y t) = doubleton (f x) (f y) (f t) := rfl

theorem doubleCongr (s : GroundNaturals Γ) (l : Pf Γ (doubleton x y t) 48)
    (r : Pf Γ (doubleton u v p) 48) (exu : Pf Γ (.eq x u) d) (eyv : Pf Γ (.eq y v) d) :
    Pf Γ (.eq t p) (d+220) := by
  have k : ∀ i, Pf Γ (.eq (three x y t i) (three u v t i)) (d+2) :=
    Fin.cases (pad exu (by omega)) (Fin.cases (pad eyv (by omega))
      (Fin.cases (pad (s.eq.refl t) (by omega)) (fun i => i.elim0)))
  have cost : depth (doubleton (0 : Fin 3) 1 2) = 7 := rfl
  have move := s.eq.substitute (doubleton (0 : Fin 3) 1 2) (by rw [cost]; decide)
    (three x y t) (three u v t) k
  rw [renDouble,renDouble,cost] at move
  exact pad (sameDouble s (ap move l) r) (by omega)

open private Order.witnesses Order.scope Order.partsOf
  from Hub.CodeGroundUniversal

private theorem openParts (h : Pf Γ (ordered x y w) 24)
    (body : let Θ := Order.scope Γ x y w
      Force.extend (Fin.succ ∘ Fin.succ) Γ Θ →
      Order.Parts Θ x.succ.succ y.succ.succ w.succ.succ 1 0 →
      Pf Θ (.eq a.succ.succ b.succ.succ) d) :
    Pf Γ (.eq a b) (d+96) := by
  let P := Order.witnesses x y w
  let Δ := ex P :: Γ.map (rename Fin.succ)
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=ex P)) (Atoms.Mem.bind (a:=P))
  have m : Pf Δ (ex P) 0 := get List.mem_cons_self
  have r := body i (Order.partsOf List.mem_cons_self)
  have k := m.exE (q:=.eq a.succ b.succ) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (h.exE (q:=.eq a b) k (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem carryParts (i : Force.extend f Γ Δ) (h : Order.Parts Γ x y t a b) :
    Order.Parts Δ (f x) (f y) (f t) (f a) (f b) :=
  ⟨carry i h.singleton,carry i h.both,carry i h.outer⟩

theorem orderedCongr (s : GroundNaturals Γ) (l : Pf Γ (ordered x y t) 24)
    (r : Pf Γ (ordered u v p) 24) (exu : Pf Γ (.eq x u) d) (eyv : Pf Γ (.eq y v) d) :
    Pf Γ (.eq t p) (d+632) := by
  apply openParts (d:=d+536) l
  intro Δ i left
  have r' := carry i r
  rw [orderedEq] at r'
  apply openParts (d:=d+440) r'
  intro Θ j right
  have k := comp i j
  have E := s.map k
  have old := carryParts j left
  have x' : Pf Θ (.eq _ _) d := carry k exu
  have y' : Pf Θ (.eq _ _) d := carry k eyv
  have single := doubleCongr E old.singleton right.singleton x' x'
  have both := doubleCongr E old.both right.both x' y'
  exact doubleCongr E old.outer right.outer single both

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckTagPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckTag
section



/-! # Existence and uniqueness of empty tags

Two tags of y exhibit ordered pairs whose second coordinates are both
empty. The empty witnesses agree by sameZero, and the first coordinates
agree by reflexivity. Apply orderedCongr to identify the tags themselves.
For existence open a single empty witness, pair it with y and use that
pair as the tag. The tag formula retains its own empty witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force

variable {n d e : Nat} {Γ : List (HF.Formula n)} {y t p c : Fin n}

theorem tagAgreement (s : GroundNaturals Γ) (u : Pf Γ (tag y t) e)
    (v : Pf Γ (tag y p) d) : Pf Γ (.eq t p) (max e (max d 972 + 48) + 48) := by
  let P := andF (empty 0) (ordered y.succ 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  let Q := andF (empty 0) (ordered y.succ.succ 0 p.succ.succ)
  let Θ := Q :: Δ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=Q)
  have E := s.map (comp i j)
  have l : Pf Θ (andF (empty 1) (ordered y.succ.succ 1 t.succ.succ)) 0 :=
    carry j (get (u:=P) List.mem_cons_self)
  have r : Pf Θ Q 0 := get List.mem_cons_self
  have z := E.sameZero (l.left (of_decide_eq_true rfl)) (r.left (of_decide_eq_true rfl))
  have pair := orderedCongr (d:=340) E (l.right (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl))
    (pad (E.eq.refl y.succ.succ) (by decide)) z
  have r' : Pf Δ (ex Q) d := carry i v
  have body := r'.exE (q:=.eq t.succ p.succ) pair (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact u.exE (q:=.eq t p) body (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem tagUnique (s : GroundNaturals Γ) (u : Pf Γ (tag y t) 0)
    (v : Pf Γ (tag y p) d) : Pf Γ (.eq t p) (d+8192) :=
  pad (tagAgreement s u v) (by omega)

theorem tagIntro (z : Pf Γ (empty c) d) (o : Pf Γ (ordered y c t) e) :
    Pf Γ (tag y t) (max d e + 36) := by
  exact Deriv.exI c (z.andI o (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem tagFromEmpty (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty c) 0) (y : Fin n) :
    Pf Γ (ex (tag y.succ 0)) 276 := by
  let P := ordered y.succ c.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have l : Pf Δ (empty c.succ) 0 := carry i e
  have r : Pf Δ P 0 := get List.mem_cons_self
  have m := tagIntro l r
  exact (Order.makePairs pair y c).exE (q:=ex (tag y.succ 0))
    (m.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem tagExists (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ) (y : Fin n) :
    Pf Γ (ex (tag y.succ 0)) 560 := by
  let P := empty (0 : Fin (n+1))
  let Δ := P :: Γ.map (rename Fin.succ)
  have pp : Order.pairLaw (n+1) ∈ Δ := .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) pair)
  have l : Pf Δ P 0 := get List.mem_cons_self
  exact (NumberCases.obtainZero s.seed).exE (q:=ex (tag y.succ 0))
    (tagFromEmpty pp l y.succ) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckTag
