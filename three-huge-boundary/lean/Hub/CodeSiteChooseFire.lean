import Hub.ForcingJointLift
import Hub.ForcingRetainedSetup
import Hub.CodeFamilyCleanValue
import Hub.CodePathSeparate
import Two.Accept
import Hub.ForcingJointCut
import Hub.ForcingMeasureRegistryMap
import Hub.ForcingJointSetup
import Hub.CodeJointLocalRow
import Hub.CodeJointLowCut
import Hub.ForcingJointSub

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFire
section



/-! # Restricting an order edge at a regular stage, including a nondiagonal right side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Q5Bounds.Choice.SetForcing
open GraphKit.Orders (cutF dep_cut regularF dep_relation relationF stepF dep_con coordinateF)
open Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Order.Compose.one from Hub.CodeComposeCut
open private Joint.lowBound from Hub.ForcingJointLift
variable {y t g a s r i u : Fin n}

/-- At an earlier coordinate every firing in the original condition also
occurs in the restriction, since the firing row already lies in the level. -/
private theorem toSlice (h : PinBuild.RegularSlice Γ x t a c)
    (rx : Hit Γ (raw x) 72) (g r : Fin n) : Joint.Sends Γ g c r x a (2^157) := by
  have u : Joint.Sends Γ g c r x a (max (2^156+100) 24+96) := by
    apply Joint.sendByRows
    intro m Δ σ j i y w b hw row tr
    have k := h.map j
    let P := regularF (σ t)
    let Q := ex (level (σ t).succ 0)
    have l := Joint.lowBound ((k.toGround.push Q).push P)
      (get (u:=P) List.mem_cons_self)
      (t:=σ c) (i:=i) (u:=y) (b:=b)
      (lev:=⟨get (u:=Q) (.tail _ List.mem_cons_self), k.lev.size⟩)
      (((rx.shiftRaw j).under Q).under P)
      (extra P (extra Q k.mem)) (extra P (extra Q hw)) (extra P (extra Q row))
    have low := (l.inlineProof (extra Q k.reg)).inlineProof k.lev.pf
    exact pad (Joint.makeFire (k.cut.put (pad hw (by decide)) low) row tr) (by decide)
  intro m Δ σ j i y fi
  exact pad (u j i y fi) (by decide)

private theorem includeBoth (k : Joint.Sends Γ g c r x a (2^157))
    (v : Hit Γ (cutF y t b) 24)
    (l : Hit Γ ((fires g y c r i u).imp (fires g x c r i u)) (2^100+1500)) :
    Goal Γ ((fires g b c r i u).imp (fires g a c r i u)) (2^157+5) := by
  let P := fires g b c r i u
  have j := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=u)
    (v.under P) (get List.mem_cons_self)
  exact (done (Joint.Sends.applyAt (k.map (Joint.push Γ P)) ((l.under P).ap j).pf)).imp

theorem sendConsistency (h : PinBuild.RegularSlice Γ x t a c)
    (rx : Hit Γ (raw x) 72) (v : Hit Γ (cutF y t b) 24)
    (l : Pf Γ (consistentF g x y c r) (2^100+1472)) :
    Pf Γ (consistentF g a b c r) (2^157+37) := by
  have j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have k := (Hit.mk l (Order.Compose.small (dep_con ..))).fresh.fresh
  have p := Order.Compose.one (h.cut.shiftCut j) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) k.left
  have q := includeBoth (Joint.Sends.map (toSlice h rx g r) j) (v.shiftCut j) (i:=1) (u:=0) k.right
  exact (p.leftRight q).all.all (Order.Compose.small (dep_con ..))

open PinBuild
private theorem evaluate (k : Pf Γ (stepF g s x y) 0)
    (i : Pf Γ (.mem c s) 566) (v : Pf Γ (coordinateF c) 0)
    (u : Pf Γ (Order.Compose.test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x y c r) (2^100+1472) := by
  have z := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at z
  have h := ((z.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap u).pf (by omega)

theorem orderedStep (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Pf Γ (stepF g s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Hit Γ (cutF x t a) 24) (r : Hit Γ (cutF y t b) 24) :
    Pf Γ (stepF g t a b) (2^157+123) := by
  have lev := levelExists (unpack v).left.pf lt
  have rx := (unpack v).right.right.left
  have left := fromLower k (ordinal reg) lev (cutBound reg (rx.pad (by decide)) l)
  have right := fromLower k (ordinal reg) lev (cutBound reg ry r)
  refine Order.Compose.build (g:=g) (s:=t) (x:=a) (y:=b) (d:=2^157+37)
    (pad left (by decide)) (pad right (by decide)) (pad (rawCut l rx) (by decide)) ?_
  intro m Δ σ j c p mem cc test
  have reg' := carry j reg
  rw [renReg] at reg'
  have h : RegularSlice Δ (σ x) (σ t) (σ a) c :=
    ⟨k.map j,reg',lev.shiftExists j,l.shiftCut j,mem⟩
  have ord := carry j (ordinal big)
  rw [renOrd] at ord
  have old := Order.Compose.trans ord (t:=σ t) (carry j lt) mem
  exact sendConsistency h (rx.shiftRaw j) (r.shiftCut j)
    (evaluate (stepCarry j v) old cc (h.trigger test))

private theorem orderedRecord (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Hit Γ (Order.record g s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Hit Γ (cutF x t a) 24) (r : Hit Γ (cutF y t b) 24) :
    Goal Γ (relationF t a b) (2^157+183) := by
  let p := stepF g s x y
  have j := orderedStep (g:=g) (x:=x) (k.push p) (extra p reg) (extra p big) (extra p lt)
    (get (u:=p) List.mem_cons_self) (ry.under p) (l.under p) (r.under p)
  have w := j.inlineProof v.right.pf
  have h := historyCut big lt v.left.pf
  apply Goal.witness (d:=2^157+171) (P:=Order.record 0 t.succ a.succ b.succ) g
  rw [renameRecord]
  exact (done h).leftRight (done w)

theorem cutOrder (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Pf Γ (relationF s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Pf Γ (cutF x t a) 0) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (relationF t a b) (2^157+231) := by
  let P := Order.record 0 s.succ x.succ y.succ
  have z : Hit Γ (ex P) 0 := ⟨v,Order.Compose.small (dep_relation s x y)⟩
  have reg' := carry (added P Γ) reg
  have big' := carry (added P Γ) big
  rw [renReg] at reg' big'
  have left : Hit Γ (cutF x t a) 24 := ⟨pad l (by decide),Order.Compose.small (dep_cut ..)⟩
  have right : Hit Γ (cutF y t b) 24 := ⟨pad r (by decide),Order.Compose.small (dep_cut ..)⟩
  refine z.elim (p:=relationF t a b) (e:=2^157+183) ?_ (Order.Compose.small (dep_relation t a b))
  rw [renameRelation]
  exact orderedRecord (k.next P) reg' big' (carry (added P Γ) lt) z.opened
    (ry.shiftRaw (added P Γ)) (left.shiftCut (added P Γ)) (right.shiftCut (added P Γ))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingPinReduce
section


/-! # Reconstructing the full allocation from the eighteen remaining conjuncts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Hub.ClassCost

open GraphKit.Orders (cutF)
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private renameId from Hub.CodeSetBlock

private abbrev recoveredHeight : Nat := 2^100 + 2323

private theorem piece {Γ : List (HF.Formula 23)} {p : HF.Formula 23} {d : Nat}
    (h : Given Γ p d) (a : d ≤ recoveredHeight) : Prepared.Part Γ p recoveredHeight 0 :=
  Prepared.one (pad (Given.pf h) a)

namespace Saved

def six : HF.Formula 10 :=
  andF weakerF <| andF commuteF <|
    andF monoF <| andF downF <| andF upF triggerF

private theorem dropDepth {a b c d e : HF.Formula 10}
    (h : depth (andF a (andF b (andF c (andF d e)))) ≤ 120) :
    depth (andF b (andF c e)) ≤ 120 := by
  simp only [depth_and] at h ⊢
  omega

theorem sixDepth : depth six ≤ 120 :=
  dropDepth (a:=sourceF) (b:=weakerF) (c:=commuteF) (d:=validF)
    (e:=andF monoF <| andF downF <| andF upF triggerF) lawsDepth

private theorem restoreLaws {Γ : List (HF.Formula 23)} {σ : Fin 10 → Fin 23}
    (h : Given Γ (rename σ six) 168)
    (src : Pf Γ (rename σ sourceF) recoveredHeight)
    (val : Pf Γ (rename σ validF) recoveredHeight) :
    Prepared.Part Γ (rename σ laws) recoveredHeight 96 := by
  unfold six at h
  have b := Given.right (Given.split h)
  have c := Given.right (Given.split b)
  rw [laws, Line.rename_and, Line.rename_and, Line.rename_and, Line.rename_and]
  exact Prepared.both (Prepared.one src) (Prepared.both (piece (Given.left (Given.split h)) (by decide))
    (Prepared.both (piece (Given.left (Given.split b)) (by decide))
      (Prepared.both (Prepared.one val) (piece c (by decide)))))

end Saved

namespace Five
open private depthEight cap from Hub.ForcingPinApplyBlock

/-- Same four witnesses as in the full block. The two cut validity
laws for each mix follow from the retained tables. -/
def smallBlock : HF.Formula 23 :=
  andF (.mem 3 6) <| andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (rename middleSlots Saved.six) (rename lastSlots Saved.six)

theorem smallBlockDepth : depth smallBlock ≤ 500 := by
  apply depthEight
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (Orders.dep_cut ..).trans (by decide)
  · exact (depth_rename (two 1 20) NameTests.nameSet).le.trans NameTests.names_depth
  · exact (depth_rename (three 0 22 22) Checks.formula).le.trans (Checks.small.trans (by decide))
  · exact Nat.zero_le _
  · exact (depth_rename middleSlots Saved.six).le.trans (Saved.sixDepth.trans (by decide))
  · exact (depth_rename lastSlots Saved.six).le.trans (Saved.sixDepth.trans (by decide))

theorem smallBlockPrice : price (telescope 19 4 smallBlock) + 64 ≤ K :=
  cap smallBlockDepth

private theorem restoreEight {Γ : List (HF.Formula 23)}
    {A B C D E F G H G' H' : HF.Formula 23}
    (h : Pf Γ (andF A (andF B (andF C (andF D (andF E (andF F (andF G H))))))) 0)
    (u : depth (andF A (andF B (andF C (andF D (andF E (andF F (andF G H))))))) ≤ 500)
    (v : depth (andF A (andF B (andF C (andF D (andF E (andF F (andF G' H'))))))) ≤ 500)
    (x : Given Γ G 168 → Prepared.Part Γ G' recoveredHeight 96)
    (y : Given Γ H 168 → Prepared.Part Γ H' recoveredHeight 96) :
    Pf Γ (andF A (andF B (andF C (andF D (andF E (andF F (andF G' H')))))))
      (recoveredHeight + 264) := by
  have a := Given.mk h (u.trans (by decide))
  have b := Given.right a
  have c := Given.right b
  have d := Given.right c
  have e := Given.right d
  have f := Given.right e
  have g := Given.right f
  have z := Prepared.both (piece (Given.left a) (by decide))
    (Prepared.both (piece (Given.left b) (by decide))
    (Prepared.both (piece (Given.left c) (by decide))
    (Prepared.both (piece (Given.left d) (by decide))
    (Prepared.both (piece (Given.left e) (by decide))
    (Prepared.both (piece (Given.left f) (by decide)) (Prepared.both (x (Given.left g)) (y (Given.right g))))))))
  exact z ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 v) 24).trans (by decide))

private theorem upgrade {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (context (setupTheory Ω)) Γ)
    (h : Pf Γ smallBlock 0) : Pf Γ block (recoveredHeight + 264) := by
  obtain ⟨r,s,t,u⟩ := PinBuild.fourLaws i
  exact restoreEight (A:=.mem 3 6) (B:=.mem 2 4) (C:=cutF 2 19 3)
    (D:=rename (two 1 20) NameTests.nameSet) (E:=inputAt 0 22) (F:=.mem 0 1)
    (G:=rename middleSlots Saved.six) (H:=rename lastSlots Saved.six)
    (G':=rename middleSlots Saved.laws) (H':=rename lastSlots Saved.laws)
    h smallBlockDepth blockDepth
    (fun a => Saved.restoreLaws (σ:=middleSlots) a r s)
    (fun b => Saved.restoreLaws (σ:=lastSlots) b t u)

/-- Supply the conclusion to `planOfBlock` with height bound `le_rfl`. -/
theorem restore {Ω : List (HF.Formula 1)} {h : Nat}
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 4 smallBlock) h)
    (height : h ≤ 2^253-3301) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  have x : Pf (scope (k:=4) (setupTheory Ω) smallBlock) (rename id block)
      (recoveredHeight + 264) := by
    rw [renameId]
    exact upgrade (scopeExt (setupTheory Ω) (k:=4) smallBlock) (get List.mem_cons_self)
  have z := closeBlock (r:=19) (m:=4) (f:=id) (u:=block) x
    ((Nat.le_add_right _ 64).trans blockPrice)
  exact pad (openBlock (n:=19) (m:=4) (u:=smallBlock) (v:=telescope 19 4 block)
    (pad allocation height) z smallBlockPrice blockPrice) (by decide)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingPinReduce

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseNames
section




/-! # The name domain at the actual last height of the retained graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

/-- Only the closed one-parameter Separation instance for eligibility is needed. -/
def domainLaw := PathSeparate.sepF NameTests.eligible

theorem domainBackground (h : Background Ω) : Background (closedAtInput domainLaw :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup NameTests.eligible (by decide)
    (NameTests.eligible_depth.trans (by decide))) (by decide) (by decide)

def names (N b : Fin n) := rename (two N b) NameTests.nameSet

theorem namesMap (g : Fin n → Fin m) :
    rename g (names N b) = names (g N) (g b) := by
  rw [names,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem namesSize (N b : Fin n) : depth (names N b) ≤ 460 :=
  (depth_rename _ _).le.trans NameTests.names_depth

private def test (x b : Fin n) := rename (two x b) NameTests.eligible

private def filterF (N L b : Fin n) :=
  HF.Formula.all (iffF (.mem 0 N.succ)
    (andF (.mem 0 L.succ) (test 0 b.succ)))

private theorem filterDepth (N L b : Fin n) : depth (filterF N L b) ≤ 470 := by
  have h := NameTests.eligible_depth
  simp only [filterF,test,iffF,depth_and,depth_rename,depth]
  omega

private theorem separate (law : closed n domainLaw ∈ Γ) (L b : Fin n) :
    Pf Γ (ex (filterF 0 L.succ b.succ)) 4 := by
  have r := PathSeparate.reopen NameTests.eligible (by decide)
    (NameTests.eligible_depth.trans (by decide)) L (fun _ => b) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at r
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (fun _ => b))) : Fin 4 → Fin (n+2)) ∘
      PathSeparate.indices 1 = two 0 b.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e] at r
  exact r

private theorem enough {P : HF.Formula n} (s : depth P ≤ 500) :
    price P + 64 ≤ K := by unfold price K; omega

private theorem fitsHere {P : HF.Formula n} (s : depth P ≤ 500) :
    price P ≤ K := (Nat.le_add_right _ 64).trans (enough s)

private theorem dropGuard {p r s : HF.Formula n}
    (a : Pf Γ (iffF p (andF r s)) 2)
    (b : Pf (s :: Γ) r (2^110)) (sm : depth (iffF p (andF r s)) ≤ 500) :
    Pf Γ (iffF p s) (2^111) := by
  have u := sm
  simp only [iffF,depth_and,depth] at u
  have t : price (andF r s) ≤ K := fitsHere (by rw [depth_and]; omega)
  have j := ap (extra p (a.left (fitsHere sm))) (get (d:=0) List.mem_cons_self)
  have k := b.andI (get (d:=0) List.mem_cons_self) t
  have l := ap (extra s (a.right (fitsHere sm))) k
  have y := (j.right t).impI.enlarge
    (max_le le_rfl (fitsHere (by rw [depth]; omega))) le_rfl
  have z := l.impI.enlarge (max_le le_rfl (fitsHere (by rw [depth]; omega))) le_rfl
  exact pad (y.andI z (fitsHere (by simp only [depth_and,depth]; omega))) (by decide)

private theorem describesNames (h : Hit Γ (Order.Compose.uniform b) (2^100+3))
    (a : Pf Γ (level b L) 0) (z : Pf Γ (filterF N L b) 0) :
    Pf Γ (names N b) (2^111+4) := by
  let s := test 0 b.succ
  let Δ := Γ.map (rename Fin.succ)
  have k : Pf (s :: Δ) (test 0 b.succ) 0 := get List.mem_cons_self
  have sm : depth (test 0 b.succ) ≤ 500 :=
    (depth_rename ..).le.trans (NameTests.eligible_depth.trans (by decide))
  have e := fitsHere sm
  rw [test,NameTests.eligible,Line.rename_and,renIn] at k e
  have tr : Pf (s :: Δ) (GraphKit.Orders.inLevelF 0 b.succ) 24 := k.left e
  have m := h.push s
  rw [renUniform] at m
  have w := carry (added s Γ) a
  rw [renLevel] at w
  have l := memOfIn m w tr
  have size := filterDepth N L b
  have pair := dropGuard (z.fresh.enlarge (max_le le_rfl (fitsHere (size.trans (by decide))))
      le_rfl) (pad l (by decide)) (by rw [filterF,depth] at size; omega)
  have cap := fitsHere ((namesSize N b).trans (by decide))
  simp only [names,NameTests.nameSet,GraphKit.Orders.setF,rename,
    Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at cap ⊢
  exact pair.allI.enlarge (max_le le_rfl cap) le_rfl

theorem nameDomain (g : Ground Γ) (o : Pf Γ (ordinalFormula b) 536)
    (l : Hit Γ (ex (level b.succ 0)) 1024) (law : closed n domainLaw ∈ Γ) :
    Pf Γ (ex (names 0 b.succ)) (2^112) := by
  let p := level b.succ 0
  let r := filterF 0 1 b.succ.succ
  have h := (g.uniformAt o).push p
  rw [renUniform] at h
  have j : closed (n+1) domainLaw ∈ p :: Γ.map (rename Fin.succ) := by
    have u := added p Γ _ law
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext fun i => i.elim0] at u
    exact u
  have a := separate j 0 b.succ
  have c := h.push r
  have t := carry (added r _) l.opened.pf
  rw [renUniform] at c
  rw [renLevel] at t
  have v := describesNames (N:=0) (L:=1) c t (get List.mem_cons_self)
  have cap (i : Fin n) : price (ex (names 0 i.succ)) + 64 ≤ K :=
    enough (by have w := namesSize 0 i.succ; rw [depth_ex]; omega)
  have cap₁ : price (ex (names 0 b.succ.succ)) + 64 ≤ K :=
    enough (by have w := namesSize 0 b.succ.succ; rw [depth_ex]; omega)
  have y := a.exE (q:=ex (names 0 b.succ.succ)) (v.exFresh ((Nat.le_add_right _ 64).trans cap₁))
      (enough (by have w := filterDepth 0 (Fin.succ 0) b.succ.succ; rw [depth_ex]; omega)) cap₁
  have u : Pf (p :: Γ.map (rename Fin.succ)) (rename Fin.succ (ex (names 0 b.succ)))
      (max 4 (2^111+4+12)+48) := by
    rw [Line.rename_ex,namesMap]; exact y
  exact pad (l.pf.exE u (room l.size) (cap b)) (by decide)

/-- The original number and every registered law remain in scope after
the graph and five pairs of forcing tables have been opened. -/
theorem original (i : Force.extend f (context Ω) Γ) :
    Force.extend (fun _ => f 18) (Line.acceptable :: Ω) Γ := by
  have j := Force.comp (extension Ω) i
  have k : Force.extend (shiftSlots 1 8) (Line.acceptable :: Ω) (retained Ω) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have u := Force.comp k j
  rw [show ((f ∘ shiftSlots 9 10) ∘ shiftSlots 1 8) = (fun _ => f 18)
    from funext (Fin.cases rfl fun x => x.elim0)] at u
  exact u

theorem retainedDomain (law : closedAtInput domainLaw ∈ Ω)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (ex (names 0 (f 16).succ)) (2^112) := by
  have r := original i _ (.tail _ (setupKept law))
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0] at r
  have u := (graphFacts i).1
  have g := (groundAt Ω).map i
  have k := (PinBuild.threeCuts g u (tables i)).2.2.big
  exact nameDomain g (PinBuild.ordinal k) (Decide.NameLevel.ofAnchor (a:=graphMap f) u) r

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCheck
section



/-! # A live check name in the retained forcing tables

The name carrier suffices to build the site. We use this before the
mixed conditions have been selected. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open private Pin.wrap Pin.lastOrder Pin.stages
  from Hub.ForcingPinApplyBlock
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Search.orderDepth from Hub.CodeRowTheory
open Pin (P)
open Decide

private def atLast (f : Fin 19 → Fin n) (N : Fin n) : Site n := ⟨f 0,f 1,N⟩

private theorem retainedSite (i : Force.extend f (context (setupTheory Ω)) Γ)
    (ns : Pf Γ (names N (f 16)) 0) :
    Pf Γ (siteAt (atLast f N)) (P+60) := by
  let j : Fin 4 → Fin n := Fin.cases (f 16) (three (f 0) (f 1) N)
  have h := (graphFacts i).1
  have g := (groundAt Ω).map i
  obtain ⟨l,v⟩ := Pin.stages (a:=graphMap f) g.equality h
  have m : Prepared.Part Γ (rename j Pin.lastOrder) P 48 := by
    simp only [Pin.lastOrder,Premise.atIndex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    have r := (tables i).lastSets (d:=N) (q:=N) (z:=N) (pad ns (by decide))
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at r
    exact Prepared.both (Prepared.one (pad l (by decide))) (Prepared.both (Prepared.one (pad v (by decide))) (Prepared.one r))
  have e : telescope 3 1 Pin.lastOrder = Link.orderF := rfl
  have s : depth (telescope 3 1 Pin.lastOrder) ≤ 2^254-64 := by
    rw [e]; exact Search.orderDepth.trans (by decide)
  have u := Pin.wrap (r:=3) (m:=1) m s
  have r : j ∘ shiftSlots 3 1 = three (f 0) (f 1) N := by funext x; rfl
  rw [e,r] at u
  exact u

private def atInput (f : Fin 19 → Fin n) (N : Fin n) (i : Fin 12) : Fin n :=
  match i.val with
  | 1 => f 0
  | 2 => f 1
  | 3 => N
  | _ => f 18

private theorem intoSite (N : Fin n) (i : Force.extend f (context Ω) Γ) :
    Force.extend (atInput f N) (atSite Ω) (siteAt (atLast f N) :: Γ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
    exact List.mem_cons_self
  obtain ⟨a,r,rfl⟩ := List.mem_map.mp h
  rw [Line.rename_comp]
  exact .tail _ (original i _ (.tail _ r))

private theorem retainedNum (i : Force.extend f (context Ω) Γ) :
    Pf Γ (number (f 18)) 512 := by
  have a := get (d:=0) (original i _ List.mem_cons_self)
  exact pad (readGuarded (k:=K) (f 18) (by decide) a).1 (by decide)

private theorem live (Ω : List (HF.Formula 1)) :
    Live (atSite (setupTheory Ω)) progressSite :=
  liveOfFamily (setupFamily Ω) (orderInputs Ω)
    (.tail _ (Order.Compose.source (k:=11) (inputPairing _)))
    (NumberCases.obtainZero (setupGround Ω).seed) (setupUnique Ω)

private theorem checked {Q : HF.Formula n} (small : depth Q ≤ 1000)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (ns : Pf Γ (names N (f 16)) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, Pf Δ (inputAt z (g (f 18))) 0 → Pf Δ (.mem z (g N)) 0 →
        Pf Δ (rename g Q) d) :
    Pf Γ Q (max J d + 54) := by
  let w := atLast f N
  let S := siteAt w
  let x := f 18
  let A := checkAt 0 x.succ
  let D := A :: (S :: Γ).map (rename Fin.succ)
  let B := HF.Formula.mem 0 N.succ
  have j := intoSite N i
  have k := added A (S :: Γ)
  have l : Force.extend Fin.succ Γ (B :: D) :=
    fun _ h => .tail _ (k _ (.tail _ h))
  have mt := extra S (retainedNum i)
  have a := totalOfFamily (setupFamily Ω) j x mt
  have num := carry k mt
  rw [Line.rename_number] at num
  have p : Pf D B J :=
    live Ω (Force.comp j k) x.succ 0 num (get List.mem_cons_self)
  have u := use l 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t : Pf D (rename Fin.succ Q) (max J d+3) := by
    apply (p.cut u).enlarge _ (by omega)
    simp only [price,K,depth,B,depth_rename]; omega
  have z := checkDepth 0 x.succ
  have v := a.exE (q:=Q) t (by rw [price,depth_ex]; unfold K; omega)
    (by unfold price K; omega)
  apply ((retainedSite i ns).cut v).enlarge _ (by unfold P J; omega)
  have sz : depth (siteAt (atLast f N)) ≤ 760 :=
    (depth_rename _ _).le.trans Search.orderDepth
  simp only [price,K,depth]; omega

/-- Add the name domain and live check name after arbitrary local
witnesses have been chosen. The input slot is preserved throughout. -/
theorem withChecked {Q : HF.Formula n} (small : depth Q ≤ 1000)
    (law : closedAtInput domainLaw ∈ Ω)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ N z, Pf Δ (names N (g (f 16))) 0 → Pf Δ (inputAt z (g (f 18))) 0 →
        Pf Δ (.mem z N) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (max J d + 102) := by
  let A := names 0 (f 16).succ
  let D := A :: Γ.map (rename Fin.succ)
  have k := added A Γ
  have ns : Pf D A 0 := get List.mem_cons_self
  have s : depth (rename Fin.succ Q) ≤ 1000 := (depth_rename ..).le.trans small
  have v : Pf D (rename Fin.succ Q) (max J d + 54) := by
    refine checked (N:=0) s (Force.comp i k) ns ?_
    intro m Δ g j z chk live
    have h := carry j ns
    dsimp only [A] at h
    rw [namesMap] at h
    rw [Line.rename_comp]
    exact use (Force.comp k j) (g 0) z h chk live
  have sz := namesSize 0 (f 16).succ
  exact pad ((retainedDomain law i).exE v
    (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega))
    (by unfold J; omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMix
section


/-! # Only the two mixed conditions and their transfer laws remain

At the last cut the membership of the first mix in its own carrier
is a theorem. The other three omitted fields come from the separate
name and numerical check construction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open GraphKit.Orders (cutF)
open private renameId from Hub.CodeSetBlock
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward

private def dropNames : Fin 23 → Fin 21 := Fin.cases 0 (Fin.cases 0 id)

def middle : Fin 10 → Fin 21 := dropNames ∘ middleSlots
def lastMix : Fin 10 → Fin 21 := dropNames ∘ lastSlots

/-- In the 21-slot scope, 0 is the final mix and 1 its cut at v.
The two six-law groups use exactly those positions. -/
def mixes : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle Saved.six) (rename lastMix Saved.six)

theorem mixesDepth : depth mixes ≤ 150 := by
  have l := Saved.sixDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [mixes,depth_and,depth_rename,depth]
  omega

private def addNames (g : Fin 21 → Fin n) (N z : Fin n) : Fin 23 → Fin n :=
  Fin.cases z (Fin.cases N g)

private theorem routes (g : Fin 21 → Fin n) (N z : Fin n) :
    addNames g N z ∘ middleSlots = g ∘ middle ∧
    addNames g N z ∘ lastSlots = g ∘ lastMix := by
  constructor
  all_goals
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (fun x => x.elim0)))))))))) i

private theorem firstValid {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (ok : Pf Γ (.mem (g 0) (g 2)) 24)
    (cut : Pf Γ (cutF (g 0) (g 17) (g 1)) 48) :
    Pf Γ (.mem (g 1) (g 4)) (2^101) := by
  let u := HF.Formula.mem (g 0) (g 2)
  let v := cutF (g 0) (g 17) (g 1)
  have r := (PinBuild.threeCuts ((groundAt Ω).map i) (graphFacts i).1 (tables i)).2.2
  have j : Force.extend id Γ (v :: u :: Γ) := by
    intro p h
    rw [renameId]
    exact .tail _ (.tail _ h)
  have z : Pf (v :: u :: Γ) u 0 := get (.tail _ List.mem_cons_self)
  have w : Pf (v :: u :: Γ) v 0 := get List.mem_cons_self
  have h := (r.map j).point (p:=g 0) (a:=g 1) z w
  exact pad ((h.inlineProof (extra u cut)).inlineProof ok) (by decide)

private theorem fullBlock {g : Fin 21 → Fin n} {z : Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (a : Pf Γ (rename g mixes) 0) (dom : Pf Γ (names N (g 18)) 0)
    (check : Pf Γ (inputAt z (g 20)) 0) (live : Pf Γ (.mem z N) 0) :
    Pf Γ (rename (addNames g N z) smallBlock) (2^101+144) := by
  have h := Given.mk a ((depth_rename ..).le.trans (mixesDepth.trans (by decide)))
  simp only [mixes,Line.rename_and,rename,renCut,Line.rename_comp] at h
  have x := Given.pf (Given.left h)
  have y := Given.pf (Given.left (Given.right h))
  have t := Given.pf (Given.right (Given.right h))
  have u := firstValid i x y
  have v : Prepared.Part Γ (rename (addNames g N z) smallBlock) (2^101) 144 := by
    obtain ⟨l,r⟩ := routes g N z
    simp only [smallBlock,Line.rename_and,rename,renCut,Line.rename_comp,l,r,
      inputAt,SetArithmetic.two_map,SetArithmetic.three_map]
    exact Prepared.both (Prepared.one u) (Prepared.both (Prepared.one (pad x (by decide))) (Prepared.both (Prepared.one (pad y (by decide)))
      (Prepared.both (Prepared.one (pad dom (by decide))) (Prepared.both (Prepared.one (pad check (by decide)))
      (Prepared.both (Prepared.one (pad live (by decide))) (Prepared.one (pad t (by decide))))))))
  exact v (by rw [price,depth_rename]; have := smallBlockDepth; unfold K; omega)

private theorem cap₂ {p : HF.Formula (19+2)} (hp : depth p ≤ 150) :
    price (telescope 19 2 p) + 64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega

private theorem cap₄ {p : HF.Formula (19+4)} (hp : depth p ≤ 500) :
    depth (rename (shiftSlots 19 2) (telescope 19 4 p)) ≤ 1000 := by
  rw [depth_rename,telescopeDepth]; omega

attribute [local irreducible] mixes smallBlock block context setupTheory
theorem allocate {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  refine restore (Ω:=Ω) (h:=2^253-3301) ?_ le_rfl
  have dm := cap₂ (p:=mixes) mixesDepth
  let Γ := context (setupTheory Ω)
  let Δ := mixes :: Γ.map (rename (shiftSlots 19 2))
  have i : Force.extend (shiftSlots 19 2) Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have goal := cap₄ (p:=smallBlock) smallBlockDepth
  refine pad (openBlock (n:=19) (m:=2) (u:=mixes) (v:=telescope 19 4 smallBlock)
    (e:=max Decide.J (2^101+144+4*12)+102) (pad mix height)
    (withChecked goal law i ?_) dm smallBlockPrice) (by decide)
  intro m Θ g j N z dom chk live
  have h : Pf Θ (rename g mixes) 0 := get (j _ List.mem_cons_self)
  have a := fullBlock (g:=g) (Force.comp i j) h dom chk live
  have v := closeBlock (r:=19) (m:=4) (u:=smallBlock) (f:=addNames g N z) a
    ((Nat.le_add_right _ 64).trans smallBlockPrice)
  rw [Line.rename_comp]
  have e : addNames g N z ∘ shiftSlots 19 4 = g ∘ shiftSlots 19 2 := by funext j; rfl
  rw [e] at v
  exact v

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCut
section




/-! # Moving the literal cut along one arrow of the retained graph

Entry at the old cut gives a temporary output. Apply the stored
ternary move to the cut formula, identify the output by Extensionality
and return an edge to the very cut supplied by the caller. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry image)
open GraphKit.Orders (cutF dep_cut)
variable {e p q a y u v t : Fin n} {σ : Fin 10 → Fin n}

open private Measure.Pinned.Signed.sendTri Measure.Pinned.Signed.tri
  from Hub.ForcingJointCut

private theorem cutSub (h : Pf Γ (cutF p t a) 0) (k : Pf Γ (cutF p t b) 0) :
    Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 a.succ).imp (.mem 0 b.succ)) 30 := by
  have l := (Hit.mk h (Order.Compose.small (dep_cut ..))).fresh.left.start
  have r := (Hit.mk k (Order.Compose.small (dep_cut ..))).fresh.right
  exact (done (ap (extra _ r.pf) l.pf)).imp (by simp only [depth]; decide)

private theorem cutEq (H : Measure.Pinned.Equality Γ)
    (h : Pf Γ (cutF p t a) 0) (k : Pf Γ (cutF p t b) 0) :
    Pf Γ (.eq a b) 59 := by
  have j := (cutSub h k).andI (cutSub k h) (of_decide_eq_true rfl)
  have l := (Deriv.allI (Δ:=Γ) j).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact ap (Decide.CheckUnique.extAt (get (d:=0) H.ext) a b) l

private theorem moveCut (g : Registry Γ e) (l : Pf Γ (entry e t u) 512)
    (py : Pf Γ (entry e p y) 0) (ac : Pf Γ (entry e a c) 0)
    (pa : Pf Γ (cutF p t a) 0) : Pf Γ (cutF y u c) 1122 := by
  let Φ := cutF (0 : Fin 3) 1 2
  have m : Clause.move Φ ∈ tests.clauses :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h : Measure.Pinned.Signed.tri Φ p t a = cutF p t a := by
    rw [Measure.Pinned.Signed.tri]; dsimp only [Φ]; rw [renCut]; rfl
  have b := Measure.Pinned.Signed.sendTri (h:=1024) g m ((dep_cut ..).trans (by decide))
    (by decide) (pad py (by decide)) (pad l (by decide))
      (pad ac (by decide)) (pad (h.symm ▸ pa) (by decide))
  rw [Measure.Pinned.Signed.tri] at b
  dsimp only [Φ] at b
  rw [renCut] at b
  exact b

private theorem atImage (g : Registry Γ e) (H : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry e t u) 512)
    (py : Pf Γ (entry e p y) 0) (ac : Pf Γ (entry e a c) 0)
    (pa : Pf Γ (cutF p t a) 0) (yb : Pf Γ (cutF y u b) 0) :
    Pf Γ (entry e a b) 1539 := by
  let v := cutF y u c
  have i : Force.extend id Γ (v :: Γ) := Atoms.EqLogic.keep (fun _ h => .tail _ h)
  have m : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have k := cutEq (H.map i) m (extra v yb)
  have t := (H.map i).rewriteEntry (h:=0)
    (pad ((H.map i).eq.refl a) (by decide)) k (extra v ac)
  exact t.inlineProof (moveCut g l py ac pa)

theorem commutePoint (g : Registry Γ e) (H : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry e t u) 512) (existsImage : Pf Γ (image e a) (2^105))
    (py : Pf Γ (entry e p y) 0) (pa : Pf Γ (cutF p t a) 0) (yb : Pf Γ (cutF y u b) 0) :
    Pf Γ (entry e a b) (2^105+48) := by
  let X := entry e.succ a.succ 0
  have k := added X Γ
  have c := carry k pa
  have d := carry k yb
  rw [renCut] at c d
  have v := atImage (g.map k) (H.map k) (t:=t.succ) (u:=u.succ) (p:=p.succ)
    (y:=y.succ) (a:=a.succ) (c:=0) (b:=b.succ) (carry k l) (carry k py)
    (get List.mem_cons_self) c d
  exact existsImage.exE (q:=entry e a b) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Closure under the graph for members of one source carrier. -/
def Images (Γ : List (HF.Formula n)) (e A : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ a, Pf Δ (.mem a (g A)) (2^100+2330) → Pf Δ (image (g e) a) (2^105)

private theorem commuteAt
    (gr : Registry Γ (σ 6)) (E : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry (σ 6) (σ 8) (σ 9)) 512)
    (src : Pf Γ (rename σ Saved.sourceF) (2^100+2323))
    (has : Images Γ (σ 6) (σ 0))
    {g : Fin n → Fin m} (i : Force.extend g Γ Δ)
    (p a y b : Fin m)
    (v : Pf Δ (.mem p (g (σ 1))) 0)
    (py : Pf Δ (entry (g (σ 6)) p y) 0)
    (pa : Pf Δ (cutF p (g (σ 8)) a) 0)
    (yb : Pf Δ (cutF y (g (σ 9)) b) 0) :
    Pf Δ (entry (g (σ 6)) a b) (2^105+48) := by
  have r : Saved.At Γ σ Saved.sourceF (2^100+2323) :=
    ⟨src, PinBuild.sourceDepth.trans (by decide)⟩
  unfold Saved.sourceF at r
  have k := (((r.map i).inst p).inst a).pf
  simp only [rename,renCut] at k
  have u := has i a (pad (ap (ap k v) pa) (by decide))
  exact commutePoint (gr.map i) (E.map i) (carry i l) u py pa yb

private theorem commuteDepth : depth Saved.commuteF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and] at h
  omega

theorem commute
    (gr : Registry Γ (σ 6)) (E : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry (σ 6) (σ 8) (σ 9)) 512)
    (src : Pf Γ (rename σ Saved.sourceF) (2^100+2323))
    (has : Images Γ (σ 6) (σ 0)) :
    Pf Γ (rename σ Saved.commuteF) (2^105+72) := by
  suffices h : Goal Γ (rename σ Saved.commuteF) (2^105+72) from
    h ((depth_rename ..).le.trans commuteDepth)
  simp only [Saved.commuteF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply commuteAt (σ:=σ) gr E l src has
    (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 3 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q)))))))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
section


/-! # The two graph squares, before either pin is chosen

The first source cut lies in the fixed level. For the other cut,
the image of P_u is P_v by reflection and uniqueness of the carrier
description. Downward closure of the graph supplies every member image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry image)
open GraphKit.Orders (cutF dep_cut)
variable {e p q a y u v t : Fin n} {σ : Fin 10 → Fin n}

open Measure.Pinned (downward)
open private Measure.Pinned.selectClause
  from Hub.ForcingBearingPin
open private Prepared.Bearing.matrixDepth
  from Hub.ForcingPinnedTest
open private Given Given.mk Given.split Given.pf Given.size Given.left Given.right
  from Hub.CodeEquationForward

private def fixes (e A : Fin n) :=
  HF.Formula.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))

private structure Arrows (Γ : List (HF.Formula n)) (j : Fin 8 → Fin n) : Prop where
  gr : Registry Γ (j 0)
  fixed : Pf Γ (fixes (j 0) (j 7)) 512
  down : Pf Γ (downward (j 0)) 512
  first : Pf Γ (threeStep (j 0) (j 1) (j 3)) 512
  second : Pf Γ (entry (j 0) (j 2) (j 5)) 512

private theorem arrows {j : Fin 8 → Fin n} (h : Pf Γ (rename j matrix) 0) :
    Arrows Γ j := by
  have a := Given.mk h ((depth_rename j matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Given.right (Given.split a)
  have c := Given.right (Given.split b)
  have r := Given.left (Given.split c)
  have d := Given.right (Given.split c)
  have s := Given.left (Given.split d)
  have e := Given.right (Given.split d)
  have u := Given.right (Given.split e)
  have v := Given.right (Given.split u)
  have t := Given.right (Given.split v)
  rw [Premise.atIndex, Line.rename_comp] at t
  refine ⟨?_, pad (Given.pf (Given.right (Given.split s))) (by decide),
    pad (Given.pf (Given.left (Given.split v))) (by decide),
    pad (Given.pf (Given.left (Given.split (Given.left (Given.split r))))) (by decide),
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split r))))) (by decide)⟩
  constructor
  intro cl m
  have z := Measure.Pinned.selectClause (e:=j 0) (Given.pf t)
    ((depth_rename ..).ge.trans (Given.size t)) m
  rw [tests.count] at z
  exact pad z (by decide)

private theorem fixedImages (h : Pf Γ (fixes e N) 512) : Images Γ e N := by
  intro m Δ g i a m₀
  have z : Pf Δ (fixes (g e) (g N)) 512 := carry i h
  have r := Hit.mk z (show depth (fixes (g e) (g N)) ≤ 430 from of_decide_eq_true rfl)
  have k : Pf Δ (entry (g e) a a) (2^100+2331) := ((r.atSlot a).ap m₀).pf
  exact pad (Deriv.exI (p:=entry (g e).succ a.succ 0) a k (of_decide_eq_true rfl))
    (by decide)

private theorem carrierImages
    (h : Pf Γ (downward e) 512) (j : Pf Γ (entry e u v) (1024+587)) :
    Images Γ e u := by
  intro m Δ g i a m₀
  have z : Pf Δ (downward (g e)) 512 := carry i h
  have l : Pf Δ (entry (g e) (g u) (g v)) (1024+587) := carry i j
  have r := Hit.mk z (show depth (downward (g e)) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Δ ((entry (g e) (g u) (g v)).imp
      (.all (.imp (.mem 0 (g u).succ) (image (g e).succ 0)))) 516 :=
    (r.atSlot (g u)).atSlot (g v)
  have x : Hit Δ ((HF.Formula.mem a (g u)).imp (image (g e) a)) (1024+590) :=
    (b.ap l).atSlot a
  exact pad (x.ap m₀).pf (by decide)

private theorem eqs (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Measure.Pinned.Equality Γ := by
  have r := original i _ (.tail _ (setupExt Ω))
  rw [closedAtInput, Line.rename_comp, show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at r
  exact ⟨((groundAt Ω).map i).equality,r⟩


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono
section





/-! # Monotonicity of both projections in the retained order tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open GraphKit.Orders (cutF edgeF relationF)
open PinBuild
open private Joint.Ordinals.readEntry from Hub.ForcingJointSetup
variable {s t y a w v u D E : Fin n} {σ : Fin 10 → Fin n}

private theorem currentSteps (Ω : List (HF.Formula 1)) : Order.Rules (setupTheory Ω) :=
  let p : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  p.rules (orderInputs Ω).equality

private theorem currentPair (i : Force.extend f (context (setupTheory Ω)) Γ) :
    pairLaw n ∈ Γ := by
  have p : closedAtInput (PureZFCore.sentence .pairing) ∈ setupTheory Ω := inputPairing _
  have r := original i _ (.tail _ p)
  rw [closedAtInput, Line.rename_comp, show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at r
  exact r

theorem readOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) : Pf Γ (relationF s x y) (2^230+195) := by
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ h => original i _ (.tail _ h)
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.readEntry (R:=w) (s:=s) (d:=x) (c:=y) (currentSteps Ω)
    (k.push P) (get List.mem_cons_self) (extra P p)
  exact a.inlineProof h

theorem writeOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (relationF s x y) d) (q : Pf Γ (relationF s y y) d) :
    Pf Γ (entry w x y) (48+(max d 512+256)) := by
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.writeAt (D:=w) (s:=s) (get (u:=P) List.mem_cons_self)
    (.tail P (currentPair i)) (extra P p) (extra P q)
  exact a.inlineProof h

theorem tableOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ E D t s) (j : Pf Γ (Pin.relation u t) 48)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) (l : Pf Γ (cutF x t a) 0)
    (q : Pf Γ (.mem y D) 0) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (entry u a b) (2^232) := by
  have qq := ap (readCarrier k.left b).1 (k.point q r)
  let P := relationF s x y
  let Q := HF.Formula.mem t s
  have order := cutOrder ((k.ground.push P).push Q)
    (extra Q (extra P k.reg)) (extra Q (extra P k.big))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (((rawOfMember k.right q).under P).under Q)
    (extra Q (extra P l)) (extra Q (extra P r))
  have ab := (order.inlineProof (extra P k.lt)).inlineProof (readOrder i h p)
  exact pad (writeOrder (d:=2^231) i j (pad ab (by decide)) (pad qq (by decide))) (by decide)

private theorem atMap (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y b : Fin m)
    (_ : Pf Δ (.mem x (g (σ 3))) 0)
    (p : Pf Δ (entry (g (σ 5)) x y) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0)
    (q : Pf Δ (.mem y (g (σ 3))) 0)
    (bc : Pf Δ (cutF y (g (σ 9)) b) 0) :
    Pf Δ (entry (g (σ 4)) a b) (2^232) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact tableOrder (Force.comp i e) (k.map e) j w p ac q bc

private theorem monoDepth : depth Saved.monoF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem monotone (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48) :
    Pf Γ (rename σ Saved.monoF) (2^232+26) := by
  suffices v : Goal Γ (rename σ Saved.monoF) (2^232+26) from
    v ((depth_rename ..).le.trans monoDepth)
  simp only [Saved.monoF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply atMap (σ:=σ) i k l h (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 3 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q))))))))

theorem twoProjections {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ) :
    Pf Γ (rename (g ∘ middle) Saved.monoF) (2^232+26) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.monoF) (2^232+26) := by
  have a := tables i
  obtain ⟨_,u,v⟩ := threeCuts ((groundAt Ω).map i) (graphFacts i).1 a
  exact ⟨monotone (σ:=g ∘ middle) i u a.middle.order a.v.order,
    monotone (σ:=g ∘ lastMix) i v a.v.order a.b.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
section


/-! # A right endpoint in the larger order is live, and a low endpoint is its own cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open GraphKit.Orders (cutF edgeF relationF inLevelF dep_in dep_cut dep_edge dep_relation)
open PinBuild
open private Order.spec from Hub.CodeSetOrderPairs
variable {s t y a w v u D E z H : Fin n} {σ : Fin 10 → Fin n}

private theorem secondMember (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ax : Pf Γ (ordered x y w) 24) (byz : Pf Γ (ordered a b w) 24)
    (diag : Pf Γ (relationF s b b) 48) : Pf Γ (.mem y D) 555 := by
  let P := ordered a b w
  let Q := ordered x y w
  have E := (eq.push P).push Q
  have h := (E.injective (x:=a) (y:=b) (u:=x) (v:=y) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self).2
  have m := ap (readCarrier row b).2 diag
  have l := ap (E.mem h (E.refl D)) (extra Q (extra P m))
  exact (l.inlineProof (extra P ax)).inlineProof byz

private theorem endpoint (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ax : Pf Γ (ordered x y w) 24)
    (z : Pf Γ (ex (ex (Order.body s w))) 155) : Pf Γ (.mem y D) 651 := by
  let P := ex (Order.body s w)
  let Q := Order.body s w
  have e := Force.comp (added P Γ) (added Q (P :: Γ.map (rename Fin.succ)))
  have h := Hit.mk z (Order.Compose.small (bodyDepth s w))
  have a := carry e ax
  rw [renameOrdered] at a
  have u := h.opened.opened
  have k := secondMember (eq.map e) (carryCarrier e row) a (a:=1) (b:=0)
    u.left.pf u.right.right.pf
  refine h.elim (p:=.mem y D) (e:=603) ?_ (of_decide_eq_true rfl)
  exact h.opened.elim (p:=.mem y.succ D.succ) (e:=555) (done k)

theorem liveRight (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ord : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) : Pf Γ (.mem y D) 699 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 w.succ)
  have i := added P Γ
  have o := carry i ord
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at o
  have h : Hit Γ (ex P) 0 := ⟨p,of_decide_eq_true rfl⟩
  have u := (Order.spec (P:=edgeF) (C:=w.succ) (s:=s.succ)
    (pad o (by decide)) 0 dep_edge).1
  rw [renameEdge] at u
  exact h.elim (p:=.mem y D) (e:=651)
    (done (endpoint (x:=x.succ) (y:=y.succ) (w:=0) (eq.map i) (carryCarrier i row)
      h.opened.left.pf (ap u h.opened.right.pf))) (of_decide_eq_true rfl)

private theorem inRank (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 0) :
    Pf Γ (inLevelF y s) 203 := by
  have a := ap (readCarrier row y).1 v
  have j : Hit Γ (ex (Order.record 0 s.succ y.succ y.succ)) 155 :=
    ⟨a,Order.Compose.small (dep_relation s y y)⟩
  refine j.elim (p:=inLevelF y s) (e:=48) ?_ (Order.Compose.small (dep_in ..))
  rw [renIn]
  exact done (unpack j.opened.right.pf).left.pf

private theorem fixedLow (k : Ground Γ) (o : Pf Γ (ordinalFormula t) 536)
    (rank : Pf Γ (inLevelF y t) (2^100+1024)) : Pf Γ (cutF y t y) (2^101) := by
  let p := HF.Formula.mem 0 y.succ
  let P := Order.Compose.belongs 0 y.succ t.succ
  have f := added p Γ
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have u := carry f o
  have z := carry f rank
  rw [renOrd] at u
  rw [renIn] at z
  have j := Decide.NameChild.down (k.map f) u z i
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have a := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Order.Compose.belongs,depth_and,depth]; omega⟩
  have out := (((done i).leftRight (done j)).imp.leftRight (done h.left.pf).imp).all
  exact pad (out (Order.Compose.small (dep_cut y t y))) (by decide)

theorem ownCut (k : CutData Γ E D t s) (row : Pf Γ (Pin.carrier H z) 48)
    (lt : Pf Γ (.mem z t) 512) (u : Pf Γ (.mem y H) 0) (v : Pf Γ (.mem y D) 0) :
    Pf Γ (cutF y t y) (2^101+769) := by
  let P := HF.Formula.mem t s
  have big := inRank k.right v
  have low := inRank row u
  let Q := inLevelF y s
  have lev := levelExists (x:=y) (s:=s) (t:=t)
    (Γ:=Q :: P :: Γ) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have o := extra Q (extra P (ordinal k.reg))
  have g := (k.ground.push P).push Q
  have z := Order.Compose.mono g o lev (extra Q (extra P lt)) (extra Q (extra P low))
  exact ((fixedLow g o z).inlineProof (extra P big)).inlineProof k.lt

/-! # Restriction of edges to earlier conditions at the two retained cutoffs -/
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest

private theorem downPoint (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ E D t s) (j : Pf Γ (Pin.relation u t) 48)
    (h : Pf Γ (Pin.relation w s) 48)
    (row : Pf Γ (Pin.carrier H z) 48) (lt : Pf Γ (.mem z t) 512)
    (small : Pf Γ (.mem y H) 0)
    (p : Pf Γ (entry w x y) 0) (l : Pf Γ (cutF x t a) 0) :
    Pf Γ (entry u a y) (2^233) := by
  have high := liveRight k.ground.equality k.right h p
  let P := HF.Formula.mem y D
  let Q := cutF y t y
  have right : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have cut := ownCut (k.map (Joint.push Γ P)) (extra P row)
    (extra P lt) (extra P small) right
  have e := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) Q)
  have r := tableOrder (Force.comp i e) (k.map e) (extra Q (extra P j)) (extra Q (extra P h))
    (extra Q (extra P p)) (extra Q (extra P l)) (extra Q right) (get List.mem_cons_self)
  exact pad ((r.inlineProof cut).inlineProof high) (by decide)

private theorem downAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    (row : Pf Γ (Pin.carrier (σ 1) z) 48) (lt : Pf Γ (.mem z (σ 9)) 512)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y : Fin m)
    (q : Pf Δ (.mem y (g (σ 1))) 0)
    (p : Pf Δ (entry (g (σ 5)) x y) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0) :
    Pf Δ (entry (g (σ 4)) a y) (2^233) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact downPoint (Force.comp i e) (k.map e) j w (carryCarrier e row) (carry e lt) q p ac

private theorem downDepth : depth Saved.downF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem down (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    (row : Pf Γ (Pin.carrier (σ 1) z) 48) (lt : Pf Γ (.mem z (σ 9)) 512) :
    Pf Γ (rename σ Saved.downF) (2^233+20) := by
  suffices v : Goal Γ (rename σ Saved.downF) (2^233+20) from
    v ((depth_rename ..).le.trans downDepth)
  simp only [Saved.downF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply downAt (σ:=σ) i k l h row lt (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem q))))))

private theorem gaps {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 2) (j 3)) 512 ∧ Pf Γ (.mem (j 4) (j 5)) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  exact ⟨pad (Given.pf (Given.left (Given.split c₂))) (by decide),
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)⟩

theorem twoDown {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ) :
    Pf Γ (rename (g ∘ middle) Saved.downF) (2^233+20) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.downF) (2^233+20) := by
  have a := tables i
  have c := (graphFacts i).1
  obtain ⟨_,u,v⟩ := threeCuts ((groundAt Ω).map i) c a
  obtain ⟨x,y⟩ := gaps c
  exact ⟨down (σ:=g ∘ middle) i u a.middle.order a.v.order a.u.carrier x,
    down (σ:=g ∘ lastMix) i v a.v.order a.b.order a.a.carrier y⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose
section



/-! # Forcing site selection in the decoder's actual joint theory -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize

theorem chooseFromMix {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (Line.acceptable :: setupTheory Ω) (chosen HeadSite.R) (2^253-2048) :=
  Five.choose (k:=4) (u:=block) (d:=3) (q:=2) (N:=1) (z:=0)
    (setupKept graph) (groundAt Ω) (allocate law mix height) blockPrice
    (by unfold Pin.P; decide) (fun _ _ _ _ => remaining)

open Search.Reflection Search.Reflection.Operation Search.Reflection.Operation.Forward
open Search.Reflection.Operation.Forward.Joint

abbrev initial (Ω : List (HF.Formula 1)) :=
  withCollection (Operation.base (Joint.full (Joint.augment (Lookup.baseList Ω))))

theorem keptInitial {u : HF.Formula 1} (i : u ∈ Ω) : u ∈ initial Ω := by
  have a : u ∈ Joint.augment (Lookup.baseList Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ i))))
  have k : u ∈ Joint.full (Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ a))))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))

/-- This is the exact choice field for `Lookup.Plan Ω`, with
`HeadSite.R`. Both registrations descend from the original background. -/
theorem chooseForLookup {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (mix : Pf (context (Lookup.target Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (Line.acceptable :: Lookup.target Ω) (chosen HeadSite.R) (2^253-2048) :=
  chooseFromMix (Ω:=initial Ω) (keptInitial law) (keptInitial graph) mix height

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins
section



/-! # Reinstalling the two restriction squares at the actual chosen conditions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize
open GraphKit.Orders (cutF)
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock

def fiveLaws : HF.Formula 10 :=
  andF Saved.weakerF <| andF Saved.monoF <| andF Saved.downF <|
    andF Saved.upF Saved.triggerF

def twoPins : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle fiveLaws) (rename lastMix fiveLaws)

theorem fiveDepth : depth fiveLaws ≤ 120 := by
  have h := Saved.sixDepth
  rw [Saved.six,depth_and,depth_and] at h
  rw [fiveLaws,depth_and]; omega

theorem pinDepth : depth twoPins ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [twoPins,depth_and,depth_rename,depth]; omega

private theorem cap {p : HF.Formula (19+2)} (h : depth p ≤ 150) :
    price (telescope 19 2 p)+64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEight
section



/-! # Eight tests left for constructing the two mixed conditions

The membership of the final condition and its cut are followed by three
tests per lift. Monotonicity, downward projection and transport of the
source cut are proved from the retained tables and the graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize
open GraphKit.Orders (cutF)
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock


def threeLaws : HF.Formula 10 :=
  andF Saved.weakerF (andF Saved.upF Saved.triggerF)

def Eight : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle threeLaws) (rename lastMix threeLaws)

theorem eightDepth : depth Eight ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  rw [fiveLaws,depth_and,depth_and,depth_and,depth_and] at h
  simp only [Eight,threeLaws,depth_and,depth_rename,depth]; omega


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEight

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseWeak
section




/-! # Weakening the upper endpoint to its cut in the same order -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open GraphKit.Orders (cutF regularF relationF inLevelF dep_in dep_cut dep_relation)
open PinBuild
open Search.Reflection.Operation.Forward.Joint
open private LowTag.Cut.ofDiagonal LowTag.projected
  from Hub.CodeJointLowCut
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst

variable {s t y a w v u D E z H : Fin n} {σ : Fin 10 → Fin n}

private theorem validAtLevel (k : Ground Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 24)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (v : Pf Γ (relationF s y y) 513) (cut : Hit Γ (cutF y t a) 24)
    (hi : Pf Γ (level s L) 24) :
    Pf Γ (relationF s a a) (2^106+168) := by
  let P := level t.succ 0
  have j := added P Γ
  have m := carry j reg
  have l := carry j all
  have q := carry j v
  rw [renReg] at m
  rw [rename,LowTag.renClaim] at l
  rw [renameRelation] at q
  have f : Decide.CheckRank.Frame Γ s L := ⟨k,big,hi⟩
  have c : LowTag.Cut (P :: Γ.map (rename Fin.succ)) y.succ t.succ 0 a.succ :=
    ⟨⟨k.map j,m,get List.mem_cons_self⟩,cut.shiftCut j,l⟩
  have d := LowTag.Cut.ofDiagonal c (f.map j) (carry j lt) q
  have low := levelBelow hi lt
  have hl : Hit Γ (ex P) 248 :=
    ⟨low,by have r := levelDepth t.succ 0; rw [depth_ex]; unfold P; omega⟩
  refine hl.elim (p:=relationF s a a) (e:=2^106+120) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  exact done d.right.right.pf

private theorem staysValid (k : Ground Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 24)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 0) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s a a) (2^106+216) := by
  let P := level s.succ 0
  have j := added P Γ
  have m := carry j reg
  have h := carry j big
  have l := carry j all
  have q := carry j (ap (readCarrier row y).1 v)
  have w := carry j cut
  rw [renReg] at m h
  rw [rename,LowTag.renClaim] at l
  rw [renameRelation] at q
  rw [renCut] at w
  have z := Decide.NameChild.existsLevel (inRank row v)
  refine z.elim (p:=relationF s a a) (e:=2^106+168) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  exact done (validAtLevel (L:=0) (k.map j) m h (carry j lt) l (pad q (by decide))
    ⟨pad w (by decide),Order.Compose.small (dep_cut ..)⟩ (get List.mem_cons_self))

private theorem weakenRel (p : Pf Γ (relationF s x y) 0)
    (rank : Pf Γ (inLevelF a s) (2^120)) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s x a) (2^120+170) := by
  let P := Order.record 0 s.succ x.succ y.succ
  have j := added P Γ
  have h : Hit Γ (cutF y t a) 0 := ⟨cut,Order.Compose.small (dep_cut ..)⟩
  have inc : Pf Γ (Order.Compose.sub a y) 512 :=
    pad ((done h.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have v : Hit Γ (ex P) 0 := ⟨p,Order.Compose.small (dep_relation ..)⟩
  have u := Order.Compose.Joint.shrink (z:=a.succ) (pad v.opened.right.pf (by decide))
    (carry j inc) (Rank.carryIn j rank)
  refine v.elim (p:=relationF s x a) (e:=2^120+122) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  apply Goal.witness (d:=2^120+110) (P:=Order.record 0 s.succ.succ x.succ.succ a.succ.succ) 0
  rw [renameRecord]
  exact (done v.opened.left.pf).leftRight (done u)

private theorem restrictRight (k : Ground Γ)
    (reg : Pf Γ (regularF t) 512) (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 699) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s a a) (2^108) := by
  let A := regularF t
  let B := regularF s
  let C := HF.Formula.mem t s
  let R := HF.Formula.mem y D
  have u := staysValid ((((k.push A).push B).push C).push R)
    (t:=t) (s:=s) (D:=D) (y:=y)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (extra R (extra C (extra B (extra A all)))) (extra R (extra C (extra B (extra A row))))
    (get List.mem_cons_self) (extra R (extra C (extra B (extra A cut))))
  have z := u.inlineProof (extra C (extra B (extra A v)))
  exact pad (((z.inlineProof (extra B (extra A lt))).inlineProof (extra A big)).inlineProof reg)
    (by decide)

private theorem lowerTarget (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF t) 512) (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (ord : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (entry w x a) (2^233) := by
  have k := (groundAt Ω).map i
  have diag := restrictRight k reg big lt all row (liveRight k.equality row ord p) cut
  let P := HF.Formula.mem a D
  have av := ap (readCarrier row a).2 diag
  have rank := (inRank (extra P row) (y:=a) (get List.mem_cons_self)).inlineProof av
  let Q := relationF s x y
  have out := weakenRel (s:=s) (x:=x) (y:=y) (get (u:=Q) List.mem_cons_self)
    (extra Q (pad rank (by decide))) (extra Q cut)
  have ab := out.inlineProof (readOrder i ord p)
  exact pad (writeOrder (d:=2^231) i ord (pad ab (by decide)) (pad diag (by decide))) (by decide)

private theorem weakenAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (big : Pf Γ (regularF (σ 9)) 512)
    (lt : Pf Γ (.mem (σ 8) (σ 9)) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier (σ 2) (σ 9)) 48) (ord : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (p a r : Fin m)
    (cut : Pf Δ (cutF p (g (σ 8)) a) 0)
    (edge : Pf Δ (entry (g (σ 4)) r p) 0) :
    Pf Δ (entry (g (σ 4)) r a) (2^233) := by
  have j := carry e reg
  have b := carry e big
  have h := carry e all
  have w := carry e ord
  rw [renReg] at j b
  rw [rename,LowTag.renClaim] at h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at w
  exact lowerTarget (Force.comp i e) j b (carry e lt) h (carryCarrier e row) w edge cut

private theorem weakDepth : depth Saved.weakerF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and] at h
  omega

theorem weaker (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (big : Pf Γ (regularF (σ 9)) 512)
    (lt : Pf Γ (.mem (σ 8) (σ 9)) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier (σ 2) (σ 9)) 48)
    (ord : Pf Γ (Pin.relation (σ 4) (σ 9)) 48) :
    Pf Γ (rename σ Saved.weakerF) (2^233+20) := by
  suffices v : Goal Γ (rename σ Saved.weakerF) (2^233+20) from
    v ((depth_rename ..).le.trans weakDepth)
  simp only [Saved.weakerF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply weakenAt (σ:=σ) i reg big lt all row ord (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem q))))))

open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private anchorDepth from Hub.ForcingPinnedTest


private theorem firstGap {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 1) (j 2)) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  exact pad (Given.pf (Given.left (Given.split c₁))) (by decide)

theorem twoWeaker {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (law : closedAtInput LowTag.law ∈ Ω) :
    Pf Γ (rename (g ∘ middle) Saved.weakerF) (2^233+20) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.weakerF) (2^233+20) := by
  have a := tables i
  have c := (graphFacts i).1
  have k := (groundAt Ω).map i
  have t := original i _ (.tail _ (setupKept law))
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (g ∘ shiftSlots 19 2) 18) ∘
    Fin.elim0 = Fin.elim0 from funext fun i => i.elim0] at t
  have all := LowTag.proveAll k t
  obtain ⟨u,v,w⟩ := threeCuts k c a
  have start := firstGap c
  have j := (gaps c).1
  have mid := Order.Compose.trans (ordinal v.reg) j start
  have last := Order.Compose.trans (ordinal w.reg) v.lt j
  exact ⟨weaker (σ:=g ∘ middle) i (firstData c).1 v.reg (pad mid (by decide)) all
      a.middle.carrier a.middle.order,
    weaker (σ:=g ∘ lastMix) i u.reg w.reg (pad last (by decide)) all a.v.carrier a.v.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseWeak

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSix
section


/-! # The remaining two mixed conditions and their up and trigger clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open Source.Forcing.Realize
open GraphKit.Orders (cutF)
open Search.Reflection.Operation.Forward.Joint
open private Prepared.Part Prepared.both Prepared.one from Hub.CodeRowTheory
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Hub.CodeEquationForward
open private renameId from Hub.CodeSetBlock


/-- The only conjuncts left here concern the mixed conditions or passage
from the smaller order to the larger one. -/
def lifts : HF.Formula 10 := andF Saved.upF Saved.triggerF

def Six : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle lifts) (rename lastMix lifts)

theorem sixDepth : depth Six ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  rw [fiveLaws,depth_and,depth_and,depth_and] at h
  simp only [Six,depth_and,depth_rename,depth]
  unfold lifts; omega

private theorem lowTagLaw (Ω : List (HF.Formula 1)) :
    closedAtInput LowTag.law ∈ initial Ω := by
  have k : closedAtInput LowTag.law ∈ Search.Reflection.Operation.Forward.Joint.full
      (Search.Reflection.Operation.Forward.Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ List.mem_cons_self)))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))


end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSix
