import Hub.CodeSetOrderPairs
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowLevel
import Hub.CodeFamilyCheckFirst
import Hub.CodeGroundUniversal
import Hub.CodeFamilyCleanValue
import Hub.CodeJointMember
import Hub.CodeSearchAdjoinPatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLowCut
section




/-! # Restricting a term condition at an arbitrary regular height
The computation uses regularity directly, including for limit stages.
A firing row witnesses its coordinate inside the restricting level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {L M : Fin n}
open private Decide.NameChild.first from Hub.CodeFamilyCheckFirst

theorem makeCut (a : Decide.CheckRank.Frame Γ c L) (q : Fin n) :
    Hit Γ (ex (cutF q.succ c.succ 0)) (2^101) := by
  have m := a.ground.intersect q L
  let P := Compose.meet q.succ L.succ 0
  have h := a.map (added P Γ)
  have low : Pf (P :: Γ.map (rename Fin.succ)) (cutF q.succ c.succ 0) (2^100+224) := by
    have i := m.opened.fresh.left.start
    have j := m.opened.fresh.right
    let p := HF.Formula.mem 0 (Fin.succ (0 : Fin (n+1)))
    let z := Compose.belongs 0 q.succ.succ c.succ.succ
    have u := h.map (added p _)
    have y := inOfMem u.lev i.right.pf
    have w : Hit (z :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) z 0 := by
      have e := dep_in 0 c.succ.succ
      exact ⟨get List.mem_cons_self,by simp only [z,Compose.belongs,depth_and,depth]; omega⟩
    have k := h.map (added z _)
    have l := memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev w.right.pf
    have e := ap (Order.extra z j.pf) (((done w.left.pf).leftRight (done l)) j.assume.size)
    have f := (((done i.left.pf).leftRight (done y)).imp.leftRight (done e).imp).all
    exact pad (f (small (dep_cut ..))) (by decide)
  have s : depth (ex (cutF q.succ c.succ 0)) ≤ 430 := by
    have z := dep_cut q.succ c.succ 0
    rw [depth_ex]
    omega
  refine ⟨pad (d:=max 4 (2^100+236)+48) (m.elim (e:=2^100+236) ?_ s) (by decide),s⟩
  exact done (low.exFresh (fits s))

structure Cut (Γ : List (HF.Formula n)) (q c L r : Fin n) : Prop where
  low : Decide.CheckRank.Frame Γ c L
  desc : Hit Γ (cutF q c r) 24
  incl : Pf Γ (.all (claim 0)) (2^101)

namespace Cut

theorem map (a : Cut Γ q c L r) (j : Force.extend f Γ Δ) :
    Cut Δ (f q) (f c) (f L) (f r) := by
  have k := carry j a.incl
  rw [rename,renClaim] at k
  exact ⟨a.low.map j,a.desc.shiftCut j,k⟩

private theorem bound (a : Cut Γ q c L r) (l : Hit Γ (rank q c b) 24) :
    Pf Γ (bounded r b) 83 := by
  let p := HF.Formula.mem 0 r.succ
  have u := (a.desc.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have f := ((l.fresh.under p).ap u.left.pf).ap u.right.pf
  exact (done f.pf).imp.all (small (boundedDepth ..))

theorem inside (a : Cut Γ q c L r) (rawQ : Hit Γ (Order.Compose.raw q) 72) :
    Pf Γ (.mem r L) (2^100+176) := by
  let P := andF (.mem 0 c.succ) (rank q.succ c.succ 0)
  have l := rawQ.ranksAt a.low.reg
  have j := a.map (added P Γ)
  have h := j.low.into l.opened.left.pf (j.bound l.opened.right)
  exact l.elim (p:=.mem r L) (e:=2^100+128) (done (pad h (by decide))) (of_decide_eq_true rfl)

private theorem rowLow (a : Cut Γ q c L r) (m : Pf Γ (.mem x r) 24)
    (h : Hit Γ (rowF x t i y z) 24) : Pf Γ (inLevelF t c) (2^100+5200) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ.succ i.succ.succ 1)
    (andF (VonNeumannArithmetic.ordered y.succ.succ z.succ.succ 0) (VonNeumannArithmetic.ordered 1 0 x.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := comp (added (ex P) Γ) (added P _)
  have k := (a.map f).low
  have l := Rank.carryIn f (a.desc.was m).right.pf
  have w := hit.opened.opened
  let R := VonNeumannArithmetic.ordered (1 : Fin (n+2)) 0 x.succ.succ
  have first := Decide.NameChild.first (k.ground.push R) (Order.extra R (ordOfReg k.reg))
    (Order.extra R l) (y:=1) (a:=0) ⟨get List.mem_cons_self,w.right.right.size⟩
  have left := first.inlineProof w.right.right.pf
  have u := Decide.NameChild.first k.ground (ordOfReg k.reg) left w.left
  apply pad (d:=max 24 (2^100+5148)+48) _ (by decide)
  refine hit.elim (e:=2^100+5148) ?_ (small (dep_in ..))
  rw [renIn]
  refine Goal.raise (d:=max 0 (2^100+5048)+48) ?_ (by decide)
  refine hit.opened.elim (e:=2^100+5048) ?_
  rw [renIn]
  exact done (pad u (by decide))

private theorem hasLow (a : Cut Γ q c L r) (h : Hit Γ (hasF r t i y z) 24) :
    Pf Γ (inLevelF t c) (2^100+5248) := by
  let P := andF (.mem 0 r.succ) (rowF 0 t.succ i.succ y.succ z.succ)
  have l := (a.map (added P Γ)).rowLow h.opened.left.pf h.opened.right
  refine h.elim (e:=2^100+5200) ?_ (small (dep_in ..))
  rw [renIn]
  exact done l

theorem fireLow (a : Cut Γ q c L r) (h : Pf Γ (fires g r t s i y) 0) :
    Pf Γ (inLevelF t c) (2^102) := by
  let P := andF (hasF r.succ t.succ i.succ y.succ 0) (tripleF g.succ t.succ s.succ 0)
  have hit := Hit.mk h (small (dep_fire ..))
  have u := (a.map (added P Γ)).hasLow hit.opened.left
  apply pad (d:=max 0 (2^100+5248)+48) _ (by decide)
  refine hit.elim (e:=2^100+5248) ?_ (small (dep_in ..))
  rw [renIn]
  exact done u

end Cut

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLowCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLowStep
section



/-! # Both comparisons at the same term-order history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {L M : Fin n}

open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
namespace Cut

private theorem liftCut (a : Cut Γ q c L r) (ct : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (inLevelF t c) (2^102)) (k : Hit Γ (cutF r t x) 24) :
    Pf Γ (cutF q t x) (2^103) := by
  let p := HF.Formula.mem 0 x.succ
  let P := Compose.belongs 0 q.succ t.succ
  have j := k.fresh.left.start
  have u := (a.desc.shiftCut (added p Γ)).was j.left.pf
  have left := (done u.left.pf).leftRight (done j.right.pf)
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have v := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Compose.belongs,depth_and,depth]; omega⟩
  have f := added P Γ
  have z := a.map f
  have e := carry f ct
  rw [renCoord] at e
  have y := includeLevel z.incl (ordOfReg z.low.reg) (ordOfReg (regularAt e))
    (Rank.carryIn f l) h.right.pf
  have m := z.desc.put (pad h.left.pf (by decide)) y
  have b := (k.shiftCut f).put m (pad h.right.pf (by decide))
  exact pad ((left.imp.leftRight (done b).imp).all (small (dep_cut q t x))) (by decide)

theorem trigger (a : Cut Γ q c L r) (ct : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (inLevelF t c) (2^102)) (k : Pf Γ (Order.Compose.test g r t s) 0) :
    Pf Γ (Order.Compose.test g q t s) (2^103+84) := by
  let P := andF (cutF r.succ t.succ 0) (tripleF g.succ t.succ s.succ 0)
  have h := Hit.mk k (small (depthTest ..))
  have j := added P Γ
  have z := carry j ct
  rw [renCoord] at z
  have v := (a.map j).liftCut z (Rank.carryIn j l) h.opened.left
  refine h.elim (e:=2^103+36) ?_ (small (depthTest g q t s))
  rw [Order.Compose.renTest]
  apply Goal.witness (P:=andF (cutF q.succ.succ t.succ.succ 0)
    (tripleF g.succ.succ t.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact ((done v).leftRight (done h.opened.right.pf)).raise (by decide)

private theorem agrees (a : Cut Γ q c L r) (h : Pf Γ (stepF g b q q) 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (k : Pf Γ (Order.Compose.test g r t s) 0) (i y : Fin n) :
    Goal Γ ((fires g r t s i y).imp
      (.all ((fires g.succ r.succ t.succ s.succ i.succ 0).imp (.eq y.succ 0)))) (2^104) := by
  let P := fires g r t s i y
  let Q := fires g.succ r.succ t.succ s.succ i.succ 0
  have f := Force.addContext Γ P
  have l := (a.map f).fireLow (g:=g) (t:=t) (s:=s) (i:=i) (y:=y) (get List.mem_cons_self)
  have v := (a.map f).trigger (Order.extra P ct) l (Order.extra P k)
  have eq := evalAt (Order.extra P h) (Order.extra P m) (Order.extra P ct) v
  have z := (Hit.mk eq (small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot y
  simp only [Line.rename_and,rename,renFire] at w
  have one := includedFire (g:=g) (c:=t) (r:=s) (j:=i) (y:=y)
    (a.desc.under P) (get List.mem_cons_self)
  have two := includedFire (g:=g.succ) (c:=t.succ) (r:=s.succ) (j:=i.succ) (y:=0)
    ((a.desc.under P).shiftCut (added Q _)) (get List.mem_cons_self)
  have u := (((w.left.ap one).fresh.under Q).ap two)
  exact (done u.pf).imp.all.imp.raise (by decide)

private theorem consistent (a : Cut Γ q c L r) (h : Pf Γ (stepF g b q q) 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (k : Pf Γ (Order.Compose.test g r t s) 0) :
    Pf Γ (consistentF g r r t s) (2^104+32) := by
  have f := comp (up Γ) (up _)
  have v := carry f ct
  have w := carry f k
  rw [renCoord] at v
  rw [Order.Compose.renTest] at w
  have left := (a.map f).agrees (stepCarry f h) (carry f m) v w 1 0
  let P := fires g.succ.succ r.succ.succ t.succ.succ s.succ.succ 1 0
  have right : Goal ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) (P.imp P) 2 :=
    (done (get (d:=0) List.mem_cons_self)).imp
  exact ((left.leftRight right).all.all) (small (dep_con g r r t s))

private theorem covers (a : Cut Γ q c L r) (h : Pf Γ (consistentF g q q t s) 80) :
    Pf Γ (consistentF g q r t s) 304 := by
  have f := comp (up Γ) (up _)
  have l := (Hit.mk h (small (dep_con ..))).fresh.fresh
  let P := fires g.succ.succ r.succ.succ t.succ.succ s.succ.succ 1 0
  have v := includedFire (g:=g.succ.succ) (c:=t.succ.succ) (r:=s.succ.succ) (j:=1) (y:=0)
    ((a.desc.shiftCut f).under P) (get List.mem_cons_self)
  exact ((done l.left.pf).leftRight (done v).imp).all.all (small (dep_con g q r t s))

theorem both (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (h : Pf Γ (stepF g b q q) 0) :
    Pf Γ (stepF g b q r) (2^105+86) ∧ Pf Γ (stepF g b r r) (2^105+86) := by
  have l := (unpack h).left.pf
  have v := (unpack h).right.right.left
  have z := inOfMem a.low.lev (a.inside v)
  have ix : Pf Γ (inLevelF r b) (2^105) :=
    pad (mono hi.ground (ordOfReg hi.reg) (Decide.NameChild.existsLevel l) lt z) (by decide)
  constructor
  · refine build (d:=2^105) (pad l (by decide)) ix (pad v.pf (by decide)) ?_
    intro m Δ f j t s i ct k
    exact pad ((a.map j).covers (evalAt (stepCarry j h) i ct k)) (by decide)
  · refine build (d:=2^105) ix ix (pad (rawCut a.desc v) (by decide)) ?_
    intro m Δ f j t s i ct k
    exact pad ((a.map j).consistent (stepCarry j h) i ct k) (by decide)

end Cut

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLowStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLow
section


/-! # Project a valid full condition to any smaller regular level

The order and the carrier are read from the actual order frame.
Use one history of q at height b to verify both q ≤ r and r ≤ r.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}

open Force (Site)
open GraphKit.Orders (carrierF)
open private Order.spec from Hub.CodeSetOrderPairs
variable {L M : Fin n} {w : Site n}

private def projected (q r b L : Fin n) :=
  andF (.mem r L) (andF (relationF b q r) (relationF b r r))

private theorem projectedSize (q r b L : Fin n) : depth (projected q r b L) ≤ 430 := by
  have u := dep_relation b q r
  have v := dep_relation b r r
  simp only [projected,depth_and,depth]
  omega

private theorem relation (l : Pf Γ (Order.history g b) 24)
    (h : Pf Γ (stepF g b q r) (2^105+86)) :
    Pf Γ (relationF b q r) (2^105+122) := by
  have u : Goal Γ (Order.record g b q r) (2^105+110) :=
    ((done l).leftRight (done h)).raise (by decide)
  have b₀ := histDepth g b
  have b₁ := dep_step g b q r
  exact Order.introduce (u (by rw [Order.record,depth_and]; omega))

namespace Cut

private theorem fromSteps (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (l : Pf Γ (Order.history g b) 24)
    (h : Pf Γ (stepF g b q q) 0) : Pf Γ (projected q r b L) (2^106) := by
  obtain ⟨qr,rr⟩ := a.both hi lt h
  have x := relation l qr
  have y := relation l rr
  have low := a.inside (unpack h).right.right.left
  have out : Goal Γ (projected q r b L) (2^106) :=
    ((done low).leftRight ((done x).leftRight (done y))).raise (by decide)
  exact out (projectedSize ..)

private theorem ofDiagonal (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (h : Pf Γ (relationF b q q) 513) :
    Hit Γ (projected q r b L) (2^106+72) := by
  let P := Order.record 0 b.succ q.succ q.succ
  let Q := stepF 0 b.succ q.succ q.succ
  have f := added P Γ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have z : Hit Γ (ex P) 513 := ⟨h,small (dep_relation b q q)⟩
  have k := (a.map (comp f j)).fromSteps (hi.map (comp f j)) (carry (comp f j) lt)
    (g:=0) (Order.extra Q z.opened.left.pf) (get List.mem_cons_self)
  have w := k.inlineProof z.opened.right.pf
  have size := projectedSize q r b L
  refine ⟨z.elim (e:=24+2^106) ?_ size,size⟩
  simp only [projected,Line.rename_and,renameRelation,rename]
  exact done w

theorem projects (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order) (pair : pairLaw n ∈ Γ)
    (v : Pf Γ (Force.valid w q) 512) :
    Pf Γ (.mem r L) (2^108) ∧ Pf Γ (Force.valid w r) (2^108) ∧
    Pf Γ (Force.edge w q r) (2^108) := by
  have s : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have x := (Order.spec o.carrier q s).1
  have y := (Order.spec o.carrier r s).2
  rw [renameCarrier] at x y
  have z := a.ofDiagonal hi lt (ap x v)
  have u := z.right
  exact ⟨pad z.left.pf (by decide),pad (ap y u.right.pf) (by decide),
    pad (o.write pair u.left.pf u.right.pf) (by decide)⟩

end Cut

/-- Open the projected condition while keeping the actual cut receipt.
The validity proof is inlined so the continuation can use it at 512. -/
theorem withProjection (a : Decide.CheckRank.Frame Γ c L) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order) (pair : pairLaw n ∈ Γ)
    (j : closed n law ∈ Γ) (v : Pf Γ (Force.valid w q) 512)
    {X : HF.Formula n} (x : depth X ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Cut Δ (f q) (f c) (f L) r → Pf Δ (.mem r (f L)) (2^108) →
      Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (Force.edge (w.map f) (f q) r) (2^239) →
      Pf Δ (rename f X) d) :
    Pf Γ X (2^108+d+48) := by
  let P := cutF q.succ c.succ 0
  let B := Force.valid (w.map Fin.succ) 0
  have u := makeCut a q
  have i := added P Γ
  have k := Force.addContext (P :: Γ.map (rename Fin.succ)) B
  have l := carry i (proveAll a.ground j)
  rw [rename,renClaim] at l
  have z : Cut (P :: Γ.map (rename Fin.succ)) q.succ c.succ L.succ 0 :=
    ⟨a.map i,u.opened.pad (by decide),l⟩
  obtain ⟨inL,valid,edge⟩ := z.projects (w:=w.map Fin.succ) (hi.map i)
    (carry i lt) (o.map i) (i _ pair) (Force.carryValid i v)
  have g := go (f:=Fin.succ) (comp i k) 0 (z.map k) (Order.extra _ inL)
    (get List.mem_cons_self) (pad (Order.extra _ edge) (by decide))
  exact pad (u.elim (e:=2^108+d) (done (g.inlineProof valid)) x) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLow

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows
section



/-! # Every typed row at a coordinate lying in the low level survives the cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {L M : Fin n}
open private Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim from Q5Bounds.Q5.Lower.Frontend.CodeJointLowLevel
namespace Cut
variable {w j : Fin n}

private theorem layers (d₁ : Rank.Layer Γ s) (d₂ : Rank.Layer Γ u)
    (d₃ : Rank.Layer Γ v) (d₄ : Rank.Layer Γ b) (top : Rank.Layer Γ c)
    (i₁ : Pf Γ (.mem s u) 24) (i₂ : Pf Γ (.mem u v) 24)
    (i₃ : Pf Γ (.mem v b) 24) (i₄ : Pf Γ (.mem b c) 24)
    (h : Hit Γ (rowF w t j y a) 24)
    (t₁ : Pf Γ (inLevelF t s) (2^106)) (j₁ : Pf Γ (inLevelF j s) (2^106))
    (y₁ : Pf Γ (inLevelF y s) (2^106)) (a₁ : Pf Γ (inLevelF a s) (2^106)) :
    Pf Γ (inLevelF w c) (2^116) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ.succ j.succ.succ 1)
    (andF (VonNeumannArithmetic.ordered y.succ.succ a.succ.succ 0) (VonNeumannArithmetic.ordered 1 0 w.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := comp (added (ex P) Γ) (added P _)
  have h' := hit.opened.opened
  have left := Rank.pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (carry f i₁) (carry f i₂) (h'.left.pad (by decide))
    (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f t₁) (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f j₁)
  have right := Rank.pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (carry f i₁) (carry f i₂) h'.right.left (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f y₁) (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f a₁)
  have out := Rank.pairRank (d₃.map f) (d₄.map f) (top.map f)
    (carry f i₃) (carry f i₄) h'.right.right left right
  apply pad (d:=max 24 (2^114)+48) _ (by decide)
  refine hit.elim (e:=2^114) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (2^112)+48) _ (by decide)
  refine hit.opened.elim (e:=2^112) ?_
  rw [renIn]
  exact (done out).raise (by decide)

private theorem sized (k : Cut Γ q c L r) (step : Rank.Steps Γ x b 4)
    (l : Pf Γ (.mem b c) 24) (bt : Pf Γ (bounded t x) 24)
    (h : Hit Γ (typed w t j y a) 0) :
    Pf Γ (.mem w L) (2^120) := by
  cases step with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          have t₁ := fromLower d₁.ground d₁.ordinal d₁.existsLevel (lowerOfBound first bt)
          have j₁ := Decide.NameChild.down d₁.ground d₁.ordinal t₁ h.right.right.left.pf
          have ct := h.right.left
          rw [coordinateF,Line.rename_and] at ct
          have rt : Hit Γ (regularF t) 72 := ct.left
          rw [regularF,GraphKit.Orders.regular,Line.rename_and] at rt
          have z := size (0 : Fin (n+1))
          have atLevel : ∀ {s : Fin n}, Rank.Layer Γ s → Hit Γ (claim s) (2^101+2) := by
            intro s _
            have h₀ := (Hit.mk k.incl (by rw [depth]; omega)).atSlot s
            rw [renClaim] at h₀
            exact h₀
          have l₁ := atLevel d₁
          have y₁ := ((((Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim l₁ t y).ap d₁.ordinal).ap rt.left.pf).ap t₁).ap
            h.right.right.right.left.pf
          have a₁ := ((((Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim l₁ t a).ap d₁.ordinal).ap rt.left.pf).ap t₁).ap
            h.right.right.right.right.pf
          have out := layers d₁ d₂ d₃ d₄ k.low.layer i₁ i₂ i₃ l h.left
            (pad t₁ (by decide)) (pad j₁ (by decide)) (pad y₁.pf (by decide)) (pad a₁.pf (by decide))
          exact pad (memOfIn k.low.layer.unif k.low.lev out) (by decide)

private theorem typedRank (k : Cut Γ q c L r) (ti : Pf Γ (inLevelF t c) (2^103))
    (h : Hit Γ (typed w t j y a) 0) :
    Pf Γ (inLevelF w c) (2^124) := by
  let U := andF (.mem 0 c.succ) (bounded t.succ 0)
  have l := Hit.mk (lowerOfIn k.low.layer.unif ti) (small (lowerDepth ..))
  have u := added U Γ
  have z : Pf Γ (.mem w L) (2^103+128+(2^120+48*4)+48) := by
    apply pad (d:=max (max (2^100+3) (2^103)+128) (2^120+48*4)+48) _ (by decide)
    refine l.elim (e:=2^120+48*4) ?_ (of_decide_eq_true rfl)
    apply done
    apply (k.low.map u).room Rank.Steps.nil l.opened.left.pf w.succ 4
    intro m Δ f ext _ b steps i
    have bt := carry ext l.opened.right.pf
    rw [renBounded] at bt
    have row := h.map (comp u ext)
    simp only [typed,Line.rename_and,renRow,renCoord,rename,renIn] at row
    exact sized (k.map (comp u ext)) steps i bt row
  exact pad (inOfMem k.low.lev z) (by decide)

open private Q5Bounds.Frontend.SetProof.Order.Compose.readType from Hub.CodeComposeCut
open private Q5Bounds.Frontend.SetProof.Order.Compose.moveFire from Hub.CodeComposeCut

private theorem fromType (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (h : Hit Γ (rowF w t j y a) 24)
    (i : Pf Γ (.mem w q) 24) : Pf Γ (inLevelF w c) (2^124+291) := by
  apply Q5Bounds.Frontend.SetProof.Order.Compose.readType (d:=2^124) (rq.typeAt i) (small (dep_in w c))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have e := r.low.ground.equality
  have s := rowIndex (c:=f t) (i:=f j) (y:=f y) (a:=f a) e (h.map ext) typed.left
  have z := memOfIn r.low.layer.unif r.low.lev (Rank.carryIn ext ti)
  have l := ap (e.mem s (e.refl (f L))) z
  rw [renIn]
  exact typedRank r (pad (inOfMem r.low.lev l) (by decide)) typed

private theorem fromHas (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (i : Hit Γ (hasF q t j y a) 24) :
    Pf Γ (hasF r t j y a) (2^124+400) := by
  let P := andF (.mem 0 q.succ) (rowF 0 t.succ j.succ y.succ a.succ)
  have f := added P Γ
  have l := k.map f
  have t₀ := l.fromType (rq.shiftRaw f) (Rank.carryIn f ti) i.opened.right i.opened.left.pf
  have z := l.desc.put (pad i.opened.left.pf (by decide : 24 ≤ 2^124+291)) t₀
  refine i.elim (p:=hasF r t j y a) (e:=2^124+352) ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 r.succ.succ)
    (rowF 0 t.succ.succ j.succ.succ y.succ.succ a.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z).leftRight (done i.opened.right.pf)

theorem survives (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (h : Pf Γ (fires g q t s i y) d) :
    Pf Γ (fires g r t s i y) (max d (2^124+400)+108) := by
  apply Q5Bounds.Frontend.SetProof.Order.Compose.moveFire (e:=2^124+400) h
  intro m Δ f ext b has
  exact (k.map ext).fromHas (rq.shiftRaw ext) (Rank.carryIn ext ti) has

/-! ## Coverage of a low label by the restricted condition -/

private theorem identity (a : Cut Γ q c L r) (sm : Pf Γ (.mem s L) 512) :
    Pf Γ (cutF s c s) (2^101) := by
  let p := HF.Formula.mem 0 s.succ
  let P := Compose.belongs 0 s.succ c.succ
  have f := added p Γ
  have k := a.low.map f
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have j := Decide.NameChild.down k.ground (ordOfReg k.reg) (inOfMem k.lev (carry f sm)) i
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have u := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Compose.belongs,depth_and,depth]; omega⟩
  have out := (((done i).leftRight (done j)).imp.leftRight (done h.left.pf).imp).all
  exact pad (out (small (dep_cut s c s))) (by decide)

private theorem transfer (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (m : Pf Γ (.mem t b) 0)
    (ct : Pf Γ (coordinateF t) 0) (k : Pf Γ (Order.Compose.test g r t u) 0)
    (p : Pf Γ (fires g s t u i y) 0) : Pf Γ (fires g r t u i y) (2^128) := by
  have low := l.fireLow p
  have k' := a.trigger ct low k
  have e := evalAt h m ct k'
  have z := (Hit.mk e (small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot y
  simp only [Line.rename_and,rename,renFire] at w
  have full := w.right.ap p
  exact pad (a.survives (unpack h).right.right.left low full.pf) (by decide)

private theorem coverage (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (rr : Pf Γ (stepF g b r r) (2^105+86))
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0) (k : Pf Γ (Order.Compose.test g r t u) 0) :
    Pf Γ (consistentF g r s t u) (2^130) := by
  let P := fires g.succ.succ s.succ.succ t.succ.succ u.succ.succ 1 0
  have f := comp (comp (up Γ) (up _)) (Force.addContext _ P)
  have v := carry f ct
  have w := carry f k
  rw [renCoord] at v
  rw [Order.Compose.renTest] at w
  have right := (a.map f).transfer (l.map f) (stepCarry f h) (carry f m) v w
    (i:=1) (y:=0) (get List.mem_cons_self)
  have e := evalAt rr m ct k
  have left := (Hit.mk e (small (dep_con ..))).fresh.fresh.left
  exact pad (((done left.pf).leftRight (done right).imp).all.all
    (small (dep_con g r s t u))) (by decide)

private theorem lifts (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (rr : Pf Γ (stepF g b r r) (2^105+86)) :
    Pf Γ (stepF g b r s) (2^130+86) := by
  refine build (d:=2^130) (pad (unpack rr).left.pf (by decide))
    (pad (unpack h).right.left.pf (by decide))
    (pad (rawCut a.desc (unpack h).right.right.left) (by decide)) ?_
  intro m Δ f j t u i ct k
  exact (a.map j).coverage (l.map j) (stepCarry j h) (stepCarry j rr) i ct k

theorem restrictStep (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (sm : Pf Γ (.mem s L) 512) (h : Pf Γ (stepF g b q s) 0) :
    Pf Γ (stepF g b r s) (2^132) := by
  let P := cutF s c s
  let Q := stepF g b q q
  have f := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have l : Cut (P :: Γ) s c L s :=
    ⟨a.low.map f,⟨get List.mem_cons_self,small (dep_cut ..)⟩,Order.extra P a.incl⟩
  have z := a.map (comp f j)
  have rr := (z.both (hi.map (comp f j)) (Order.extra Q (Order.extra P lt))
    (g:=g) (get List.mem_cons_self)).2
  have out := z.lifts (l.map j) (Order.extra Q (Order.extra P h)) rr
  exact pad ((out.inlineProof (Order.extra P (stepSelf h))).inlineProof (a.identity sm)) (by decide)

end Cut
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointActivityRank
section


/-! # Ranks needed for projecting an active child

Suppose L is the level at c and A is in L. An entry ⟨t,z⟩ ∈ A
immediately bounds t by the first coordinate lemma. For the tag,
use the two right membership proofs z ∈ {t,z} ∈ ⟨t,z⟩. Thus z
belongs to L as well. Every s with z = {s} then lies in L. In
particular, to retain activity along q ↦ r it will suffice to
compare q and r against conditions s in L. There is no need to
assume that q or the entire carrier belongs to L.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

theorem second (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem j L) (2^101)) (v : Pf Γ (VonNeumannArithmetic.ordered t z j) 24) :
    Pf Γ (.mem z L) (2^102) := by
  let P := andF (doubleton t.succ.succ t.succ.succ 1)
    (andF (doubleton t.succ.succ z.succ.succ 0) (doubleton 1 0 j.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := ⟨v,of_decide_eq_true rfl⟩
  have i := comp (Order.added (ex P) Γ) (Order.added P _)
  have F := a.map i
  have E := F.ground.equality
  have o := ordOfReg F.reg
  have parts := hit.opened.opened
  have outer := E.rightMem parts.right.right.pf
  have inner := E.rightMem parts.right.left.pf
  have first := NameChild.down F.ground o (inOfMem F.lev (carry i u)) outer
  have h := NameChild.down F.ground o first inner
  have r := memOfIn (F.ground.uniformAt o) F.lev h
  refine pad (hit.elim (p:=.mem z L) (e:=2^101+3000) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (hit.opened.elim (p:=.mem z.succ L.succ) (done r)).raise (by decide)

theorem label (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem A L) 512) (e : Pf Γ (entry A t z) 24) :
    Pf Γ (.mem z L) (2^103) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ z.succ 0) (.mem 0 A.succ)
  have i := Order.added P Γ
  have hit : Hit Γ (ex P) 24 := ⟨e,of_decide_eq_true rfl⟩
  have F := a.map i
  have o := ordOfReg F.reg
  have p := NameChild.down F.ground o (inOfMem F.lev (carry i u)) hit.opened.right.pf
  have b := memOfIn (F.ground.uniformAt o) F.lev p
  have l := second F (pad b (by decide)) hit.opened.left.pf
  exact pad (hit.elim (p:=.mem z L) (done l) (of_decide_eq_true rfl)) (by decide)

theorem labelMember (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem z L) (2^103)) (v : Pf Γ (doubleton s s z) 24) :
    Pf Γ (.mem s L) (2^104) := by
  have o := ordOfReg a.reg
  have j := a.ground.equality.leftMem (pad v (by decide))
  have l := NameChild.down a.ground o (inOfMem a.lev u) j
  exact pad (memOfIn (a.ground.uniformAt o) a.lev l) (by decide)

theorem child (a : CheckRank.Frame Γ c L) (u : Pf Γ (.mem A L) 512)
    (v : Pf Γ (Atoms.EqLogic.active w q t A) 512) :
    Pf Γ (.mem t L) (2^102) := by
  let P := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) q.succ 0)
  have i := Order.added P Γ
  unfold Atoms.EqLogic.active at v
  have hit : Hit Γ (ex P) 512 := ⟨v,of_decide_eq_true rfl⟩
  have F := a.map i
  have o := ordOfReg F.reg
  have p := NameChild.entryRank F.ground o (inOfMem F.lev (carry i u)) hit.opened.left.pf
  have h := memOfIn (F.ground.uniformAt o) F.lev p
  exact pad (hit.elim (p:=.mem t L) (done h) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointActivityRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointActivity
section


/-! # Projecting activity to a smaller condition

For each tag z keep the same row of A. Under the assumption that z
is nonempty, open its singleton description. The old label s is in L
by the rank lemma. Replace q ≤ s with r ≤ s and use the same witness
s. The comparison assumption is the only use of the order of labels.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Force (edge N)

def Compare (Γ : List (HF.Formula n)) (w : Site n) (L q r : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (.mem s (f L)) 512 →
      Pf Δ (edge (w.map f) (f q) s) 512 → Pf Δ (edge (w.map f) (f r) s) (2^239)

theorem Compare.map (a : Compare Γ w L q r) (i : Force.extend f Γ Δ) :
    Compare Δ (w.map f) (f L) (f q) (f r) := fun j => a (comp i j)

private theorem single (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem z L) (2^103))
    (u : Pf Γ (Filter.condition w q z) 25) :
    Pf Γ (Filter.condition w r z) (2^239+2^104+132) := by
  let P := andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))
  let Λ := P :: Γ.map (rename Fin.succ)
  let S := HF.Formula.mem 0 L.succ
  have i := Order.added P Γ
  have j := Force.addContext Λ S
  have b : Hit Γ (ex P) 25 := ⟨u,of_decide_eq_true rfl⟩
  have low := labelMember (a.map i) (carry i l) b.opened.left.pf
  have e := b.opened.right.left.pf
  have f := b.opened.right.right.right.pf
  have m := h (comp i j) 0 (pad (Order.extra S e) (by decide))
    (get List.mem_cons_self) (pad (Order.extra S f) (by decide))
  have p := m.inlineProof low
  have t := (carryValid i v).andI p (of_decide_eq_true rfl)
  have y := b.opened.left.pf.andI (e.andI t (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have k : Pf Λ (Filter.condition (w.map Fin.succ) r.succ z.succ)
      (2^104+2^239+84) := by
    unfold Filter.condition
    exact Deriv.exI 0 y (of_decide_eq_true rfl)
  exact b.elim (p:=Filter.condition w r z) (done k) (of_decide_eq_true rfl)

private theorem replace (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem z L) (2^103))
    (u : Pf Γ (Filter.mark w q z) 24) :
    Pf Γ (Filter.mark w r z) (2^239+2^104+134) := by
  let U := N (empty z)
  have i := Force.addContext Γ U
  have t : Pf (U :: Γ) (Filter.condition w q z) 25 :=
    ap (Order.extra U u) (get (d:=0) List.mem_cons_self)
  have e := single (a.map i) (h.map i) (Order.extra U v) (Order.extra U l) t
  exact e.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem project (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem A L) 512)
    (u : Pf Γ (Atoms.EqLogic.active w q t A) 512) :
    Pf Γ (Atoms.EqLogic.active w r t A) (2^240) := by
  let P := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) q.succ 0)
  let Q := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) r.succ 0)
  unfold Atoms.EqLogic.active at u ⊢
  have b : Hit Γ (ex P) 512 := ⟨u,of_decide_eq_true rfl⟩
  have i := Order.added P Γ
  have e := b.opened.left.pf
  have k := label (a.map i) (carry i l) e
  have m := replace (a.map i) (h.map i) (carryValid i v) k b.opened.right.pf
  have z := e.andI m (of_decide_eq_true rfl)
  have w := z.exFresh (of_decide_eq_true rfl)
  exact pad (b.elim (p:=ex Q) (done w) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointActivity

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
section




/-! # Restricting the condition preserves every comparison to a low label

Unpack the stored order graph with pair injectivity. The original
history serves for the projected comparison, and the diagonal needed
to write the order graph comes from the validity of the label.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Force (Site)
open GraphKit.Orders (carrierF)
open private Order.spec from Hub.CodeSetOrderPairs
variable {L M : Fin n} {w : Site n}

namespace Cut

private theorem decode (e : EqEnv Γ)
    (h : Pf Γ (VonNeumannArithmetic.ordered q s z) 24)
    (a : Pf Γ (VonNeumannArithmetic.ordered x y z) 24)
    (r : Pf Γ (relationF b x y) 48) : Pf Γ (relationF b q s) 5174 := by
  let P := VonNeumannArithmetic.ordered q s z
  let Q := VonNeumannArithmetic.ordered x y z
  have k := ((e.push P).push Q).decode (w:=z) (x:=q) (y:=s) (u:=x) (v:=y) b
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ap ((k.inlineProof (Order.extra P a)).inlineProof h) r

private theorem readEdge (e : EqEnv Γ) (o : Frame Γ b w.carrier w.order)
    (h : Pf Γ (Force.edge w q s) 512) :
    Pf Γ (relationF b q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap ((o.openedAt P).fromEdges 0) hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := decode ((e.next P).map f) (b:=b.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

private theorem restrictRelation (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (sm : Pf Γ (.mem s L) 512) (h : Pf Γ (relationF b q s) 5318) :
    Pf Γ (relationF b r s) (2^132+108) := by
  let P := Order.record 0 b.succ q.succ s.succ
  let Q := stepF 0 b.succ q.succ s.succ
  have f := added P Γ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have z : Hit Γ (ex P) 5318 := ⟨h,small (dep_relation b q s)⟩
  have k := (a.map (comp f j)).restrictStep (hi.map (comp f j)) (carry (comp f j) lt)
    (s:=s.succ) (carry (comp f j) sm) (g:=0) (get List.mem_cons_self)
  have u : Goal (P :: Γ.map (rename Fin.succ)) (Order.record 0 b.succ r.succ s.succ)
      (2^132+48) := (done z.opened.left.pf).leftRight (done (k.inlineProof z.opened.right.pf))
  have b₀ := histDepth 0 b.succ
  have b₁ := dep_step 0 b.succ r.succ s.succ
  have out := Order.introduce (u (by rw [Order.record,depth_and]; omega))
  refine z.elim (e:=2^132+60) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done out

theorem compare (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (o : Frame Γ b w.carrier w.order)
    (pair : pairLaw n ∈ Γ) : Activity.Compare Γ w L q r := by
  intro m Δ f j s v sm h
  have o' : Frame Δ (f b) (w.map f).carrier (w.map f).order := o.map j
  have low := a.map j
  have k := readEdge (w:=w.map f) low.low.ground.equality o' h
  have l := low.restrictRelation (hi.map j) (carry j lt) sm k
  have t : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have diag := (Order.spec o'.carrier s t).1
  rw [renameCarrier] at diag
  exact pad (o'.write (j _ pair) l (pad (ap diag v) (by decide))) (by decide)

end Cut
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedBase
section


/-! # What is required of a projected condition

The projected condition is chosen after the child is known to be
low. Supply a single valid condition above q and low in the head.
It must retain all comparisons against low tags. Predicate descent
is required at that condition on the given child only. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

def Projected (Γ : List (HF.Formula n)) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 → Pf Δ (.mem t (f L)) 512 →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r, Pf Ξ (.mem r (g (f L))) (2^220) →
            Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
            Pf Ξ (Force.edge (w.map (g ∘ f)) (g q) r) (2^239) →
            Activity.Compare Ξ (w.map (g ∘ f)) (g (f L)) (g q) r →
            (Pf Ξ (Select.At (w.map (g ∘ f)) (g q) (g t) (g ∘ f ∘ ρ) P) (36*T) →
              Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T)) →
            Pf Ξ (rename g X) (40*T)) →
        Pf Δ X (41*T)

theorem Projected.map (p : Projected Γ w L A ρ P) (i : Force.extend f Γ Δ) :
    Projected Δ (w.map f) (f L) (f A) (f ∘ ρ) P := fun j => p (comp i j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryBase
section


/-! # Lifting conditions and names in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Hub.ClassCost
attribute [local irreducible] Force.tr

abbrev Relation := ∀ {n r : Nat}, List (HF.Formula n) → Site n → Fin n → Fin n →
    (Fin r → Fin n) → (Fin r → Fin n) → Prop

structure Moves (R : Relation) : Prop where
  reindex : ∀ {n m r} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n} {σ τ : Fin r → Fin n},
    R Γ w p q σ τ → Force.extend f Γ Δ →
    R Δ (w.map f) (f p) (f q) (f ∘ σ) (f ∘ τ)
  flip : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → R Γ w q p τ σ
  below : ∀ {n r d} {Γ : List (HF.Formula n)} {w : Site n}
    {p q t : Fin n} {σ τ : Fin r → Fin n} {X : HF.Formula n},
    R Γ w p q σ τ → Pf Γ (Force.valid w t) 512 → Pf Γ (edge w t q) 512 →
    depth X ≤ 40000 → 32*T ≤ d →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f p)) 512 →
      R Δ (w.map f) s (f t) (f ∘ σ) (f ∘ τ) → Pf Δ (rename f X) d) →
    Pf Γ X (d+2^218)
  name : ∀ {n r d} {Γ : List (HF.Formula n)} {w : Site n}
    {p q y : Fin n} {σ τ : Fin r → Fin n} {X : HF.Formula n},
    R Γ w p q σ τ → Pf Γ (named w y) 512 → depth X ≤ 40000 → 32*T ≤ d →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (named (w.map f) x) 512 →
      R Δ (w.map f) (f p) (f q) (Fin.cases x (f ∘ σ)) (Fin.cases (f y) (f ∘ τ)) →
      Pf Δ (rename f X) d) → Pf Γ X (d+2^218)

structure Incidence (R : Relation) : Prop extends Moves R where
  validity : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Pf Γ (Force.valid w p) 512
  live : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i, Pf Γ (named w (σ i)) 512
  data : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Foundation.Data Γ w
  closed : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Decide.NameClosure Γ w
  eq : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i j, Pf Γ
      ((tr w p σ (.eq i j)).imp (tr w q τ (.eq i j))) (32*T)
  active : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i j, Pf Γ
      ((Atoms.EqLogic.active w p (σ i) (σ j)).imp (Atoms.EqLogic.active w q (τ i) (τ j))) (32*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryMember
section


/-! # Membership transfer from equality and activity

Assume a denial below the matched condition q and lift this extension
to p. The source membership supplies a further refinement and an
active child equal to the queried name. Lift that refinement back,
then lift the live child as a new slot. Transfer equality and activity
at the matched conditions to contradict the denial.

Each of the two condition lifts and the one name lift adds 2^218.
The liveness and activity receipts are discharged by cut, so their
heights are combined by maximum. This keeps the total below 33*T. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename two)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q u x y z : Fin n}
    {σ τ : Fin r → Fin n} {R : Relation}
attribute [local irreducible] Force.tr

private theorem fromChild (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w q) 512)
    (c : Pf Γ (Atoms.EqLogic.active w q y z) (32*T+1))
    (e : Pf Γ (eqAt w q x y) (32*T+1)) : Pf Γ (memAt w q x z) (32*T+800) := by
  let C := Atoms.EqLogic.active w q y z
  have i := addContext Γ C
  have h : Pf (C :: Γ) C Decide.H := get List.mem_cons_self
  have t := Decide.assignChild (A.map i) (carryValid i v) h (carryEq i e)
  apply (c.cut t).enlarge _ (by decide)
  have a := Atoms.EqLogic.activeDepth w q y z
  have b : depth (memAt w q x z) ≤ 86 := Atoms.Mem.memDepth ..
  change max (max K (price (C.imp (memAt w q x z)))) K ≤ K
  simp only [price,C,depth,K]; omega

private theorem atSlots (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r) :
    Pf Γ ((eqAt w p (σ i) (σ j)).imp (eqAt w q (τ i) (τ j))) (32*T) := by
  have h := k.eq a i j
  unfold eqAt tr
  unfold tr at h
  exact h

private theorem matched (k : Incidence R) (i j : Fin r)
    (a : R Γ w p q (Fin.cases x σ) (Fin.cases y τ))
    (c : Pf Γ (Atoms.EqLogic.active w p x (σ j)) 512)
    (e : Pf Γ (eqAt w p (σ i) x) 512) :
    Pf Γ (memAt w q (τ i) (τ j)) (32*T+800) := by
  have b := ap (k.active a 0 j.succ) c
  have f := ap (atSlots k a i.succ 0) e
  exact fromChild (k.data a) (k.validity (k.flip a)) b f

private theorem againstDenial (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w q) 512) (l : Pf Γ (edge w q u) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p x (σ j)) 512)
    (e : Pf Γ (eqAt w p (σ i) x) 512)
    (no : Pf Γ (notMem w u (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+2^218+900) := by
  have lx := k.closed a (sameContext Γ) p (σ j) x (k.validity a) (k.live a j) c
  let C := named w x
  have h := addContext Γ C
  have name : Pf (C :: Γ) C 512 := get List.mem_cons_self
  have b := k.name (X:=.bot) (d:=32*T+805) (k.reindex (k.flip a) h) name
    (of_decide_eq_true rfl) (by decide) (by
      intro m Δ f t y ly b
      have g := comp h t
      have r := matched k i j (k.flip b) (carryActive g c) (carryEq g e)
      exact denyMem (carryValid g v) (carryEdge g l) (carryNotMem g no) r)
  exact (lx.cut b).enlarge (of_decide_eq_true rfl) (by decide)

private theorem liftWitness (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w u) 512) (l : Pf Γ (edge w u p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w u x (σ j)) 512)
    (e : Pf Γ (eqAt w u (σ i) x) 512)
    (no : Pf Γ (notMem w q (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+2*2^218+900) := by
  refine k.below (X:=.bot) (d:=32*T+2^218+900) (k.flip a) v l (of_decide_eq_true rfl) (by decide) ?_
  intro m Δ f t y vy yq b
  exact againstDenial k (k.flip b) i j vy yq (carryActive t c) (carryEq t e)
    (carryNotMem t no)

private theorem denyTransfer (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w u) 512) (l : Pf Γ (edge w u q) 512)
    (mem : Pf Γ (memAt w p (σ i) (σ j)) 0)
    (no : Pf Γ (notMem w u (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+3*2^218+1060) := by
  refine k.below (X:=.bot) (d:=32*T+2*2^218+1060) a v l (of_decide_eq_true rfl) (by decide) ?_
  intro m Δ f t y vy yp b
  refine Foundation.witness (k:=32*T+2*2^218+900)
    (Foundation.carryMem t mem) vy yp ?_
  intro n Θ g h z x vz zy c e
  have n₀ := carryNotMem (comp t h) no
  exact liftWitness k (k.reindex b h) i j vz zy c e n₀

private theorem transferMem (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (mem : Pf Γ (memAt w p (σ i) (σ j)) 0) :
    Pf Γ (memAt w q (τ i) (τ j)) (32*T+3*2^218+1076) := by
  refine Decide.regular (σ:=two (τ i) (τ j)) (d:=32*T+3*2^218+1060)
    (k.data a) (k.validity (k.flip a)) (.mem 0 1) (by decide) ?_
  intro m Δ f t y vy yq no
  rw [SetArithmetic.two_map] at no
  exact denyTransfer k (k.reindex a t) i j vy yq (Foundation.carryMem t mem) no

theorem Incidence.member (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r) :
    Pf Γ ((tr w p σ (.mem i j)).imp (tr w q τ (.mem i j))) (33*T) := by
  let U := memAt w p (σ i) (σ j)
  let V := memAt w q (τ i) (τ j)
  have h : Force.extend id Γ (U :: Γ) := addContext Γ U
  have b := transferMem k (k.reindex a h) i j (get List.mem_cons_self)
  have e : Pf Γ (U.imp V) (33*T) := by
    apply b.impI.enlarge _ (by decide)
    have u : depth U ≤ 86 := Atoms.Mem.memDepth ..
    have v : depth V ≤ 86 := Atoms.Mem.memDepth ..
    change max K (price (U.imp V)) ≤ K
    rw [price,depth]; unfold K; omega
  unfold U V memAt tr at e
  unfold tr
  exact e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryMember

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetry
section


/-! # Equivariance of the full restricted translation

Membership follows from equality and the action on active children. At an implication,
lift the condition that tests the target, reverse the comparison for
the premise, and use it in its original direction for the conclusion.
At a universal quantifier, lift the actual target name. A high name
can be moved even when all the initial parameters are fixed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Hub.ClassCost
attribute [local irreducible] Force.tr

def cost (a : HF.Formula r) : Nat := 33*T + 2^220 * (depth a + 1)

private theorem small (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (h : depth u ≤ 9000) :
    depth (tr w p σ u) ≤ 40000 := by
  have a : depth (tr w p σ u) ≤ 86+4*depth u := by
    unfold tr; exact Line.Ground.depth_bound ..
  omega

private theorem link (s : depth u ≤ 9000)
    (body : Pf (tr w p σ u :: Γ) (tr w q τ u) d) :
    Pf Γ ((tr w p σ u).imp (tr w q τ u)) (d+2) := by
  have a := small w p σ s
  have b := small w q τ s
  apply body.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold Force.K; omega

private theorem reindex (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (f : Fin n → Fin m) (u : HF.Formula r) :
    rename f (tr w p σ u) = tr (w.map f) (f p) (f ∘ σ) u := by
  rw [tr,Line.Ground.renameTranslate]
  unfold tr
  rfl

theorem transfer {R : Relation} (L : Incidence R) (a : R Γ w p q σ τ)
    (s : depth u ≤ 9000) :
    Pf Γ ((tr w p σ u).imp (tr w q τ u)) (cost u) := by
  induction u generalizing n with
  | bot =>
    apply pad (link (d:=0) s ?_) (by unfold cost T; omega)
    unfold tr
    exact get List.mem_cons_self
  | eq i j => exact pad (L.eq a i j) (by unfold cost; omega)
  | mem i j => exact pad (L.member a i j) (by unfold cost; omega)
  | imp b c ih jh =>
    rw [depth] at s
    have sm : depth (b.imp c) ≤ B+4 := by rw [depth]; unfold B; omega
    let z := max (cost b) (cost c) + 16
    let D := tr w p σ (b.imp c) :: Γ
    have i : Force.extend id Γ D := addContext _ _
    have g : Pf D (tr w p σ (b.imp c)) 0 := get List.mem_cons_self
    apply pad (link (d:=z+2^218+10) (by rw [depth]; omega) ?_)
      (by unfold z cost; rw [depth]; omega)
    apply belowI (d:=z+2^218) sm
    intro m Δ f j t vt tq h
    have e := comp i j
    refine L.below (d:=z) (L.reindex a e) vt tq
      (small _ _ _ (u:=c) (by omega)) (by unfold z cost; omega) ?_
    intro k Θ l k' y vy yp rel
    rw [reindex]
    have x := ap (ih (L.flip rel) (by omega)) (carryTr k' h)
    have y' := Force.mp (e:=cost b+2) sm (carryTr (comp j k') g)
      (pad vy (by unfold cost T; omega)) (pad yp (by unfold cost T; omega))
      (pad x (by unfold cost T; omega))
    exact pad (ap (jh rel (by omega)) y') (by unfold z; omega)
  | all b ih =>
    rw [depth] at s
    have sm : depth (.all b) ≤ B+4 := by rw [depth]; unfold B; omega
    let D := tr w p σ (.all b) :: Γ
    have i : Force.extend id Γ D := addContext _ _
    have g : Pf D (tr w p σ (.all b)) 0 := get List.mem_cons_self
    apply pad (link (d:=cost b+10+2^218+6) (by rw [depth]; omega) ?_)
      (by unfold cost; rw [depth]; omega)
    apply forallI (d:=cost b+10+2^218) sm
    intro m Δ f j y ly
    refine L.name (d:=cost b+10) (L.reindex a (comp i j)) ly
      (small _ _ _ (u:=b) (by omega)) (by unfold cost; omega) ?_
    intro k Θ l k' x lx rel
    rw [reindex,show l ∘ Fin.cases y (f ∘ τ) = Fin.cases (l y) (l ∘ (f ∘ τ))
      from funext (Fin.cases rfl fun _ => rfl)]
    have b' := Force.allE sm (carryTr (comp j k') g) lx
    exact pad (ap (ih rel (by omega)) b') (by unfold cost T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetry

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointDense
section


/-! # Descent by homogeneity over low parameters

To descend forcing from p to q, compare p to a condition p' compatible
with each given refinement of q. The two routes agree on the parameters.
Stability is used only after passing to a common refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Hub.ClassCost
attribute [local irreducible] Force.tr

def Dense (Γ : List (HF.Formula n)) (w : Site n) (p q : Fin n)
    (σ : Fin r → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ p' z, Pf Θ (Force.valid (w.map (g ∘ f)) p') 512 →
      Pf Θ (Force.valid (w.map (g ∘ f)) z) 512 →
      Pf Θ (edge (w.map (g ∘ f)) z p') 512 →
      Pf Θ (edge (w.map (g ∘ f)) z (g t)) 512 →
      ∀ {R : Relation}, Incidence R →
      R Θ (w.map (g ∘ f)) (g (f p)) p' ((g ∘ f) ∘ σ) ((g ∘ f) ∘ σ) →
      Pf Θ .bot (36*T+20000)) →
    Pf Δ .bot (37*T)

theorem descend (l : Force.Laws Γ w) (h : Dense Γ w p q σ)
    (v : Pf Γ (Force.valid w q) 512) (s : depth u ≤ 9000)
    (a : Pf Γ (tr w p σ u) (36*T)) :
    Pf Γ (tr w q σ u) (38*T) := by
  apply pad (Select.stableAt (d:=37*T+10) l v (s.trans (by decide)) ?_) (by decide)
  apply belowI (d:=37*T) (by simp only [depth,B]; omega)
  intro m Δ f i t vt tq no
  unfold tr
  apply h i t vt tq
  intro k Θ g j p' z vp vz zp zt R rules rel
  have e := comp i j
  have x := ap (transfer rules rel s) (carryTr e a)
  -- Cut the expensive transfer before descending to the common refinement.
  -- The depth-dependent persistence cost is paid on the other branch.
  have y := Force.feed (σ:=(g ∘ f) ∘ σ) (a:=u) (l.map e) (pad vz (by decide))
    (s.trans (by decide)) (s.trans (by decide)) x
    (fun laws live test => Force.down laws (s.trans (by decide))
      (pad (Order.extra _ vp) (by decide)) live (pad (Order.extra _ zp) (by decide)) test)
  have n := carryTr j no
  exact pad (Select.conflictAt (s.trans (by decide)) vz zt n y)
    (by unfold cost T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointDense

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointHeadRanks
section


/-! # A common rank for a finite family of live names

Start at the given κ below b. For a new name x open a bound α on the
ranks of its members. Regularity gives t below b strictly above α and
the previous rank. The level at t contains x by its defining equation.
It contains all the old names by monotonicity. Repeat once per name,
using two existential eliminations per step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

theorem addOne (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (lx : Pf Γ (named w x) 512) (i : Pf Γ (.mem h b) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (.mem t (f b)) 24 → Pf Δ (.mem (f h) t) 48 →
      Pf Δ (inLevelF (f x) t) (2^100+256) → Pf Δ .bot (51*T+d)) :
    Pf Γ .bot (51*T+d+96) := by
  let P := andF (.mem 0 b.succ) (bounded x.succ 0)
  let Q := andF (.mem 0 b.succ.succ) (andF (.mem h.succ.succ 0) (.mem 1 0))
  have j := Order.added P Γ
  have k := Order.added Q (P :: Γ.map (rename Fin.succ))
  have ij := comp j k
  have l := (a.high.values.character x).left.ap (Live.toHigh a lx)
  have p := Live.boundTwo (c:=z.succ) (a.map j) (Graph.carryPair j pair)
    (carry j e) (carry j i) l.opened.left.pf
  have r := Hit.mk p (of_decide_eq_true rfl)
  have old := carry k l.opened.right.pf
  rw [renBounded] at old
  have layer := (a.map ij).high.below r.opened.left.pf
  have u := fromLower layer.ground layer.ordinal layer.existsLevel
    (lowerOfBound r.opened.right.right.pf old)
  have q := body ij 0 r.opened.left.pf r.opened.right.left.pf u
  have w' := r.elim (p:=.bot) (e:=51*T+d) (done q) (of_decide_eq_true rfl)
  have j' := l.elim (p:=.bot) (e:=max (2^123+351) (51*T+d)+48)
    (done w') (of_decide_eq_true rfl)
  exact pad j' (by unfold T; omega)

def Gather (Γ : List (HF.Formula n)) (b : Fin n) (τ : Fin k → Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h, Pf Δ (.mem h (f b)) 24 →
    (∀ j, Pf Δ (inLevelF (f (τ j)) h) (2^110+1024*k)) → Pf Δ .bot d

theorem gather (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (τ : Fin k → Fin n) (live : ∀ i, Pf Γ (named w (τ i)) 512)
    (body : Gather Γ b τ (51*T+d)) : Pf Γ .bot (51*T+d+96*k) := by
  induction k generalizing d with
  | zero => exact body (Force.sameContext Γ) κ a.rise (fun j => j.elim0)
  | succ k ih =>
    apply pad (ih (d:=d+96) (τ ∘ Fin.succ) (fun i => live i.succ) ?_) (by omega)
    intro m Δ f i h small old
    apply addOne (z:=f z) (d:=d) (a.map i) (Graph.carryPair i pair) (carry i e)
      (Foundation.carryName i (live 0)) small
    intro l Θ g j t low rise new
    apply body (comp i j) t low
    intro r
    refine Fin.cases ?_ (fun v => ?_) r
    · exact pad new (by omega)
    have layer := (a.map (comp i j)).high.below low
    exact pad (mono layer.ground layer.ordinal layer.existsLevel rise
      (Rank.carryIn j (old v))) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointHeadRanks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice
section


/-! # Choosing a regular head and its computed level

Specialize the actual cofinality clause at h below b. Keep the new
limit-stage predicate for use in projection. The proof of existence of
its level comes from restriction of the computation at b. The level
belongs to M because each of its elements lies at rank c below b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

open private ForcedFinish.Link.top_depth from Hub.CodeSearchSite
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Hub.CodeEquationForward

def cofinal (b : Fin n) := rename (fun _ => b) cofinalHeads
def limitAt (c : Fin n) := rename (fun _ => c) limitStage

theorem carryCofinal (i : Force.extend f Γ Δ) (p : Pf Γ (cofinal b) d) :
    Pf Δ (cofinal (f b)) d := by
  have t := carry i p
  rw [cofinal,Line.rename_comp] at t
  exact t

private def chosen (h c b : Fin n) := andF (.mem h c) (andF (.mem c b)
  (rename (fun _ => c) goodHead))

private def selected (G : HF.Formula 1) (h c b : Fin n) := andF (.mem h c) (andF (.mem c b)
  (rename (fun _ => c) G))

private def ample (G : HF.Formula 1) (b : Fin n) := rename (fun _ : Fin 1 => b)
  (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0)
    (andF (.mem 0 2) (rename (fun _ => 0) G))))))

private theorem aboveAbstract (G : HF.Formula 1) (v : Pf Γ (ample G b) 48) (a : Pf Γ (.mem h b) 24)
    (size : depth (ample G b) ≤ 710) :
    Order.Given Γ (ex (selected G h.succ 0 b.succ)) 51 := by
  have f := (v.allE h).enlarge (max_le le_rfl
    ((Nat.le_add_right _ 64).trans (Order.space size))) le_rfl
  have aux {P : HF.Formula (n+1)} (d : depth (.all P) ≤ 710) :
      depth (rename (SetProof.atSlot h) P) ≤ 710 := by
    rw [depth_rename]; rw [depth] at d; omega
  have j := aux size
  simp only [ample,rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at f j
  change Pf Γ ((HF.Formula.mem h b).imp (ex (selected G h.succ 0 b.succ))) 50 at f
  change depth ((HF.Formula.mem h b).imp (ex (selected G h.succ 0 b.succ))) ≤ 710 at j
  exact Order.Given.mk (ap f a) (by rw [depth] at j; omega)

private theorem above (v : Pf Γ (cofinal b) 48) (a : Pf Γ (.mem h b) 24) :
    Order.Given Γ (ex (chosen h.succ 0 b.succ)) 51 := by
  have size : depth (cofinal b) ≤ 710 := by
    rw [cofinal,depth_rename]
    exact ForcedFinish.Link.top_depth.trans (by decide)
  exact aboveAbstract goodHead v a size

theorem levelIn (a : CheckRank.Frame Γ b M) (j : Pf Γ (.mem c b) 24)
    (l : CheckRank.Frame Γ c L) : Pf Γ (.mem L M) (2^120) := by
  let D := HF.Formula.mem 0 L.succ
  have m := (l.map (Order.added D Γ)).lev
  have s := inOfMem (x:=0) m (get (d:=0) List.mem_cons_self)
  have r := (done s).imp.all (small (boundedDepth L c))
  exact pad (a.into j r) (by decide)

structure Level (Γ : List (HF.Formula n)) (b M c L : Fin n) : Prop where
  small : Pf Γ (.mem c b) 24
  limitStage : Pf Γ (limitAt c) 72
  frame : CheckRank.Frame Γ c L
  inside : Pf Γ (.mem L M) (2^120)

theorem Level.map (s : Level Γ b M c L) (i : Force.extend f Γ Δ) :
    Level Δ (f b) (f M) (f c) (f L) := by
  have v := carry i s.limitStage
  rw [limitAt,Line.rename_comp] at v
  exact ⟨carry i s.small,v,s.frame.map i,carry i s.inside⟩

private theorem atLevel (a : CheckRank.Frame Γ b M) (bc : Pf Γ (.mem c b) 48)
    (lim : Pf Γ (limitAt c) 72) (r : Pf Γ (regularF c) 96)
    (old : Pf Γ (.mem h c) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L → Pf Δ (.mem (f h) c) 24 → Pf Δ .bot (2^120+50*T)) :
    Pf Γ .bot (2^120+50*T+54) := by
  have j := Force.addContext Γ (HF.Formula.mem c b)
  have l := Force.addContext (HF.Formula.mem c b :: Γ) (regularF c)
  have g := comp j l
  have small := get (Γ:=regularF c :: HF.Formula.mem c b :: Γ)
    (d:=24) (.tail _ List.mem_cons_self)
  have z := (a.map g).below small
  have e := Order.added (level c.succ 0) (regularF c :: HF.Formula.mem c b :: Γ)
  have reg := carry e (get (Γ:=regularF c :: HF.Formula.mem c b :: Γ)
    (d:=24) List.mem_cons_self)
  rw [renReg] at reg
  have low : CheckRank.Frame _ c.succ 0 :=
    ⟨z.ground.map e,reg,pad z.existsLevel.opened.pf (by decide)⟩
  have l' := carry e (Order.extra (regularF c) (Order.extra (HF.Formula.mem c b) lim))
  rw [limitAt,Line.rename_comp] at l'
  have q := body (comp g e) c.succ 0
    ⟨carry e small,l',low,levelIn (a.map (comp g e)) (carry e small) low⟩
    (carry (comp j (comp l e)) old)
  have h' := z.existsLevel.elim (p:=.bot) (e:=2^120+50*T) (done q) (of_decide_eq_true rfl)
  have r' : Pf (HF.Formula.mem c b :: Γ) .bot (2^120+50*T+51) := by
    apply ((Order.extra (HF.Formula.mem c b) r).cut h').enlarge _ (by decide)
    have sm := regDepth c
    simp only [price,depth,K]
    omega
  exact (bc.cut r').enlarge (of_decide_eq_true rfl) (by decide)

theorem choose (a : CheckRank.Frame Γ b M) (p : Pf Γ (cofinal b) 48)
    (i : Pf Γ (.mem h b) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L → Pf Δ (.mem (f h) c) 24 → Pf Δ .bot (2^120+50*T)) :
    Pf Γ .bot (51*T) := by
  have u := above p i
  let B := chosen h.succ 0 b.succ
  let Δ := B :: Γ.map (rename Fin.succ)
  have size := Order.Given.size u
  rw [depth_ex] at size
  have v : Order.Given Δ B 0 := Order.Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans size)
  have k := Order.added B Γ
  have bc := Order.Given.pf (Order.Given.left (Order.Given.right v))
  have head := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.right v)))
  have r : Pf Δ (regularF 0) 96 := Order.Given.pf (Order.Given.left (Order.Given.split head))
  have lim : Pf Δ (limitAt 0) 72 := Order.Given.pf head
  have i' := atLevel (a.map k) bc lim r (Order.Given.pf (Order.Given.left v))
    (fun j => body (comp k j))
  exact pad ((Order.Given.pf u).exE (q:=.bot) i' (Order.space (Order.Given.size u)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointHeadTargets
section



/-! # The common level for all five slots of a separation instance

Both the level and the names are available before selecting any fresh
condition. The remaining operation is projection of an active row and
its predicate. It may use the limit-stage clause at the chosen level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {P : HF.Formula 5}

private theorem short (τ : Fin k → Fin n) (inside : ∀ i, Pf Γ (.mem (τ i) L) (2^120))
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ →
      (∀ i, Pf Ξ (.mem (τ i) L) 0) → Pf Ξ .bot (50*T)) :
    Pf Γ .bot (2^120+50*T) := by
  let B := List.ofFn (fun i => HF.Formula.mem (τ i) L)
  have i : Force.extend id Γ (B ++ Γ) :=
    Atoms.EqLogic.keep (fun _ r => List.mem_append.mpr (.inr r))
  have e := body i (fun j => get (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  apply e.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact inside j
  exact get h

theorem five (a : FamilySite.Data Γ w W κ U b M) (s : Family.Laws Γ)
    (p : Pf Γ (cofinal b) 48)
    (τ : Fin 5 → Fin n) (live : ∀ j, Pf Γ (named w (τ j)) 512)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L →
      (∀ j, Pf Δ (.mem (f (τ j)) L) 0) → Pf Δ .bot (50*T)) :
    Pf Γ .bot (51*T+528) := by
  refine Atoms.Equation.openOne (q:=.bot) (e:=51*T+480) (NumberCases.obtainZero s.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  apply gather (d:=0) (z:=0) (a.map i) (s.map i).pair e (Fin.succ ∘ τ)
    (fun j => Foundation.carryName i (live j))
  intro l Θ f j h low old
  have k := comp i j
  apply choose (a.map k).high (carryCofinal k p) low
  intro r Ξ g t c L v rise
  refine short (L:=L) (g ∘ f ∘ Fin.succ ∘ τ) ?_ ?_
  · have h := (a.map (comp k t)).high.below v.small
    intro x
    have u := mono h.ground h.ordinal h.existsLevel rise (Rank.carryIn t (old x))
    exact pad (memOfIn (v.frame.ground.uniformAt (ordOfReg v.frame.reg)) v.frame.lev u)
      (by decide)
  · intro Ψ u hx
    exact body (comp (comp k t) u) c L (v.map u) hx

/-- The predicate-specific input at a common head. The level is fixed
before opening the `Low` continuation and extends over all its refinements. -/
def Project (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ (c L : Fin m) (τ : Fin 5 → Fin m), Level Δ (f b) (f M) c L →
      (∀ j, Pf Δ (named (w.map f) (τ j)) 512) → (∀ j, Pf Δ (.mem (τ j) L) 0) →
      Filter.Low Δ (w.map f) L (τ 0) (Select.tail τ) P

theorem targets (a : FamilySite.Data Γ w W κ U b M) (s : Family.Laws Γ)
    (p : Pf Γ (cofinal b) 48) (u : Project Γ w b M P) : Filter.Targets Γ w M P := by
  intro m Δ f i τ live k
  apply pad (five (a.map i) (s.map i) (carryCofinal i p) τ live ?_) (by decide)
  intro l Θ g j c L lev inside
  exact k j L (pad lev.inside (by decide))
    (u (comp i j) c L (g ∘ τ) lev (fun t => Foundation.carryName j (live t)) inside)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointHeadTargets

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointHomogeneous
section







/-! # Restricting the label to a common regular level

The arithmetic inputs are gone from the order problem. Comparison only
concerns a small label. Homogeneity only concerns forcing atoms,
extensions, and the two directions of the action on names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Select.useLive from Hub.CodeJointMember
open private setupLaws from Hub.CodeSearchProject
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

def Homogeneous (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c L q r, Head.Level Δ (f b) (f M) c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (w.map f) q r) (2^239) →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) (2^120)) → Symmetry.Dense Δ (w.map f) q r τ

theorem Homogeneous.map (h : Homogeneous Γ w b M) (j : Force.extend f Γ Δ) :
    Homogeneous Δ (w.map f) (f b) (f M) := fun i => h (comp j i)

theorem Homogeneous.project (h : Homogeneous Γ w b M)
    (a : CheckRank.Frame Γ b M) (o : Order.Frame Γ b w.carrier w.order)
    (pair : Order.pairLaw n ∈ Γ) (d : Force.Laws Γ w) (z : NameClosure Γ w)
    (j : Order.closed n LowTag.law ∈ Γ) (s : depth P ≤ 9000)
    (τ : Fin 5 → Fin n) (l : Head.Level Γ b M c L)
    (live : ∀ i, Pf Γ (named w (τ i)) 512) (low : ∀ i, Pf Γ (.mem (τ i) L) (2^120)) :
    Filter.Projected Γ w L (τ 0) (Select.tail τ) P := by
  intro m Δ f i q t v act tl X sm go
  have nt := z i q (f (τ 0)) t v (Foundation.carryName i (live 0)) act
  -- Save liveness once, before passing to the smaller order.
  have j' := Force.addContext Δ (named (w.map f) t)
  have i' := comp i j'
  have u := l.map i'
  have law := DecoderArithmetic.Values.closedMap i' j
  apply pad (Select.useLive (k:=40*T+2^108+48) nt (sm.trans (by decide)) (by decide) ?_)
    (by decide)
  apply pad (LowTag.withProjection (d:=40*T) (w:=w.map f) u.frame (a.map i') u.small
    (o.map i') (Graph.carryPair i' pair) law (Order.extra _ v) sm ?_) (by decide)
  intro k Θ g b' r cut small vr qr
  have bis := comp j' b'
  have e := comp i bis
  have fresh := carryValid bis v
  have comparison : Activity.Compare Θ (w.map (g ∘ f)) (g (f L)) (g q) r :=
    cut.compare (w:=w.map (g ∘ f)) (a.map e) (l.map e).small (o.map e) (Graph.carryPair e pair)
  have move := h e _ _ _ _ (l.map e) cut fresh vr small qr
  let σ : Fin 5 → Fin k := Fin.cases (g t) ((g ∘ f) ∘ Select.tail τ)
  have dense : Symmetry.Dense Θ (w.map (g ∘ f)) (g q) r σ := move σ
    (Fin.cases (Foundation.carryName b' (get List.mem_cons_self))
      (fun x => Foundation.carryName e (live x.succ)))
    (Fin.cases (pad (carry bis tl) (by decide)) (fun x => carry e (low x.succ)))
  exact go bis r (pad small (by decide)) vr qr comparison
    (Symmetry.descend (Force.Laws.map d e) dense vr (s.trans (by decide)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointHomogeneous

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedKeys
section


/-! # A common bound at any regular height

The regularity clause can bound two indices simultaneously once
there are two distinct keys in a single earlier level. Given an empty
set x, take x and {x}. Starting at α, enlarge twice within c. The
first enlargement contains x and the second contains both keys. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
open Atoms.Equation (openOne makeSet)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

private theorem distinct (E : Order.EqEnv Γ) (e : Pf Γ (empty x) 0)
    (o : Pf Γ (doubleton x x y) 0) :
    Pf Γ (Force.N (.eq x y)) 512 := by
  let D := HF.Formula.eq x y
  have k := E.push D
  have h : Pf (D :: Γ) D 0 := get List.mem_cons_self
  have p := k.back h (Order.extra D (E.leftMem (pad o (by decide))))
  have n : Pf Γ (Force.N (.mem x x)) 2 :=
    (e.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact (ap (Order.extra D n) p).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem commonAt (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (i : Pf Γ (.mem α c) 24) (j : Pf Γ (.mem β c) 24)
    (u₀ : Pf Γ (.mem α u) 24) (v₀ : Pf Γ (.mem u v) 24)
    (u₁ : Pf Γ (.mem u c) 24) (v₁ : Pf Γ (.mem v c) 24) :
    Pf Γ (Live.common α β c) (2^123+351) := by
  have low := a.below u₁
  have high := a.below v₁
  have l := fromLower low.ground low.ordinal low.existsLevel
    (lowerOfBound u₀ (CheckRank.emptyBound (pad e (by decide)) α))
  have t := mono high.ground high.ordinal high.existsLevel v₀ l
  refine openOne (q:=Live.common α β c) (e:=2^123+303)
    (makeSet pair x x) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f o
  have m := Rank.carryIn f l
  have d := Rank.doubleRank (low.map f) (high.map f) (carry f v₀)
    (pad o (by decide)) m m
  exact Live.twoKeys (a.map f) (carry f v₁) (Graph.carryPair f pair)
    (distinct (x:=x.succ) (y:=0) (a.map f).ground.equality (carry f e) o)
    (pad (Rank.carryIn f t) (by decide)) (pad d (by decide)) (carry f i) (carry f j)

theorem commonBelow (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (i : Pf Γ (.mem α c) 24) (j : Pf Γ (.mem β c) 24) :
    Pf Γ (Live.common α β c) (2^123+447) := by
  refine openOne (q:=Live.common α β c) (e:=2^123+399)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f h
  have l := Hit.mk h (of_decide_eq_true rfl)
  refine openOne (q:=Live.common α.succ β.succ c.succ) (e:=2^123+351)
    ((a.map f).limit l.right.pf).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ g k
  have r := Hit.mk k (of_decide_eq_true rfl)
  have z := comp f g
  exact commonAt (x:=x.succ.succ) (u:=1) (v:=0) (a.map z) (Graph.carryPair z pair)
    (carry z e) (carry z i) (carry z j) (carry g l.left.pf) r.left.pf
    (carry g l.right.pf) r.right.pf

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedKeys
