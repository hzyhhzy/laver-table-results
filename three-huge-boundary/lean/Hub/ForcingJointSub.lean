import Hub.CodeComposeCut
import Hub.CodeNumericCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointSub
section


/-! # Shrinking the right argument of a step along inclusion of the row sets -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private moveFire from Hub.CodeComposeCut

theorem hasOfSub (inc : Pf Γ (sub x y) d) (h : Hit Γ (hasF x s i z a) 24) :
    Pf Γ (hasF y s i z a) (max d 24+90) := by
  let P := andF (.mem 0 x.succ) (rowF 0 s.succ i.succ z.succ a.succ)
  have l := (Hit.mk inc (of_decide_eq_true rfl)).fresh.under P
  have k := l.ap h.opened.left.pf
  apply pad (d:=max 24 (max (max (d+2) 24+1) 24+36)+48) _ (by omega)
  refine h.elim ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 y.succ.succ)
    (rowF 0 s.succ.succ i.succ.succ z.succ.succ a.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done k.pf).leftRight (done h.opened.right.pf)

theorem fireOfSub (inc : Pf Γ (sub x y) d)
    (h : Pf Γ (fires g x s r i z) e) :
    Pf Γ (fires g y s r i z) (max e (max d 24+90)+108) := by
  apply moveFire h
  intro m Δ f ext a k
  exact hasOfSub (x:=f x) (y:=f y) (Force.carry ext inc) k

/-- An arbitrary refinement of y passes all of z's active rows when z ⊆ y. -/
theorem shrinkCons (inc : Pf Γ (sub z y) d) (h : Pf Γ (consistentF g x y t r) e) :
    Pf Γ (consistentF g x z t r) (max d e+300) := by
  let P := fires g.succ.succ z.succ.succ t.succ.succ r.succ.succ 1 0
  have f := Force.comp (up Γ) (up _)
  have k := (Hit.mk h (small (dep_con ..))).fresh.fresh
  have l : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (sub z.succ.succ y.succ.succ) d := extra _ (Force.carry f inc)
  have m := fireOfSub l (g:=g.succ.succ) (s:=t.succ.succ) (r:=r.succ.succ)
    (i:=1) (z:=0) (get (u:=P) (d:=0) List.mem_cons_self)
  have b := (k.right.under P).ap m
  exact pad (((done k.left.pf).leftRight (done b.pf).imp).all.all
    (small (dep_con g x z t r))) (by omega)

theorem shrink (h : Pf Γ (stepF g s x y) 64)
    (inc : Pf Γ (sub z y) 512) (inside : Pf Γ (inLevelF z s) (2^120)) :
    Pf Γ (stepF g s x z) (2^120+86) := by
  refine build (d:=2^120) (pad (unpack h).left.pf (by decide))
    inside (pad (unpack h).right.right.left.pf (by decide)) ?_
  intro m Δ σ j t r i c b
  have u := evalAt (stepCarry j h) i c b
  exact pad (shrinkCons (z:=σ z) (Force.carry j inc) u) (by decide)

theorem cutSub (inc : Pf Γ (sub x y) 256) (a₀ : Hit Γ (cutF x t a) 24)
    (b₀ : Hit Γ (cutF y t b) 24) : Pf Γ (sub a b) 512 := by
  let p := HF.Formula.mem 0 a.succ
  have k := a₀.fresh.left.start
  have l := ((Hit.mk inc (of_decide_eq_true rfl)).fresh.under p).ap k.left.pf
  have j := (b₀.shiftCut (added p Γ)).put l.pf (pad k.right.pf (by decide))
  exact pad ((done j).imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointSub

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointTrigger
section


/-! # A test against a union gives a test against each constituent -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private introduceTest from Hub.CodeUnionQuotient

theorem historyRow (h : Pf Γ (history g s) 0)
    (i : Pf Γ (.mem t s) 0) (r a : Fin n) :
    Hit Γ (equation g t r a) 7 := by
  have k : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h,small (histDepth g s)⟩
  have c := k.atSlot t
  rw [rename,renRows] at c
  have j := (c.ap i).atSlot r
  rw [rename,renEquation] at j
  have z := j.atSlot a
  rw [renEquation] at z
  exact z

theorem triggerAt (k : Scope Γ t) (hist : Pf Γ (history g s) 0)
    (lt : Pf Γ (.mem t s) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (a₀ : Pf Γ (cutF x t a) 0)
    (b₀ : Hit Γ (cutF y t b) 24) (act : Pf Γ (tripleF g t r b) 24) :
    Pf Γ (test g x t r) (2^120+124) := by
  have cut : Hit Γ (cutF x t a) 24 := ⟨pad a₀ (by decide),small (dep_cut ..)⟩
  have h : Slice Γ x t a := ⟨k,rawx,cut⟩
  have z := (historyRow hist lt r b).left.ap act
  have p := shrink (z.pad (by decide)).pf (cutSub inc cut b₀)
    (pad h.inside (by decide))
  exact pad (introduceTest a₀ ((historyRow hist lt r a).right.ap p).pf) (by decide)

private theorem useCut (k : Scope Γ t) (hist : Pf Γ (history g s) 0)
    (lt : Pf Γ (.mem t s) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (a₀ : Pf Γ (cutF x t a) 0)
    (act : Hit Γ (test g y t r) 0) : Pf Γ (test g x t r) (2^120+172) := by
  let P := andF (cutF y.succ t.succ 0) (tripleF g.succ t.succ r.succ 0)
  have j := added P Γ
  have u := Force.carry j hist
  have v := Force.carry j a₀
  rw [renameHistory] at u
  rw [renCut] at v
  have l := triggerAt (k.map j) u (Force.carry j lt) (rawx.shiftRaw j)
    (y:=y.succ) (Force.carry j inc) v act.opened.left act.opened.right.pf
  refine act.elim (e:=2^120+124) ?_ (small (depthTest ..))
  rw [renTest]
  exact done l

/-- The upper bound witness w can be independent of both row sets.
In particular d need not yet have a diagonal step at the later stage. -/
theorem trigger (k : Ground Γ) (hist : Pf Γ (history g s) 0)
    (upper : Pf Γ (inLevelF w s) 24) (lt : Pf Γ (.mem t s) 0)
    (coord : Pf Γ (coordinateF t) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (act : Pf Γ (test g y t r) 0) :
    Pf Γ (test g x t r) (2^144+48) := by
  let P := cutF x.succ t.succ 0
  have j := added P Γ
  have h : Scope Γ t := ⟨k,coord,levelExists upper lt⟩
  have m := Force.carry j hist
  have n₀ := Force.carry j act
  rw [renameHistory] at m
  rw [renTest] at n₀
  have c : Hit Γ (ex P) (2^144) :=
    ⟨cut k upper lt coord x,by rw [depth_ex]; have a : depth P ≤ 70 := dep_cut ..; omega⟩
  have l := useCut (h.map j) m (Force.carry j lt) (rawx.shiftRaw j)
    (y:=y.succ) (Force.carry j inc) c.opened.pf ⟨n₀,small (depthTest ..)⟩
  apply pad (d:=max (2^144) (2^120+172)+48) _ (by decide)
  refine c.elim (e:=2^120+172) ?_ (small (depthTest ..))
  rw [renTest]
  exact done l

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointTrigger

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointSend
section



/-! # Transfer uniqueness by sending each firing to one of the two original conditions -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private renameId from Hub.CodeSetBlock

theorem push (Γ : List (HF.Formula n)) (p : HF.Formula n) : Force.extend id Γ (p :: Γ) := by
  intro u hu
  rw [renameId]
  exact .tail _ hu

def Sends (Γ : List (HF.Formula n)) (g t r x y : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i u : Fin m, Pf Δ (fires (f g) (f x) (f t) (f r) i u) 0 →
      Pf Δ (fires (f g) (f y) (f t) (f r) i u) d

theorem Sends.self (x : Fin n) : Sends Γ g t r x x d := fun _ _ _ h => pad h (Nat.zero_le _)

theorem Sends.map (l : Sends Γ g t r x y d) (i : Force.extend f Γ Δ) :
    Sends Δ (f g) (f t) (f r) (f x) (f y) d :=
  fun j => l (Force.comp i j)

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

theorem Sends.unique (l : Sends Γ g t r x y d) (c : Pf Γ (consistentF g y z t r) e) :
    Pf Γ (consistentF g x x t r) (max d e+100) := by
  have j := (Hit.mk c (small (dep_con ..))).fresh.fresh
  let P := fires g.succ.succ x.succ.succ t.succ.succ r.succ.succ 1 0
  let Q := fires g.succ.succ.succ x.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0
  have k : Sends ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      g.succ.succ t.succ.succ r.succ.succ x.succ.succ y.succ.succ d :=
    l.map (Force.comp (up Γ) (up _))
  have a := k (push _ P) 1 0 (get List.mem_cons_self)
  have b := k (Force.comp (push _ P) (added Q _)) 2 0 (get List.mem_cons_self)
  have v := (((j.left.under P).ap a).fresh.under Q).ap b
  exact pad (((done v.pf).imp.all.imp.leftRight (identity P)).all.all
    (small (dep_con g x x t r))) (by omega)

theorem retain (k : Pf Γ (consistentF g y x t r) d) (v : Pf Γ (fires g x t r i u) e) :
    Pf Γ (fires g y t r i u) (max d e+30) := by
  have a := ((Hit.mk k (small (dep_con ..))).atSlot i).atSlot u
  exact pad (ap a.right.pf v) (by omega)

theorem makeFire (m : Pf Γ (.mem w x) d) (h : Pf Γ (rowF w t i u a) 24)
    (k : Pf Γ (tripleF g t r a) 24) : Pf Γ (fires g x t r i u) (max d 24+72) := by
  have v : Pf Γ (hasF x t i u a) (max d 24+36) := by
    refine Goal.witness (P:=andF (.mem 0 x.succ)
      (rowF 0 t.succ i.succ u.succ a.succ)) w ?_ (of_decide_eq_true rfl)
    rw [Line.rename_and,renRow]
    exact (done m).leftRight (done h)
  apply pad (d:=max (max d 24+36) 24+36) _ (by omega)
  refine Goal.witness (P:=andF (hasF x.succ t.succ i.succ u.succ 0)
    (tripleF g.succ t.succ r.succ 0)) a ?_ (small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done v).leftRight (done k)

theorem sendByRows (g t r x y : Fin n)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i u w a : Fin m, Pf Δ (.mem w (f x)) 24 → Pf Δ (rowF w (f t) i u a) 24 →
      Pf Δ (tripleF (f g) (f t) (f r) a) 24 → Pf Δ (fires (f g) (f y) (f t) (f r) i u) d) :
    Sends Γ g t r x y (max d 24+96) := by
  intro m Δ f j i u h
  let P := andF (hasF (f x).succ (f t).succ i.succ u.succ 0)
    (tripleF (f g).succ (f t).succ (f r).succ 0)
  let Q := andF (.mem 0 (f x).succ.succ) (rowF 0 (f t).succ.succ i.succ.succ u.succ.succ 1)
  have k := added Q (P :: Δ.map (rename Fin.succ))
  have z := Hit.mk h (small (dep_fire ..))
  have v := z.opened.left.opened
  have w := use (Force.comp (Force.comp j (added P Δ)) k) i.succ.succ u.succ.succ 0 1
    v.left.pf v.right.pf (Force.carry k z.opened.right.pf)
  apply pad (d:=max 0 (max 24 d+48)+48) _ (by omega)
  refine z.elim (e:=max 24 d+48) ?_ (small (dep_fire ..))
  exact z.opened.left.elim (p:=rename Fin.succ (fires (f g) (f y) (f t) (f r) i u))
    (e:=d) (done w)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointSend

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingJointCover
section


/-! # Splitting firing rows in the union at an arbitrary tested coordinate -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

abbrev H := 2^160

def cover (x y z : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 z.succ).imp (orF (.mem 0 x.succ) (.mem 0 y.succ)))

theorem Sends.applyAt (l : Sends Γ g t r x y d) (v : Pf Γ (fires g x t r i u) e) :
    Pf Γ (fires g y t r i u) (max (d+2) e + 1) := by
  let P := fires g x t r i u
  have a : Pf (P :: Γ) (fires g y t r i u) d := l (push Γ P) i u (get List.mem_cons_self)
  have h : depth P ≤ 120 := (dep_fire ..).trans (by decide)
  have k : depth (fires g y t r i u) ≤ 120 := (dep_fire ..).trans (by decide)
  exact ap ((done a).imp (by rw [depth]; omega)) v

theorem Sends.union (inc : Pf Γ (cover x y z) 256) (l : Sends Γ g t r x v H)
    (k : Sends Γ g t r y v H) : Sends Γ g t r z v (H+136) := by
  apply sendByRows (d:=H+40)
  intro m Δ f ext i u w a h row test
  let P := HF.Formula.mem w (f x)
  let Q := HF.Formula.mem w (f y)
  have c : Pf Δ (cover (f x) (f y) (f z)) 256 := Force.carry ext inc
  have s : Hit Δ (orF P Q) 259 := ((Hit.mk c (of_decide_eq_true rfl)).atSlot w).ap h
  have l₁ : Sends (P :: Δ) (f g) (f t) (f r) (f x) (f v) H := l.map (Force.comp ext (push _ P))
  have l₂ : Sends (Q :: Δ) (f g) (f t) (f r) (f y) (f v) H := k.map (Force.comp ext (push _ Q))
  have a₁ := l₁.applyAt (makeFire
    (x:=f x) (w:=w) (get (d:=0) List.mem_cons_self) (extra P row) (extra P test))
  have a₂ := l₂.applyAt (makeFire
    (x:=f y) (w:=w) (get (d:=0) List.mem_cons_self) (extra Q row) (extra Q test))
  exact pad (Decide.Graph.casesOr s (small (dep_fire ..)) a₁ a₂) (by decide)

structure Bounds (Γ : List (HF.Formula n)) (x y a : Fin n) : Prop where
  early : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ w t i u b : Fin m, Pf Δ (.mem t (f a)) 0 → Pf Δ (.mem w (f x)) 24 →
      Pf Δ (rowF w t i u b) 24 → Pf Δ (inLevelF w (f a)) (2^155)
  late : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ w t i u b : Fin m, Pf Δ (coordinateF t) 0 → Pf Δ (.mem w (f y)) 24 →
      Pf Δ (rowF w t i u b) 24 → Pf Δ (.mem t (f a)) (2^155)

theorem Bounds.map (l : Bounds Γ x y a) (i : Force.extend f Γ Δ) :
    Bounds Δ (f x) (f y) (f a) :=
  ⟨fun j => l.early (Force.comp i j),fun j => l.late (Force.comp i j)⟩

theorem Bounds.back (l : Bounds Γ x y a) (cut : Hit Γ (cutF x a c) 24)
    (lt : Pf Γ (.mem t a) 0) (h : Pf Γ (consistentF g y c t r) (2^145)) :
    Sends Γ g t r x y H := by
  have z : Sends Γ g t r x y (max (2^155+256) 24+96) := by
    apply sendByRows
    intro m Δ f ext i u w b hw row tr
    have k := l.early ext w (f t) i u b (Force.carry ext lt) hw row
    have m₀ := (cut.shiftCut ext).put (pad hw (by decide)) k
    have s := Force.carry ext h
    rw [renCons] at s
    exact pad (retain s (makeFire m₀ row tr)) (by decide)
  intro m Δ f i u v b
  exact pad (z i u v b) (by decide)

theorem Bounds.absent (l : Bounds Γ x y a) (coord : Pf Γ (coordinateF t) 0)
    (lt : Pf Γ (Force.N (.mem t a)) 0) (g r : Fin n) :
    Sends Γ g t r y x H := by
  have z : Sends Γ g t r y x (max (2^155+256) 24+96) := by
    apply sendByRows
    intro m Δ f ext i u w b hw row _
    have v := Force.carry ext coord
    rw [renCoord] at v
    have no : Pf Δ .bot (2^155+1) := ap (Force.carry ext lt) (l.late ext w (f t) i u b v hw row)
    let P := fires (f g) (f x) (f t) (f r) i u
    have d : depth P ≤ 120 := (dep_fire ..).trans (by decide)
    apply (extra (Force.N P) no).impI.classical.enlarge _ (by decide)
    simp only [price,K,depth]
    omega
  intro m Δ f i u v b
  exact pad (z i u v b) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingJointCover
