import Hub.ForcingJointCut
import Hub.CodeSiteChooseFire
import Hub.CodeUnionQuotient
import Hub.CodePathSeparate
import Hub.CodeOwnerNames
import Hub.CodeGroundUniversal
import Hub.CodeCheckChild
import Hub.CodeChainActive
import Hub.CodeNumericCheck

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossStep
section


/-! # A fixed early target in two stages of the same history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Q5Bounds.Choice.SetForcing
open Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Decide.NameChild.existsLevel from Hub.CodeFamilyCheckFirst
open private lowBound from Hub.ForcingJointLift

theorem crossBounds (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0) :
    Bounds Γ x y a := by
  have inY := (unpack lo).left.pf
  have lv := Decide.NameChild.existsLevel inY
  constructor
  · intro m Δ f j w t i u v lt mem row
    have a₀ := carry j reg
    rw [renReg] at a₀
    exact lowBound (k.map j) a₀ (lv.shiftExists j) (unpack (stepCarry j hi)).right.right.left
      lt mem row
  · intro m Δ f j w t i u v coord mem row
    have a₀ := carry j reg
    rw [renReg] at a₀
    exact rev j t (ordOfReg (regularAt coord)) (rowStage (k.map j) (ordOfReg a₀)
      (Rank.carryIn j inY) mem row)

private theorem sendCons (own : Pf Γ (consistentF g x x t r) 80)
    (h : Sends Γ g t r y x (H+4)) : Pf Γ (consistentF g x y t r) (H+38) := by
  let P := fires g.succ.succ y.succ.succ t.succ.succ r.succ.succ 1 0
  have k := (Hit.mk own (small (dep_con ..))).fresh.fresh
  have j := comp (comp (up Γ) (up _)) (push _ P)
  have z := h j 1 0 (get List.mem_cons_self)
  exact ((done k.left.pf).leftRight (done z).imp).all.all (small (dep_con ..))

private theorem restrictCons (k : Ground Γ) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (hi : Pf Γ (stepF g b x y) 0) (low : Pf Γ (stepF g a c c) 0)
    (lim : Bounds Γ x c a) (cut : Hit Γ (cutF x a c) 24)
    (l : Pf Γ (.mem t a) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g c t r) 0) :
    Pf Γ (consistentF g c y t r) (H+38) := by
  have lv := Decide.NameChild.existsLevel (unpack low).left.pf
  have sl : PinBuild.RegularSlice Γ x a c t :=
    ⟨k,pad reg (by decide),lv.pad (by decide),cut,l⟩
  have p := sl.trigger act
  have u := trans (ordOfReg big) lt l
  let P := HF.Formula.mem t b
  have z := evalAt (extra P hi) (t:=t) (get List.mem_cons_self) (extra P v) (extra P p)
  have top := z.inlineProof u
  have bot := evalAt low l v act
  have back : Sends Γ g t r x c H := lim.back cut l (pad bot (by decide))
  apply sendCons bot
  intro m Δ f j i u e
  have a₀ := carry j top
  rw [renCons] at a₀
  have b₀ : Sends Δ (f g) (f t) (f r) (f x) (f c) H := back.map j
  exact pad (b₀.applyAt (retain a₀ e)) (by decide)

/-- Restriction of a high comparison retains all fired rows at each early test. -/
theorem stepDown (k : Ground Γ) (rev : Reverse Γ a) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (diag : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g a c c) 0)
    (early : Pf Γ (stepF g a y y) 0) (cut : Hit Γ (cutF x a c) 24)
    (hi : Pf Γ (stepF g b x y) 0) : Pf Γ (stepF g a c y) (H+124) := by
  have lim := crossBounds k rev reg diag low
  refine build (d:=H+38) (pad (unpack low).left.pf (by decide))
    (pad (unpack early).left.pf (by decide))
    (pad (unpack low).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r l v act
  have s := carry j reg
  have h := carry j big
  rw [renReg] at s h
  exact restrictCons (k.map j) s h (carry j lt) (stepCarry j hi) (stepCarry j low)
    (lim.map j) (cut.shiftCut j) l v act

private theorem raiseCons (k : Ground Γ) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g a c y) 0)
    (lim : Bounds Γ x y a) (cut : Hit Γ (cutF x a c) 24)
    (l : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g x t r) 0) :
    Pf Γ (consistentF g x y t r) (H+38) := by
  have inc : Pf Γ (sub c x) 256 :=
    pad ((done cut.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have u := trigger k hist (unpack hi).left.pf l v (unpack low).right.right.left inc act
  apply sendCons (evalAt hi l v act)
  intro m Δ f j i z e
  have v' := carry j v
  rw [renCoord] at v'
  have h := (lim.map j).stage v' e
  let P := HF.Formula.mem (f t) (f a)
  have u' := carry j u
  rw [renTest] at u'
  have m := evalAt (extra P (stepCarry j low)) (t:=f t) (get List.mem_cons_self)
    (extra P v') (extra P u')
  have b₀ := fireOfSub (x:=f c) (y:=f x) (extra P (carry j inc)) (retain m (extra P e))
  have sz := dep_fire (f g) (f x) (f t) (f r) i z
  apply (h.cut b₀).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem highLevel (k : Ground Γ) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (early : Pf Γ (stepF g a y y) 0) : Pf Γ (inLevelF y b) H :=
  pad (mono k (ordOfReg big) (Decide.NameChild.existsLevel (unpack hi).left.pf)
    lt (unpack early).left.pf) (by decide)

/-- A firing of the early target already places the tested coordinate below a. -/
theorem stepUp (k : Ground Γ) (rev : Reverse Γ a) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (hist : Pf Γ (history g b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (early : Pf Γ (stepF g a y y) 0) (cut : Hit Γ (cutF x a c) 24)
    (lo : Pf Γ (stepF g a c y) 0) : Pf Γ (stepF g b x y) (H+124) := by
  have lim := crossBounds k rev reg hi early
  have upY := highLevel k big lt hi early
  refine build (d:=H+38) (pad (unpack hi).left.pf (by decide)) (pad upY (by decide))
    (pad (unpack hi).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r l v act
  have h := carry j hist
  rw [renameHistory] at h
  exact raiseCons (k.map j) h (stepCarry j hi) (stepCarry j lo)
    (lim.map j) (cut.shiftCut j) l v act

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingCrossHistory
section


/-! # Compare relations after choosing the history supplied by final validity -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Hub.ForcingJointSetup

theorem atHistory (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF s) 24) (hg : Pf Γ (history g s) 573)
    (p : Pf Γ (relationF s x y) 0) : Pf Γ (stepF g s x y) (2^225+52) := by
  let W := Order.witness s x y
  have j := added W Γ
  let σ : Fin 6 → Fin (n+1) := Fin.cases s.succ (Fin.cases g.succ (Fin.cases 0
    (Fin.cases x.succ (Fin.cases y.succ (fun _ => (α 18).succ)))))
  have t := carry ((inputAt (Force.comp i j)).fill σ rfl) (earlySteps Ω).changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have u := carry j reg
  have v := carry j hg
  rw [renReg] at u
  rw [renameHistory] at v
  have h : Hit Γ (ex W) 0 := ⟨p,small (dep_relation ..)⟩
  have b := ap (ap (ap (ap t u) v) h.opened.left.pf) h.opened.right.pf
  refine h.elim (p:=stepF g s x y) (e:=2^225+4) ?_ (small (dep_step ..))
  rw [renameStep]
  exact done b

theorem asRelation (hg : Pf Γ (history g s) 573)
    (p : Pf Γ (stepF g s x y) (2^200)) : Pf Γ (relationF s x y) (2^200+36) :=
  Order.introduce (g:=g) (d:=2^200+24) (hg.andI p (by
    have a := histDepth g s
    have b := dep_step g s x y
    simp only [price,depth_and,K]
    omega))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingCrossHistory

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
section



/-! # Upward projection for arbitrary pairs of retained tables

The history for the high condition supplies one common history for the
early comparison and its right endpoint. Only the restriction at the
lower height is needed to synchronize the two earlier witnesses. -/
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

open GraphKit.Orders (cutF regularF stepF relationF dep_step dep_cut dep_relation)
open PinBuild
open Order.Compose.Joint
variable {s t y a w v u D E z H g : Fin n} {σ : Fin 10 → Fin n}

private theorem atHistory (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF s) 24) (hg : Pf Γ (Order.history g s) 573)
    (p : Pf Γ (relationF s x y) 0) : Pf Γ (stepF g s x y) (2^225+52) := by
  let W := Order.witness s x y
  have j := added W Γ
  let σ : Fin 6 → Fin (n+1) := Fin.cases s.succ (Fin.cases g.succ (Fin.cases 0
    (Fin.cases x.succ (Fin.cases y.succ (fun _ => (f 18).succ)))))
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ q => original i _ (.tail _ q)
  have l : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  have t := carry ((k.next W).fill σ rfl) l.changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have u := carry j reg
  have v := carry j hg
  rw [renReg] at u
  rw [renameHistory] at v
  have h : Hit Γ (ex W) 0 := ⟨p,Order.Compose.small (dep_relation ..)⟩
  have b := ap (ap (ap (ap t u) v) h.opened.left.pf) h.opened.right.pf
  refine h.elim (p:=stepF g s x y) (e:=2^225+4) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done b

private theorem atUpper (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (hist : Pf Γ (Order.history g s) 0) (hi : Pf Γ (stepF g s x x) 0)
    (low : Pf Γ (stepF g t a y) 0) (early : Pf Γ (stepF g t y y) 0)
    (cut : Hit Γ (cutF x t a) 24) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^201) := by
  have rev : Reverse Γ t := env.reverse (pad (ordOfReg reg) (by decide))
  have u := stepUp env.ground rev reg big lt hist hi early cut low
  have lim := crossBounds env.ground rev reg hi early
  have diag := Ordinals.asRelation (pad hist (by decide))
    (lim.liftStep early (highLevel env.ground big lt hi early))
  have step := Ordinals.asRelation (pad hist (by decide)) (pad u (by decide))
  exact pad (writeOrder i ord step diag) (by decide)

private theorem synchronize (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (rec₀ : Hit Γ (Order.record g s x x) 0)
    (low : Pf Γ (relationF t a y) 0) (early : Pf Γ (relationF t y y) 0)
    (cut : Hit Γ (cutF x t a) 24) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^227) := by
  have h := historyCut (pad big (by decide)) lt rec₀.left.pf
  have p := atHistory i reg h low
  have q := atHistory i reg h early
  let A := Order.history g s
  let B := stepF g s x x
  let C := stepF g t a y
  let D := stepF g t y y
  have j := Force.comp (Joint.push Γ A) (Force.comp (Joint.push _ B) (Force.comp (Joint.push _ C) (Joint.push _ D)))
  have v := atUpper (t:=t) (s:=s) (x:=x) (a:=a) (y:=y) (g:=g) (w:=w)
    (Force.comp i j) (env.map j)
    (extra D (extra C (extra B (extra A reg)))) (extra D (extra C (extra B (extra A big))))
    (carry j lt) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut j) (extra D (extra C (extra B (extra A ord))))
  have u := (v.inlineProof (extra C (extra B (extra A q)))).inlineProof (extra B (extra A p))
  exact pad ((u.inlineProof (extra A rec₀.right.pf)).inlineProof rec₀.left.pf) (by decide)

private theorem raiseEntry (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (hi : Pf Γ (relationF s x x) 155)
    (low : Pf Γ (relationF t a y) 0) (early : Pf Γ (relationF t y y) 0)
    (cut : Pf Γ (cutF x t a) 0) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^227+48) := by
  let P := Order.record 0 s.succ x.succ x.succ
  have j := added P Γ
  have z : Hit Γ (ex P) 155 := ⟨hi,Order.Compose.small (dep_relation s x x)⟩
  have reg' := carry j reg
  have big' := carry j big
  have l := carry j low
  have u := carry j early
  have c := carry j cut
  have o := carry j ord
  rw [renReg] at reg' big'
  rw [renameRelation] at l u
  rw [renCut] at c
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at o
  refine z.elim (p:=entry w x y) (e:=2^227) ?_ (of_decide_eq_true rfl)
  rw [Order.renameEntry]
  exact done (synchronize (w:=w.succ) (Force.comp i j) (env.map j) reg' big' (carry j lt)
    z.opened l u ⟨pad c (by decide),Order.Compose.small (dep_cut ..)⟩ o)

private theorem upperTable (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ) (k : CutData Γ E D t s)
    (j : Pf Γ (Pin.relation u t) 48) (h : Pf Γ (Pin.relation w s) 48)
    (v : Pf Γ (.mem x D) 0) (l : Pf Γ (cutF x t a) 0)
    (p : Pf Γ (entry u a y) 0) : Pf Γ (entry w x y) (2^232) := by
  have hi := ap (readCarrier k.right x).1 v
  have early := ap (readCarrier k.left y).1 (liveRight k.ground.equality k.left j p)
  have low := readOrder i j p
  let A := relationF t a y
  let B := relationF t y y
  let C := regularF t
  let D := regularF s
  let F := HF.Formula.mem t s
  have e := Force.comp (Joint.push Γ A) (Force.comp (Joint.push _ B)
    (Force.comp (Joint.push _ C) (Force.comp (Joint.push _ D) (Joint.push _ F))))
  have q := raiseEntry (t:=t) (s:=s) (x:=x) (a:=a) (y:=y) (w:=w)
    (Force.comp i e) (env.map e)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra F (extra D (extra C (extra B (extra A hi)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (extra F (extra D (extra C (extra B (extra A l)))))
    (extra F (extra D (extra C (extra B (extra A h)))))
  have q₀ := q.inlineProof (extra D (extra C (extra B (extra A k.lt))))
  have q₁ := (q₀.inlineProof (extra C (extra B (extra A k.big)))).inlineProof (extra B (extra A k.reg))
  exact pad ((q₁.inlineProof (extra A early)).inlineProof low) (by decide)

private theorem upAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y : Fin m)
    (v : Pf Δ (.mem x (g (σ 3))) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0)
    (p : Pf Δ (entry (g (σ 4)) a y) 0) :
    Pf Δ (entry (g (σ 5)) x y) (2^232) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact upperTable (Force.comp i e) (env.map e) (k.map e) j w v ac p

private theorem upDepth : depth Saved.upF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem upward (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48) :
    Pf Γ (rename σ Saved.upF) (2^232+32) := by
  suffices v : Goal Γ (rename σ Saved.upF) (2^232+32) from
    v ((depth_rename ..).le.trans upDepth)
  simp only [Saved.upF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply upAt (σ:=σ) i env k l h
    (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 4 3 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q))))))))))

theorem twoUp {r : Fin 21 → Fin n}
    (i : Force.extend (r ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ) :
    Pf Γ (rename (r ∘ middle) Saved.upF) (2^232+32) ∧
    Pf Γ (rename (r ∘ lastMix) Saved.upF) (2^232+32) := by
  have a := tables i
  obtain ⟨_,u,v⟩ := threeCuts env.ground (graphFacts i).1 a
  exact ⟨upward (σ:=r ∘ middle) i env u a.middle.order a.v.order,
    upward (σ:=r ∘ lastMix) i env v a.v.order a.b.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestSyntax
section



/-! # Monotone operators on subsets of a set of codes

The first two slots of P are z and G. All further slots are parameters.
The bound M for the code z is independent of those parameters.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

abbrev lift (σ : Fin k → Fin n) := Fin.succ ∘ σ

def step (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G x : Fin n) :=
  andF (.mem x M) (rename (Fin.cases x (Fin.cases G σ)) P)

def sub (G H : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 G.succ).imp (.mem 0 H.succ))

def post (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 G.succ).imp (step P (lift σ) M.succ G.succ 0))

def defines (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G D : Fin n) :=
  HF.Formula.all (iffF (.mem 0 D.succ) (step P (lift σ) M.succ G.succ 0))

def largest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :=
  HF.Formula.all ((post P (lift σ) M.succ 0).imp (sub 0 J.succ))

def promote (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G H : Fin n) :=
  HF.Formula.all ((step P (lift σ) M.succ G.succ 0).imp
    (step P (lift σ) M.succ H.succ 0))

def monotone (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :=
  HF.Formula.all (.all ((sub 1 0).imp
    (promote P (lift (lift σ)) M.succ.succ 1 0)))

def somePost (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M x : Fin n) :=
  ex (andF (post P (lift σ) M.succ 0) (.mem x.succ 0))

def envelope (P : HF.Formula (k+2)) : HF.Formula (k+2) :=
  somePost P (fun i => i.succ.succ) 1 0

def packet (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :=
  andF (defines P σ M J J) (largest P σ M J)

def existsGreatest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :=
  ex (packet P (lift σ) M.succ 0)

theorem renStep (f : Fin n → Fin m) :
    rename f (step P σ M G x) = step P (f ∘ σ) (f M) (f G) (f x) := by
  rw [step,step,Line.rename_and,Line.rename_comp]
  have e : f ∘ Fin.cases x (Fin.cases G σ) =
      Fin.cases (f x) (Fin.cases (f G) (f ∘ σ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [e]; rfl

theorem renSub (f : Fin n → Fin m) :
    rename f (sub G H) =
      sub (f G) (f H) := by
  simp only [sub,rename]
  rfl

theorem renPost (f : Fin n → Fin m) :
    rename f (post P σ M G) =
      post P (f ∘ σ) (f M) (f G) := by
  simp only [post,rename,renStep]
  rfl

theorem renDefines (f : Fin n → Fin m) :
    rename f (defines P σ M G H) =
      defines P (f ∘ σ) (f M) (f G) (f H) := by
  simp only [defines,rename,iffF,Line.rename_and,renStep]
  rfl

theorem renLargest (f : Fin n → Fin m) :
    rename f (largest P σ M G) =
      largest P (f ∘ σ) (f M) (f G) := by
  simp only [largest,rename,renPost,renSub]
  rfl

theorem renPromote (f : Fin n → Fin m) :
    rename f (promote P σ M G H) =
      promote P (f ∘ σ) (f M) (f G) (f H) := by
  simp only [promote,rename,renStep]
  rfl

theorem renMonotone (f : Fin n → Fin m) :
    rename f (monotone P σ M) =
      monotone P (f ∘ σ) (f M) := by
  simp only [monotone,rename,renSub,renPromote]
  rfl

theorem renSome (f : Fin n → Fin m) :
    rename f (somePost P σ M x) =
      somePost P (f ∘ σ) (f M) (f x) := by
  simp only [somePost,rename,Line.rename_ex,Line.rename_and,renPost]
  rfl

theorem renPacket (f : Fin n → Fin m) :
    rename f (packet P σ M G) =
      packet P (f ∘ σ) (f M) (f G) := by
  simp only [packet,Line.rename_and,renDefines,renLargest]

theorem stepEnvelope :
    step (envelope P) σ M M x = andF (.mem x M) (somePost P σ M x) := by
  rw [step,envelope,renSome]; rfl

theorem depStep (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G x : Fin n) :
    depth (step P σ M G x) = depth P + 3 := by
  rw [step,depth_and,depth_rename,depth]; omega

theorem depPost (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :
    depth (post P σ M G) = depth P + 5 := by
  simp only [post,depth,depStep]; omega

theorem depDefines (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G D : Fin n) :
    depth (defines P σ M G D) = depth P + 8 := by
  simp only [defines,iffF,depth_and,depth,depStep]; omega

theorem depEnvelope (P : HF.Formula (k+2)) : depth (envelope P) = depth P + 10 := by
  simp only [envelope,somePost,depth_ex,depth_and,depPost,depth]; omega

theorem depMono (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M : Fin n) :
    depth (monotone P σ M) = depth P + 8 := by
  simp only [monotone,promote,sub,depth,depStep]; omega

theorem depLargest (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :
    depth (largest P σ M J) = depth P + 7 := by
  simp only [largest,sub,depth,depPost]; omega

theorem depPacket (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M J : Fin n) :
    depth (packet P σ M J) = depth P + 10 := by
  simp only [packet,depth_and,depDefines,depLargest]; omega

end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestRead
section


/-! # Reading the pointwise laws at arbitrary slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem schemaAt (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :
    rename (Fin.cases M (Fin.cases G σ)) (PathSeparate.schema P) =
      ex (defines P (lift σ) M.succ G.succ 0) := by
  simp only [PathSeparate.schema,defines,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases M (Fin.cases G σ))) : Fin (k+4) → Fin (n+2)) ∘
      PathSeparate.indices (k+1) = Fin.cases 0 (Fin.cases G.succ.succ (lift (lift σ))) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [e]; rfl

theorem separate (a : k ≤ 8) (s : depth P ≤ 1000)
    (h : Order.closed n (PathSeparate.sepF P) ∈ Γ) (σ : Fin k → Fin n) (M G : Fin n) :
    Pf Γ (ex (defines P (lift σ) M.succ G.succ 0)) 20 := by
  rw [← schemaAt]
  exact pad (PathSeparate.reopen P (by omega) s M (Fin.cases G σ) h) (by omega)

theorem atPoint (s : depth P ≤ 1000) (h : Pf Γ (defines P σ M G D) d) (x : Fin n) :
    Pf Γ (iffF (.mem x D) (step P σ M G x)) (d+2) := by
  have l : price (defines P σ M G D) ≤ K := by rw [price,depDefines]; unfold K; omega
  have t := (h.allE x).enlarge (max_le le_rfl l) le_rfl
  simp only [iffF,Line.rename_and,rename,renStep] at t
  exact t

theorem directions (s : depth P ≤ 1000) (h : Pf Γ (defines P σ M G D) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x D).imp (step P σ M G x)) (d+26) ∧
      Pf Γ ((step P σ M G x).imp (.mem x D)) (d+26) := by
  have l : price (iffF (.mem x D) (step P σ M G x)) ≤ K := by
    simp only [iffF,price,depth_and,depth,depStep,K]; omega
  exact ⟨(atPoint s h x).left l,(atPoint s h x).right l⟩

theorem postAt (s : depth P ≤ 1000) (h : Pf Γ (post P σ M G) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x G).imp (step P σ M G x)) (d+2) := by
  have l : price (post P σ M G) ≤ K := by rw [price,depPost]; unfold K; omega
  have t := (h.allE x).enlarge (max_le le_rfl l) le_rfl
  rw [rename,renStep] at t
  exact t

theorem subAt (h : Pf Γ (sub G J) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x G).imp (.mem x J)) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

theorem maximalAt (s : depth P ≤ 1000) (h : Pf Γ (largest P σ M J) d) (G : Fin n) :
    Pf Γ ((post P σ M G).imp (sub G J)) (d+2) := by
  have l : price (largest P σ M J) ≤ K := by rw [price,depLargest]; unfold K; omega
  have t := (h.allE G).enlarge (max_le le_rfl l) le_rfl
  rw [rename,renPost,renSub] at t
  exact t

theorem grow (s : depth P ≤ 1000) (h : Pf Γ (monotone P σ M) d)
    (a : Pf Γ (sub G H) e) {l : Nat} (b : Pf Γ (step P σ M G x) l) :
    Pf Γ (step P σ M H x) (max (max (d+4) e + 3) l + 1) := by
  have l₁ : price (monotone P σ M) ≤ K := by rw [price,depMono]; unfold K; omega
  have f := (h.allE G).enlarge (max_le le_rfl l₁) le_rfl
  have z : Pf Γ (.all ((sub G.succ 0).imp
      (promote P (lift σ) M.succ G.succ 0))) (d+2) := by
    rw [rename,rename,renSub,renPromote] at f
    exact f
  have l₂ : price (.all ((sub G.succ 0).imp (promote P (lift σ) M.succ G.succ 0))) ≤ K := by
    simp only [price,K,sub,promote,depth,depStep]; omega
  have a' := (z.allE H).enlarge (max_le le_rfl l₂) le_rfl
  rw [rename,renSub,renPromote] at a'
  have u : Pf Γ (promote P σ M G H) (max (d+4) e + 1) := ap a' a
  have l₃ : price (promote P σ M G H) ≤ K := by
    simp only [price,K,promote,depth,depStep]; omega
  have t := (u.allE x).enlarge (max_le le_rfl l₃) le_rfl
  rw [rename,renStep,renStep] at t
  exact ap t b

end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestEnvelope
section


/-! # The set of codes belonging to some postfixed set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem give (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (good : Pf Γ (post P σ M G) 0) (inside : Pf Γ (.mem x G) 0) :
    Pf Γ (.mem x J) 61 := by
  have h := ap (postAt (s.trans (by decide)) good x) inside
  have z : price (step P σ M G x) ≤ K := by rw [price,depStep]; unfold K; omega
  have v : Pf Γ (andF (post P σ M G) (.mem x G)) 24 := by
    apply good.andI inside
    simp only [price,K,depth_and,depPost,depth]; omega
  have a : Pf Γ (somePost P σ M x) 36 := by
    apply Deriv.exI (p:=andF (post P (lift σ) M.succ 0) (.mem x.succ 0)) G
    · rw [Line.rename_and,renPost]
      exact v
    · simp only [price,K,depth_ex,depth_and,depPost,depth]; omega
  have incl := (directions (by rw [depEnvelope];omega) defn x).2
  rw [stepEnvelope] at incl
  refine ap incl ((h.left z).andI a ?_)
  simp only [price,K,somePost,depth_ex,depth_and,depPost,depth]; omega

theorem maximal (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0) :
    Pf Γ (largest P σ M J) 73 := by
  let A := post P (lift σ) M.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  let Θ := B :: Δ.map (rename Fin.succ)
  have i := Order.added A Γ
  have j := Order.added B Δ
  have u := carry (Force.comp i j) defn
  rw [renDefines] at u
  have v := carry j (get (u:=A) (d:=0) List.mem_cons_self)
  unfold A at v
  rw [renPost] at v
  have a : Pf Θ (.mem 0 J.succ.succ) 61 := give s u v (get List.mem_cons_self)
  unfold Θ Δ B A at a
  apply a.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth,depPost]; omega

theorem point (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73)
    (inside : Pf Γ (.mem x J) 0) : Pf Γ (step P σ M J x) (d+128) := by
  have a := ap (directions (by rw [depEnvelope];omega) defn x).1 inside
  rw [stepEnvelope] at a
  have b : Pf Γ (somePost P σ M x) 51 := by
    apply a.right
    simp only [price,K,somePost,depth_ex,depth_and,depPost,depth]; omega
  let A := andF (post P (lift σ) M.succ 0) (.mem x.succ 0)
  have room : price A ≤ K := by
    simp only [A,price,K,depth_and,depPost,depth]; omega
  apply pad (b.exE (e:=d+80) (q:=step P σ M J x) ?_ ?_ ?_) (by omega)
  · rw [renStep]
    have i := Order.added A Γ
    have w := carry i mon
    have z := carry i ma
    rw [renMonotone] at w
    rw [renLargest] at z
    have a' : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
    have g := a'.left room
    have u := ap (maximalAt (s.trans (by decide)) z 0) g
    have v := ap (postAt (s.trans (by decide)) g x.succ) (a'.right room)
    exact pad (grow (s.trans (by decide)) w u v) (by omega)
  · simp only [price,K,depth_ex,depth_and,depPost,depth]; omega
  · rw [price,depStep]; unfold K; omega

theorem postJ (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73) :
    Pf Γ (post P σ M J) (d+144) := by
  have i := Order.added (.mem 0 J.succ) Γ
  have a := carry i defn
  have b := carry i mon
  have c := carry i ma
  rw [renDefines] at a
  rw [renMonotone] at b
  rw [renLargest] at c
  have t := point s a b c (x:=0) (get List.mem_cons_self)
  apply t.impI.allI.enlarge _ (by omega)
  simp only [price,K,depth,depStep]; omega
end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestEnvelope

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestEquation
section


/-! # The envelope is a fixed point

Separate the image of the envelope and prove that image postfixed.
Maximality gives precisely the missing inclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem subsetImage (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (good : Pf Γ (post P σ M J) (d+144)) : Pf Γ (sub J D) (d+154) := by
  have i := Order.added (.mem 0 J.succ) Γ
  have a := carry i defn
  have b := carry i good
  rw [renDefines] at a
  rw [renPost] at b
  have u := ap (postAt (s.trans (by decide)) b 0) (get (d:=0) List.mem_cons_self)
  have v := ap (directions (s.trans (by decide)) a 0).2 u
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

theorem postImage (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (mon : Pf Γ (monotone P σ M) d) (inc : Pf Γ (sub J D) (d+154)) :
    Pf Γ (post P σ M D) (d+164) := by
  have i := Order.added (.mem 0 D.succ) Γ
  have a := carry i defn
  have b := carry i mon
  have c := carry i inc
  rw [renDefines] at a
  rw [renMonotone] at b
  rw [renSub] at c
  have p := ap (directions (s.trans (by decide)) a 0).1 (get (d:=0) List.mem_cons_self)
  have q := grow (s.trans (by decide)) b c p
  apply q.impI.allI.enlarge _ (by omega)
  simp only [price,K,depth,depStep]; omega

theorem equation (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (good : Pf Γ (post P σ M J) (d+144)) (rev : Pf Γ (sub D J) (d+165)) :
    Pf Γ (defines P σ M J J) (d+198) := by
  let A := step P (lift σ) M.succ J.succ 0
  have i := Order.added A Γ
  have a := carry i defn
  have b := carry i rev
  rw [renDefines] at a
  rw [renSub] at b
  have u := ap (directions (s.trans (by decide)) a 0).2 (get (d:=0) List.mem_cons_self)
  have w := ap (subAt b 0) u
  have back : Pf (Γ.map (rename Fin.succ)) (A.imp (.mem 0 J.succ)) (d+170) := by
    apply w.impI.enlarge _ (by omega)
    simp only [A,price,K,depth,depStep]; omega
  have p := good.subst Fin.succ
  rw [renPost] at p
  have front := postAt (s.trans (by decide)) p 0
  have cap : price (iffF (.mem 0 J.succ) A) ≤ K := by
    simp only [A,iffF,price,K,depth,depth_and,depStep]; omega
  have q := front.andI back cap
  apply q.allI.enlarge _ (by omega)
  simp only [A,price,K,depth,depth_and,depStep]; omega

theorem fixed (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73)
    (good : Pf Γ (post P σ M J) (d+144)) : Pf Γ (packet P σ M J) (d+222) := by
  have pd := postImage s defn mon (subsetImage s defn good)
  have rev : Pf Γ (sub D J) (d+165) :=
    pad (ap (maximalAt (s.trans (by decide)) ma D) pd) (by omega)
  apply pad ((equation s defn good rev).andI ma ?_) (by omega)
  simp only [price,K,depth_and,depLargest,depDefines]; omega

theorem build (a : k ≤ 8) (s : depth P ≤ 990) (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) : Pf Γ (packet P σ M J) (d+270) := by
  have ma := maximal s defn
  have good := postJ s defn mon ma
  have sep := separate a (s.trans (by decide)) lo σ M J
  apply pad (sep.exE (e:=d+222) (q:=packet P σ M J) ?_ ?_ ?_) (by omega)
  · rw [renPacket]
    have i := Order.added (defines P (lift σ) M.succ J.succ 0) Γ
    have b := carry i mon
    have c := carry i ma
    have r := carry i good
    rw [renMonotone] at b
    rw [renLargest] at c
    rw [renPost] at r
    exact fixed s (D:=0) (get List.mem_cons_self) b c r
  · rw [price,depth_ex,depDefines]; unfold K; omega
  · rw [price,depPacket]; unfold K; omega
end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestEquation

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatest
section



/-! # Greatest fixed points by two instances of Separation

For a template P(z,G,σ) let B(G,z) mean z ∈ M ∧ P(z,G,σ).
Given a deduction of monotonicity, `derive` constructs a set J satisfying
z ∈ J ↔ B(J,z) and containing each G for which z ∈ G implies B(G,z).
Use `install` to put both Separation instances into the background.
Use `openWith` to work under a fresh J, `atCode` for its equation and
`coinduct` for its maximality. No positivity or semantic truth oracle
for P is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem install {Ω : List (HF.Formula 1)} (b : Background Ω)
    (a : k ≤ 8) (s : depth P ≤ 990) :
    Background (closedAtInput (PathSeparate.sepF P) ::
      closedAtInput (PathSeparate.sepF (envelope P)) :: Ω) := by
  have u := PathSeparate.sepAtSetup (envelope P) (by omega) (by rw [depEnvelope]; omega)
  have v := PathSeparate.sepAtSetup P (by omega) (s.trans (by decide))
  exact (b.consClosed u (by decide) (by decide)).consClosed v (by decide) (by decide)

theorem derive (a : k ≤ 8) (s : depth P ≤ 990)
    (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope P)) ∈ Γ)
    (mon : Pf Γ (monotone P σ M) d) :
    Pf Γ (existsGreatest P σ M) (d+330) := by
  have sep := separate a (by rw [depEnvelope]; omega) hi σ M M
  have cap : price (existsGreatest P σ M) + 64 ≤ K := by
    rw [price,existsGreatest,depth_ex,depPacket]; unfold K; omega
  apply pad (sep.exE (e:=d+282) (q:=existsGreatest P σ M) ?_ ?_ cap) (by omega)
  · have i := Order.added (defines (envelope P) (lift σ) M.succ M.succ 0) Γ
    have u := carry i mon
    rw [renMonotone] at u
    have z := i _ lo
    rw [Order.closed,Line.rename_comp,
      show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun r => r.elim0] at z
    have v := build a s z (J:=0) (get List.mem_cons_self) u
    apply v.exFresh
    exact le_trans (Nat.le_add_right _ 64) cap
  · rw [price,depth_ex,depDefines,depEnvelope]; unfold K; omega

theorem openWith {Q : HF.Formula n} (s : depth P ≤ 990)
    (out : price Q + 64 ≤ K) (h : Pf Γ (existsGreatest P σ M) d)
    (body : Pf (packet P (lift σ) M.succ 0 :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) e) : Pf Γ Q (max d e + 48) := by
  apply h.exE body _ out
  rw [price,depth_ex,depPacket]; unfold K; omega

theorem atCode (s : depth P ≤ 990) (h : Pf Γ (packet P σ M J) d)
    (x : Fin n) : Pf Γ (iffF (.mem x J) (step P σ M J x)) (d+26) := by
  have room : price (packet P σ M J) ≤ K := by rw [price,depPacket]; unfold K; omega
  exact atPoint (s.trans (by decide)) (h.left room) x

theorem coinduct (s : depth P ≤ 990) (h : Pf Γ (packet P σ M J) d)
    (p : Pf Γ (post P σ M G) e) : Pf Γ (sub G J) (max (d+26) e + 1) := by
  have room : price (packet P σ M J) ≤ K := by rw [price,depPacket]; unfold K; omega
  exact ap (maximalAt (s.trans (by decide)) (h.right room) G) p
end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestPositive
section


/-! # From positive occurrences to a deduction of monotonicity

Check G syntactically, while it is still a formal variable. The
deduction can subsequently be specialised even at coinciding slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

def check : {r : Nat} → Bool → Fin r → HF.Formula r → Bool
  | _, _, _, .bot => true
  | _, _, i, .eq x y => x != i && y != i
  | _, b, i, .mem x y => x != i && (y != i || b)
  | _, b, i, .imp p q => check (!b) i p && check b i q
  | _, b, i, .all p => check b i.succ p

def toward (b : Bool) (x y : Fin n) :=
  if b then sub x y else sub y x

private theorem unchanged (p : HF.Formula n) (u : depth p = 0) :
    Pf Γ (p.imp p) 8 := by
  have h : Pf (p :: Γ) p 0 := get List.mem_cons_self
  apply h.impI.enlarge _ (by decide)
  simp only [price,K,depth,u]; omega

theorem transfer {r : Nat} {p : HF.Formula r} {i : Fin r} {b : Bool}
    (s : depth p ≤ 990) (h : check b i p = true) (f g : Fin r → Fin n)
    (same : ∀ j, j ≠ i → f j = g j)
    (inc : Pf Γ (toward b (f i) (g i)) 0) :
    Pf Γ ((rename f p).imp (rename g p)) (8 * depth p + 8) := by
  induction p generalizing n b with
  | bot => exact unchanged .bot rfl
  | eq x y =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1,same y h.2]
    exact unchanged _ rfl
  | mem x y =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1]
    by_cases e : y = i
    · subst y
      have hb := h.2.resolve_left (by simp)
      subst b
      exact pad (subAt inc (g x)) (by rw [depth]; decide)
    · rw [same y e]
      exact unchanged _ rfl
  | imp p q hp hq =>
    rw [depth] at s ⊢
    rw [check,Bool.and_eq_true] at h
    have a := hp (by omega) h.1 g f (fun j e => (same j e).symm)
      (by cases b <;> exact inc)
    have z := hq (by omega) h.2 f g same inc
    let A := (rename f p).imp (rename f q)
    let B := rename g p
    let Δ := B :: A :: Γ
    have x : Pf Δ A 0 := get (.tail _ List.mem_cons_self)
    have y : Pf Δ B 0 := get List.mem_cons_self
    have inc' : ∀ u ∈ Γ, u ∈ Δ := fun _ hu => .tail _ (.tail _ hu)
    have v := ap (z.weaken inc') (ap x (ap (a.weaken inc') y))
    unfold Δ B A at v
    apply v.impI.impI.enlarge _ (by omega)
    simp only [price,K,depth,depth_rename]; omega
  | @all r p ih =>
    rw [depth] at s ⊢
    rw [check] at h
    let f' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift f)
    let g' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift g)
    have e : ∀ j, j ≠ i.succ → f' j = g' j := by
      refine Fin.cases (fun _ => rfl) ?_
      intro j a
      exact congrArg Fin.succ (same j (fun k => a (congrArg Fin.succ k)))
    let A := (rename f p.all)
    have u : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have cap : price A ≤ K := by unfold A; rw [price,depth_rename,depth]; unfold K; omega
    have w := (inc.weaken (Θ:=A :: Γ) (fun _ hu => .tail _ hu)).subst Fin.succ
    have v := ih (by omega) h f' g' e (Γ:=(A :: Γ).map (rename Fin.succ))
      (by cases b <;> simp only [toward,↓reduceIte,Bool.false_eq_true,renSub] at w ⊢ <;> exact w)
    have t := ap v (u.fresh.enlarge (max_le le_rfl cap) le_rfl)
    apply t.allI.impI.enlarge _ (by omega)
    simp only [A,price,K,depth,depth_rename]; omega

theorem atStep (s : depth P ≤ 990) (h : check true 1 P = true)
    (inc : Pf Γ (sub G H) 0) (σ : Fin k → Fin n) (M x : Fin n) :
    Pf Γ ((step P σ M G x).imp (step P σ M H x)) (8 * depth P + 80) := by
  let f : Fin (k+2) → Fin n := Fin.cases x (Fin.cases G σ)
  let g : Fin (k+2) → Fin n := Fin.cases x (Fin.cases H σ)
  have e : ∀ j, j ≠ 1 → f j = g j := by
    refine Fin.cases (fun _ => rfl) (Fin.cases ?_ (fun _ _ => rfl))
    exact fun a => False.elim (a rfl)
  have a := transfer s h f g e inc
  have cap (U : Fin n) : price (step P σ M U x) ≤ K := by
    rw [price,depStep]; unfold K; omega
  let A := step P σ M G x
  have p : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have u := ap (Order.extra A a) (p.right (cap G))
  have t := (p.left (cap G)).andI u (cap H)
  apply t.impI.enlarge _ (by omega)
  simp only [A,price,K,step,depth_and,depth,depth_rename,g]; omega

theorem monotonicity (s : depth P ≤ 990) (h : check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (monotone P σ M) (8 * depth P + 96) := by
  let A := sub (1 : Fin (n+2)) 0
  let Δ := A :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have a : Pf Δ A 0 := get List.mem_cons_self
  have b := a.subst Fin.succ
  unfold A at b
  rw [renSub] at b
  have u := atStep s h b (lift (lift (lift σ))) M.succ.succ.succ 0
  unfold Δ A at u
  apply u.allI.impI.allI.allI.enlarge _ (by omega)
  simp only [price,K,sub,depth,depStep]; omega

/-- A successful syntactic test discharges the entire monotonicity premise. -/
theorem ofPositive (a : k ≤ 8) (s : depth P ≤ 990) (h : check true 1 P = true)
    (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope P)) ∈ Γ)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (existsGreatest P σ M) (8 * depth P + 426) :=
  derive a s lo hi (monotonicity s h σ M)
end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGreatestPairs
section


/-! # Fixed point equations for the raw condition and name actions

The oriented table S or the previously obtained condition permutation
F is a parameter T. Neither transfer requires the input to be a clean
name or a valid condition. Totality, functionality and preservation of
levels are separate statements about these equations.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

namespace Permutation
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two)
variable {T z : Fin n}

inductive Target where
  | condition
  | name

def incident (S τ i j : Fin n) :=
  orF (tripleF S τ i j) (tripleF S τ j i)

def swap (S τ i j : Fin n) :=
  orF (incident S τ i j)
    (andF (.eq i j) ((ex (incident S.succ τ.succ i.succ 0)).imp .bot))

abbrev up4 (x : Fin n) := x.succ.succ.succ.succ
abbrev up6 (x : Fin n) := (up4 x).succ.succ

def isRow (v : Fin n) := ex (ex (ex (ex (rowF (up4 v) 3 2 1 0))))

def rowMatch (G S v w τ i y a j b : Fin n) :=
  andF (rowF v τ i y a) (andF (rowF w τ j y b) (andF (swap S τ i j) (entry G a b)))

def conditionMember (G S v w : Fin n) :=
  orF (ex (ex (ex (ex (ex (ex
    (rowMatch (up6 G) (up6 S) (up6 v) (up6 w) 5 4 3 2 1 0)))))))
    (andF (.eq v w) ((isRow v).imp .bot))

def label (F d b : Fin n) :=
  orF (ex (ex (andF (doubleton 1 1 d.succ.succ)
    (andF (doubleton 0 0 b.succ.succ) (entry F.succ.succ 1 0)))))
    (andF (.eq d b) ((ex (doubleton 0 0 d.succ)).imp .bot))

def nameMatch (G F v w u d a b : Fin n) :=
  andF (ordered u d v) (andF (ordered a b w) (andF (entry G u a) (label F d b)))

def nameMember (G F v w : Fin n) :=
  orF (ex (ex (ex (ex (nameMatch (up4 G) (up4 F) (up4 v) (up4 w) 3 2 1 0)))))
    (andF (.eq v w) ((ex (ex (ordered 1 0 v.succ.succ))).imp .bot))

def member (t : Target) (G T v w : Fin n) :=
  match t with
  | .condition => conditionMember G T v w
  | .name => nameMember G T v w

def covers (t : Target) (G T x y : Fin n) :=
  andF (.all ((HF.Formula.mem 0 x.succ).imp (ex (andF (.mem 0 y.succ.succ)
    (member t G.succ.succ T.succ.succ 1 0)))))
    (.all ((HF.Formula.mem 0 y.succ).imp (ex (andF (.mem 0 x.succ.succ)
      (member t G.succ.succ T.succ.succ 0 1)))))

def ends (t : Target) (G M T z x y : Fin n) :=
  andF (ordered x y z) (andF (.mem x M) (andF (.mem y M) (covers t G T x y)))

def admits (t : Target) (G M T z : Fin n) :=
  ex (ex (ends t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0))

def operator (t : Target) : HF.Formula 4 := admits t 1 2 3 0

theorem small (t : Target) : depth (operator t) ≤ 990 := by
  cases t <;> exact of_decide_eq_true rfl

theorem positive (t : Target) : check true 1 (operator t) = true := by
  cases t <;> rfl

theorem construct (t : Target)
    (lo : Order.closed n (PathSeparate.sepF (operator t)) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope (operator t))) ∈ Γ)
    (M T : Fin n) :
    Pf Γ (existsGreatest (operator t) (two M T) M) 8346 :=
  pad (ofPositive (by decide) (small t) (positive t) lo hi (two M T) M)
    (by have := small t; omega)

/-- Keep the exact code delivered by a graph-entry elimination. -/
theorem atSlots (t : Target) (G M T z : Fin n) :
    step (operator t) (two M T) M G z = andF (.mem z M) (admits t G M T z) := by
  cases t <;> rfl

def graph (t : Target) (G M T : Fin n) :=
  packet (operator t) (two M T) M G

theorem graphAt {t : Target} (h : Pf Γ (graph t G M T) d) (z : Fin n) :
    Pf Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) (d+26) := by
  rw [← atSlots]
  exact atCode (small t) h z

theorem carryGraph {t : Target} (i : Force.extend f Γ Δ)
    (h : Pf Γ (graph t G M T) d) : Pf Δ (graph t (f G) (f M) (f T)) d := by
  have z := carry i h
  rw [graph,renPacket,SetArithmetic.two_map] at z
  exact z

theorem useGraph {t : Target} {Q : HF.Formula n} (cap : price Q + 64 ≤ K)
    (lo : Order.closed n (PathSeparate.sepF (operator t)) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope (operator t))) ∈ Γ)
    (body : Pf (graph t 0 M.succ T.succ :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) d) : Pf Γ Q (max 8346 d + 48) := by
  apply openWith (small t) cap (construct t lo hi M T)
  rw [lift,SetArithmetic.two_map]
  exact body

end Permutation
end Q5Bounds.Frontend.SetProof.Greatest
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGreatestPairs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationBase
section





/-! # Discharging witnesses in the graph proofs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

abbrev Ext (Γ : List (HF.Formula n)) := Order.closed n GroundMatrix.Equality.extF ∈ Γ

theorem Ext.map (u : Ext Γ) (j : Force.extend f Γ Δ) : Ext Δ := j _ u

theorem cite (h : Pf Γ P d) (s : depth P ≤ 1000) (q : depth Q ≤ 1000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

theorem readOr (t : Pf Γ (orF P Q) d)
    (hp : depth P ≤ 1000) (hq : depth Q ≤ 1000)
    (a : Pf (P :: Γ) (.eq x y) e) (b : Pf (Q :: Γ) (.eq x y) e) :
    Pf Γ (.eq x y) (max d e+24) := by
  let neg := (HF.Formula.eq x y).imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (P :: neg :: Γ) (.eq x y) e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra P h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K]; omega
  · omega

theorem openAt {A : HF.Formula (n+1)} (h : Pf Γ (ex A) d)
    (ha : depth A ≤ 5000) (hq : depth Q ≤ 5000)
    (body : let Ξ := A :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Ξ → Pf Ξ A 0 → Pf Ξ (rename Fin.succ Q) e) :
    Pf Γ Q (max d e+48) := by
  exact h.exE (body (Order.added A Γ) (get List.mem_cons_self))
    (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega)

theorem openPair {A : HF.Formula (n+2)} (h : Pf Γ (ex (ex A)) d)
    (ha : depth A ≤ 4000) (hq : depth Q ≤ 4000)
    (body : let Ξ := A :: (ex A :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
      Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ → Pf Ξ A 0 →
      Pf Ξ (rename (Fin.succ ∘ Fin.succ) Q) e) : Pf Γ Q (max d e+96) := by
  refine pad (openAt h (by rw [depth_ex]; omega) (hq.trans (by decide))
    (e:=e+48) ?_) (by omega)
  intro Δ i h'
  refine pad (openAt h' (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Θ j h''
  rw [Line.rename_comp]
  exact body (comp i j) h''

theorem pairInj (E : EqEnv Γ) (a : Pf Γ (ordered x y z) d) (b : Pf Γ (ordered u v z) e) :
    Pf Γ (.eq x u) (max d e+512) ∧ Pf Γ (.eq y v) (max d e+512) := by
  have c := ((E.push (ordered x y z)).push (ordered u v z)).injective
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=z) (.tail _ List.mem_cons_self) List.mem_cons_self
  have s : depth (ordered x y z) ≤ 1000 := of_decide_eq_true rfl
  have r : depth (ordered u v z) ≤ 1000 := of_decide_eq_true rfl
  constructor
  · exact pad (cite a s (of_decide_eq_true rfl)
      (cite (extra _ b) r (of_decide_eq_true rfl) c.1)) (by omega)
  · exact pad (cite a s (of_decide_eq_true rfl)
      (cite (extra _ b) r (of_decide_eq_true rfl) c.2)) (by omega)

theorem changeFirst {k : Nat} (E : EqEnv Γ) (A : HF.Formula (k+1)) (s : depth A ≤ 1000)
    (σ : Fin k → Fin n) (same : Pf Γ (.eq x y) d)
    (h : Pf Γ (rename (Fin.cases x σ) A) e) :
    Pf Γ (rename (Fin.cases y σ) A) (max d e + 12200) := by
  have a : ∀ j, Pf Γ (.eq (Fin.cases x σ j) (Fin.cases y σ j)) (d+2) := by
    refine Fin.cases (pad same (by omega)) (fun j => pad (E.refl (σ j)) (by omega))
  exact pad (ap (E.substitute A (s.trans (by decide)) _ _ a) h) (by omega)

theorem changeTwo {k : Nat} (E : EqEnv Γ) (A : HF.Formula (k+2)) (s : depth A ≤ 1000)
    (σ : Fin k → Fin n) (a : Pf Γ (.eq x u) d) (b : Pf Γ (.eq y v) d)
    (h : Pf Γ (rename (Fin.cases x (Fin.cases y σ)) A) e) :
    Pf Γ (rename (Fin.cases u (Fin.cases v σ)) A) (max d e + 12200) := by
  have c : ∀ j, Pf Γ (.eq (Fin.cases x (Fin.cases y σ) j)
      (Fin.cases u (Fin.cases v σ) j)) (d+2) := by
    exact Fin.cases (pad a (by omega)) (Fin.cases (pad b (by omega))
      (fun j => pad (E.refl (σ j)) (by omega)))
  exact pad (ap (E.substitute A (s.trans (by decide)) _ _ c) h) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase
section




/-! # The permutation associated to a partial matching

All cases are set-language deductions. An index outside the matching
is fixed even when the input is not a syntactically valid coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

/-- Quantify over new slots and hypotheses, so the matching can be read
at arbitrary indices of a member of the set being transformed. -/
structure Swaps (Γ : List (HF.Formula n)) (S : Fin n) : Prop where
  eq : Order.EqEnv Γ
  single : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {τ i j k}, Pf Δ (incident (f S) τ i j) 0 → Pf Δ (incident (f S) τ i k) 0 →
      Pf Δ (.eq j k) (2^199)
  below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {τ i j}, Pf Δ (incident (f S) τ i j) 0 → Pf Δ (.mem j τ) (2^199)

theorem Swaps.map (a : Swaps Γ S) (h : Force.extend f Γ Δ) : Swaps Δ (f S) :=
  ⟨a.eq.map h,fun r => a.single (comp h r),fun r => a.below (comp h r)⟩

namespace Switch

def moved (S τ i : Fin n) := ex (incident S.succ τ.succ i.succ 0)
def fixed (S τ i j : Fin n) := andF (.eq i j) (N (moved S τ i))

theorem orDepth (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

theorem tripleDepth (S τ i j : Fin n) : depth (tripleF S τ i j) = 30 := rfl

theorem incidentDepth (S τ i j : Fin n) : depth (incident S τ i j) = 32 := by
  simp only [incident,orDepth,tripleDepth]
  rfl

theorem movedDepth (S τ i : Fin n) : depth (moved S τ i) = 35 := by
  simp only [moved,depth_ex,incidentDepth]

theorem fixedDepth (S τ i j : Fin n) : depth (fixed S τ i j) = 39 := by
  simp only [fixed,depth_and,depth,movedDepth]
  rfl

theorem swapDepth (S τ i j : Fin n) : depth (swap S τ i j) = 40 := by
  change depth (orF (incident S τ i j) (fixed S τ i j)) = _
  simp only [orDepth,incidentDepth,fixedDepth]
  rfl

theorem incSmall (S τ i j : Fin n) : depth (incident S τ i j) ≤ 430 :=
  (incidentDepth S τ i j).le.trans (by decide)

theorem swapSmall (S τ i j : Fin n) : depth (swap S τ i j) ≤ 430 :=
  (swapDepth S τ i j).le.trans (by decide)

theorem movSmall (S τ i : Fin n) : depth (moved S τ i) ≤ 430 :=
  (movedDepth S τ i).le.trans (by decide)

theorem fixSmall (S τ i j : Fin n) : depth (fixed S τ i j) ≤ 430 :=
  (fixedDepth S τ i j).le.trans (by decide)

theorem left (a : Pf Γ A d) (s : depth (orF A B) ≤ 430) :
    Pf Γ (orF A B) (d+16) := by
  have b : Pf (N A :: Γ) (N A) 0 := get List.mem_cons_self
  change depth ((N A).imp B) ≤ 430 at s
  apply (extra (N B) (ap b (extra (N A) a))).impI.classical.impI.enlarge
  · simp only [price,depth,K] at s ⊢; omega
  · omega

theorem right (a : Pf Γ B d) (s : depth (orF A B) ≤ 430) :
    Pf Γ (orF A B) (d+2) := by
  apply (extra (N A) a).impI.enlarge (max_le le_rfl (Order.fits s)) le_rfl

theorem fromFalse (a : Pf Γ .bot d) (s : depth A ≤ 430) : Pf Γ A (d+10) := by
  apply (extra (N A) a).impI.classical.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem some (a : Pf Γ (incident S τ i j) d) : Pf Γ (moved S τ i) (d+12) :=
  Deriv.exI (p:=incident S.succ τ.succ i.succ 0) j a (Order.fits (movSmall S τ i))

theorem reverseIncident (a : Pf Γ (incident S τ i j) 0) :
    Pf Γ (incident S τ j i) 36 := by
  have l : Pf (tripleF S τ i j :: Γ) (incident S τ j i) 16 :=
    right (A:=tripleF S τ j i) (B:=tripleF S τ i j) (get (d:=14) List.mem_cons_self)
      (incSmall S τ j i)
  have r : Pf (tripleF S τ j i :: Γ) (incident S τ j i) 16 :=
    left (A:=tripleF S τ j i) (B:=tripleF S τ i j) (get (d:=0) List.mem_cons_self)
      (incSmall S τ j i)
  exact casesOr (A:=tripleF S τ i j) (B:=tripleF S τ j i) (R:=incident S τ j i)
    (Hit.mk a (incSmall S τ i j)) (incSmall S τ j i) l r

end Switch

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationRead
section



/-! # Opening a graph entry at its actual endpoints -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)

theorem orderedDepth (a b z : Fin n) : depth (ordered a b z) = 19 := rfl
theorem doubleDepth (a b z : Fin n) : depth (doubleton a b z) = 7 := rfl
theorem entryDepth (a b z : Fin n) : depth (entry a b z) = 24 := rfl
theorem rowDepth (w τ i y a : Fin n) : depth (rowF w τ i y a) = 31 := by
  simp only [rowF,depth_ex,depth_and,orderedDepth]; rfl

theorem depMember (t : Target) (G T v w : Fin n) :
    depth (member t G T v w) ≤ 200 := by
  cases t <;> simp only [member,conditionMember,nameMember,Switch.orDepth,
    rowMatch,nameMatch,label,isRow,depth_and,depth_ex,rowDepth,orderedDepth,doubleDepth,
    entryDepth,Switch.swapDepth,depth] <;> decide

theorem renMember (f : Fin n → Fin m) :
    rename f (member t G T v w) = member t (f G) (f T) (f v) (f w) := by cases t <;> rfl

theorem renCovers (f : Fin n → Fin m) :
    rename f (covers t G T x y) = covers t (f G) (f T) (f x) (f y) := by
  simp only [covers,Line.rename_and,rename,Line.rename_ex,renMember]; rfl

theorem depCovers (t : Target) (G T x y : Fin n) :
    depth (covers t G T x y) ≤ 220 := by
  have l := depMember t G.succ.succ T.succ.succ 1 0
  have r := depMember t G.succ.succ T.succ.succ 0 1
  simp only [covers,depth_and,depth,depth_ex]; omega

def report (t : Target) (G M T x y : Fin n) :=
  andF (.mem x M) (andF (.mem y M) (covers t G T x y))

theorem reportSmall (t : Target) (G M T x y : Fin n) :
    depth (report t G M T x y) ≤ 230 := by
  have s := depCovers t G T x y
  simp only [report,depth_and,depth]; omega

theorem renReport (f : Fin n → Fin m) :
    rename f (report t G M T x y) = report t (f G) (f M) (f T) (f x) (f y) := by
  simp only [report,Line.rename_and,renCovers]; rfl

theorem depEnds (t : Target) (G M T z a b : Fin n) :
    depth (ends t G M T z a b) ≤ 240 := by
  change depth (andF (ordered a b z) (report t G M T a b)) ≤ 240
  have p : depth (ordered a b z) = 19 := rfl
  have s := reportSmall t G M T a b
  rw [depth_and]; omega

open Order.Compose (Hit)

private theorem recoverEnds (E : EqEnv Γ)
    (u : Pf Γ (ordered x y z) 24) (v' : Pf Γ (ends t G M T z a b) 0) :
    Pf Γ (report t G M T x y) 13000 := by
  have s : price (ends t G M T z a b) ≤ K := by
    have := depEnds t G M T z a b
    unfold price K; omega
  obtain ⟨l,r⟩ := pairInj E (v'.left s) u
  let F := report t (2:Fin 5) 3 4 0 1
  have z' := changeTwo E F ((reportSmall ..).trans (by decide)) (three G M T) l r (e:=24)
  unfold F at z'
  rw [renReport,renReport] at z'
  exact pad (z' (v'.right s)) (by decide)

private theorem getEnds (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Pf Γ (ordered x y z) 24) (m : Pf Γ (.mem z G) 24) :
    Pf Γ (report t G M T x y) 13100 := by
  have s := depEnds t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0
  have a : Hit Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) 26 := by
    refine ⟨graphAt h z,?_⟩
    simp only [iffF,admits,depth_ex,depth_and,depth]; omega
  have p := (a.left.ap m).right
  apply pad (openPair (e:=13000) (Q:=report t G M T x y) p.pf (s.trans (by decide))
    ((reportSmall ..).trans (by decide)) ?_) (by decide)
  intro Θ i v'
  rw [renReport]
  exact recoverEnds (E.map i) (z:=z.succ.succ) (a:=1) (b:=0) (carry i u) v'

theorem readEntry (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0) (r : Pf Γ (entry G x y) 512) :
    Pf Γ (report t G M T x y) 13200 := by
  apply pad (openAt (e:=13100) (Q:=report t G M T x y) r (of_decide_eq_true rfl)
    ((reportSmall ..).trans (by decide)) ?_) (by decide)
  intro Θ i w'
  rw [renReport]
  exact getEnds (E.map i) (carryGraph i h) (z:=0)
    (w'.left (of_decide_eq_true rfl)) (w'.right (of_decide_eq_true rfl))

theorem readCovers (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0) (r : Pf Γ (entry G x y) 512) :
    Pf Γ (covers t G T x y) 13248 := by
  have p := Hit.mk (readEntry E h r) ((reportSmall ..).trans (by decide))
  exact p.right.right.pf

theorem forward (c : Pf Γ (covers t G T x y) 13248) (u : Pf Γ (.mem v x) 512) :
    Pf Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0))) 13275 := by
  have b := Hit.mk c ((depCovers ..).trans (by decide))
  have a := (b.left.atSlot v).pf
  simp only [rename,Line.rename_ex,Line.rename_and,renMember] at a
  exact ap a u

theorem backward (c : Pf Γ (covers t G T x y) 13248) (u : Pf Γ (.mem w y) 512) :
    Pf Γ (ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))) 13275 := by
  have b := Hit.mk c ((depCovers ..).trans (by decide))
  have a := (b.right.atSlot w).pf
  simp only [rename,Line.rename_ex,Line.rename_and,renMember] at a
  exact ap a u
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationInsert
section



/-! # Inserting an entry at an actual pair code -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Order.Compose (Goal done Hit)

theorem renEnds (f : Fin n → Fin m) :
    rename f (ends t G M T z x y) = ends t (f G) (f M) (f T) (f z) (f x) (f y) := by
  change rename f (andF (ordered x y z) (report t G M T x y)) = _
  rw [Line.rename_and,renReport]; rfl

/-- The converse of readEntry uses the actual Kuratowski code in M. -/
theorem insertEntry (h : Pf Γ (graph t G M T) 0) (o : Pf Γ (ordered x y z) 48)
    (m : Pf Γ (.mem z M) e) (r : Pf Γ (report t G M T x y) d) :
    Pf Γ (entry G x y) (max d e + 250) := by
  have p : Goal Γ (admits t G M T z) (max 48 d+24+12+12) := by
    unfold admits
    apply Goal.witness x
    rw [Line.rename_ex]
    apply Goal.witness y
    rw [renEnds,renEnds]
    exact (done o).leftRight (done r)
  have s := depEnds t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0
  have a : Hit Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) 26 := by
    refine ⟨graphAt h z,?_⟩
    simp only [iffF,admits,depth_ex,depth_and,depth]; omega
  have k := (done m).leftRight p
  have z' := a.right.ap (k (by simp only [admits,depth_ex,depth_and,depth]; omega))
  exact pad (Decide.Graph.entryIntro o z'.pf) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationInsert

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationLayer
section


/-! # Comparing outputs through four literal membership edges -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Line.Ground (inductionF progressiveF beforeF)
def uniqueAt (G x : Fin n) : HF.Formula n :=
  .all (.all ((entry G.succ.succ x.succ.succ 1).imp
    ((entry G.succ.succ x.succ.succ 0).imp (.eq 1 0))))

def layer : {r : Nat} → Nat → Fin r → Fin r → HF.Formula r
  | _, 0, G, x => uniqueAt G x
  | _, j+1, G, x => andF (uniqueAt G x)
      (.all ((HF.Formula.mem 0 x.succ).imp (layer j G.succ 0)))

def before (i : Nat) (G x : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 x.succ).imp (layer i G.succ 0))

def uniqueTest : HF.Formula 2 := layer 4 1 0
def uniqueAx : HF.Formula 0 := Foundation.close (inductionF uniqueTest)

theorem renLayer (i : Nat) (f : Fin n → Fin m) :
    rename f (layer i G x) = layer i (f G) (f x) := by
  induction i generalizing n m with
  | zero => rfl
  | succ j ih =>
    rw [layer,Line.rename_and,rename,rename,ih]; rfl

theorem renBefore (i : Nat) (f : Fin n → Fin m) :
    rename f (before i G x) = before i (f G) (f x) := by
  rw [before,rename,rename,renLayer]; rfl

theorem depLayer (i : Nat) (G x : Fin n) : depth (layer i G x) = 28 + 5*i := by
  induction i generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [layer,depth_and,depth,depth,depth,ih]
    have h : depth (uniqueAt G x) = 28 := rfl
    omega

theorem depBefore (i : Nat) (G x : Fin n) : depth (before i G x) = 30 + 5*i := by
  simp only [before,depth,depLayer]; omega

theorem register {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput uniqueAx :: Ω) :=
  h.consClosed (Foundation.ordinary uniqueTest (by decide)
    (by unfold uniqueTest; rw [depLayer]; decide)) le_rfl le_rfl

variable {i : Nat}

theorem descend (s : i ≤ 4) (h : Pf Γ (before i G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+2) e + 1) := by
  have k : price (before i G x) ≤ K := by rw [price,depBefore]; unfold K; omega
  have a := (h.allE v).enlarge (max_le le_rfl k) le_rfl
  rw [rename,renLayer] at a
  exact ap a m

theorem takeUnique (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (uniqueAt G x) (d+24) := by
  have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
  rw [layer] at h k
  exact h.left k

theorem dropOne (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+26) e + 1) := by
  have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
  rw [layer] at h k
  exact descend s (h.right k) m

theorem thin (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (layer i G x) (d+24+i*64) := by
  induction i generalizing n d with
  | zero => exact takeUnique s h
  | succ i ih =>
    have u := takeUnique s h
    have j := Order.added (.mem 0 x.succ) Γ
    have p := carry j h
    rw [renLayer] at p
    have b := ih (by omega) (dropOne s p (v:=0) (get (d:=0) List.mem_cons_self))
    have c : Pf Γ (before i G x) (d+60+i*64) := by
      apply b.impI.allI.enlarge _ (by omega)
      simp only [K,price,depth,depLayer]; omega
    have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
    rw [layer] at k ⊢
    exact pad (u.andI c k) (by omega)

theorem uniqueUse (h : Pf Γ (uniqueAt G x) d) (u : Pf Γ (entry G x y) e)
    (v : Pf Γ (entry G x z) e) : Pf Γ (.eq y z) (max d e+6) := by
  have r : Pf Γ ((entry G x y).imp ((entry G x z).imp (.eq y z))) (d+4) :=
    by
      have k : price (uniqueAt G x) ≤ K := by
        change 136 ≤ K
        decide
      have p := (h.allE y).enlarge (max_le le_rfl k) le_rfl
      have r : depth (uniqueAt G x) = 28 := rfl
      unfold uniqueAt at r
      rw [depth] at r
      apply (p.allE z).enlarge (max_le le_rfl ?_) le_rfl
      rw [depth] at r
      rw [price,depth,depth_rename]; unfold K; omega
  exact pad (ap (ap r u) v) (by omega)

private theorem du (G x : Fin n) : depth (uniqueAt G x) = 28 := rfl

private theorem de (G x y : Fin n) : depth (entry G x y) = 24 := rfl

def UniqueStep (Γ : List (HF.Formula n)) (G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y z, Pf Δ (before 4 (f G) x) 0 → Pf Δ (entry (f G) x y) 512 →
      Pf Δ (entry (f G) x z) 512 → Pf Δ (.eq y z) (2^204)

theorem closeUnique (h : UniqueStep Γ G) (law : Order.closed n uniqueAx ∈ Γ) :
    Pf Γ (functional G) (2^205) := by
  let A := before 4 G.succ 0
  let D := A :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let B := entry G.succ.succ.succ 2 0
  let C := entry G.succ.succ.succ 2 1
  let Q := B :: C :: R.map (rename Fin.succ)
  have i := Order.added A Γ
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R Q := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have p : Pf D (before 4 G.succ 0) 0 := get List.mem_cons_self
  have u := carry (comp j k) p
  rw [renBefore] at u
  have t : Pf Q (.eq 1 0) (2^204) := h (comp i (comp j k)) 2 1 0 u
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (uniqueAt G.succ 0) (2^204+12) := by
    unfold Q R B C at t
    apply t.impI.impI.allI.allI.enlarge _ le_rfl
    simp only [price,depth,de,K]; omega
  have b : Pf D (before 3 G.succ 0) 300 := by
    have q := Order.added (.mem (0 : Fin (n+2)) 1) D
    have r := carry q p
    rw [renBefore] at r
    have g := thin (i:=3) (by decide) (descend (by decide) r (v:=0) (get (d:=0) List.mem_cons_self))
    apply g.impI.allI.enlarge _ (by decide)
    simp only [price,depth,depLayer,K]; omega
  have v : Pf D (layer 4 G.succ 0) (2^204+36) :=
    by
      have r : price (layer 4 G.succ 0) ≤ K := by rw [price,depLayer]; unfold K; omega
      exact pad (a.andI b r) (by decide)
  have progress : Pf Γ (.all (A.imp (layer 4 G.succ 0))) (2^204+42) :=
    by
      apply v.impI.allI.enlarge _ le_rfl
      simp only [A,price,depth,depLayer,depBefore,K]; omega
  have atG := Foundation.reopenAt (p:=inductionF uniqueTest) (fun _ => G)
    (by rw [Line.Ground.depth_induction,uniqueTest,depLayer]; decide) law
  simp only [inductionF,progressiveF,beforeF,uniqueTest,rename,renLayer] at atG
  have r : Pf Γ (.all (layer 4 G.succ 0)) (2^204+43) := ap atG progress
  have k : price (.all (layer 4 G.succ 0)) ≤ K := by rw [price,depth,depLayer]; decide
  have w := takeUnique (i:=3) (by decide) (r.fresh.enlarge (max_le le_rfl k) le_rfl)
  apply w.allI.enlarge _ (by decide)
  simp only [price,depth,du,K]; omega
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationLayer
