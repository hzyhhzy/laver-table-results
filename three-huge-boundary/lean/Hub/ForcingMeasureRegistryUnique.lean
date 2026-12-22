import Hub.ForcingBearingPin
import Hub.CodeDecideChecks
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble
import Hub.ForcingGraphGapReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryUnique
section



/-! # Uniqueness for the graph components defined by a set equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open Force (get ap)

structure Equality (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ

theorem Equality.map (h : Equality Γ) (i : Force.extend f Γ Δ) : Equality Δ :=
  ⟨h.eq.map i,i _ h.ext⟩

theorem setShape (P : HF.Formula 2) (x u : Fin n) :
    binary (Orders.setF P) x u =
      .all (andF (.imp (.mem 0 x.succ) (binary P 0 u.succ))
        (.imp (binary P 0 u.succ) (.mem 0 x.succ))) := by
  simp only [binary,Orders.setF,rename,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem inclusion (sm : depth P ≤ 470)
    (hx : Pf Γ (binary (Orders.setF P) x u) h)
    (hy : Pf Γ (binary (Orders.setF P) y u) h) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) (.mem 0 y.succ)) (h+30) := by
  rw [setShape] at hx hy
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have a : Pf Δ (.mem 0 x.succ) 0 := get List.mem_cons_self
  have left := hx.fresh.enlarge (show _ ≤ K by
    simp only [price,K,depth,depth_and,binary,depth_rename]; omega) le_rfl
  have right := hy.fresh.enlarge (show _ ≤ K by
    simp only [price,K,depth,depth_and,binary,depth_rename]; omega) le_rfl
  have l := left.left (by simp only [price,K,depth,depth_and,binary,depth_rename]; omega)
  have r := right.right (by simp only [price,K,depth,depth_and,binary,depth_rename]; omega)
  have b := Force.ap (Order.extra _ r) (Force.ap (Order.extra _ l) a)
  exact b.impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem Equality.unique (E : Equality Γ) (sm : depth P ≤ 470)
    (hx : Pf Γ (binary (Orders.setF P) x u) h)
    (hy : Pf Γ (binary (Orders.setF P) y u) h) : Pf Γ (.eq x y) (h+59) := by
  have z := (inclusion sm hx hy).andI (inclusion sm hy hx) (of_decide_eq_true rfl)
  have g := (Deriv.allI (Δ:=Γ) z).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  have ext := Decide.CheckUnique.extAt (get (d:=0) E.ext) x y
  have v := Force.ap ext g
  exact Force.pad v (by omega)

theorem Equality.rewriteEntry (E : Equality Γ) (xz : Pf Γ (.eq x z) (h+59))
    (yv : Pf Γ (.eq y v) (h+59)) (xy : Pf Γ (entry e x y) 0) :
    Pf Γ (entry e z v) (h+417) := by
  let Q : HF.Formula 3 := entry 0 1 2
  have d : depth Q = 24 := rfl
  have t := E.eq.substitute Q (d.le.trans (by decide))
    (d:=h+59) (three e x y) (three e z v)
    (Fin.cases (Force.pad (E.eq.refl e) (by omega)) (Fin.cases xz (fun _ => yv)))
  have b := Force.ap t xy
  exact Force.pad b (by rw [d]; omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankTransfer
section




/-! # Functions whose graphs are among the registered tests

For a functional binary relation, the input and its image determine
the edge between the outputs. The two outputs may have been chosen
independently. Only the hypotheses about this *one* relation are used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Hub.ClassCost
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 2} {p q : HF.Formula n}

open Premise (atIndex)

open Measure.Pinned (Equality)
open SetArithmetic (three)

def univalent (P : HF.Formula 2) : HF.Formula 0 :=
  .all (.all (.all ((binary P 1 2).imp ((binary P 0 2).imp (.eq 1 0)))))

structure FunctionAt (Γ : List (HF.Formula n)) (E : Fin n) (P : HF.Formula 2) : Prop where
  eq : Order.EqEnv Γ
  sm : depth P ≤ 574
  unique : Pf Γ (rename Fin.elim0 (univalent P)) 0
  send : Pf Γ (registered E (.move P)) 0
  receive : Pf Γ (registered E (.reflect P)) 0

theorem FunctionAt.map (s : FunctionAt Γ E P) (i : Force.extend f Γ Δ) :
    FunctionAt Δ (f E) P := by
  have u := carry i s.unique
  rw [Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext fun a => a.elim0] at u
  exact ⟨s.eq.map i,s.sm,u,renLaw _ i s.send,renLaw _ i s.receive⟩

theorem FunctionAt.eqOf (s : FunctionAt Γ E P)
    (ux : Pf Γ (binary P u x) d) (vx : Pf Γ (binary P v x) h) :
    Pf Γ (.eq u v) (max d h + 8) := by
  have z : depth (univalent P) ≤ 600 := by
    have r := s.sm
    simp only [univalent,depth,binary,depth_rename]; omega
  have t := s.unique
  unfold univalent at t z
  have a := t.specialise x (capGap (z.trans (by decide)))
  have b := a.specialise u (capGap (by simp only [depth] at z ⊢; omega))
  have c := b.specialise v (capGap (by simp only [depth] at z ⊢; omega))
  simp only [rename,renBinary] at c
  have law : Pf Γ ((binary P u x).imp ((binary P v x).imp (.eq u v))) 6 := c
  exact pad (ap (ap law ux) vx) (by omega)

/-- A reflected witness for the defining formula gives access to the
actual output by uniqueness. -/
theorem FunctionAt.close (s : FunctionAt Γ E P)
    (dom : Pf Γ (image E x) d) (ux : Pf Γ (binary P u x) h) :
    Pf Γ (image E u) (max d h + 480) := by
  have r := pullOne (s.sm.trans (by decide)) s.receive dom ux
  let A := Measure.Pinned.ready P E.succ 0 x.succ
  let Θ := A :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Θ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have i : Pf Θ A 0 := get List.mem_cons_self
  have sa : depth A ≤ 600 := by
    have := s.sm
    simp only [A,Measure.Pinned.ready,binary,depth_and,depth_rename]
    have : depth (image E.succ 0) = 27 := rfl
    omega
  have m := i.left (capGap (sa.trans (by decide)))
  have w := i.right (capGap (sa.trans (by decide)))
  have uu := carry e ux
  rw [renBinary] at uu
  have v := (s.map e).eqOf w uu
  let Q : HF.Formula 2 := image 0 1
  have sub := (s.eq.map e).substitute Q (of_decide_eq_true rfl)
    (d:=max 24 h+8) (two E.succ 0) (two E.succ u.succ)
    (Fin.cases (pad ((s.eq.map e).refl _) (by omega)) (fun _ => v))
  have a : Pf Θ (rename Fin.succ (image E u)) (max 24 h+8+69+12*27+1) :=
    pad (ap sub m) (by have : depth Q = 27 := rfl; omega)
  exact pad (r.exE a (fitsGap (by rw [depth_ex]; change depth A + 3 ≤ _; omega))
    (of_decide_eq_true rfl)) (by omega)

theorem FunctionAt.arrow (s : FunctionAt Γ E P) (xy : Pf Γ (entry E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 1200 := by
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine pad (openImage (s.close dom ux) (p:=entry E u v) (h:=700)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e t ut
  have q := s.map e
  have send := applyTwo (s.sm.trans (by decide)) q.send ut
    (show Pf Δ (entry (f E) (f x) (f y)) 0 from carry e xy)
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a := carry e ux
  have b := carry e vy
  rw [renBinary] at a b
  have eq := q.eqOf (ap first a) b
  let Q : HF.Formula 3 := entry 0 1 2
  have j := q.eq.substitute Q (of_decide_eq_true rfl)
    (d:=133) (three (f E) (f u) t) (three (f E) (f u) (f v))
    (Fin.cases (pad (q.eq.refl _) (by decide)) (Fin.cases (pad (q.eq.refl _) (by decide))
      (fun _ => eq)))
  exact pad (ap j ut) (by have : depth Q = 24 := rfl; omega)

/-- The image of the second rank belongs to the domain.  Moving
membership backwards along W → R recovers the original rank in W. -/
theorem FunctionAt.ranks (s : FunctionAt Γ E P)
    (totalAt : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (memLaw : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (wr : Pf Γ (entry E W R) 0) (xy : Pf Γ (entry E x y) 0)
    (yr : Pf Γ (.mem y R) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 1200 ∧ Pf Γ (.mem u W) 1500 ∧ Pf Γ (.mem v R) 800 := by
  have j := s.arrow xy ux vy
  have source : Pf Γ (image E y) 3 :=
    ap (u:=.mem y R) (v:=image E y)
      ((totalAt.allE y).enlarge (of_decide_eq_true rfl) le_rfl) yr
  have dest := s.close source vy
  have vr : Pf Γ (.mem v R) 800 := pad (ap (u:=image E v) (v:=.mem v R)
    ((back.allE v).enlarge (of_decide_eq_true rfl) le_rfl) dest) (by decide)
  have t := applyTwo (P:=.mem 0 1) (by decide) memLaw j (pad wr (by decide))
  have impl : Pf Γ ((HF.Formula.mem v R).imp (.mem u W)) 1324 :=
    t.right (of_decide_eq_true rfl)
  exact ⟨j,pad (ap impl vr) (by decide),vr⟩

theorem FunctionAt.arrowShort (s : FunctionAt Γ E P) (xy : Pf Γ (entry E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 550 := by
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine pad (openImage (s.close dom ux) (p:=entry E u v) (h:=500)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e t ut
  have q := s.map e
  have send := applyTwo (s.sm.trans (by decide)) q.send ut
    (show Pf Δ (entry (f E) (f x) (f y)) 0 from carry e xy)
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a := carry e ux
  have b := carry e vy
  rw [renBinary] at a b
  have eq := q.eqOf (ap first a) b
  let Q : HF.Formula 3 := entry 0 1 2
  have j := q.eq.substitute Q (of_decide_eq_true rfl)
    (d:=133) (three (f E) (f u) t) (three (f E) (f u) (f v))
    (Fin.cases (pad (q.eq.refl _) (by decide)) (Fin.cases (pad (q.eq.refl _) (by decide))
      (fun _ => eq)))
  exact pad (ap j ut) (by have : depth Q = 24 := rfl; omega)

/-- Open one functional value above an edge. Its defining formula
and its arrow are hypotheses of the continuation. -/
theorem FunctionAt.openNext (s : FunctionAt Γ E P) (xy : Pf Γ (entry E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (binary P w (f y)) 0 → Pf Δ (entry (f E) (f u) w) 0 →
        Pf Δ (rename f p) h) :
    Pf Γ p (max 492 (125+h)+48) := by
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  apply openImage (s.close dom ux) sz
  intro m Ω f i w uw
  have q := s.map i
  have a : Pf Ω (entry (f E) (f x) (f y)) 0 := carry i xy
  have send := applyTwo (s.sm.trans (by decide)) q.send uw a
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have ux₂ := carry i ux
  rw [renBinary] at ux₂
  let A := binary P w (f y)
  have pa : Pf Ω A 125 := ap first ux₂
  let e := Force.addContext Ω A
  have b := body (Force.comp i e) w (get (.head _)) (Order.extra A uw)
  exact b.inlineProof pa

/-- Name both intermediate points and both functional values. -/
theorem FunctionAt.openMiddle (s : FunctionAt Γ E P) (xy : Pf Γ (threeStep E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0)
    (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z t w l, Pf Δ (entry (f E) (f x) z) 0 → Pf Δ (entry (f E) z t) 0 →
        Pf Δ (entry (f E) t (f y)) 0 → Pf Δ (binary P w z) 0 → Pf Δ (binary P l t) 0 →
        Pf Δ (entry (f E) (f u) w) 0 → Pf Δ (entry (f E) w l) 0 →
          Pf Δ (entry (f E) l (f v)) 0 → Pf Δ (rename f p) h) :
    Pf Γ p (h+1040) := by
  apply pad (openStep (p:=p) xy (h:=h+896) sz ?_) (by omega)
  intro m Δ f e z t xz zt ty
  have ux₁ := carry e ux
  rw [renBinary] at ux₁
  apply pad ((s.map e).openNext xz ux₁ (h:=h+723) (p:=rename f p)
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  intro r Ω g i w wz uw
  let j := Force.comp e i
  have b : Pf Ω (entry (g (f E)) (g z) (g t)) 0 := carry i zt
  rw [Line.rename_comp]
  apply pad ((s.map j).openNext b wz (h:=h+550) (p:=rename (g ∘ f) p)
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  intro a Ξ r o l lt wl
  let j' := Force.comp j o
  have c : Pf Ξ (entry (r (g (f E))) (r (g t)) (r (g (f y)))) 0 :=
    carry (Force.comp i o) ty
  have vy₂ := carry j' vy
  rw [renBinary] at vy₂
  let B := entry (r (g (f E))) l (r (g (f v)))
  have pb : Pf Ξ B 550 := (s.map j').arrowShort c lt vy₂
  have wz' := carry o wz
  rw [renBinary] at wz'
  let j'' := Force.comp j' (Force.addContext Ξ B)
  have ret := body j'' (r (g z)) (r (g t)) (r w) l
    (Order.extra B (carry (Force.comp i o) xz))
    (Order.extra B (carry o b)) (Order.extra B c) (Order.extra B wz')
    (Order.extra B lt) (Order.extra B (carry o uw)) (Order.extra B wl) (get (.head _))
  rw [Line.rename_comp]
  exact pad (ret.inlineProof pb) (by omega)

theorem FunctionAt.doubleRanks (s : FunctionAt Γ E P)
    (totalAt : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (memLaw : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (wr : Pf Γ (canopy E W R) 0) (xy : Pf Γ (threeStep E x y) 0)
    (yr : Pf Γ (.mem y R) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (threeStep E u v) 1200 ∧ Pf Γ (.mem u W) 1500 ∧ Pf Γ (.mem v R) 800 := by
  have j : Pf Γ (threeStep E u v) 1200 := by
    apply pad (s.openMiddle xy ux vy (h:=72) (p:=threeStep E u v) (of_decide_eq_true rfl) ?_)
      (by decide)
    intro m Δ f i z t w l xz zt ty wz lt uw wl lv
    exact introStep uw wl lv
  have source : Pf Γ (image E y) 3 :=
    ap (u:=.mem y R) (v:=image E y)
      ((totalAt.allE y).enlarge (of_decide_eq_true rfl) le_rfl) yr
  have dest := s.close source vy
  have vr : Pf Γ (.mem v R) 800 := pad (ap (u:=image E v) (v:=.mem v R)
    ((back.allE v).enlarge (of_decide_eq_true rfl) le_rfl) dest) (by decide)
  have inside : Pf (threeStep E u v :: Γ) (.mem u W) 280 :=
    stepInW (E:=E) (R:=R) (y:=v) (Order.extra _ memLaw) (get (.head _))
      (Order.extra _ wr) (Order.extra _ back)
  exact ⟨j,pad (inside.inlineProof j) (by decide),vr⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankTransfer
