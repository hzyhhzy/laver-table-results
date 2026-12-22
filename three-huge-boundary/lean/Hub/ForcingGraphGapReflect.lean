import Hub.ForcingGraphGapOne
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapReflect
section


/-! # Returning the bounded existential
Only the endpoints travel back along the graph. The witness furnished
on the right never needs an inverse image.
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
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)

def between (x z R : Fin n) :=
  andF (.mem z R) (andF (.mem x z) (atIndex dcStage z))

private theorem onPair (x z : Fin n) :
    binary (stageAbove dcStage) z x = andF (.mem x z) (atIndex dcStage z) := by
  rw [binary,stageAbove,Line.rename_and,Line.rename_comp]
  rfl

theorem bounded (x R : Fin n) : binary (boundedStage dcStage) x R =
    ex (between x.succ 0 R.succ) := by
  simp only [binary,boundedStage,stageAbove,between,atIndex,Line.rename_ex,Line.rename_and,
    rename,Line.rename_comp]
  rfl

theorem betweenDepth (x z R : Fin n) : depth (between x z R) ≤ 600 := by
  have a := stageDepth
  simp only [between,atIndex,depth_and,depth,depth_rename]
  omega

private theorem inputDepth (E z x : Fin n) :
    depth (Measure.Pinned.ready (stageAbove dcStage) E z x) ≤ 620 := by
  have sz := stageDepth
  have k : depth (image E z) = 27 := rfl
  simp only [Measure.Pinned.ready,k,onPair,depth_and,atIndex,depth_rename,depth]
  omega

private theorem enter (s : Area Γ E W R l)
    (hx : Pf Γ (Measure.Pinned.ready (stageAbove dcStage) E z x) 0) :
    Pf Γ (ex (between x.succ 0 R.succ)) 90 := by
  have sz := inputDepth E z x
  rw [Measure.Pinned.ready,onPair] at sz hx
  have a := s.back (hx.left (capGap (sz.trans (by decide))))
  have b := hx.right (capGap (sz.trans (by decide)))
  have t : Pf Γ (between x z R) (max (0+24+3) (0+24)+24) :=
    a.andI b (capGap ((betweenDepth ..).trans (by decide)))
  apply pad (d:=max (0+24+3) (0+24)+24+12) _ (by decide)
  refine Deriv.exI z ?_ (capGap ?_)
  · simp only [between,Line.rename_and,renIndex,rename]
    exact t
  · rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)

private theorem bind (s : Area Γ E W R l)
    (w : Pf Γ (ex (Measure.Pinned.ready (stageAbove dcStage) E.succ 0 x.succ)) d) :
    Pf Γ (binary (boundedStage dcStage) x R) (d+150) := by
  let F := Measure.Pinned.ready (stageAbove dcStage) E.succ 0 x.succ
  let Ω := F :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ω := fun _ h => .tail _ (List.mem_map_of_mem h)
  have v := enter (x:=x.succ) (z:=0) (s.map i) (get (.head _))
  have b : Pf Ω (rename Fin.succ (binary (boundedStage dcStage) x R)) 90 := by
    rw [renBinary,bounded]
    exact v
  apply pad (w.exE b ?_ ?_) (by omega)
  · apply fitsGap
    rw [depth_ex]
    exact (Nat.add_le_add_right (inputDepth ..) _).trans (by decide)
  · apply fitsGap
    rw [bounded,depth_ex]
    exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)

theorem Area.over (s : Area Γ E W R l)
    (dom : Pf Γ (image E x) d) (p : Pf Γ (.mem x y) h) (q : Pf Γ (atIndex dcStage y) k) :
    Pf Γ (binary (boundedStage dcStage) x R) (max (max d h) k + 230) := by
  have sz := stageDepth
  have a : Pf Γ (binary (stageAbove dcStage) y x) (max h k + 24) := by
    rw [onPair]
    exact p.andI q (capGap (by simp only [depth_and,depth,atIndex,depth_rename]; omega))
  have b := pullOne (Q:=stageAbove dcStage)
    (by simp only [stageAbove,depth_and,depth,depth_rename];omega) s.reflect dom a
  exact pad (bind s b) (by omega)

theorem pushBetween {T : Fin n} (sub : Pf Γ (incCut R T) 0)
    (v : Pf Γ (binary (boundedStage dcStage) y R) k) :
    Pf Γ (binary (boundedStage dcStage) y T) (max k 80+48) := by
  rw [bounded] at v
  let F := between y.succ 0 R.succ
  let Ω := F :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ω := fun _ h => .tail _ (List.mem_map_of_mem h)
  have a : Pf Ω F 0 := get (.head _)
  have g : Pf Ω (incCut R.succ T.succ) 0 := carry i sub
  have h : Pf Ω ((HF.Formula.mem 0 R.succ).imp (.mem 0 T.succ)) 2 :=
    (g.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have sm := capGap ((betweenDepth y.succ 0 R.succ).trans (by decide))
  have u : Pf Ω (between y.succ 0 T.succ) 49 := (ap h (a.left sm)).andI (a.right sm)
    (capGap ((betweenDepth ..).trans (by decide)))
  have body : Pf Ω (rename Fin.succ (binary (boundedStage dcStage) y T)) 80 := by
    rw [renBinary,bounded]
    refine pad (d:=49+12) (Deriv.exI (p:=between y.succ.succ 0 T.succ.succ) 0 ?_ (capGap ?_)) (by decide)
    · simp only [between,Line.rename_and,renIndex,rename]
      exact u
    · rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)
  exact v.exE body (fitsGap (by rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)))
    (fitsGap (by rw [bounded,depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)))

theorem Area.backAcross (s : Area Γ E W R l)
    (xy : Pf Γ (entry E x y) d) (v : Pf Γ (binary (boundedStage dcStage) y R) k) :
    Pf Γ (ex (between x.succ 0 W.succ)) (max d k + 216) := by
  rw [← bounded]
  have a := stageDepth
  have sz : depth (boundedStage dcStage) ≤ 600 := by
    simp only [boundedStage,depth_ex,stageAbove,depth_and,depth,depth_rename]
    omega
  apply pad (openCanopy (p:=binary (boundedStage dcStage) x W) (h:=max d k+142)
    s.left (by rw [binary,depth_rename]; omega) ?_) (by omega)
  intro m Δ f i z wz inc
  rw [renBinary]
  have test := (s.map i).pass
  have transfer := applyTwo sz test
    (show Pf Δ (entry (f E) (f x) (f y)) d from carry i xy) (pad wz (Nat.zero_le _))
  have j := transfer.right (capGap (by simp only [binary,depth_and,depth,depth_rename]; omega))
  have l := carry i v
  rw [renBinary] at l
  exact pad (ap j (pushBetween inc l)) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapReflect

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNext
section


/-! # Repeated use of the same stage reflection
A reflected stage arrives with its position in W and hence with an
image. This is enough to feed the very same construction again.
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
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)

structure Fixed (Γ : List (HF.Formula n)) (E W R l t : Fin n) : Prop extends Area Γ E W R l where
  arrow : Pf Γ (entry E l t) 0
  atL : Pf Γ (atIndex dcStage l) 192

variable {t : Fin n}

theorem Fixed.map (s : Fixed Γ E W R l t) (i : Force.extend f Γ Δ) :
    Fixed Δ (f E) (f W) (f R) (f l) (f t) := by
  have t := carry i s.atL
  rw [renIndex] at t
  exact ⟨s.toArea.map i,carry i s.arrow,t⟩

/-- One whole reflected existential. -/
theorem Fixed.next (s : Fixed Γ E W R l t) (xy : Pf Γ (entry E x y) 0)
    (xw : Pf Γ (.mem x W) 210) (px : Pf Γ (atIndex dcStage x) 128)
    (inside : Pf Γ (image E y) 3) :
    Pf Γ (ex (between x.succ 0 W.succ)) 810 := by
  have pt := applyOne (stageDepth.trans (by decide)) s.send s.arrow s.atL
  have yt := s.moveMem xy s.arrow (s.below xw px)
  have high := s.over inside yt pt
  exact pad (s.backAcross xy high) (by decide)

theorem openImage (a : Pf Γ (image E x) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (entry (f E) (f x) y) 0 → Pf Δ (rename f p) h) :
    Pf Γ p (max d h+48) := by
  apply a.exE _ (of_decide_eq_true rfl) (fitsGap (sz.trans (by decide)))
  exact body (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i)) 0 (get (.head _))

theorem openStage (a : Pf Γ (ex (between x.succ 0 W.succ)) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f W)) 128 → Pf Δ (.mem (f x) z) 128 →
      Pf Δ (atIndex dcStage z) 128 → Pf Δ (rename f p) h) :
    Pf Γ p (max d h+48) := by
  let q := between x.succ 0 W.succ
  let Ω := q :: Γ.map (rename Fin.succ)
  have v : Pf Ω q 0 := get (.head _)
  have small : depth q ≤ 600 := betweenDepth ..
  apply a.exE _ (fitsGap (by rw [depth_ex]; change depth q + 3 ≤ _; omega))
    (fitsGap (sz.trans (by decide)))
  unfold q between at v small
  have cost := capGap (small.trans (by decide))
  have next := v.right cost
  rw [depth_and] at small
  exact body (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i)) 0
    (pad (v.left cost) (by decide)) (pad (next.left (capGap (by omega))) (by decide))
    (pad (next.right (capGap (by omega))) (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack
section




/-! # Seven existential introductions in the pure set derivation -/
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
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)
open private Prepared.Part Prepared.both Prepared.one
  from Hub.CodeRowTheory
open private ForcedFinish.Link.bridgeBodyFit ForcedFinish.Link.bridgeFit
  from Hub.CodeSearchSite
open private fieldsDepth from Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet

def fixedOn (E L : Fin n) := HF.Formula.all (.imp (.mem 0 L.succ) (entry E.succ 0 0))

structure BaseRows (Γ : List (HF.Formula n)) (E W R κ l L : Fin n) : Prop extends Area Γ E W R l where
  start : Pf Γ (.mem κ W) 0
  old : Pf Γ (.mem l R) 0
  sendK : Pf Γ (threeStep E κ l) 0
  stageK : Pf Γ (atIndex dcStage κ) 0
  levelK : Pf Γ (binary levelFormula L κ) 0
  fixed : Pf Γ (fixedOn E L) 0
  large : Pf Γ (atIndex Premise.aboveOmega κ) 0

theorem BaseRows.map (s : BaseRows Γ E W R κ l L) (i : Force.extend f Γ Δ) :
    BaseRows Δ (f E) (f W) (f R) (f κ) (f l) (f L) := by
  have k := carry i s.stageK
  have l := carry i s.levelK
  have a := carry i s.large
  rw [renIndex] at k a
  rw [renBinary] at l
  exact ⟨s.toArea.map i,carry i s.start,carry i s.old,carry i s.sendK,k,l,carry i s.fixed,a⟩

def Goal (E : Fin n) := atIndex (heights dcStage) E

theorem goalDepth (E : Fin n) : depth (Goal E) ≤ 750 := by
  rw [Goal,atIndex,depth_rename]
  exact (heightsDepth stageDepth).trans (by decide)

theorem renGoal (f : Fin n → Fin m) (E : Fin n) :
    rename f (Goal E) = Goal (f E) := renIndex ..

variable {a b : Fin n}

private def matrix (E κ u l a v b L : Fin n) : Fin 8 → Fin n :=
  Fin.cases E (Fin.cases κ (Fin.cases u (Fin.cases l
    (Fin.cases a (Fin.cases v (Fin.cases b (fun _ => L)))))))

private def words (E κ u l a v b L : Fin n) : Fin 8 → Fin n :=
  Fin.cases κ (Fin.cases u (Fin.cases l (Fin.cases a
    (Fin.cases v (Fin.cases b (Fin.cases L (fun _ => E)))))))

private theorem rotateBack (E κ u l a v b L : Fin n) :
    words E κ u l a v b L ∘ rotate = matrix E κ u l a v b L := by
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

/-- The three hidden slots, in de Bruijn order, are Z', Z and λ.
The two extra pin steps will use Z and its image Z'. -/
private theorem bridgeSize : depth Premise.bridgeBody ≤ 610 :=
  ForcedFinish.Link.bridgeBodyFit.trans (by decide)

private theorem bridgeLoose : depth Premise.bridge ≤ 640 :=
  ForcedFinish.Link.bridgeFit.trans (by decide)

private theorem makeBridge {σ : Fin 8 → Fin n} {j t : Fin n}
    (kj : Pf Γ (entry (σ 0) (σ 1) j) 0) (jt : Pf Γ (entry (σ 0) j t) 0)
    (tl : Pf Γ (entry (σ 0) t (σ 3)) 0)
    (zy : Pf Γ (entry (σ 0) z y) 0) (yw : Pf Γ (entry (σ 0) y w) 0)
    (sj : Pf Γ (atIndex dcStage j) 64)
    (sz : Pf Γ (atIndex dcStage z) 128) (sy : Pf Γ (atIndex dcStage y) 192)
    (st : Pf Γ (atIndex dcStage t) 128) (sw : Pf Γ (atIndex dcStage w) 256)
    (kz : Pf Γ (.mem (σ 1) z) 128) (zj : Pf Γ (.mem z j) 128)
    (jy : Pf Γ (.mem j y) 129) (yt : Pf Γ (.mem y t) 129)
    (tw : Pf Γ (.mem t w) 130) (wl : Pf Γ (.mem w (σ 3)) 130)
    (tu : Pf Γ (.mem t (σ 2)) 256) :
    Pf Γ (rename σ Premise.bridge) 460 := by
  let f : Fin 13 → Fin n := Fin.cases w (Fin.cases t (Fin.cases y (Fin.cases z (Fin.cases j σ))))
  have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 256) :=
    Prepared.one (pad h b)
  have rows : Prepared.Part Γ (rename f Premise.bridgeBody) 256 144 := by
    simp only [Premise.bridgeBody,Line.rename_and,renIndex]
    exact Prepared.both
      (Prepared.both (Prepared.both (piece sj (by decide)) (piece sz (by decide)))
        (Prepared.both (piece sy (by decide))
          (Prepared.both (piece st (by decide)) (Prepared.one sw)))) <|
      Prepared.both
        (Prepared.both (Prepared.both (piece kz (by decide)) (piece zj (by decide))) <|
           Prepared.both (Prepared.both (piece jy (by decide)) (piece yt (by decide))) <|
             Prepared.both (piece tw (by decide))
               (Prepared.both (piece wl (by decide)) (Prepared.one tu)))
        (Prepared.both (Prepared.both (piece kj (by decide))
           (Prepared.both (piece jt (by decide)) (piece tl (by decide))))
           (Prepared.both (piece zy (by decide)) (piece yw (by decide))))
  have h := rows (capGap (by rw [depth_rename]; exact bridgeSize.trans (by decide)))
  have q := Prepared.closeBlock (r:=8) (m:=5) (u:=Premise.bridgeBody)
    (f:=f) h (capGap (show depth Premise.bridge ≤ 1000 from bridgeLoose.trans (by decide)))
  have a : f ∘ Prepared.shiftSlots 8 5 = σ := by funext x; rfl
  rw [a] at q
  exact q

private theorem advance (s : BaseRows Γ E W R κ l L)
    (xy : Pf Γ (entry E x y) 0) (uv : Pf Γ (entry E u v) 0)
    (h : Pf Γ (.mem x u) d) (large : 124 ≤ d) : Pf Γ (.mem y v) (d+1) := by
  have t := applyTwo (P:=.mem 0 1) (by decide) s.relate xy uv
  have z : Pf Γ ((HF.Formula.mem x u).imp (.mem y v)) 124 :=
    t.left (of_decide_eq_true rfl)
  exact pad (ap z h) (by omega)

private theorem domainBelow (s : BaseRows Γ E W R κ l L)
    (jl : Pf Γ (entry E x y) 0) (zx : Pf Γ (.mem z x) d) (size : 7 ≤ d) :
    Pf Γ (image E z) (d+1) := by
  have a := s.lower
  rw [atIndex,Premise.downward] at a
  have b := a.specialise x (of_decide_eq_true rfl)
  have c := b.specialise y (of_decide_eq_true rfl)
  have t : Pf Γ ((entry E x y).imp (.all (.imp (.mem 0 x.succ) (image E.succ 0)))) 4 := c
  have k : Pf Γ ((HF.Formula.mem z x).imp (image E z)) 7 :=
    ((ap t jl).allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k zx) (by omega)

private theorem beforeMiddle {t : Fin n} (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jt : Pf Γ (entry E x t) 0) (tl : Pf Γ (entry E t l) 0)
    (tu : Pf Γ (.mem t u) 256) (ul : Pf Γ (.mem u l) 512)
    (su : Pf Γ (atIndex dcStage u) 128) :
    Pf Γ (ex (between κ.succ 0 x.succ)) 600 := by
  have p : Pf Γ (between t u l) 536 := by
    unfold between
    have d := stageDepth
    exact ul.andI (tu.andI su (capGap (by simp only [depth_and,depth,atIndex,depth_rename]; omega)))
      (capGap ((betweenDepth ..).trans (by decide)))
  have witness : Pf Γ (binary (boundedStage dcStage) t l) 548 := by
    rw [bounded]
    refine Deriv.exI u ?_ (capGap ?_)
    · simp only [between,Line.rename_and,renIndex,rename]
      exact p
    · rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)
  have bound : depth (boundedStage dcStage) ≤ 600 := by
    have h := stageDepth
    simp only [boundedStage,depth_ex,stageAbove,depth_and,depth,depth_rename]
    omega
  have next := applyTwo bound s.pass jt tl
  have first := next.right (capGap (by simp only [binary,depth_and,depth,depth_rename]; omega))
  have pair := applyTwo bound s.pass kj jt
  have r := pair.right (capGap (by simp only [binary,depth_and,depth,depth_rename]; omega))
  rw [← bounded]
  exact pad (ap r (ap first witness)) (by decide)

private theorem BaseRows.bridge {t : Fin n} (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jt : Pf Γ (entry E x t) 0) (tl : Pf Γ (entry E t l) 0)
    (tu : Pf Γ (.mem t u) 256) (ul : Pf Γ (.mem u l) 512)
    (su : Pf Γ (atIndex dcStage u) 128) :
    Pf Γ (rename (matrix E κ u l a v b L) Premise.bridge) 660 := by
  let p := rename (matrix E κ u l a v b L) Premise.bridge
  have short : depth p ≤ 750 := by
    unfold p
    rw [depth_rename]
    exact bridgeLoose.trans (by decide)
  apply pad (openStage (beforeMiddle s kj jt tl tu ul su) (h:=560) short ?_) (by decide)
  intro m Δ f i z zj kz sz
  have j₁ : Pf Δ (entry (f E) (f x) (f t)) 0 := carry i jt
  apply pad (openImage (domainBelow (s.map i) j₁ zj (by decide)) (h:=510) (p:=rename f p)
    (by rw [depth_rename]; exact short) ?_) (by decide)
  intro r Ω g j y zy
  let e := Force.comp i j
  have j₂ : Pf Ω (entry (g (f E)) (g (f x)) (g (f t))) 0 := carry e jt
  have t₂ : Pf Ω (entry (g (f E)) (g (f t)) (g (f l))) 0 := carry e tl
  have yt := advance (s.map e) zy j₂ (carry j zj) (by decide)
  rw [Line.rename_comp]
  apply pad (openImage (domainBelow (s.map e) t₂ yt (by decide)) (h:=460) (p:=rename (g ∘ f) p)
    (by rw [depth_rename]; exact short) ?_) (by decide)
  intro d Θ c k w yw
  let ef := Force.comp e k
  let jk := Force.comp j k
  have h := s.map ef
  have first : Pf Θ (entry (c (g (f E))) (c (g (f κ))) (c (g (f x)))) 0 := carry ef kj
  have next : Pf Θ (entry (c (g (f E))) (c (g (f x))) (c (g (f t)))) 0 := carry ef jt
  have last : Pf Θ (entry (c (g (f E))) (c (g (f t))) (c (g (f l)))) 0 := carry ef tl
  have zy' : Pf Θ (entry (c (g (f E))) (c (g z)) (c y)) 0 := carry k zy
  have sj := applyOne (stageDepth.trans (by decide)) h.send first h.stageK
  have st := applyOne (stageDepth.trans (by decide)) h.send next sj
  have sz₁ := carry jk sz
  rw [renIndex] at sz₁
  have sy := applyOne (stageDepth.trans (by decide)) h.send zy' sz₁
  have sw := applyOne (stageDepth.trans (by decide)) h.send yw sy
  have jy := advance h first zy' (carry jk kz) (by decide)
  have tw := advance h next yw jy (by decide)
  have wl := advance h yw last (carry k yt) (by decide)
  unfold p
  rw [Line.rename_comp,Line.rename_comp]
  exact makeBridge (σ:=(c ∘ g ∘ f) ∘ matrix E κ u l a v b L) first next last zy' yw sj sz₁ sy st sw
    (carry jk kz) (carry jk zj) jy (carry k yt) tw wl (carry ef tu)

theorem BaseRows.close {t : Fin n} (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jt : Pf Γ (entry E x t) 0) (tl : Pf Γ (entry E t l) 0)
    (tu : Pf Γ (.mem t u) 256)
    (stageL : Pf Γ (atIndex dcStage l) 192)
    (stageU : Pf Γ (atIndex dcStage u) 128)
    (stageA : Pf Γ (atIndex dcStage a) 256)
    (stageV : Pf Γ (atIndex dcStage v) 256)
    (stageB : Pf Γ (atIndex dcStage b) 512)
    (ku : Pf Γ (.mem κ u) 600)
    (ul : Pf Γ (.mem u l) 512)
    (la : Pf Γ (.mem l a) 512)
    (av : Pf Γ (.mem a v) 512)
    (vb : Pf Γ (.mem v b) 512)
    (uv : Pf Γ (entry E u v) 0)
    (ab : Pf Γ (entry E a b) 0) : Pf Γ (Goal E) 1000 := by
  have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 660) :=
    Prepared.one (pad h b)
  let σ := matrix E κ u l a v b L
  have bridge := s.bridge (a:=a) (v:=v) (b:=b) kj jt tl tu ul stageU
  have rows : Prepared.Part Γ (rename σ (fields dcStage)) 660 144 := by
    simp only [fields,Premise.stages,Premise.chain,Premise.arrows,Premise.fixed,Line.rename_and,stepRename,
      renIndex,Line.rename_comp,SetArithmetic.two_map]
    exact Prepared.both
      (Prepared.both (piece s.stageK (by decide)) <| Prepared.both (piece stageU (by decide)) <|
       Prepared.both (piece stageL (by decide)) <| Prepared.both (piece stageA (by decide)) <|
       Prepared.both (piece stageV (by decide)) (piece stageB (by decide))) <|
      Prepared.both (Prepared.both (piece ku (by decide)) <| Prepared.both (piece ul (by decide)) <|
       Prepared.both (piece la (by decide)) <| Prepared.both (piece av (by decide)) (piece vb (by decide))) <|
      Prepared.both (Prepared.both (Prepared.both (piece s.sendK (by decide)) (Prepared.one bridge)) <|
        Prepared.both (piece uv (by decide)) (piece ab (by decide))) <|
      Prepared.both (Prepared.both (piece s.levelK (by decide)) (piece s.fixed (by decide)))
        (piece s.large (by decide))
  have ready : Pf Γ (rename (words E κ u l a v b L) (rename rotate (fields dcStage))) 804 := by
    rw [Line.rename_comp,rotateBack]
    exact rows (capGap (by rw [depth_rename];exact (fieldsDepth stageDepth).trans (by decide)))
  have packet := Prepared.closeBlock (r:=1) (m:=7) (u:=rename rotate (fields dcStage))
    (f:=words E κ u l a v b L) ready (capGap ((heightsDepth stageDepth).trans (by decide)))
  rw [show words E κ u l a v b L ∘ Prepared.shiftSlots 1 7 = fun _ => E
        from funext (Fin.cases rfl fun i => i.elim0)] at packet
  exact pad packet (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
end
-- END Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack
