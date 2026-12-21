import Hub.CodeUnionQuotient
import Hub.CodeGroundUniversal
import Hub.CodeSetExtractInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeCut
section



/-! # Existence of arbitrary cuts from one binary intersection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

theorem regularAt (h : Pf Γ (coordinateF t) 0) : Pf Γ (regularF t) 24 := by
  have a := Hit.mk h (small (dep_coord ..))
  rw [coordinateF,Line.rename_and] at a
  exact a.left.pf

theorem ordOfReg (a : Pf Γ (regularF t) 24) : Pf Γ (ordinalFormula t) 48 := by
  have h := Hit.mk a (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.left.pf

theorem Ground.unif (k : Ground Γ) (a : Pf Γ (coordinateF t) 0) :
    Hit Γ (uniform t) (2^100+3) :=
  k.uniformAt (ordOfReg (regularAt a))

theorem Ground.intersect (k : Ground Γ) (y u : Fin n) :
    Hit Γ (ex (Compose.meet y.succ u.succ 0)) 4 := by
  have h : Hit Γ (closed n intersection) 0 :=
    ⟨get k.meet,by rw [closed,depth_rename,intersectionDepth]; decide⟩
  rw [closed,intersection,rename] at h
  have i := h.atSlot y
  rw [rename,rename] at i
  exact i.atSlot u

theorem levelExists (i : Pf Γ (inLevelF x s) 24)
    (a : Pf Γ (.mem t s) 0) : Hit Γ (ex (level t.succ 0)) 296 := by
  let P := andF (level s.succ 0) (.mem x.succ 0)
  have h : Hit Γ (ex P) 24 := ⟨i,small (dep_in ..)⟩
  have v := levelBelow h.opened.left.pf (t:=t.succ) (Force.carry (added P Γ) a)
  have d : depth (ex (level t.succ 0)) ≤ 430 := by
    have b := levelDepth t.succ 0
    rw [depth_ex]
    omega
  refine ⟨h.elim (e:=248) ?_ d,d⟩
  rw [Line.rename_ex,renLevel]
  exact done v

def belongs (w y t : Fin n) := andF (.mem w y) (inLevelF w t)

theorem renBelongs (σ : Fin n → Fin m) (w y t : Fin n) :
    rename σ (belongs w y t) = belongs (σ w) (σ y) (σ t) := by
  rw [belongs,Line.rename_and,renIn]
  rfl

theorem Hit.point (h : Hit Γ (cutF y t b) d) (w : Fin n) :
    Hit Γ (iffF (.mem w b) (belongs w y t)) (d+2) := by
  have i : Hit Γ (.all (iffF (.mem 0 b.succ) (belongs 0 y.succ t.succ))) d := h
  have j := i.atSlot w
  simp only [iffF,Line.rename_and,rename,renBelongs] at j
  exact j

theorem Hit.was (h : Hit Γ (cutF y t b) d) (i : Pf Γ (.mem w b) e) :
    Hit Γ (belongs w y t) (max (d+26) e+1) := (h.point w).left.ap i

theorem Hit.put (h : Hit Γ (cutF y t b) d) (i : Pf Γ (.mem w y) e)
    (b₀ : Pf Γ (inLevelF w t) e) : Pf Γ (.mem w b) (max (d+26) (e+24)+1) := by
  have f := (h.point w).right
  exact Force.ap f.pf (((done i).leftRight (done b₀)).raise (by omega : max e e + 24 ≤ e+24)
    f.assume.size)

private theorem fromMeet (k : Ground Γ) (a : Pf Γ (coordinateF t) 0)
    (v : Pf Γ (level t u) 0) (m : Hit Γ (meet y u b) 0) :
    Pf Γ (cutF y t b) (2^100+200) := by
  have h := m.fresh.left.start
  have j := m.fresh.right
  let p := HF.Formula.mem 0 b.succ
  let q := belongs 0 y.succ t.succ
  have u := Force.carry (added p Γ) v
  rw [renLevel] at u
  have i := inOfMem u h.right.pf
  have l := (k.unif a).push q
  rw [renUniform] at l
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have r := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [q,belongs,depth_and,depth]; omega⟩
  have w := Force.carry (added q Γ) v
  rw [renLevel] at w
  have t₀ := memOfIn l w z.right.pf
  have e := ap (extra q j.pf) (((done z.left.pf).leftRight (done t₀)) j.assume.size)
  have f := (((done h.left.pf).leftRight (done i)).imp.leftRight (done e).imp).all
  exact pad (f (small (dep_cut y t b))) (by decide)

private theorem usingLevel (k : Ground Γ) (a : Pf Γ (coordinateF t) 0)
    (v : Pf Γ (level t u) 0) (y : Fin n) :
    Goal Γ (ex (cutF y.succ t.succ 0)) (2^100+260) := by
  have i := k.intersect y u
  let P := meet y.succ u.succ 0
  have l := Force.carry (added P Γ) v
  have r := Force.carry (added P Γ) a
  rw [renLevel] at l
  rw [renCoord] at r
  have c := fromMeet (k.next P) r l i.opened
  refine i.elim (e:=2^100+212) ?_
  rw [Line.rename_ex,renCut]
  apply Goal.witness (P:=cutF y.succ.succ t.succ.succ 0) 0
  rw [renCut]
  exact done c

theorem cut (k : Ground Γ) (i : Pf Γ (inLevelF x s) 24)
    (h : Pf Γ (.mem t s) 0) (a : Pf Γ (coordinateF t) 0) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) (2^144) := by
  let P := level t.succ 0
  have j := levelExists i h
  have r := Force.carry (added P Γ) a
  rw [renCoord] at r
  have d : depth (ex (cutF y.succ t.succ 0)) ≤ 430 := by
    have b := dep_cut y.succ t.succ 0
    rw [depth_ex]
    omega
  apply pad (d:=2^100+308) _ (by decide)
  refine j.elim (e:=2^100+260) ?_ d
  rw [Line.rename_ex,renCut]
  exact usingLevel (k.next P) r j.opened.pf y.succ

theorem deriveLower (h : Inputs Ω)
    (lower : ∀ {n} {Γ : List (HF.Formula n)} {g x y s t a b : Fin n}, Ground Γ →
      Pf Γ (regularF s) 0 → Pf Γ (stepF g s x y) 0 → Pf Γ (stepF g s y y) 0 →
      Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
      Pf Γ (cutF x t a) 24 → Pf Γ (cutF y t b) 0 →
      Pf Γ (stepF g t a b) (2^180)) :
    StepComposition Ω :=
  deriveFrom h ⟨cut,lower⟩ (levelsOf (source h.levels))

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeRaw
section


/-! # Preserving the three raw support clauses under a cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open Term (rowF hasF)
variable {i j : Fin n}

def typed (w t i y a : Fin n) :=
  andF (rowF w t i y a) (andF (coordinateF t)
    (andF (.mem i t) (andF (inLevelF y t) (inLevelF a t))))

def hasType (w : Fin n) :=
  ex (ex (ex (ex (typed w.succ.succ.succ.succ 3 2 1 0))))

def allTyped (x : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) (hasType 0))

def rank (x s b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) ((inLevelF 0 s.succ).imp (inLevelF 0 b.succ)))

def ranks (x s : Fin n) :=
  ex (andF (.mem 0 s.succ) (rank x.succ s.succ 0))

def allRanks (x : Fin n) :=
  HF.Formula.all ((regularF 0).imp (ranks x.succ 0))

def idx (x s b : Fin n) :=
  HF.Formula.all (.all (.all ((hasF x.succ.succ.succ s.succ.succ.succ 2 1 0).imp
    (.mem 2 b.succ.succ.succ))))

def indices (x s : Fin n) :=
  ex (andF (.mem 0 s.succ) (idx x.succ s.succ 0))

def allIndices (x : Fin n) :=
  HF.Formula.all ((coordinateF 0).imp (indices x.succ 0))

theorem renHas (σ : Fin n → Fin m) (x s i y a : Fin n) :
    rename σ (hasF x s i y a) = hasF (σ x) (σ s) (σ i) (σ y) (σ a) := rfl

theorem renRow (σ : Fin n → Fin m) (w s i y a : Fin n) :
    rename σ (rowF w s i y a) = rowF (σ w) (σ s) (σ i) (σ y) (σ a) := rfl

theorem renRank (σ : Fin n → Fin m) (x s b : Fin n) :
    rename σ (rank x s b) = rank (σ x) (σ s) (σ b) := by
  simp only [rank,rename,renIn]
  rfl

theorem renIdx (σ : Fin n → Fin m) (x s b : Fin n) :
    rename σ (idx x s b) = idx (σ x) (σ s) (σ b) := rfl

theorem rawEq (x : Fin n) :
    raw x = andF (allTyped x) (andF (allRanks x) (allIndices x)) := by
  simp only [raw,rawF,Line.rename_and,Line.rename_ex,rename,renRow,renCoord,
    renIn,renReg,renHas]
  rfl

theorem Hit.fields (h : Hit Γ (raw x) d) :
    Hit Γ (andF (allTyped x) (andF (allRanks x) (allIndices x))) d := by
  rw [rawEq] at h
  exact h

theorem Hit.ranksAt (h : Hit Γ (raw x) d) (i : Pf Γ (regularF t) e) :
    Hit Γ (ranks x t) (max (d+50) e+1) := by
  have a := h.fields.right.left.atSlot t
  simp only [rename,renReg,ranks,Line.rename_ex,Line.rename_and,renRank] at a
  exact a.ap i

theorem Hit.typeAt (h : Hit Γ (raw x) d) (i : Pf Γ (.mem w x) e) :
    Hit Γ (hasType w) (max (d+26) e+1) := by
  have a := h.fields.left.atSlot w
  simp only [rename,hasType,typed,Line.rename_ex,Line.rename_and,renRow,renCoord,renIn] at a
  exact a.ap i

theorem Hit.shiftCut (h : Hit Γ (cutF x t a) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (cutF (σ x) (σ t) (σ a)) d := by
  have b := h.map f
  rw [renCut] at b
  exact b

theorem Hit.shiftRaw (h : Hit Γ (raw x) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (raw (σ x)) d := by
  have b := h.map f
  rw [renRaw] at b
  exact b

theorem Hit.intoHas (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (hasF a c i y w) 0) :
    Pf Γ (hasF x c i y w) 159 := by
  let P := andF (.mem 0 a.succ) (rowF 0 c.succ i.succ y.succ w.succ)
  have z := ((h.shiftCut (added P Γ)).was l.opened.left.pf).left
  have dep : depth (hasF x c i y w) ≤ 430 := of_decide_eq_true rfl
  refine l.elim (e:=111) ?_ dep
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 x.succ.succ)
    (rowF 0 c.succ.succ i.succ.succ y.succ.succ w.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z.pf).leftRight (done l.opened.right.pf)

theorem Hit.innerIdx (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (idx x s b) 24) :
    Goal Γ (idx a s b) 174 := by
  let p := hasF a.succ.succ.succ s.succ.succ.succ 2 1 0
  have f := Force.comp (Force.comp (up Γ) (up _)) (added p _)
  have i := (h.shiftCut f).intoHas (c:=s.succ.succ.succ) (i:=2) (y:=1) (w:=0)
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  exact (done ((l.fresh.fresh.fresh.under p).ap i).pf).imp.all.all.all

theorem Hit.innerRank (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (rank x s b) 24) :
    Goal Γ (rank a s b) 82 := by
  let p := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  exact (done ((l.fresh.under p).ap u.left.pf).pf).imp.all

theorem Hit.keepIdx (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (indices x s) 123) :
    Goal Γ (indices a s) 258 := by
  let P := andF (.mem 0 s.succ) (idx x.succ s.succ 0)
  have z := (h.shiftCut (added P Γ)).innerIdx l.opened.right
  refine l.elim (e:=210) ?_
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness (P:=andF (.mem 0 s.succ.succ) (idx a.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renIdx]
  exact (done l.opened.left.pf).leftRight z

theorem Hit.keepRank (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (ranks x s) 123) :
    Goal Γ (ranks a s) 171 := by
  let P := andF (.mem 0 s.succ) (rank x.succ s.succ 0)
  have z := (h.shiftCut (added P Γ)).innerRank l.opened.right
  refine l.elim (e:=118) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness (P:=andF (.mem 0 s.succ.succ) (rank a.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renRank]
  exact (done l.opened.left.pf).leftRight z

theorem rawCut (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (raw x) 72) :
    Pf Γ (raw a) 312 := by
  have r := l.fields
  let p := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have j := (r.left.fresh.under p).ap u.left.pf
  have b := (h.shiftCut (added (regularF 0) Γ)).keepRank r.right.left.fresh.start
  have c := (h.shiftCut (added (coordinateF 0) Γ)).keepIdx r.right.right.fresh.start
  have i := (done j.pf).imp.all.leftRight (b.imp.all.leftRight c.imp.all)
  have k := small (depthRaw a)
  rw [rawEq] at k ⊢
  exact i k

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeRaw

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeMono
section


/-! # Monotonicity of computed levels -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

variable {l f : Nat}

theorem fromLower (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (lev : Hit Γ (ex (level t.succ 0)) e) (x : Pf Γ (lowerBound w t) f) :
    Pf Γ (inLevelF w t) (max (max (max d e) f) (2^100)+256) := by
  let P := level t.succ 0
  have h := (k.uniformAt o).push P
  rw [renUniform] at h
  have a := Force.carry (added P Γ) x
  rw [renLower] at a
  have q := lev.opened.pf
  have b := ((h.values q).character w.succ).right.ap a
  have i := inOfMem q b.pf
  apply pad (d:=max e (max (max d f) (2^100)+208)+48) _ (by omega)
  refine lev.elim (e:=max (max d f) (2^100)+208) ?_ (small (dep_in w t))
  rw [renIn]
  exact (done i).raise (by omega)

theorem liftBound (o : Pf Γ (ordinalFormula t) d) (i : Pf Γ (.mem c t) l)
    (x : Pf Γ (lowerBound w c) f) :
    Pf Γ (lowerBound w t) (max (max d l) f+150) := by
  let P := andF (.mem 0 c.succ) (bounded w.succ 0)
  have k := Force.carry (added P Γ) o
  rw [renOrd] at k
  have z := Hit.mk x (small (lowerDepth ..))
  have a := trans k (t:=c.succ) (Force.carry (added P Γ) i) z.opened.left.pf
  have b := lowerOfBound a z.opened.right.pf
  apply pad (d:=max f (max d l+102)+48) _ (by omega)
  refine z.elim (e:=max d l+102) ?_ (small (lowerDepth w t))
  rw [renLower]
  exact (done b).raise (by omega)

theorem mono (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (lev : Hit Γ (ex (level t.succ 0)) e) (i : Pf Γ (.mem c t) l)
    (x : Pf Γ (inLevelF w c) f) :
    Pf Γ (inLevelF w t) (max (max (max d e) (max l f)) (2^100)+1024) := by
  have h := k.uniformAt (ordinalDown o i)
  exact pad (fromLower k o lev (liftBound o i (lowerOfIn h x))) (by omega)

theorem Hit.shiftExists (h : Hit Γ (ex (level t.succ 0)) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (ex (level (σ t).succ 0)) d := by
  have k := h.map f
  rw [Line.rename_ex,renLevel] at k
  exact k

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeMono

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeSlice
section



/-! # Level bounds for cuts and reuse of a smaller trigger -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

structure Scope (Γ : List (HF.Formula n)) (t : Fin n) : Prop extends Ground Γ where
  coord : Pf Γ (coordinateF t) 0
  lev : Hit Γ (ex (level t.succ 0)) 296

theorem Scope.map (h : Scope Γ t) (f : Force.extend σ Γ Δ) :
    Scope Δ (σ t) := by
  have k := Force.carry f h.coord
  rw [renCoord] at k
  exact ⟨h.toGround.map f,k,h.lev.shiftExists f⟩

theorem Scope.ord (h : Scope Γ t) : Pf Γ (ordinalFormula t) 48 :=
  ordOfReg (regularAt h.coord)

structure Slice (Γ : List (HF.Formula n)) (x t a : Fin n) : Prop extends Scope Γ t where
  raw : Hit Γ (Compose.raw x) 72
  cut : Hit Γ (cutF x t a) 24

theorem Slice.map (h : Slice Γ x t a) (f : Force.extend σ Γ Δ) :
    Slice Δ (σ x) (σ t) (σ a) :=
  ⟨h.toScope.map f,h.raw.shiftRaw f,h.cut.shiftCut f⟩

theorem Slice.bound (h : Slice Γ x t a) (i : Hit Γ (rank x t b) 24) :
    Pf Γ (bounded a b) 83 := by
  let p := HF.Formula.mem 0 a.succ
  have u := (h.cut.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have f := ((i.fresh.under p).ap u.left.pf).ap u.right.pf
  exact (done f.pf).imp.all (small (boundedDepth ..))

theorem Slice.lower (h : Slice Γ x t a) : Pf Γ (lowerBound a t) 171 := by
  let P := andF (.mem 0 t.succ) (rank x.succ t.succ 0)
  have l := h.raw.ranksAt (regularAt h.coord)
  have z := (h.map (added P Γ)).bound l.opened.right
  have m := lowerOfBound l.opened.left.pf z
  refine l.elim (e:=119) ?_ (small (lowerDepth a t))
  rw [renLower]
  exact done m

theorem Slice.inside (h : Slice Γ x t a) : Pf Γ (inLevelF a t) (2^100+256) :=
  fromLower h.toGround h.ord h.lev h.lower

structure Smaller (Γ : List (HF.Formula n)) (x t a c : Fin n) : Prop extends Slice Γ x t a where
  mem : Pf Γ (.mem c t) 0

theorem Smaller.map (h : Smaller Γ x t a c) (f : Force.extend σ Γ Δ) :
    Smaller Δ (σ x) (σ t) (σ a) (σ c) :=
  ⟨h.toSlice.map f,Force.carry f h.mem⟩

theorem Smaller.liftCut (h : Smaller Γ x t a c) (i : Hit Γ (cutF a c b) 24) :
    Pf Γ (cutF x c b) (2^100+1200) := by
  let p := HF.Formula.mem 0 b.succ
  let q := belongs 0 x.succ c.succ
  have j := i.fresh.left.start
  have r := (h.cut.shiftCut (added p Γ)).was j.left.pf
  have u := (done r.left.pf).leftRight (done j.right.pf)
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have e := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [q,belongs,depth_and,depth]; omega⟩
  have s := h.map (added q Γ)
  have w := mono s.toGround s.ord s.lev s.mem z.right.pf
  have l := s.cut.put (pad z.left.pf (by decide : 24 ≤ 2^100+1024)) w
  have k := i.shiftCut (added q Γ)
  have d := k.put l (pad z.right.pf (by decide : 24 ≤ 2^100+1049))
  exact pad ((u.imp.leftRight (done d).imp).all (small (dep_cut x c b))) (by decide)

theorem Smaller.trigger (h : Smaller Γ x t a c) (i : Pf Γ (test g a c r) 0) :
    Pf Γ (test g x c r) (2^100+1284) := by
  let P := andF (cutF a.succ c.succ 0) (tripleF g.succ c.succ r.succ 0)
  have z := Hit.mk i (small (depthTest ..))
  have w := (h.map (added P Γ)).liftCut z.opened.left
  refine z.elim (e:=2^100+1236) ?_ (small (depthTest g x c r))
  rw [renTest]
  apply Goal.witness (P:=andF (cutF x.succ.succ c.succ.succ 0)
    (tripleF g.succ.succ c.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact (done w).leftRight (done z.opened.right.pf)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeSlice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowIndex
section


/-! # The coordinate of a coded row is unique -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open Term (rowF)
variable {i j : Fin n}

/- Compare the outer pairs first. Their first components are equal, so the
   second inner pair law can be read at the first inner code as well. -/
private theorem firstOf (k : EqEnv Γ) (h : Pf Γ (ordered x y w) d)
    (l : Pf Γ (ordered u v w) e) : Pf Γ (.eq x u) (max (max 500 d) e + 2) := by
  have a := ((k.push (ordered u v w)).push (ordered x y w)).injective
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=w) List.mem_cons_self (.tail _ List.mem_cons_self)
  have t : Pf Γ ((ordered u v w).imp ((ordered x y w).imp (.eq x u))) 500 :=
    a.1.impI.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (ap t l) h) (by omega)

private theorem moveCode (k : EqEnv Γ) (h : Pf Γ (ordered x y u) 24)
    (i : Pf Γ (.eq u w) 502) : Pf Γ (ordered x y w) 2000 := by
  have r : ∀ j, Pf Γ (.eq (three x y u j) (three x y w j)) 502 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))
    · exact pad (k.refl x) (by decide)
    · exact pad (k.refl y) (by decide)
    · exact i
  have a := k.substitute (ordered (0 : Fin 3) 1 2) (by decide)
    (three x y u) (three x y w) r
  exact pad (ap a h) (by decide)

private theorem compareRows (k : EqEnv Γ)
    (h : Pf Γ (ordered c i x) 24) (p : Pf Γ (ordered x y w) 48)
    (l : Pf Γ (ordered t j u) 24) (q : Pf Γ (ordered u v w) 48) :
    Pf Γ (.eq c t) 2002 :=
  firstOf k h (moveCode k l (firstOf k q p))

private theorem readRow (h : Hit Γ (rowF w c i y a) 24)
    (size : depth p ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l r : Fin m, Pf Δ (ordered (f c) (f i) l) 24 → Pf Δ (ordered l r (f w)) 48 →
        Pf Δ (rename f p) d) : Pf Γ p (d+120) := by
  let P := andF (ordered c.succ.succ i.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))
  have u : Hit Γ (ex (ex P)) 24 := h
  have i := Force.comp (added (ex P) Γ) (added P _)
  have v := u.opened.opened
  have x := use i 1 0 v.left.pf v.right.right.pf
  rw [← Line.rename_comp] at x
  exact pad (u.elim (p:=p) (u.opened.elim (p:=rename Fin.succ p) (done x))
    size) (by omega)

theorem rowIndex (k : EqEnv Γ) (h : Hit Γ (rowF w c i y a) 24)
    (l : Hit Γ (rowF w t j z b) 24) : Pf Γ (.eq c t) (2^80) := by
  apply pad (d:=2242) _ (by decide)
  apply readRow (d:=2122) h (of_decide_eq_true rfl)
  intro m Δ f ext L R A B
  have s : Hit Δ (rowF (f w) (f t) (f j) (f z) (f b)) 24 := l.map ext
  apply readRow (d:=2002) s (of_decide_eq_true rfl)
  intro m' Δ' g ext' L' R' A' B'
  exact compareRows ((k.map ext).map ext') (x:=g L) (y:=g R) (w:=g (f w))
    (c:=g (f c)) (i:=g (f i)) (Force.carry ext' A) (Force.carry ext' B) A' B'

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowIndex

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped
section



/-! # The firing row survives restriction to a later coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open Term (rowF hasF)
variable {i j : Fin n}

/-- The finite rank increase for an existing row of pairs. -/
def RowRank : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {t c w j y a : Fin n}, Ground Γ →
    Pf Γ (coordinateF t) 0 → Hit Γ (ex (level t.succ 0)) 296 →
    Pf Γ (.mem c t) 0 → Hit Γ (rowF w c j y a) 0 → Pf Γ (.mem j c) 0 →
    Pf Γ (inLevelF y c) 0 → Pf Γ (inLevelF a c) 0 →
    Pf Γ (inLevelF w t) (2^148)

private theorem rankAt (k : Scope Γ t) (rr : RowRank)
    (h : Hit Γ (typed w c j y a) 0) (m : Pf Γ (.mem c t) (2^80+11)) :
    Pf Γ (inLevelF w t) (2^148+15) := by
  let A := HF.Formula.mem c t
  let B := rowF w c j y a
  let C := HF.Formula.mem j c
  let D := inLevelF y c
  let E := inLevelF a c
  have f := ((((k.toGround.push A).push B).push C).push D).push E
  have r := extra E (extra D (extra C (extra B (extra A k.coord))))
  have l := ((((k.lev.under A).under B).under C).under D).under E
  have q := rr (w:=w) (c:=c) (j:=j) (y:=y) (a:=a) f r l
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),h.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (done q).imp.imp.imp.imp.imp
  have b := h.right.right

  have x := dep_in y c
  have s := dep_in a c
  have i := dep_in w t
  have u : depth B ≤ 64 := of_decide_eq_true rfl
  have v : depth E ≤ 60 := s
  have t₀ : depth D ≤ 60 := x
  have j := z (by simp only [A,C,depth]; omega)
  exact ap (ap (ap (ap (ap j m) h.left.pf) b.left.pf) b.right.left.pf) b.right.right.pf

private theorem readType (h : Hit Γ (hasType w) 99)
    (size : depth p ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c j y a : Fin m, Hit Δ (typed (f w) c j y a) 0 → Pf Δ (rename f p) d) :
    Pf Γ p (d+291) := by
  let P := typed w.succ.succ.succ.succ 3 2 1 0
  have i := Force.comp (Force.comp (Force.comp (added (ex (ex (ex P))) Γ)
    (added (ex (ex P)) _)) (added (ex P) _)) (added P _)
  have x := use i 3 2 1 0 h.opened.opened.opened.opened
  rw [← Line.rename_comp,← Line.rename_comp,← Line.rename_comp] at x
  have r := h.elim (p:=p) (h.opened.elim (p:=rename Fin.succ p)
    (h.opened.opened.elim (p:=rename Fin.succ (rename Fin.succ p))
      (h.opened.opened.opened.elim
        (p:=rename Fin.succ (rename Fin.succ (rename Fin.succ p))) (done x)))) size
  exact pad r (by omega)

theorem Smaller.returnRow (k : Smaller Γ x t a c) (rr : RowRank)
    (h : Hit Γ (rowF w c j y b) 24) (i : Pf Γ (.mem w x) 24) :
    Pf Γ (inLevelF w t) (2^148+306) := by
  apply readType (d:=2^148+15) (k.raw.typeAt i) (small (dep_in w t))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have s := rowIndex (c:=f c) (i:=f j) (y:=f y) (a:=f b) r.equality (h.map ext) typed.left
  have z := ap (r.equality.mem s (r.equality.refl (f t))) r.mem
  rw [renIn]
  exact rankAt r.toScope rr typed z

theorem Smaller.returnHas (k : Smaller Γ x t a c) (rr : RowRank)
    (i : Hit Γ (hasF x c j y b) 24) :
    Pf Γ (hasF a c j y b) (2^148+415) := by
  let P := andF (.mem 0 x.succ) (rowF 0 c.succ j.succ y.succ b.succ)
  have r := k.map (added P Γ)
  have t₀ := r.returnRow rr i.opened.right i.opened.left.pf
  have z := r.cut.put (pad i.opened.left.pf (by decide : 24 ≤ 2^148+306)) t₀
  refine i.elim (p:=hasF a c j y b) (e:=2^148+367) ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 a.succ.succ)
    (rowF 0 c.succ.succ j.succ.succ y.succ.succ b.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z).leftRight (done i.opened.right.pf)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeFire
section


/-! # Transferring the firing and consistency clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open Term (rowF hasF)
open private renameId from Hub.CodeSetBlock
variable {i j : Fin n}
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
open GraphKit.Orders (dep_fire)
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF

theorem renFire (σ : Fin n → Fin m) (g x s r i y : Fin n) :
    rename σ (fires g x s r i y) =
      fires (σ g) (σ x) (σ s) (σ r) (σ i) (σ y) := rfl

private theorem moveFire (h : Pf Γ (fires g x s r i y) d)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a : Fin m, Hit Δ (hasF (f x) (f s) (f i) (f y) a) 24 →
        Pf Δ (hasF (f u) (f s) (f i) (f y) a) e) :
    Pf Γ (fires g u s r i y) (max d e+108) := by
  let P := andF (hasF x.succ s.succ i.succ y.succ 0) (tripleF g.succ s.succ r.succ 0)
  have a := Hit.mk h (small (dep_fire ..))
  have b := use (added P Γ) 0 a.opened.left
  apply pad (d:=max d (max e 24+36)+48) _ (by omega)
  refine a.elim (e:=max e 24+36) ?_ (small (dep_fire g u s r i y))
  rw [renFire]
  apply Goal.witness (P:=andF (hasF u.succ.succ s.succ.succ i.succ.succ y.succ.succ 0)
    (tripleF g.succ.succ s.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renHas,renTriple]
  exact (done b).leftRight (done a.opened.right.pf)

theorem includedFire (h : Hit Γ (cutF x t a) 24) (i : Pf Γ (fires g a c r j y) 0) :
    Pf Γ (fires g x c r j y) 270 := by
  apply moveFire (e:=162) i
  intro m Δ f ext b k
  let P := hasF (f a) (f c) (f j) (f y) b
  have z := ((h.shiftCut ext).under P).intoHas (c:=f c) (i:=f j) (y:=f y) (w:=b)
    ⟨get List.mem_cons_self,k.size⟩
  have d : depth P ≤ 60 := of_decide_eq_true rfl
  have v : depth (hasF (f x) (f c) (f j) (f y) b) ≤ 60 := of_decide_eq_true rfl
  exact ap ((done z).imp (by rw [depth]; omega)) k.pf

theorem Smaller.back (k : Smaller Γ x t a c) (rr : RowRank)
    (h : Pf Γ (fires g x c r i y) d) :
    Pf Γ (fires g a c r i y) (max d (2^148+415)+108) := by
  apply moveFire (e:=2^148+415) h
  intro m Δ f ext b h
  exact (k.map ext).returnHas rr h

private def unique (g x c r i y : Fin n) :=
  (fires g x c r i y).imp (.all ((fires g.succ x.succ c.succ r.succ i.succ 0).imp
    (.eq y.succ 0)))

private theorem one (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (unique g x c r i y) d) :
    Goal Γ (unique g a c r i y) (max d 270+14) := by
  let P := fires g a c r i y
  let Q := fires g.succ a.succ c.succ r.succ i.succ 0
  have v := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=y)
    (h.under P) (get List.mem_cons_self)
  have u := includedFire (g:=g.succ) (c:=c.succ) (r:=r.succ) (j:=i.succ) (y:=0)
    ((h.under P).shiftCut (added Q _)) (get List.mem_cons_self)
  have k := ((((l.under P).ap v).fresh.under Q).ap u)
  exact (done k.pf).imp.all.imp.raise (by omega)

private theorem includeAt (h : Smaller Γ x t a c) (b₀ : Hit Γ (cutF y t b) 24)
    (rr : RowRank)
    (l : Hit Γ ((fires g y c r i z).imp (fires g x c r i z)) (2^100+1500)) :
    Goal Γ ((fires g b c r i z).imp (fires g a c r i z)) (2^148+525) := by
  let P := fires g b c r i z
  have j := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=z)
    (b₀.under P) (get List.mem_cons_self)
  have e := (l.under P).ap j
  have f : Force.extend id Γ (P :: Γ) := by
    intro p i
    rw [renameId]
    exact .tail _ i
  exact (done ((h.map f).back rr e.pf)).imp

theorem Smaller.consistency (h : Smaller Γ x t a c) (b₀ : Hit Γ (cutF y t b) 24)
    (rr : RowRank) (l : Pf Γ (consistentF g x y c r) (2^100+1472)) :
    Pf Γ (consistentF g a b c r) (2^148+557) := by
  have f := Force.comp (up Γ) (up _)
  have j := (Hit.mk l (small (dep_con ..))).fresh.fresh
  have p := one (h.cut.shiftCut f) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) j.left
  have q := includeAt (h.map f) (b₀.shiftCut f) rr (g:=g.succ.succ)
    (r:=r.succ.succ) (i:=1) (z:=0) j.right
  exact (p.leftRight q).all.all (small (dep_con ..))

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeFire

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel
section



/-! # Opening the levels used to bound a term row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

structure Layer (Γ : List (HF.Formula n)) (t : Fin n) : Prop where
  ground : Ground Γ
  ordinal : Pf Γ (ordinalFormula t) 160
  existsLevel : Hit Γ (ex (level t.succ 0)) 600

structure Top (Γ : List (HF.Formula n)) (t : Fin n) : Prop where
  ground : Ground Γ
  coord : Pf Γ (coordinateF t) 0
  existsLevel : Hit Γ (ex (level t.succ 0)) 296

theorem carryIn (f : Force.extend σ Γ Δ) (i : Pf Γ (inLevelF x t) d) :
    Pf Δ (inLevelF (σ x) (σ t)) d := by
  have k := Force.carry f i
  rwa [renIn] at k

theorem Layer.map (h : Layer Γ t) (f : Force.extend σ Γ Δ) : Layer Δ (σ t) :=
  ⟨h.ground.map f,Force.carry f h.ordinal,h.existsLevel.shiftExists f⟩

theorem Top.map (h : Top Γ t) (f : Force.extend σ Γ Δ) : Top Δ (σ t) := by
  have k := Force.carry f h.coord
  rw [renCoord] at k
  exact ⟨h.ground.map f,k,h.existsLevel.shiftExists f⟩

theorem Top.here (h : Top Γ t) : Layer Γ t :=
  ⟨h.ground,pad (ordOfReg (regularAt h.coord)) (by decide),h.existsLevel.pad (by decide)⟩

theorem Top.below (h : Top Γ t) (i : Pf Γ (.mem c t) 24) : Layer Γ c := by
  have ord := ordinalDown (ordOfReg (regularAt h.coord)) i
  have lev := h.existsLevel
  let P := level t.succ 0
  have r := levelBelow lev.opened.pf (t:=c.succ) (Force.carry (added P Γ) i)
  have d : depth (ex (level c.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have a := levelDepth c.succ 0
    omega
  refine ⟨h.ground,pad ord (by decide),?_,d⟩
  apply pad (d:=max 296 248+48) _ (by decide)
  refine lev.elim (e:=248) ?_ d
  rw [Line.rename_ex,renLevel]
  exact done r

theorem Top.limit (h : Top Γ t) (i : Pf Γ (.mem c t) 24) :
    Hit Γ (ex (andF (.mem c.succ 0) (.mem 0 t.succ))) 99 := by
  have r := Hit.mk (regularAt h.coord) (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 t.succ)
      (ex (andF (.mem 1 0) (.mem 0 t.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot c).ap i

theorem Layer.unif (h : Layer Γ t) : Hit Γ (uniform t) (2^100+3) :=
  h.ground.uniformAt h.ordinal

theorem Layer.contains (h : Layer Γ t) (i : Pf Γ (.mem c t) d) :
    Pf Γ (inLevelF c t) (max d (2^100)+256) := by
  let P := level t.succ 0
  have j := h.unif.push P
  rw [renUniform] at j
  have v := h.existsLevel.opened.pf
  have law := (j.values v).left.atSlot c.succ
  have mem : Pf (P :: Γ.map (rename Fin.succ)) (.mem c.succ 0) (max (2^100+32) d+1) :=
    ap law.pf (Force.carry (added P Γ) i)
  apply pad (d:=max 600 (max (2^100+32) d+1+36)+48) _ (by omega)
  refine h.existsLevel.elim (e:=max (2^100+32) d+1+36) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (inOfMem v mem)

private theorem useEq (k : EqEnv Γ) (a : Pf Γ (.mem x u) d) (z : Fin n) :
    Pf (.eq z x :: Γ) (.mem z u) (max 15 d+1) := by
  have f := k.push (.eq z x)
  have eq : Pf (.eq z x :: Γ) (.eq z x) 0 := get List.mem_cons_self
  exact ap (f.mem (f.symm eq) (f.refl u)) (extra _ a)

theorem subsetDouble (k : EqEnv Γ) (h : Pf Γ (doubleton x y z) 48)
    (a : Pf Γ (.mem x u) d) (b : Pf Γ (.mem y u) d) :
    Pf Γ (sub z u) (max d 80 + 40) := by
  let p := HF.Formula.mem 0 z.succ
  have k' := k.next p
  have r : Pf (p :: Γ.map (rename Fin.succ)) (doubleton x.succ y.succ z.succ) 48 :=
    Force.carry (added p Γ) h
  have cases := doubletonOut r (w:=0) (get (d:=0) List.mem_cons_self)
  have m : Pf (p :: Γ.map (rename Fin.succ)) (.mem x.succ u.succ) d := Force.carry (added p Γ) a
  have l : Pf (p :: Γ.map (rename Fin.succ)) (.mem y.succ u.succ) d := Force.carry (added p Γ) b
  have out := orCases cases (useEq k' m 0) (useEq k' l 0) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad ((done out).imp.all (of_decide_eq_true rfl)) (by omega)

theorem boundedDouble (k : Layer Γ t) (h : Pf Γ (doubleton x y z) 48)
    (a : Pf Γ (inLevelF x t) d) (b : Pf Γ (inLevelF y t) d) :
    Pf Γ (bounded z t) (max d (2^100) + 320) := by
  let P := level t.succ 0
  have j := k.unif.push P
  rw [renUniform] at j
  have v := k.existsLevel.opened.pf
  have f := added P Γ
  have eq := k.ground.equality.next P
  have r : Pf (P :: Γ.map (rename Fin.succ)) (doubleton x.succ y.succ z.succ) 48 :=
    Force.carry f h
  have m := memOfIn j v (carryIn f a)
  have l := memOfIn j v (carryIn f b)
  have sub := subsetDouble eq r m l
  let q := HF.Formula.mem 0 z.succ.succ
  have v' := Force.carry (added q (P :: Γ.map (rename Fin.succ))) v
  rw [renLevel] at v'
  have hit := (Hit.mk sub (of_decide_eq_true rfl)).fresh.start
  have out := inOfMem v' hit.pf
  apply pad (d:=max 600 (max d (2^100)+256)+48) _ (by omega)
  refine k.existsLevel.elim (e:=max d (2^100)+256) ?_ (small (boundedDepth ..))
  rw [renBounded]
  exact ((done out).imp.all).raise (by omega)

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRankPair
section


/-! # Each unordered pair uses one increase of the level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

theorem doubleRank (lo : Layer Γ s) (hi : Layer Γ t) (i : Pf Γ (.mem s t) 24)
    (h : Pf Γ (doubleton x y z) 48) (a : Pf Γ (inLevelF x s) d)
    (b : Pf Γ (inLevelF y s) d) :
    Pf Γ (inLevelF z t) (max d (2^100)+620) := by
  have low := lowerOfBound i (boundedDouble lo h a b)
  exact pad (fromLower hi.ground hi.ordinal hi.existsLevel low) (by omega)

theorem pairRank (lo : Layer Γ s) (mid : Layer Γ u) (hi : Layer Γ t)
    (sm : Pf Γ (.mem s u) 24) (mt : Pf Γ (.mem u t) 24)
    (h : Hit Γ (ordered x y z) 48) (a : Pf Γ (inLevelF x s) d)
    (b : Pf Γ (inLevelF y s) d) :
    Pf Γ (inLevelF z t) (max d (2^100)+1400) := by
  let P := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 48 := h
  have j := Force.comp (added (ex P) Γ) (added P _)
  have a' := carryIn j a
  have b' := carryIn j b
  have sm' : Pf (P :: (ex P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (.mem s.succ.succ u.succ.succ) 24 := Force.carry j sm
  have mt' : Pf (P :: (ex P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (.mem u.succ.succ t.succ.succ) 24 := Force.carry j mt
  have h' := hit.opened.opened
  have first := doubleRank (lo.map j) (mid.map j) sm' (pad h'.left.pf (by decide)) a' a'
  have second := doubleRank (lo.map j) (mid.map j) sm' h'.right.left.pf a' b'
  have out := doubleRank (mid.map j) (hi.map j) mt' h'.right.right.pf first second
  apply pad (d:=max 48 (max d (2^100)+1320)+48) _ (by omega)
  refine hit.elim (e:=max d (2^100)+1320) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (max d (2^100)+1260)+48) _ (by omega)
  refine hit.opened.elim (e:=max d (2^100)+1260) ?_
  rw [renIn]
  exact (done out).raise (by omega)

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRankPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRankSteps
section


/-! # Choosing finitely many intermediate levels below a limit ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

open private renameId from Hub.CodeSetBlock

inductive Steps (Γ : List (HF.Formula n)) (c : Fin n) : Fin n → Nat → Prop
  | nil : Steps Γ c c 0
  | next {r u : Fin n} {k : Nat} : Steps Γ c r k → Pf Γ (.mem r u) 24 →
      Layer Γ u → Steps Γ c u (k+1)

theorem Steps.map (a : Steps Γ c s d) (f : Force.extend σ Γ Δ) :
    Steps Δ (σ c) (σ s) d := by
  induction a with
  | nil => exact .nil
  | next _ i l ih => exact ih.next (Force.carry f i) (l.map f)

theorem Top.room {k : Nat} (h : Top Γ t) (steps : Steps Γ c s k)
    (i : Pf Γ (.mem s t) 24) (w : Fin n) (l : Nat)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m},
      Force.extend σ Γ Δ → Top Δ (σ t) → ∀ r, Steps Δ (σ c) r (k+l) →
      Pf Δ (.mem r (σ t)) 24 → Pf Δ (inLevelF (σ w) (σ t)) (2^120)) :
    Pf Γ (inLevelF w t) (2^120 + 48*l) := by
  induction l generalizing n k with
  | zero =>
    have idMap : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact run (σ:=id) (Δ:=Γ) idMap h s steps i
  | succ l ih =>
    let P := andF (.mem s.succ 0) (.mem 0 t.succ)
    have hit := h.limit i
    have f := added P Γ
    have top := h.map f
    have st := (steps.map f).next hit.opened.left.pf (top.below hit.opened.right.pf)
    apply pad (d:=max 99 (2^120 + 48*l)+48) _ (by omega)
    refine hit.elim (e:=2^120 + 48*l) ?_ (small (dep_in ..))
    rw [renIn]
    apply done
    apply ih (n:=n+1) (k:=k+1) (w:=w.succ) top st hit.opened.right.pf
    intro m Δ σ g t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact run (σ:=σ ∘ Fin.succ) (Δ:=Δ) (Force.comp f g) t' r b p

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRankSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowRank
section



/-! # The rank of a raw row at a larger coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

private theorem atLayers (d₁ : Layer Γ s) (d₂ : Layer Γ u) (d₃ : Layer Γ v)
    (d₄ : Layer Γ b) (top : Layer Γ t)
    (i : Pf Γ (.mem c s) 24) (i₁ : Pf Γ (.mem s u) 24)
    (i₂ : Pf Γ (.mem u v) 24) (i₃ : Pf Γ (.mem v b) 24) (i₄ : Pf Γ (.mem b t) 24)
    (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (r : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  let P := andF (ordered c.succ.succ j.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))
  have hit : Hit Γ (ex (ex P)) 0 := h
  have f := Force.comp (added (ex P) Γ) (added P _)
  have h' := hit.opened.opened
  have c₁ := carryIn f (d₁.contains i)
  have j₁ := carryIn f (d₁.contains (trans d₁.ordinal i l))
  have y₁ := carryIn f (mono d₁.ground d₁.ordinal d₁.existsLevel i m)
  have a₁ := carryIn f (mono d₁.ground d₁.ordinal d₁.existsLevel i r)
  have left := pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (Force.carry f i₁) (Force.carry f i₂) (h'.left.pad (by decide))
    (pad (e:=2^100+1024) c₁ (by decide)) (pad j₁ (by decide))
  have right := pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (Force.carry f i₁) (Force.carry f i₂) h'.right.left y₁ a₁
  have out := pairRank (d₃.map f) (d₄.map f) (top.map f)
    (Force.carry f i₃) (Force.carry f i₄) h'.right.right left right
  apply pad (d:=max 0 (2^118)+48) _ (by decide)
  refine hit.elim (e:=2^118) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (2^116)+48) _ (by decide)
  refine hit.opened.elim (e:=2^116) ?_
  rw [renIn]
  exact (done out).raise (by decide)

theorem finish (h : Top Γ t) (steps : Steps Γ c b 4) (i : Pf Γ (.mem b t) 24)
    (r : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (k : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  cases steps with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact atLayers d₁ d₂ d₃ d₄ h.here first i₁ i₂ i₃ i r l m k

end Rank

/-- A row from any earlier coordinate is small at t. The level witness
at t is supplied by `levelExists` applied to the original raw bound. -/
theorem rowRank (k : Ground Γ) (ct : Pf Γ (coordinateF t) 0)
    (lev : Hit Γ (ex (level t.succ 0)) 296)
    (i : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (n : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^148) := by
  have u : Rank.Top Γ t := ⟨k,ct,lev⟩
  apply pad (d:=2^120+48*4) _ (by decide)
  apply u.room Rank.Steps.nil (pad i (by decide)) w 4
  intro k' Δ σ f top r steps j'
  exact Rank.finish top steps j' (h.map f) (Force.carry f l)
    (Rank.carryIn f m) (Rank.carryIn f n)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowRank

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeComposeFinish
section



/-! # Fixed-history composition from the four ground inputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Hub.ClassCost

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

private theorem evaluate (k : Pf Γ (stepF g s x y) 0)
    (i : Pf Γ (.mem c s) 78) (v : Pf Γ (coordinateF c) 0)
    (b : Pf Γ (test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x y c r) (2^100+1472) := by
  have a := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by decide)

/-- A valid step restricts to arbitrary cuts on both sides.
Only the step on the right needs to be assumed reflexive. -/
theorem lower (k : Ground Γ) (reg : Pf Γ (regularF s) 0)
    (xy : Pf Γ (stepF g s x y) 0) (yy : Pf Γ (stepF g s y y) 0)
    (i : Pf Γ (.mem t s) 0) (coord : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (cutF x t a) 24) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (stepF g t a b) (2^180) := by
  have h : Scope Γ t := ⟨k,coord,levelExists (unpack xy).left.pf i⟩
  have u : Slice Γ x t a := ⟨h,(unpack xy).right.right.left,⟨l,small (dep_cut ..)⟩⟩
  have v : Slice Γ y t b :=
    ⟨h,(unpack yy).right.right.left,⟨pad r (by decide),small (dep_cut ..)⟩⟩
  apply pad (d:=2^148+643) _ (by decide)
  refine build (d:=2^148+557) (pad u.inside (by decide)) (pad v.inside (by decide))
    (pad (rawCut u.cut u.raw) (by decide)) ?_
  intro m Δ σ ext c j mem cc test
  have small : Smaller Δ (σ x) (σ t) (σ a) c := ⟨u.map ext,mem⟩
  have ord := Force.carry ext (ordOfReg (pad reg (by decide)))
  rw [renOrd] at ord
  have old := trans ord (t:=σ t) (Force.carry ext i) mem
  have f := evaluate (stepCarry ext xy) old cc (small.trigger test)
  refine small.consistency (v.cut.shiftCut ext) ?_ f
  intro n Γ t c w j y a ground ct lev earlier row index left right
  exact rowRank ground ct lev earlier row index left right

/-- No level or step law is taken as a ground axiom. The two ordinary
induction instances are applied to the predicates Q and C. -/
theorem derive (h : Inputs Ω) : StepComposition Ω :=
  deriveLower h (fun ground reg xy yy i coord left right =>
    lower ground reg xy yy i coord left right)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeComposeFinish

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowLift
section


/-! # Lifting binary deductions through the assignment guards -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def every (g p : HF.Formula (n+1)) : HF.Formula n := .all (g.imp p)

def existsIn (g p : HF.Formula (n+1)) : HF.Formula n := ex (andF g p)

structure Step (p q r : HF.Formula n) (j d : Nat) : Prop where
  first : depth p ≤ j
  second : depth q ≤ j
  out : depth r ≤ j
  run {Γ : List (HF.Formula n)} {h : Nat} : D Γ p h → D Γ q h → D Γ r (h+d)

theorem Step.applyAt (a : Step p q r j d) (x : D Γ p h) (y : D Γ q e) :
    D Γ r (max h e+d) :=
  a.run (x.enlarge le_rfl (le_max_left ..)) (y.enlarge le_rfl (le_max_right ..))

theorem applyImp (p q : HF.Formula n) (hp : depth p ≤ 805) (hq : depth q ≤ 805) :
    Step (p.imp q) p q 810 1 := by
  refine ⟨by rw [depth]; omega,by omega,by omega,?_⟩
  intro Γ h f x
  exact (f.mp x).enlarge (max_le le_rfl le_rfl) (by omega)

theorem useImp (p q : HF.Formula n) (hp : depth p ≤ 805) (hq : depth q ≤ 805) :
    Step p (p.imp q) q 810 1 := by
  obtain ⟨i,j,k,u⟩ := applyImp p q hp hq
  exact ⟨j,i,k,fun x f => u f x⟩

theorem room {p : HF.Formula n} (h : depth p ≤ 2000) : price p ≤ cap := by
  unfold price cap
  omega

private theorem room64 {p : HF.Formula n} (h : depth p ≤ 2000) : price p + 64 ≤ cap := by
  unfold price cap
  omega

theorem ax (i : p ∈ Γ) : D Γ p 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl

theorem push (q : HF.Formula n) (u : D Γ p h) : D (q :: Γ) p h :=
  u.weaken fun _ i => .tail _ i

theorem ap (u : D Γ (p.imp q) d) (v : D Γ p e) : D Γ q (max d e+1) :=
  (u.mp v).enlarge (max_le le_rfl le_rfl) le_rfl

theorem introAt (a : D (p :: Γ) q d) (hp : depth p ≤ 1000) (hq : depth q ≤ 1000) :
    D Γ (p.imp q) (d+2) := by
  exact a.impI.enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl

variable {g x y z : HF.Formula (n+1)}

theorem everyDepth (hg : depth g ≤ j) (hx : depth x ≤ j) :
    depth (every g x) ≤ j+2 := by
  simp only [every,depth]
  omega

theorem existsDepth (hg : depth g ≤ j) (hx : depth x ≤ j) :
    depth (existsIn g x) ≤ j+6 := by
  simp only [existsIn,depth_ex,depth_and]
  omega

private theorem fresh (a : D Γ (every g x) h) (hx : depth (every g x) ≤ 2000) :
    D (Γ.map (rename Fin.succ)) (g.imp x) (h+2) :=
  a.fresh.enlarge (max_le le_rfl (room hx)) le_rfl

theorem Step.everywhere (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (every g y) (every g z) (j+2) (d+9) := by
  have b := everyDepth hg a.first
  have c := everyDepth hg a.second
  have o := everyDepth hg a.out
  refine ⟨b,c,o,?_⟩
  intro Γ h u v
  have pick {t : HF.Formula (n+1)} (f : D Γ (every g t) h)
      (ht : depth (every g t) ≤ j+2) : D (g :: Γ.map (rename Fin.succ)) t (h+3) :=
    (ap (push g (fresh f (ht.trans (by omega)))) (ax List.mem_cons_self)).enlarge le_rfl (by omega)
  have t := a.run (pick u b) (pick v c)
  have k := introAt t (hg.trans small) (a.out.trans small)
  exact k.allI.enlarge (max_le le_rfl (room (o.trans (by omega)))) (by omega)

private theorem openPair (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000)
    (u : D Γ (every g x) h) :
    D (andF g y :: Γ.map (rename Fin.succ)) g 24 ∧
    D (andF g y :: Γ.map (rename Fin.succ)) z (h+27+d) := by
  have size : depth (andF g y) ≤ 2000 := by
    have := a.second
    rw [depth_and]
    omega
  have t : D (andF g y :: Γ.map (rename Fin.succ)) (andF g y) 0 := ax List.mem_cons_self
  have l := t.left (room size)
  have r := t.right (room size)
  have f := push (andF g y) (fresh u ((everyDepth hg a.first).trans (by omega)))
  exact ⟨l,a.run ((ap f l).enlarge le_rfl (by omega)) (r.enlarge le_rfl (by omega))⟩

theorem Step.mixed (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (existsIn g y) (existsIn g z) (j+6) (d+120) := by
  have b := existsDepth hg a.second
  have c := existsDepth hg a.out
  refine ⟨(everyDepth hg a.first).trans (by omega),b,c,?_⟩
  intro Γ h u v
  obtain ⟨l,r⟩ := openPair a hg small u
  have m : depth (andF g z) ≤ 2000 := by rw [existsIn,depth_ex] at c; omega
  have t := (l.andI r (room m)).exFresh (room (c.trans (by omega)))
  exact (v.exE (q:=existsIn g z) t (room64 (b.trans (by omega)))
    (room64 (c.trans (by omega)))).enlarge le_rfl (by omega)

theorem Step.finish (a : Step x y (rename Fin.succ r) j d)
    (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (existsIn g y) r (j+6) (d+80) := by
  have b := existsDepth hg a.second
  have c := a.out
  rw [depth_rename] at c
  refine ⟨(everyDepth hg a.first).trans (by omega),b,c.trans (by omega),?_⟩
  intro Γ h u v
  have t := (openPair a hg small u).2
  exact (v.exE (q:=r) t (room64 (b.trans (by omega)))
    (room64 (c.trans (by omega)))).enlarge le_rfl (by omega)

theorem raise (g : HF.Formula (n+1)) (hg : depth g ≤ 800)
    (a : D Γ p d) (hp : depth p ≤ 800) :
    D Γ (every g (rename Fin.succ p)) (d+6) := by
  apply (push g (a.subst Fin.succ)).impI.allI.enlarge _ le_rfl
  simp only [price,cap,depth,depth_rename]
  omega

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowLift

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowBody
section


/-! # The two assignment binders and the outer implication clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Children (member more)

def old (p : HF.Formula n) := rename Fin.succ (rename Fin.succ p)

def allE (s : Fin 6 → Fin n) (σ : Fin n) (x : HF.Formula (n+2)) :=
  every (member s) (every (more σ) x)

def someE (s : Fin 6 → Fin n) (σ : Fin n) (x : HF.Formula (n+2)) :=
  existsIn (member s) (existsIn (more σ) x)

theorem oldDepth (hp : depth p ≤ 800) : depth (old p) ≤ 800 := by
  rw [old,depth_rename,depth_rename]
  exact hp

theorem raiseTwice (s : Fin 6 → Fin n) (σ : Fin n) (a : D Γ p d)
    (hp : depth p ≤ 800) : D Γ (allE s σ (old p)) (d+12) := by
  have u : D (member s :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
    push _ (a.subst Fin.succ)
  have t := raise (more σ) (of_decide_eq_true rfl) u (by rw [depth_rename]; exact hp)
  apply t.impI.allI.enlarge _ le_rfl
  have g : depth (member s) ≤ 800 := of_decide_eq_true rfl
  have k : depth (more σ) ≤ 800 := of_decide_eq_true rfl
  simp only [price,cap,every,depth,depth_rename]
  omega

variable {x y z : HF.Formula (n+2)} {σ : Fin n}

theorem Step.all (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y z 810 d) :
    Step (allE s σ x) (allE s σ y) (allE s σ z) 814 (d+18) :=
  (a.everywhere (g:=more σ) (of_decide_eq_true rfl) (by decide)).everywhere
    (g:=member s) (of_decide_eq_true rfl) (by decide)

theorem Step.some (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y z 810 d) :
    Step (allE s σ x) (someE s σ y) (someE s σ z) 822 (d+240) :=
  (a.mixed (g:=more σ) (of_decide_eq_true rfl) (by decide)).mixed
    (g:=member s) (of_decide_eq_true rfl) (by decide)

theorem Step.exit (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y (old p) 810 d) :
    Step (allE s σ x) (someE s σ y) p 822 (d+160) :=
  (a.finish (g:=more σ) (r:=rename Fin.succ p) (of_decide_eq_true rfl) (by decide)).finish
    (g:=member s) (r:=p) (of_decide_eq_true rfl) (by decide)

/-- A matrix which suffices in an arbitrary assignment of its free slots. -/
structure Closes (a v : HF.Formula n) : Prop where
  bound : depth v ≤ 950
  run {Γ : List (HF.Formula n)} : D Γ v 0 → D Γ a 600

theorem Closes.atRow {v : HF.Formula n} {a : Fin n}
    (h : Closes (answer s a σ) v) : Children.Solves s a σ v 950 600 :=
  ⟨h.bound,fun _ i => h.run (ax i)⟩

variable {a l m' b c u v f g : HF.Formula n}

def single (a l r u v : HF.Formula n) :=
  andF ((l.imp r).imp a) (andF u v)

def double (a l r b c u v f g : HF.Formula n) :=
  andF ((l.imp r).imp a) (andF ((b.imp c).imp r)
    (andF u (andF v (andF f g))))

theorem separate {x y : HF.Formula n} (t : D Γ (andF x y) d)
    (low : depth (andF x y) ≤ 950) :
    D Γ x (d+24) ∧ D Γ y (d+24) ∧ depth y ≤ 950 := by
  have b := room (low.trans (by decide))
  exact ⟨t.left b,t.right b,by rw [depth_and] at low; omega⟩

theorem closeSingle (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hu : depth u ≤ 900) (hv : depth v ≤ 900)
    (work : ∀ {Γ : List (HF.Formula n)}, D Γ u 48 → D Γ v 48 → D Γ l 0 → D Γ r 575) :
    Closes a (single a l r u v) := by
  have dep : depth (single a l r u v) ≤ 950 := by
    simp only [single,depth,depth_and]
    omega
  refine ⟨dep,?_⟩
  intro Γ h
  obtain ⟨root,k,b₁⟩ := separate h dep
  obtain ⟨i,j,_⟩ := separate k b₁
  have t := work (push l i) (push l j) (ax List.mem_cons_self)
  have z := introAt t (hl.trans (by decide)) (hr.trans (by decide))
  exact (ap root z).enlarge le_rfl (by decide)

theorem closeDouble (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hu : depth u ≤ 900) (hv : depth v ≤ 900) (hf : depth f ≤ 900) (hg : depth g ≤ 900)
    (work : ∀ {Γ : List (HF.Formula n)}, D Γ u 120 → D Γ v 120 → D Γ f 120 → D Γ g 120 →
      D Γ l 0 → D Γ b 0 → D Γ c 575) :
    Closes a (double a l r b c u v f g) := by
  have dep : depth (double a l r b c u v f g) ≤ 950 := by
    simp only [double,depth,depth_and]
    omega
  refine ⟨dep,?_⟩
  intro Γ h
  obtain ⟨root,k,b₁⟩ := separate h dep
  obtain ⟨inner,k,b₂⟩ := separate k b₁
  obtain ⟨i,k,b₃⟩ := separate k b₂
  obtain ⟨j,k,b₄⟩ := separate k b₃
  obtain ⟨e₁,e₂,_⟩ := separate k b₄
  have extend {w : HF.Formula n} {h : Nat} (pr : D Γ w h) (z : h ≤ 120) :
      D (b :: l :: Γ) w 120 := (push b (push l pr)).enlarge le_rfl z
  have t := work (extend i (by decide)) (extend j (by decide))
    (extend e₁ le_rfl) (extend e₂ le_rfl)
    (ax (.tail _ List.mem_cons_self)) (ax List.mem_cons_self)
  have y := ap (push l inner) (introAt t (hb.trans (by decide)) (hc.trans (by decide)))
  have z := introAt y (hl.trans (by decide)) (hr.trans (by decide))
  exact (ap root z).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowBody

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowSteps
section


/-! # The five quantified logical schemata in set deduction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

variable (s : Fin 6 → Fin n) (σ : Fin n)
  {a l b c : HF.Formula n} {x y f : HF.Formula (n+2)}

private theorem small (h : depth p ≤ 800) : depth p ≤ 805 := h.trans (by decide)

private theorem outImp (b : depth p ≤ 822) (c : depth q ≤ 822) :
    depth (p.imp q) ≤ 900 := by rw [depth]; omega

private theorem midImp (b : depth p ≤ 800) (c : depth q ≤ 800) :
    depth (p.imp q) ≤ 805 := by rw [depth]; omega

/-- 20. Use the extension supplied by the substitution test. -/
theorem specialize (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hp : depth p ≤ 800)
    (hx : depth x ≤ 800) :
    Closes a (single a l p (l.imp (allE s σ x)) (someE s σ (x.imp (old p)))) := by
  have run := (useImp x (old p) (small hx) (small (oldDepth hp))).exit s σ (p:=p)
  refine closeSingle ha hl hp (outImp (hl.trans (by decide)) run.first)
    (run.second.trans (by decide)) ?_
  intro Γ u v h
  exact (run.applyAt (ap u h) v).enlarge le_rfl (by decide)

/-- 21. The implication and the antecedent use the same new assignment. -/
theorem distribute (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hf : depth f ≤ 800) (hx : depth x ≤ 800) (hy : depth y ≤ 800) :
    Closes a (double a l r b c (l.imp (allE s σ f)) (b.imp (allE s σ x))
      ((allE s σ y).imp c) (allE s σ (f.imp (x.imp y)))) := by
  have i := (applyImp f (x.imp y) (small hf) (midImp hx hy)).all s σ
  have j := (applyImp x y (small hx) (small hy)).all s σ
  refine closeDouble ha hl hr hb hc
    (outImp (hl.trans (by decide)) (i.second.trans (by decide)))
    (outImp (hb.trans (by decide)) (j.second.trans (by decide)))
    (outImp (j.out.trans (by decide)) (hc.trans (by decide)))
    (i.first.trans (by decide)) ?_
  intro Γ u v g k h w
  have xy := i.applyAt k (ap u h)
  exact (ap g (j.applyAt xy (ap v w))).enlarge le_rfl (by decide)

/-- 22. Weaken the antecedent through both binders. -/
theorem vacuous (ha : depth a ≤ 800) (hp : depth p ≤ 800) (hr : depth r ≤ 800)
    (hy : depth y ≤ 800) :
    Closes a (single a p r ((allE s σ y).imp r) (allE s σ ((old p).imp y))) := by
  have i := (applyImp (old p) y (small (oldDepth hp)) (small hy)).all s σ
  refine closeSingle ha hp hr
    (outImp (i.out.trans (by decide)) (hr.trans (by decide))) (i.first.trans (by decide)) ?_
  intro Γ u v h
  exact (ap u (i.applyAt v (raiseTwice s σ h hp))).enlarge le_rfl (by decide)

/-- 23. Retain the witnesses of the instantiation test. -/
theorem introduce (ha : depth a ≤ 800) (hp : depth p ≤ 800) (hr : depth r ≤ 800)
    (hy : depth y ≤ 800) :
    Closes a (single a p r ((someE s σ y).imp r) (someE s σ ((old p).imp y))) := by
  have i := (useImp (old p) y (small (oldDepth hp)) (small hy)).some s σ
  refine closeSingle ha hp hr
    (outImp i.out (hr.trans (by decide))) (i.second.trans (by decide)) ?_
  intro Γ u v h
  exact (ap u (i.applyAt (raiseTwice s σ h hp) v)).enlarge le_rfl (by decide)

/-- 24. The last transfer has an old conclusion and closes both witnesses. -/
theorem eliminate (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hf : depth f ≤ 800) (hx : depth x ≤ 800) (hy : depth y ≤ 800) :
    Closes a (double a l r b c (l.imp (allE s σ f)) (b.imp (someE s σ x))
      (allE s σ (f.imp (x.imp y))) (allE s σ (y.imp (old c)))) := by
  have i := (applyImp f (x.imp y) (small hf) (midImp hx hy)).all s σ
  have j := (applyImp x y (small hx) (small hy)).some s σ
  have k := (applyImp y (old c) (small hy) (small (oldDepth hc))).exit s σ (p:=c)
  refine closeDouble ha hl hr hb hc
    (outImp (hl.trans (by decide)) (i.second.trans (by decide)))
    (outImp (hb.trans (by decide)) j.second)
    (i.first.trans (by decide)) (k.first.trans (by decide)) ?_
  intro Γ u v g t h w
  have xy := i.applyAt g (ap u h)
  have z := j.applyAt xy (ap v w)
  exact (k.applyAt t z).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowSteps

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowDiagram
section


/-! # Specializing the fifth field of the decoder book -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost
open private Line.rename_number Line.rename_or Line.rename_ex from Hub.ClassCost

open private Line.diagram_depth Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Hub.ClassCost

private theorem fifth {x y z u v w : HF.Formula m} {ρ : Fin m → Fin n}
    (h : D Γ (rename ρ (andF x (andF y (andF z (andF u (andF v w)))))) 0)
    (b : depth (andF x (andF y (andF z (andF u (andF v w))))) ≤ 950) :
    D Γ (rename ρ v) 120 := by
  have i : depth (rename ρ (andF x (andF y (andF z (andF u (andF v w)))))) ≤ 950 :=
    (depth_rename ..).le.trans b
  simp only [Line.rename_and] at h i
  obtain ⟨_,h₁,b₁⟩ := separate h i
  obtain ⟨_,h₂,b₂⟩ := separate h₁ b₁
  obtain ⟨_,h₃,b₃⟩ := separate h₂ b₂
  obtain ⟨_,h₄,b₄⟩ := separate h₃ b₃
  exact (separate h₄ b₄).1

theorem diagram (f : Children.Frame Γ s) :
    D Γ (rename (three (s 2) (s 3) (s 4)) Line.diagramF) 120 := by
  have h := f.valid
  unfold Children.book Line.bookF at h
  have z := fifth h Line.book_depth
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact z

private theorem takeGuard {p q : HF.Formula (m+1)} {ρ : Fin m → Fin n}
    (f : D Γ (rename ρ (.all (p.imp q))) d) (i : Fin n)
    (g : D Γ (rename (Fin.cases i ρ) p) e) (b : depth (.all (p.imp q)) ≤ 900) :
    D Γ (rename (Fin.cases i ρ) q) (max (d+2) e + 1) ∧ depth q ≤ 900 := by
  have x := f.specialise i (room (b.trans (by decide)))
  rw [rename] at x
  refine ⟨ap x g,?_⟩
  simp only [depth] at b
  omega

private theorem reverseAt {p q : HF.Formula m} {ρ : Fin m → Fin n}
    (f : D Γ (rename ρ (Line.both p q)) d) (b : depth (Line.both p q) ≤ 900) :
    D Γ ((rename ρ q).imp (rename ρ p)) (d+24) := by
  have i := (depth_rename ρ _).le.trans b
  rw [Line.both,Line.rename_and] at f i
  exact f.right (room (i.trans (by decide)))

def atomicAt (s : Fin 6 → Fin n) (a σ : Fin n) :=
  rename (three σ a (s 4)) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms

theorem readDiagram (f : Children.Frame Γ s) {a σ : Fin n}
    (live : D Γ (.mem σ (s 2)) d) (num : D Γ (VonNeumannArithmetic.number a) d) :
    D Γ ((atomicAt s a σ).imp (entry (s 3) a σ)) (max 120 d + 30) := by
  have h := diagram f
  have b := Line.diagram_depth
  unfold Line.diagramF at h b
  obtain ⟨u,r⟩ := takeGuard h σ live b
  obtain ⟨v,t⟩ := takeGuard (e:=d) u a (by rw [Line.rename_number]; exact num) r
  have z := reverseAt v t
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact z.enlarge le_rfl (by omega)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowDiagram

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeLogicRowAtom
section


/-! # Building the equality disjunct of the concrete atomic diagram -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Hub.ClassCost
open private Line.rename_number Line.rename_or Line.rename_ex from Hub.ClassCost

private theorem witness {p : HF.Formula (m+1)} (ρ : Fin m → Fin n) (i : Fin n)
    (f : D Γ (rename (Fin.cases i ρ) p) d) (low : depth (ex p) ≤ 850) :
    D Γ (rename ρ (ex p)) (d+12) := by
  rw [Line.rename_ex]
  refine Deriv.exI i ?_ (room ?_)
  · rw [Line.rename_comp]
    have t : atSlot i ∘ Fin.cases 0 (Fin.succ ∘ ρ) = Fin.cases i ρ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [t]
    exact f
  · rw [depth_ex,depth_rename]
    rw [depth_ex] at low
    omega

private theorem skip {p q : HF.Formula n} (h : depth (andF p q) ≤ 850) :
    price (andF p q) ≤ cap ∧ depth q ≤ 850 :=
  ⟨room (h.trans (by decide)),by rw [depth_and] at h; omega⟩

private theorem alternative {a b c : HF.Formula n}
    (h : depth (orF a (andF b c)) ≤ 850) (x : D Γ b d) (y : D Γ c d) :
    D Γ (orF a (andF b c)) (d+26) := by
  change depth ((a.imp .bot).imp (andF b c)) ≤ 850 at h
  have small : depth (andF b c) ≤ 2000 := by rw [depth] at h; omega
  have u := push (a.imp .bot) (x.andI y (room small))
  exact u.impI.enlarge (max_le le_rfl (room (h.trans (by decide)))) (by omega)

private theorem put {a b c f k l t : HF.Formula n}
    (low : depth (andF a (andF b (andF c (andF f (orF k (andF l t)))))) ≤ 850)
    (ha : D Γ a d) (hb : D Γ b d) (hc : D Γ c d) (hf : D Γ f d)
    (hl : D Γ l d) (ht : D Γ t d) :
    D Γ (andF a (andF b (andF c (andF f (orF k (andF l t)))))) (d+122) := by
  obtain ⟨ba,a₁⟩ := skip low
  obtain ⟨bb,a₂⟩ := skip a₁
  obtain ⟨bc,a₃⟩ := skip a₂
  obtain ⟨bf,a₄⟩ := skip a₃
  have z := alternative a₄ hl ht
  exact (ha.andI (hb.andI (hc.andI (hf.andI z bf) bc) bb) ba).enlarge le_rfl (by omega)

def fillings (s : Fin 6 → Fin n) (a σ x v : Fin n) : Fin 7 → Fin n :=
  Fin.cases v (Fin.cases v (Fin.cases x (Fin.cases x (three σ a (s 4)))))

def eqTest (s : Fin 6 → Fin n) (a σ x v : Fin n) :=
  rename (fillings s a σ x v) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt 3 5 3 2)

theorem eqTestDepth (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    depth (eqTest s a σ x v) ≤ 850 := by
  rw [eqTest,depth_rename]
  decide +kernel

private theorem fillDiagram {p : HF.Formula 7} (s : Fin 6 → Fin n) (a σ x v : Fin n)
    (b : depth (ex (ex (ex (ex p)))) ≤ 850)
    (h : D Γ (rename (fillings s a σ x v) p) d) :
    D Γ (rename (three σ a (s 4)) (ex (ex (ex (ex p))))) (d+48) := by
  refine witness _ x (witness _ x (witness _ v (witness _ v h ?_) ?_) ?_) b
  all_goals simp only [depth_ex] at b ⊢; omega

theorem selfAtom {a σ x v : Fin n}
    (num : D Γ (VonNeumannArithmetic.number x) d)
    (term : D Γ (tripleF (s 4) x σ v) d)
    (shape : D Γ (eqTest s a σ x v) d) (self : D Γ (.eq v v) d) :
    D Γ (atomicAt s a σ) (d+170) := by
  have b : depth Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms ≤ 850 :=
    by decide +kernel
  unfold atomicAt
  unfold Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms at b ⊢
  refine fillDiagram (d:=d+122) s a σ x v b ?_
  have low {u : HF.Formula 7} (e : depth (ex (ex (ex (ex u)))) ≤ 850) :
      depth (rename (fillings s a σ x v) u) ≤ 850 := by
    rw [depth_rename]
    simp only [depth_ex] at e
    omega
  have t := low b
  simp only [Line.rename_and,Line.rename_or,Line.rename_number] at t ⊢
  exact put t num num term term shape self

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeLogicRowAtom
