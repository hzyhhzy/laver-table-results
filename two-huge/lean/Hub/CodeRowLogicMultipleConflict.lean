import Hub.CodeRowLogicSpecialDiv
import Hub.CodeRowDecoderWitness
import Hub.CodeRowLogicSpecialSlots
import Hub.CodeRowLogicReflMatrix

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleConflict
section


/-! # A marked row modulus cannot divide one

At index i the modulus D succeeds M·(i+1). Its predecessor is
nonempty. A nonzero quotient giving one would force that predecessor
to lie in one, and a zero quotient gives the empty output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open MP.Witness.Reach.Pure (Mod divOpen)
variable {D r : Fin n}

private theorem bounded (A : Base Γ) (ni : Pf Γ (number i) 512)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (prodF M j v) 0)
    (p : Pf Γ (.mem x M) d) : Pf Γ (.mem x v) (d + (2^220 + 2^227)) := by
  let P := HF.Formula.mem x M
  let R := prodF j M v
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) R)
  have g := positive (z:=x) (M:=M) (v:=v) (A.map e)
    (extra R (extra P ni)) (extra R (extra P s)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))
  exact (g.inlineProof (extra P (A.facts.mulAt (pad w (by decide))))).inlineProof p

private theorem noMember (e : Pf Γ (empty y) 24) (h : Pf Γ (.mem x y) d) :
    Pf Γ .bot (max 26 d + 1) := by
  have no : Pf Γ ((HF.Formula.mem x y).imp .bot) 26 :=
    (e.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap no h

private theorem oneCase (A : Base Γ) (e : Pf Γ (empty y) 24)
    (t : Pf Γ (successor y v) 0) (xz : Pf Γ (.mem x z) d) (zv : Pf Γ (.mem z v) 0) :
    Pf Γ .bot (d + 1024) := by
  have lr := ap (AddAdvance.successorTest (pad t (by decide)) z).1 zv
  let P := HF.Formula.mem z y
  let Q := HF.Formula.eq z y
  have E := A.facts.data.basis.env.push Q
  have h : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have w := ap (E.mem (E.refl x) h) (extra Q xz)
  exact pad (Unpair.splitAt lr
    (noMember (x:=z) (extra P e) (get (d:=0) List.mem_cons_self))
    (noMember (extra Q e) w) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem noZero (A : Base Γ) (t : Pf Γ (successor y v) 0)
    (h : Pf Γ (prodF D r v) 0) (er : Pf Γ (empty r) 24) :
    Pf Γ .bot 19000 := by
  have E := A.facts.data.basis.env
  have eq := MP.Ring.emptyOutput A.facts er h
  have yv := AddAdvance.selfMember E (pad t (by decide))
  have t := ap (E.mem (E.refl y) (E.symm eq)) yv
  exact pad (noMember er t) (by decide)

private theorem noProduct (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (.mem x M) 0) (e : Pf Γ (empty y) 24) (t : Pf Γ (successor y v) 0)
    (nr : Pf Γ (number r) 0) (h : Pf Γ (prodF D r v) 0) : Pf Γ .bot (2^229) := by
  let F := A.facts
  have lr := Commutative.decompose F.data F.compare F.left F.addInd F.ind (pad nr (by decide))
  have a := noZero (A.map (Force.addContext Γ (empty r))) (extra _ t) (extra _ h)
    (get List.mem_cons_self)
  let P := Commutative.pred r
  let R := andF (number 0) (successor 0 r.succ)
  let Δ := R :: (P::Γ).map (rename Fin.succ)
  have u := Force.comp (Force.addContext Γ P) (bind _ R)
  have v₀ : Pf Δ R 0 := get List.mem_cons_self
  have zD := AddAdvance.selfMember F.data.basis.env (pad m.last (by decide))
  have xz := bounded A m.ni (pad m.first (by decide)) m.product p
  have zv := bounded (i:=0) (j:=r.succ) (A.map u)
    (pad (v₀.left (of_decide_eq_true rfl)) (by decide))
    (v₀.right (of_decide_eq_true rfl)) (Unpair.prodMap u h) (carry u zD)
  let Z := HF.Formula.mem z.succ v.succ
  have b := oneCase (y:=y.succ) (z:=z.succ) (x:=x.succ) (v:=v.succ) (A.map (Force.comp u (Force.addContext Δ Z)))
    (extra Z (carry u e)) (extra Z (Values.succMap u t)) (extra Z (carry u xz))
    (get List.mem_cons_self)
  have hp : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have c := hp.exE (p:=R) (q:=.bot) (b.inlineProof zv)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (Unpair.splitAt lr a c (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem notOne (A : Base Γ) (m : Mod Γ M i s z D)
    (_nv : Pf Γ (number v) 512) (p : Pf Γ (.mem x M) 0)
    (e : Pf Γ (empty y) 24) (t : Pf Γ (successor y v) 0)
    (bad : Pf Γ (Div D v) 0) : Pf Γ .bot (2^230) := by
  refine pad (divOpen (q:=.bot) (e:=2^229) bad (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ f j r nr h
  exact noProduct (A.map j) (m.map j) (carry j p) (carry j e) (Values.succMap j t) nr h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleConflict

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOther
section


/-! # Multiplying by a new modulus preserves every other table bit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}

private theorem oneWay (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (jl : Pf Γ (.mem j l) 0) (sq : depth q ≤ 200)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ t y, Pf Δ (prodF (g M) t y) 0 → Pf Δ (Div t (g M)) (2^227) →
        Pf Δ (plus (g D) y (g B)) 0 → Pf Δ (rename g q) (2^232)) :
    Pf (.mem i j :: Γ) q (2^232 + 2^228) := by
  let e := Force.addContext Γ (HF.Formula.mem i j)
  refine gap (A.map e) (m.map e) (b.map e) (get List.mem_cons_self)
    (extra _ jl) (extra _ nl) sq ?_
  intro n Δ f k d t y nd dd st prod sum
  have c := carry (Force.comp e k) h
  rw [Common.map] at c
  have div := Common.hit c nd dd st
  exact body (Force.comp e k) t y prod (pad div (by decide)) sum

theorem pull (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (bv : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (jl : Pf Γ (.mem j l) 0)
    (ne : Pf Γ ((HF.Formula.eq i j).imp .bot) 0) (hit : Pf Γ (Div D w) 0) :
    Pf Γ (Div D v) (2^232+2^229) := by
  refine pad (divOpen (e:=2^232+2^228+128) hit ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n Δ f k x nx dx
  rw [divRename]
  have F := A.map k
  have m' := m.map k
  have b' := b.map k
  let N := (HF.Formula.mem (f i) (f j)).imp .bot
  have tr := MP.Witness.Reach.Grow.trichotomy F m'.ni b'.ni
  have jlt := ap (ap (extra N tr) (get (d:=0) List.mem_cons_self)) (extra N (carry k ne))
  have cases : Pf Δ (orF (.mem (f i) (f j)) (.mem (f j) (f i))) (2^227+3) :=
    jlt.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have c := carry k h
  rw [Common.map] at c
  have bv' := Unpair.prodMap k bv
  have nv' := Values.num k nv
  have up := oneWay F m' b' c (Values.num k nl) (carry k jl) (divSizeSmall (f D) (f v)) (by
    intro n' Δ' g i t y prod div sum
    rw [divRename]
    exact cross (F.map i) (m'.map i) (pad (Values.num i nx) (by decide)) (Values.num i nv')
      (Unpair.prodMap i dx) (Unpair.prodMap i bv') prod div (.inl sum))
  have down := oneWay F b' m' c (Values.num k nl) (carry k il) (divSizeSmall (f D) (f v)) (by
    intro n' Δ' g i t y prod div sum
    rw [divRename]
    exact cross (F.map i) (m'.map i) (pad (Values.num i nx) (by decide)) (Values.num i nv')
      (Unpair.prodMap i dx) (Unpair.prodMap i bv') prod div (.inr sum))
  exact pad (Unpair.splitAt cases up down (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOther

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialStage
section


/-! # Prefix bits of a congruence table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

def Mark (H i r : Fin n) := andF (.mem i r) (.mem i H)

def Bit (D H i r v : Fin n) :=
  andF ((Div D v).imp (Mark H i r)) ((Mark H i r).imp (Div D v))

def Entry (M H r v i s z D : Fin n) :=
  (successor i s).imp ((prodF M s z).imp ((successor z D).imp (Bit D H i r v)))

def Stage (l M H r v : Fin n) :=
  HF.Formula.all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.all (.all (Entry M.succ.succ.succ.succ H.succ.succ.succ.succ r.succ.succ.succ.succ
      v.succ.succ.succ.succ 3 2 1 0))))))

def product (l M H r : Fin n) :=
  ex (andF (number 0) (Stage l.succ M.succ H.succ r.succ 0))

def productTest : HF.Formula 5 := product 1 2 3 0

theorem Mark.map (f : Fin n → Fin m) :
    rename f (Mark H i r) = Mark (f H) (f i) (f r) := by
  rw [Mark,Line.rename_and]
  rfl

theorem Bit.map (f : Fin n → Fin m) :
    rename f (Bit D H i r v) = Bit (f D) (f H) (f i) (f r) (f v) := by
  simp only [Bit,Line.rename_and,rename,Mark.map,divRename]

theorem Entry.map (f : Fin n → Fin m) :
    rename f (Entry M H r v i s z D) =
      Entry (f M) (f H) (f r) (f v) (f i) (f s) (f z) (f D) := by
  simp only [Entry,rename,Line.rename_prod,Bit.map]
  rfl

theorem Stage.map (f : Fin n → Fin m) :
    rename f (Stage l M H r v) = Stage (f l) (f M) (f H) (f r) (f v) := by
  simp only [Stage,rename,Line.rename_number,Entry.map]
  rfl

theorem product.map (f : Fin n → Fin m) :
    rename f (product l M H r) = product (f l) (f M) (f H) (f r) := by
  rw [product,Line.rename_ex,Line.rename_and,Line.rename_number,Stage.map]
  rfl

theorem Bit.size (D H i r v : Fin n) : depth (Bit D H i r v) ≤ 170 := by
  simp only [Bit,depth_and,depth,Mark,MP.Witness.Reach.Pure.Div,depth_ex,AddAdvance.numDepth,Unpair.prodDepth]
  decide

theorem Entry.size (M H r v i s z D : Fin n) : depth (Entry M H r v i s z D) ≤ 180 := by
  have := Bit.size D H i r v
  simp only [Entry,depth,AddAdvance.succDepth,Unpair.prodDepth]
  omega

theorem Stage.size (l M H r v : Fin n) : depth (Stage l M H r v) ≤ 200 := by
  have := Entry.size M.succ.succ.succ.succ H.succ.succ.succ.succ r.succ.succ.succ.succ
    v.succ.succ.succ.succ 3 2 1 0
  simp only [Stage,depth,AddAdvance.numDepth]
  omega

theorem product.size (l M H r : Fin n) : depth (product l M H r) ≤ 210 := by
  have := Stage.size l.succ M.succ H.succ r.succ 0
  rw [product,depth_ex,depth_and,AddAdvance.numDepth]
  omega

theorem productDepth : depth productTest ≤ 210 := product.size ..

theorem product.intro (nv : Pf Γ (number v) 512) (h : Pf Γ (Stage l M H r v) d) :
    Pf Γ (product l M H r) (max 512 d+36) := by
  have t : Build Γ (product l M H r) AddSeed.K (max 512 d + 36) := by
    unfold product
    apply Build.one (d:=max 512 d + 24) v
    rw [Line.rename_and,Line.rename_number,Stage.map]
    exact (done nv).and (done h)
  exact t (fit ((product.size ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead
section


/-! # Uniform testing of a finite table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ h => List.mem_map_of_mem h

theorem Stage.intro (l M H r v : Fin n)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i s z D, Mod Δ (g M) i s z D → Pf Δ (.mem i (g l)) 0 →
        Pf Δ (Bit D (g H) i (g r) (g v)) d) :
    Pf Γ (Stage l M H r v) (d+32) := by
  let N := number (0 : Fin (n+1))
  let L := HF.Formula.mem 0 l.succ
  let Θ := L :: N :: Γ.map (rename Fin.succ)
  let a := Force.comp (Values.bind Γ N) (Force.addContext _ L)
  let j := Force.comp (fresh Θ) (Force.comp (fresh _) (fresh _))
  let S := successor (3 : Fin (n+4)) 2
  let T := prodF M.succ.succ.succ.succ 2 1
  let Z := successor (1 : Fin (n+4)) 0
  let k := Force.comp j (Force.comp (Force.addContext _ S)
    (Force.comp (Force.addContext _ T) (Force.addContext _ Z)))
  have h : Pf Θ N 0 := get (.tail _ List.mem_cons_self)
  have t : Pf Θ L 0 := get List.mem_cons_self
  have b := body (Force.comp a k) 3 2 1 0
    ⟨pad (Values.num k h) (by decide),get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩ (carry k t)
  apply b.impI.impI.impI.allI.allI.allI.impI.impI.allI.enlarge _ (by omega)
  have := Bit.size (0 : Fin (n+4)) H.succ.succ.succ.succ 3 r.succ.succ.succ.succ v.succ.succ.succ.succ
  simp only [price,depth,S,T,Z,N,L,Unpair.prodDepth,AddAdvance.succDepth,
    AddAdvance.numDepth,AddSeed.K,GroundMatrix.Terms.Addition.cap,Function.comp_apply,id_eq]
  omega

theorem Stage.hit (stage : Pf Γ (Stage l M H r v) 0)
    (m : Mod Γ M i s z D) (il : Pf Γ (.mem i l) 0) :
    Pf Γ (Bit D H i r v) 1000 := by
  have y := (stage.allE i).enlarge (max_le le_rfl (fit ((Stage.size ..).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,Entry.map] at y
  let A := HF.Formula.all (.all (.all (Entry M.succ.succ.succ H.succ.succ.succ
    r.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0)))
  have u : Pf Γ A 514 := ap (ap y m.ni) il
  have a : price A ≤ AddSeed.K := fit (by
    have := Entry.size M.succ.succ.succ H.succ.succ.succ r.succ.succ.succ v.succ.succ.succ
      i.succ.succ.succ 2 1 0
    simp only [A,depth]; omega)
  have t := (u.allE s).enlarge (max_le le_rfl a) le_rfl
  simp only [rename,Entry.map] at t
  let B := HF.Formula.all (.all (Entry M.succ.succ H.succ.succ r.succ.succ v.succ.succ
    i.succ.succ s.succ.succ 1 0))
  have b : price B ≤ AddSeed.K := fit (by
    have := Entry.size M.succ.succ H.succ.succ r.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0
    simp only [B,depth]; omega)
  have g := ((show Pf Γ B 516 from t).allE z).enlarge (max_le le_rfl b) le_rfl
  simp only [rename,Entry.map] at g
  let C := HF.Formula.all (Entry M.succ H.succ r.succ v.succ i.succ s.succ z.succ 0)
  have c : price C ≤ AddSeed.K := fit (by
    have := Entry.size M.succ H.succ r.succ v.succ i.succ s.succ z.succ 0
    simp only [C,depth]; omega)
  have h := ((show Pf Γ C 518 from g).allE D).enlarge (max_le le_rfl c) le_rfl
  rw [Entry.map] at h
  exact pad (ap (ap (ap h m.first) m.product) m.last) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStart
section



/-! # An empty initial segment has the all-zero bit pattern -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open MP.Witness.Reach.Pure (Mod)
variable {r D H : Fin n}

private theorem vacuous (u : Pf Γ .bot d) (cost : depth p ≤ 200) : Pf Γ p (d+10) := by
  apply (extra (p.imp .bot) u).impI.classical.enlarge _ le_rfl
  simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

private theorem initialBit (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (.mem x M) 0) (ez : Pf Γ (empty r) 24)
    (one : Pf Γ (successor r v) 0) (nv : Pf Γ (number v) 512) (H : Fin n) :
    Pf Γ (Bit D H i r v) (2^230+64) := by
  let P := Div D v
  let Q := Mark H i r
  have ps : depth P ≤ 200 := divSizeSmall ..
  have qs : depth Q ≤ 200 := of_decide_eq_true rfl
  have no := notOne (A.map (Force.addContext Γ P)) (m.map (Force.addContext Γ P))
    (extra P nv) (extra P p) (extra P ez) (extra P one) (get List.mem_cons_self)
  have never : Pf (Q::Γ) ((HF.Formula.mem i r).imp .bot) 26 :=
    ((extra Q ez).allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have h : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have bad := ap never (h.left (of_decide_eq_true rfl))
  have f : Pf Γ (P.imp Q) (2^230+12) := (vacuous no qs).impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have g : Pf Γ (Q.imp P) 39 := (vacuous bad ps).impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (f.andI g (fit ((Bit.size ..).trans (by decide)))) (by decide)

theorem product.start (A : Base Γ) (ez : Pf Γ (empty r) 24)
    (nr : Pf Γ (number r) 512) (p : Pf Γ (.mem x M) 0) (l H : Fin n) :
    Pf Γ (product l M H r) (2^231) := by
  refine pad (Values.pickSucc (p:=product l M H r) (e:=2^230+200)
    A.facts.data nr ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e v nv t
  rw [product.map]
  let S := successor (f r) v
  have a := Force.comp e (Force.addContext Δ S)
  have stage : Pf (S::Δ) (Stage (f l) (f M) (f H) (f r) v) (2^230+96) := by
    refine Stage.intro (d:=2^230+64) _ _ _ _ _ ?_
    intro b Ξ g j i s z D h _
    have m := Force.comp a j
    have one : Pf (S::Δ) S 0 := get List.mem_cons_self
    exact initialBit (A.map m) h (carry m p) (r:=g (f r)) (carry m ez)
      (Values.succMap j one) (Values.num j (pad (extra S nv) (by decide))) (g (f H))
  exact pad (product.intro (pad nv (by decide)) (stage.inlineProof t)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStart

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiple
section



/-! # Common multiple by one Separation instance

The case split and the multiplication step use only the arithmetic
base. The ambient proof supplies induction for the one predicate
"there is a positive common multiple through this index".
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U : Fin n}

def multipleTest : HF.Formula 5 := existsCommon 0

theorem multipleDepth : depth multipleTest ≤ 250 := existsCommon.size _

theorem multipleDepthSmall : depth multipleTest ≤ 210 := by decide +kernel

private theorem testAt (σ : Fin 4 → Fin n) (l : Fin n) :
    Strong.test multipleTest σ l = existsCommon l := by
  rw [Strong.test,multipleTest,existsCommon.map]
  rfl

private theorem beginMultiple (A : Base Γ)
    (ez : Strong.Pf Γ (empty i) 24) (ni : Strong.Pf Γ (number i) 512) :
    Strong.Pf Γ (existsCommon i) (2^228+3000) := by
  let P := empty i
  let Q := number i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have t := existsCommon.start (i:=i) (A.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad ((h.inlineProof (Strong.extra P ni)).inlineProof ez) (by decide)

private theorem stepMultiple (A : Base Γ) (s : Strong.Pf Γ (successor i j) 24)
    (ni : Strong.Pf Γ (number i) 512) (nj : Strong.Pf Γ (number j) 512)
    (u : Strong.Pf Γ (existsCommon i) 51) :
    Strong.Pf Γ (existsCommon j) (2^228+3000) := by
  let P := successor i j
  let N := number i
  let Q := number j
  let R := existsCommon i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  have f := Force.comp (Force.addContext (N::P::Γ) Q) (Force.addContext (Q::N::P::Γ) R)
  have t := existsCommon.next (i:=i) (j:=j) (A.map (Force.comp e f))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := h.inlineProof (Strong.extra Q (Strong.extra N (Strong.extra P u)))
  have z := w.inlineProof (Strong.extra N (Strong.extra P nj))
  exact Strong.pad ((z.inlineProof (Strong.extra P ni)).inlineProof s) (by decide)

theorem multiple (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (nl : Strong.Pf Γ (number l) 512) :
    Strong.Pf Γ (existsCommon l) (2^229) := by
  let σ : Fin 4 → Fin n := fun _ => l
  have a : Strong.Cases Γ multipleTest σ (2^228+3000) :=
    ⟨multipleDepth.trans (by decide),by
      intro m Δ f e i z ni
      rw [testAt]
      exact beginMultiple (A.map e) z ni,by
      intro m Δ f e i j s ni nj ih
      rw [testAt] at ih ⊢
      exact stepMultiple (A.map e) s ni nj ih⟩
  refine Strong.pad (Strong.withDomain (d:=2^228+3648) G.site.region
    (p:=existsCommon l) ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (Values.closedMap ext paid)
    (y:=f l) (Strong.carry ext nl)
  rw [testAt] at u
  rw [existsCommon.map]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiple

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleInduct
section



/-! # Induction for the code of a finite set of bits

The length, common multiple and set are parameters in the Separation
test. Only the index up to which the code agrees with the set varies.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

def NextProduct : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {l M H r j : Fin n},
    Base Γ → Pf Γ (number l) 512 → Pf Γ (number M) 512 →
    Pf Γ (number r) 512 → Pf Γ (number j) 512 → Pf Γ (successor r j) 0 →
    Pf Γ (Common l M) 0 → Pf Γ (product l M H r) 0 →
    Pf Γ (product l M H j) (2^232+2^229+1000000)

private theorem evaluate (σ : Fin 4 → Fin n) (r : Fin n) :
    Strong.test productTest σ r = product (σ 0) (σ 1) (σ 2) r := by
  rw [Strong.test,productTest,product.map]
  rfl

private theorem beginProduct (A : Base Γ)
    (ez : Strong.Pf Γ (empty i) 24) (ni : Strong.Pf Γ (number i) 512)
    (p : Pf Γ (.mem x M) 0) (l H : Fin n) :
    Strong.Pf Γ (product l M H i) (2^232+2^229+1010000) := by
  let P := empty i
  let Q := number i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have t := product.start (r:=i) (A.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra Q (extra P p)) l H
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad ((h.inlineProof (Strong.extra P ni)).inlineProof ez) (by decide)

private theorem stepProduct (next : NextProduct) (A : Base Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512) (h : Pf Γ (Common l M) 0)
    (s : Strong.Pf Γ (successor i j) 24)
    (ni : Strong.Pf Γ (number i) 512) (nj : Strong.Pf Γ (number j) 512)
    (u : Strong.Pf Γ (product l M H i) 51) :
    Strong.Pf Γ (product l M H j) (2^232+2^229+1010000) := by
  let P := successor i j
  let N := number i
  let Q := number j
  let R := product l M H i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  have f := Force.comp (Force.addContext (N::P::Γ) Q) (Force.addContext (Q::N::P::Γ) R)
  have t := next (r:=i) (j:=j) (H:=H) (A.map (Force.comp e f))
    (extra R (extra Q (extra N (extra P nl)))) (extra R (extra Q (extra N (extra P nm))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (extra R (extra Q (extra N (extra P h)))) (get List.mem_cons_self)
  have res := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := res.inlineProof (Strong.extra Q (Strong.extra N (Strong.extra P u)))
  have z := w.inlineProof (Strong.extra N (Strong.extra P nj))
  exact Strong.pad ((z.inlineProof (Strong.extra P ni)).inlineProof s) (by decide)

theorem checkedInductionOf (next : NextProduct) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (h : Pf Γ (Common l M) 0) (p : Pf Γ (.mem x M) 0)
    (H r : Fin n) (nr : Strong.Pf Γ (number r) 512) :
    Strong.Pf Γ (product l M H r) (2^232+2^229+2000000) := by
  let σ := Source.Forcing.Decoder.four l M H l
  have a : Strong.Cases Γ productTest σ (2^232+2^229+1010000) :=
    ⟨productDepth.trans (by decide),by
      intro m Δ f e i z ni
      rw [evaluate]
      exact beginProduct (A.map e) z ni (carry e p) (f l) (f H),by
      intro m Δ f e i j s ni nj ih
      rw [evaluate] at ih ⊢
      have u := carry e h
      rw [Common.map] at u
      exact stepProduct (l:=f l) (M:=f M) (H:=f H) next (A.map e) (Values.num e nl) (Values.num e nm) u s ni nj ih⟩
  refine Strong.pad (Strong.withDomain (d:=2^232+2^229+1010648) G.site.region
    (p:=product l M H r) ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (Values.closedMap ext paid)
    (y:=f r) (Strong.carry ext nr)
  rw [evaluate] at u
  rw [product.map]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAt
section


/-! # Opening the positive common multiple in the working context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U : Fin n}

private theorem underPositive (h : Strong.Pf Γ (Nonzero M) 48) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, Pf Δ (empty z) 0 → Pf Δ (.mem z (g M)) 0 → Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (d+100) := by
  let Z := empty (0 : Fin (n+1))
  let B := HF.Formula.mem 0 M.succ
  let P := andF Z B
  let Δ := P :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) B))
  have b := body a 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have r : price P ≤ Strong.K := of_decide_eq_true rfl
  have w := (b.inlineProof (Strong.extra Z (u.right r))).inlineProof (u.left r)
  exact Strong.pad (h.exE (p:=P) (q:=q) w (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

theorem multipleAt (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (nl : Strong.Pf Γ (number l) 512) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ M z, Pf Δ (number M) 0 → Pf Δ (empty z) 0 → Pf Δ (.mem z M) 0 →
        Pf Δ (Common (g l) M) 0 → Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (max d (2^229)+256) := by
  let N := number (0 : Fin (n+1))
  let C := Common l.succ 0
  let W := andF (Nonzero 0) C
  let P := andF N W
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) C))
  have a : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have sm : depth C ≤ 220 := Common.size ..
  have sb : depth W ≤ 230 := by
    have := Nonzero.size (0 : Fin (n+1))
    rw [show W = andF (Nonzero 0) C by rfl,depth_and]
    omega
  have p : price P ≤ Strong.K := Strong.fit (by
    rw [show P = andF N W by rfl,depth_and,show depth N = 19 by rfl];omega)
  have w := a.right p
  have wr := Strong.fit (sb.trans (show 230 ≤ 4000 by decide))
  have t : Strong.Pf (C::N::Δ) (rename Fin.succ q) (d+100) := by
    refine underPositive (M:=0) (Strong.extra C (Strong.extra N (w.left wr)))
      (by rw [depth_rename]; exact sq) ?_
    intro r Θ f e z ez zm
    have nc : Pf (C::N::Δ) C 0 := get List.mem_cons_self
    have nn : Pf (C::N::Δ) N 0 := get (.tail _ List.mem_cons_self)
    have u := carry e nc
    unfold C at u
    rw [Common.map] at u
    rw [Line.rename_comp]
    exact body (Force.comp j e) (f 0) z (Values.num e nn) ez zm u
  have res := (t.inlineProof (Strong.extra N (w.right wr))).inlineProof (a.left p)
  exact Strong.pad ((multiple A G paid nl).exE (p:=P) (q:=q) res
    (Strong.room ((existsCommon.size ..).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleBuild
section



/-! # Reading the product induction at the length of the entire table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

theorem product.openAt (h : Strong.Pf Γ (product l M H r) e) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ v, Pf Δ (number v) 0 → Pf Δ (Stage (g l) (g M) (g H) (g r) v) 0 →
        Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (max d e + 100) := by
  let N := number (0 : Fin (n+1))
  let S := Stage l.succ M.succ H.succ r.succ 0
  let P := andF N S
  let Δ := P :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) S))
  have b := body a 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have t : depth S ≤ 200 := Stage.size ..
  have bP : depth P ≤ 210 := by
    rw [show P = andF N S by rfl,depth_and,show depth N = 19 by rfl]
    omega
  have pc := Strong.fit (bP.trans (show 210 ≤ 4000 by decide))
  have w := (b.inlineProof (Strong.extra N (u.right pc))).inlineProof (u.left pc)
  exact Strong.pad (h.exE (p:=P) (q:=q) w
    (Strong.room ((product.size ..).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem buildOf (next : NextProduct) (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (H : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, Pf Δ (number M) 0 → Pf Δ (number v) 0 →
        Pf Δ (Stage (f l) M (f H) (f l) v) 0 → Strong.Pf Δ (rename f q) d) :
    Strong.Pf Γ q (max d (2^232+2^230)+10000) := by
  refine Strong.pad (multipleAt (d:=max d (2^232+2^229+2000000)+100) A G pay₁
    (nl.enlarge (by decide) le_rfl) sq ?_) (by omega)
  intro m Δ f a M z nm _ pos common
  have h := checkedInductionOf next (A.map a) (G.map a) (Values.closedMap a pay₂)
    (Values.num a nl) (pad nm (by decide)) common pos (f H) (f l)
    ((Values.num a nl).enlarge (by decide) le_rfl)
  refine product.openAt (d:=d) h (by rw [depth_rename]; exact sq) ?_
  intro l' Θ g e v nv table
  rw [Line.rename_comp]
  exact body (Force.comp a e) (g M) v (Values.num e nm) nv table

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialFactor
section


/-! # Choosing the next modulus and product -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem mul (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Pf Δ (number z) 512 → Pf Δ (prodF (g x) (g y) z) 0 →
        Pf Δ (rename g q) d) : Pf Γ q (max (2^227) d+100) := by
  refine pad (Values.pick (e:=24+d) Values.mulSize (A.facts.data.mulAt nx ny) sq ?_) (by omega)
  intro m Δ f e z nz p
  let P := prodF (f x) (f y) z
  have a := body (Force.comp e (Force.addContext Δ P)) z (pad (extra P nz) (by decide))
    (get List.mem_cons_self)
  exact a.inlineProof p

theorem pickFactor (A : Base Γ) (nr : Pf Γ (number r) 512) (nm : Pf Γ (number M) 512)
    (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0) (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z D, Mod Δ (g M) (g r) (g j) z D → Pf Δ (number D) 512 →
        Pf Δ (rename g q) d) : Pf Γ q (max (2^227) d+500) := by
  refine pad (mul (d:=max 732 d+100) A nm nj sq ?_) (by omega)
  intro m Δ f e z nz p
  refine pad (Values.pickSucc (e:=24+d) (A.map e).facts.data nz
    (by rw [depth_rename]; exact sq) ?_) (by omega)
  intro k Θ g t D nd st
  rw [Line.rename_comp]
  let S := successor (g z) D
  let u := Force.comp t (Force.addContext Θ S)
  have v : Force.extend (g ∘ f) Γ (S::Θ) := Force.comp e u
  have hh : Mod (S::Θ) (g (f M)) (g (f r)) (g (f j)) (g z) D :=
    ⟨Values.num u (Values.num e nr),Values.succMap u (Values.succMap e sj),Unpair.prodMap u p,get List.mem_cons_self⟩
  have a := body v (g z) D hh (pad (extra S nd) (by decide))
  exact a.inlineProof st

theorem pickProduct (A : Base Γ) (nr : Pf Γ (number r) 512) (nm : Pf Γ (number M) 512)
    (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0) (nv : Pf Γ (number v) 512)
    (sq : depth q ≤ 4000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z D w, Mod Δ (g M) (g r) (g j) z D → Pf Δ (number w) 512 →
        Pf Δ (prodF D (g v) w) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (max (2^227) d+1000) := by
  refine pad (pickFactor (d:=max (2^227) d+100) A nr nm nj sj sq ?_) (by omega)
  intro m Δ f e z D b nd
  refine mul (A.map e) nd (Values.num e nv) (by rw [depth_rename]; exact sq) ?_
  intro k Θ g t w nw p
  rw [Line.rename_comp]
  exact body (Force.comp e t) (g z) (g D) w (b.map t) nw p

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialFactor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSkip
section


/-! # Extending the table at an unset address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

theorem Mark.forward (sj : Pf Γ (successor r j) 0) (m : Pf Γ (Mark H i r) d) :
    Pf Γ (Mark H i j) (max 282 (d+37)+25) := by
  have a := m.left (of_decide_eq_true rfl)
  have b := m.right (of_decide_eq_true rfl)
  have t : Pf Γ (orF (.mem i r) (.eq i r)) (d+37) :=
    Unpair.left a (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have h := ap (AddAdvance.successorTest (pad sj (by decide)) i).2 t
  exact pad (h.andI b (of_decide_eq_true rfl)) (by omega)

theorem Mark.reverse (sj : Pf Γ (successor r j) 0)
    (bad : Pf Γ ((HF.Formula.eq i r).imp ((HF.Formula.mem i H).imp .bot)) 100)
    (m : Pf Γ (Mark H i j) d) : Pf Γ (Mark H i r) (max 282 (d+24)+100) := by
  have a := m.left (of_decide_eq_true rfl)
  have b := m.right (of_decide_eq_true rfl)
  have t := ap (AddAdvance.successorTest (pad sj (by decide)) i).1 a
  let N := (HF.Formula.mem i r).imp .bot
  have eq := ap (extra N t) (get (d:=0) List.mem_cons_self)
  have h := ap (ap (extra N bad) eq) (extra N b)
  have k := h.impI.classical.enlarge (show _ ≤ AddSeed.K from of_decide_eq_true rfl) le_rfl
  exact pad (k.andI b (of_decide_eq_true rfl)) (by omega)

theorem Bit.read (h : Pf Γ (Bit D H i r v) d) (p : Pf Γ (Div D v) e) :
    Pf Γ (Mark H i r) (max (d+24) e + 1) :=
  ap (h.left (fit ((Bit.size ..).trans (by decide)))) p

theorem Bit.write (h : Pf Γ (Bit D H i r v) d) (p : Pf Γ (Mark H i r) e) :
    Pf Γ (Div D v) (max (d+24) e + 1) :=
  ap (h.right (fit ((Bit.size ..).trans (by decide)))) p

private theorem advance (A : Base Γ) (sj : Pf Γ (successor r j) 0)
    (il : Pf Γ (.mem i l) 0) (skip : Pf Γ ((Mark H r l).imp .bot) 0)
    (a : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i j v) 2000 := by
  let E := HF.Formula.eq i r
  let X := HF.Formula.mem i H
  have bad : Pf Γ (E.imp (X.imp .bot)) 100 := by
    have g := (A.facts.data.basis.env.push E).push X
    have eq : Pf (X::E::Γ) E 0 := get (.tail _ List.mem_cons_self)
    have t := ap (g.mem eq (g.refl H)) (get (d:=0) List.mem_cons_self)
    have u := ap (g.mem eq (g.refl l)) (extra X (extra E il))
    have x := ap (extra X (extra E skip)) (u.andI t (of_decide_eq_true rfl))
    exact x.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  let P := Div D v
  let Q := Mark H i j
  have lhs := Mark.forward (extra P sj) (Bit.read (extra P a) (get (d:=0) List.mem_cons_self))
  have rhs := Bit.write (extra Q a)
    (Mark.reverse (extra Q sj) (extra Q bad) (get (d:=0) List.mem_cons_self))
  have x : Pf Γ (P.imp Q) 1400 :=
    lhs.impI.enlarge (max_le le_rfl (fit (by
      have := divSizeSmall D v
      simp only [P,depth,Mark,depth_and]; omega))) (by decide)
  have y : Pf Γ (Q.imp P) 1400 :=
    rhs.impI.enlarge (max_le le_rfl (fit (by
      have := divSizeSmall D v
      simp only [Q,depth,Mark,depth_and]; omega))) (by decide)
  exact pad (x.andI y (fit ((Bit.size ..).trans (by decide)))) (by decide)

theorem Stage.skip (A : Base Γ) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Stage l M H r v) 0) (no : Pf Γ ((Mark H r l).imp .bot) 0) :
    Pf Γ (Stage l M H j v) 2032 := by
  refine Stage.intro (d:=2000) l M H j v ?_
  intro m Δ f e i s z D mod il
  have t := carry e h
  rw [Stage.map] at t
  have b := carry e no
  rw [rename,Mark.map] at b
  exact advance (A.map e) (Values.succMap e sj) il b (Stage.hit t mod il)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSkip

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSet
section


/-! # Setting the current bit by multiplication -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem sameSucc (A : Base Γ)
    (e : Pf Γ (.eq i r) 0) (x : Pf Γ (successor i s) 0) (y : Pf Γ (successor r a) 0) :
    Pf Γ (.eq a s) 1440 := by
  have E := A.facts.data.basis.env
  have m := Unpair.shiftSucc E (pad e (by decide)) (pad x (by decide))
  let S := successor r s
  exact (AddAdvance.sameSucc (b:=s) (E.push S) (extra S (pad y (by decide)))
    (get List.mem_cons_self)).inlineProof m

theorem sameFactor (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (eq : Pf Γ (.eq i r) 0) : Pf Γ (.eq B D) 30000 := by
  have E := A.facts.data.basis.env
  have t := sameSucc A eq m.first b.first
  have p := rewriteMul A (pad (E.refl M) (by decide)) (pad t (by decide))
    (pad (E.refl u) (by decide)) (pad b.product (by decide))
  let P := prodF M s u
  let e := Force.addContext Γ P
  have h := (Unpair.LeftProof.sameMul (u:=z) (v:=u) (x:=M) (y:=s)
    (A.map e).facts.data (A.map e).facts.compare
    (extra P (pad m.product (by decide))) (get List.mem_cons_self)).inlineProof p
  let Q := HF.Formula.eq z u
  have y := sameSucc (i:=z) (r:=u) (A.map (Force.addContext Γ Q)) (get List.mem_cons_self)
    (extra Q m.last) (extra Q b.last)
  exact pad (y.inlineProof h) (by decide)

theorem Bit.set (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (eq : Pf Γ (.eq i r) 0) (rh : Pf Γ (.mem r H) 0)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0) :
    Pf Γ (Bit D H i a w) 40000 := by
  have E := A.facts.data.basis.env
  have g := sameFactor A m b eq
  let T := HF.Formula.eq B D
  have y := rewriteMul (A.map (Force.addContext Γ T)) (get (p:=T) List.mem_cons_self)
    (extra T (pad (E.refl v) (by decide))) (extra T (pad (E.refl w) (by decide)))
    (extra T (pad p (by decide)))
  have t := divIntro nv (y.inlineProof g)
  have ij := ap (E.mem (E.symm eq) (E.refl a)) (AddAdvance.selfMember E (pad b.first (by decide)))
  have ih := ap (E.mem (E.symm eq) (E.refl H)) rh
  have h := ij.andI ih (of_decide_eq_true rfl)
  let P := Div D w
  let Q := Mark H i a
  have x : Pf Γ (P.imp Q) 35000 := by
    apply (extra P h).impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [P,depth,depth_and]
    omega
  have y : Pf Γ (Q.imp P) 35000 := by
    apply (extra Q t).impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [depth,Q,Mark,depth_and]
    omega
  exact pad (x.andI y (fit ((Bit.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSet

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSweep
section



/-! # Preservation of the prefix while setting the next table bit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem untouched (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (rl : Pf Γ (.mem r l) 0)
    (ne : Pf Γ ((HF.Formula.eq i r).imp .bot) 0)
    (t : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i a w) (2^232+2^229+10000) := by
  let P := Div D w
  let Q := Mark H i a
  let ep := Force.addContext Γ P
  have s := pull (w:=w) (A.map ep) (m.map ep) (b.map ep)
    (extra P h) (extra P nl) (extra P nv) (extra P p) (extra P il) (extra P rl)
    (extra P ne) (get List.mem_cons_self)
  have l := Mark.forward (extra P b.first) (Bit.read (extra P t) s)
  let X := HF.Formula.eq i r
  let Y := HF.Formula.mem i H
  have bad : Pf Γ (X.imp (Y.imp .bot)) 100 := by
    have g := ap (extra X ne) (get (d:=0) List.mem_cons_self)
    exact (extra Y g).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have g := Mark.reverse (extra Q b.first) (extra Q bad) (get (d:=0) List.mem_cons_self)
  have f := Bit.write (extra Q t) g
  let V := Div D v
  let e := Force.comp (Force.addContext Γ Q) (Force.addContext (Q::Γ) V)
  have y := (push (D:=D) (A.map e) (get List.mem_cons_self) (extra V (extra Q p))).inlineProof f
  have x : Pf Γ (P.imp Q) (2^232+2^229+6000) := by
    apply l.impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [P,depth,Mark,depth_and]
    omega
  have z : Pf Γ (Q.imp P) (2^232+2^229+6000) := by
    apply y.impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [depth,Q,Mark,depth_and]
    omega
  exact pad (x.andI z (fit ((Bit.size ..).trans (by decide)))) (by decide)

private theorem sweep (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (rl : Pf Γ (.mem r l) 0)
    (rh : Pf Γ (.mem r H) 0)
    (t : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i a w) (2^232+2^229+12000) := by
  let P := HF.Formula.eq i r
  let Q := P.imp .bot
  let e := Force.addContext Γ P
  let j := Force.addContext Γ Q
  have y := Bit.set (A.map e) (m.map e) (b.map e) (get List.mem_cons_self)
    (extra P rh) (extra P nv) (extra P p)
  have n := untouched (A.map j) (m.map j) (b.map j) (extra Q h) (extra Q nl)
    (extra Q nv) (extra Q p) (extra Q il) (extra Q rl) (get List.mem_cons_self) (extra Q t)
  have split : Pf Γ (orF P Q) 2 :=
    (get (Γ:=Q::Γ) (p:=Q) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (Unpair.splitAt split y n (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((Bit.size ..).trans (by decide))) (by decide)

theorem Stage.multiply (A : Base Γ) (b : Mod Γ M r a u B) (h : Pf Γ (Common l M) 0)
    (nl : Pf Γ (number l) 512) (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (rl : Pf Γ (.mem r l) 0) (rh : Pf Γ (.mem r H) 0) (t : Pf Γ (Stage l M H r v) 0) :
    Pf Γ (Stage l M H a w) (2^232+2^229+12032) := by
  refine Stage.intro (d:=2^232+2^229+12000) l M H a w ?_
  intro m Δ f e i s z D mod il
  have t' := carry e t
  have h' := carry e h
  rw [Stage.map] at t'
  rw [Common.map] at h'
  exact sweep (A.map e) mod (b.map e) h' (Values.num e nl) (Values.num e nv)
    (Unpair.prodMap e p) il (carry e rl) (carry e rh) (Stage.hit t' mod il)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSweep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialNext
section



/-! # Adjoining exactly the next marked modulus -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Hub.ClassCost
open private Unpair.prodDepth from Hub.CodeAddSeedMul

private theorem extend (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (nv : Pf Γ (number v) 512) (t : Pf Γ (Stage l M H r v) 0)
    (rl : Pf Γ (.mem r l) 0) (rh : Pf Γ (.mem r H) 0) :
    Pf Γ (product l M H j) (2^232+2^229+20000) := by
  refine pad (pickProduct (d:=2^232+2^229+15000) A nr nm nj sj nv
    ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e z D w b nw p
  have c := carry e h
  have u := carry e t
  rw [Common.map] at c
  rw [Stage.map] at u
  rw [product.map]
  have g := Stage.multiply (A.map e) b c (Values.num e nl) (Values.num e nv)
    p (carry e rl) (carry e rh) u
  exact pad (product.intro nw g) (by decide)

private theorem tick (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (nv : Pf Γ (number v) 512) (t : Pf Γ (Stage l M H r v) 0) :
    Pf Γ (product l M H j) (2^232+2^229+30000) := by
  let P := Mark H r l
  let N := P.imp .bot
  let L := HF.Formula.mem r l
  let R := HF.Formula.mem r H
  let e := Force.comp (Force.addContext Γ L) (Force.addContext (L::Γ) R)
  have w := extend (l:=l) (H:=H) (r:=r) (A.map e) (Values.num e nl) (Values.num e nm)
    (Values.num e nr) (Values.num e nj) (Values.succMap e sj) (extra R (extra L h))
    (Values.num e nv) (extra R (extra L t)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have y := w.weaken (Θ:=R::L::P::Γ) (by
    intro u i
    rcases List.mem_cons.mp i with rfl|i
    · exact List.mem_cons_self
    rcases List.mem_cons.mp i with rfl|i
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ i)))
  have a : Pf (P::Γ) P 0 := get List.mem_cons_self
  have positive := (y.inlineProof (extra L (a.right (of_decide_eq_true rfl)))).inlineProof
    (a.left (of_decide_eq_true rfl))
  have negative := product.intro (extra N nv) (Stage.skip (A.map (Force.addContext Γ N))
    (extra N sj) (extra N t) (get List.mem_cons_self))
  have split : Pf Γ (orF P N) 2 :=
    (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have s : depth (product l M H j) ≤ 200 := by
    have := Entry.size M.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ
      j.succ.succ.succ.succ.succ (0 : Fin (n+1)).succ.succ.succ.succ 3 2 1 0
    simp only [product,Stage,depth_ex,depth_and,AddAdvance.numDepth,depth]
    omega
  exact pad (Unpair.splitAt split positive negative (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) s) (by decide)

theorem product.next (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (u : Pf Γ (product l M H r) 0) :
    Pf Γ (product l M H j) (2^232+2^229+1000000) := by
  let N := number (0 : Fin (n+1))
  let T := Stage l.succ M.succ H.succ r.succ 0
  let R := andF N T
  let Θ := R :: Γ.map (rename Fin.succ)
  let e := Force.comp (Values.bind Γ R) (Force.addContext Θ T)
  have a : Pf Θ R 0 := get List.mem_cons_self
  have t : depth T ≤ 200 := Stage.size ..
  have cost : price R ≤ AddSeed.K := fit (by
    simp only [R,N,depth_and,AddAdvance.numDepth]
    omega)
  have y := carry e h
  rw [Common.map] at y
  have w := tick (H:=H.succ) (v:=0) (A.map e) (Values.num e nl) (Values.num e nm)
    (Values.num e nr) (Values.num e nj) (Values.succMap e sj) y
    (pad (extra T (a.left cost)) (by decide)) (get List.mem_cons_self)
  have z : Pf Θ (rename Fin.succ (product l M H j)) (2^232+2^229+30024) := by
    rw [product.map]
    exact (w.inlineProof (a.right cost)).enlarge le_rfl (by decide)
  exact pad (u.exE (p:=R) (q:=product l M H j) z
    (room ((product.size ..).trans (by decide)))
    (room ((product.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialNext

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAll
section



/-! # Product induction with the actual successor construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

private theorem nextProduct : NextProduct := by
  intro n Γ l M H r j A nl nm nr nj s h p
  exact product.next A nl nm nr nj s h p

theorem checkedInduction (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (h : Pf Γ (Common l M) 0) (p : Pf Γ (.mem x M) 0)
    (H r : Fin n) (nr : Strong.Pf Γ (number r) 512) :
    Strong.Pf Γ (product l M H r) (2^232+2^229+2000000) :=
  checkedInductionOf nextProduct A G paid nl nm h p H r nr

theorem build (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (H : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, Pf Δ (number M) 0 → Pf Δ (number v) 0 →
        Pf Δ (Stage (f l) M (f H) (f l) v) 0 → Strong.Pf Δ (rename f q) d) :
    Strong.Pf Γ q (max d (2^232+2^230)+10000) :=
  buildOf nextProduct A G pay₁ pay₂ nl H sq body

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAll

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest
section



/-! # Successful substitution requests shared by the logical axioms

A request records just the data for a positive test at any sufficiently
large search bound. A bound may be chosen after the derivation has been
transported. Term requests replace the substituend by zero, so that the
test checks that the term has no unbound occurrences.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)

structure Query (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (k : Nat) (t x y : Fin n) : Prop where
  large : k ≤ 1
  tag : ∃ j, k ≤ j ∧ j ≤ 31 ∧ Pf Γ (numeralF (f 5) j) 0
  ask : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L O l D M c o,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (number o) 0 →
    AddSeed.Pf Δ (numeralF o k) 0 → Small Δ L o (2^230) →
    ∃ a b z w, Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b z w ∧
      Fits Δ (queryStage.view (querySlots (g ∘ f) L O l D M c
        (if k = 0 then o else g t) o (g x) (g y) a b z w) Inst.ask) (2^231)

theorem Query.map {j : Nat} (h : Query Γ f j t x y) (e : Force.extend g Γ Δ) :
    Query Δ (g ∘ f) j (g t) (g x) (g y) := by
  obtain ⟨j',lo,hi,tag⟩ := h.tag
  have named := mapLit e tag
  exact ⟨h.large,⟨j',lo,hi,named⟩, fun i => h.ask (Force.comp e i)⟩

def transferCost := 2^232 + 2^231

/-- Use the two certified queries at a single extended stack. -/
def Substitute (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ t x y v τ, Query Γ f 0 t t t → Query Γ f 1 t x y →
    Pf Γ (number t) 512 → Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ (tripleF (f (site 4)) t (f 9) v) 0 →
    Pf Γ (.mem v (f (site 2))) 0 → Pf Γ (ordered v (f 9) τ) 24 →
    Pf Γ (.mem τ (f (site 2))) 24 →
    Pf Γ ((sat (f (site 2)) (f (site 3)) x τ).imp
      (sat (f (site 2)) (f (site 3)) y (f 9))) transferCost ∧
    Pf Γ ((sat (f (site 2)) (f (site 3)) y (f 9)).imp
      (sat (f (site 2)) (f (site 3)) x τ)) transferCost

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatch
section


/-! # Rows of a substitution table

Two stacks agree on all free variables, and on the bound slots strictly
below the current depth. When substitution is enabled, the next bound
slot on the left agrees with the chosen open term on the right.
Term comparison quantifies over both outputs, giving uniqueness as well
as transfer. Consequently the two directions of formula comparison use
the same term table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

/-- Every pair of outputs agrees. Term totality supplies existence. -/
def same (T s t a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (tripleF T.succ.succ a.succ.succ s.succ.succ 1)
    (.imp (tripleF T.succ.succ b.succ.succ t.succ.succ 0) (.eq 1 0))))

def variableAt (k : Nat) (T s t i : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (tagged k 0 i.succ)
    (same T.succ s.succ t.succ 0 0)))

def free (T s t : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (variableAt 1 T.succ s.succ t.succ 0))

def bound (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (variableAt 0 T.succ s.succ t.succ 0))

def hole (insert : Bool) (T s t z x : Fin n) : HF.Formula n :=
  if insert then .all (.imp (number 0) (.imp (tagged 0 0 z.succ)
    (same T.succ s.succ t.succ 0 x.succ)))
  else .imp .bot .bot

def aligned (insert : Bool) (U T x z s t : Fin n) : HF.Formula n :=
  andF (.mem s U) (andF (.mem t U)
    (andF (free T s t) (andF (bound T s t z) (hole insert T s t z x))))

def payload (form : Bool) (U T D s t a b : Fin n) : HF.Formula n :=
  if form then law (sat U D a s) (sat U D b t) else same T s t a b

def row (insert form : Bool) (U T D x z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (aligned insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0)
    (payload form U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ)))

theorem sameMap (g : Fin n → Fin m) :
    rename g (same T s t a b) = same (g T) (g s) (g t) (g a) (g b) := by
  simp only [same,rename,tripleMap]
  rfl

theorem variableMap (g : Fin n → Fin m) (j : Nat) :
    rename g (variableAt j T s t i) = variableAt j (g T) (g s) (g t) (g i) := by
  simp only [variableAt,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap]
  rfl

theorem freeMap (g : Fin n → Fin m) : rename g (free T s t) = free (g T) (g s) (g t) := by
  simp only [free,rename,Line.rename_number,variableMap]
  rfl

theorem boundMap (g : Fin n → Fin m) :
    rename g (bound T s t z) = bound (g T) (g s) (g t) (g z) := by
  simp only [bound,rename,variableMap]
  rfl

theorem holeMap (g : Fin n → Fin m) :
    rename g (hole insert T s t z x) = hole insert (g T) (g s) (g t) (g z) (g x) := by
  cases insert
  · rfl
  · simp only [hole,↓reduceIte,rename,Line.rename_number,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair,sameMap]
    rfl

theorem alignedMap (g : Fin n → Fin m) :
    rename g (aligned insert U T x z s t) =
      aligned insert (g U) (g T) (g x) (g z) (g s) (g t) := by
  simp only [aligned,Line.rename_and,rename,freeMap,boundMap,holeMap]

theorem payloadMap (g : Fin n → Fin m) :
    rename g (payload form U T D s t a b) =
      payload form (g U) (g T) (g D) (g s) (g t) (g a) (g b) := by
  cases form
  · exact sameMap g
  · simp only [payload,↓reduceIte,law,Line.rename_and,rename,MP.satMap]

theorem rowMap (g : Fin n → Fin m) :
    rename g (row insert form U T D x z a b) =
      row insert form (g U) (g T) (g D) (g x) (g z) (g a) (g b) := by
  simp only [row,rename,alignedMap,payloadMap]
  rfl

theorem sameSize (T s t a b : Fin n) : depth (same T s t a b) = 34 := by
  simp only [same,depth,GuardRewrite.Lookup.tripleDepth]
  rfl

theorem tagSmall (i : Nat) (h : i ≤ 1) (a z : Fin n) :
    depth (tagged i a z) ≤ 150 := by
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  have := literalSizeAll (0 : Fin (n+1)) i
  omega

theorem varSize (i : Nat) (h : i ≤ 1) (T s t z : Fin n) :
    depth (variableAt i T s t z) ≤ 158 := by
  have := tagSmall i h 0 z.succ
  simp only [variableAt,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem freeSize (T s t : Fin n) : depth (free T s t) ≤ 160 := by
  have := varSize 1 (by decide) T.succ s.succ t.succ 0
  simp only [free,depth,DecoderLookup.numberDepth]
  omega

theorem boundSize (T s t z : Fin n) : depth (bound T s t z) ≤ 160 := by
  have := varSize 0 (by decide) T.succ s.succ t.succ 0
  simp only [bound,depth]
  omega

theorem holeSize (insert : Bool) (T s t z x : Fin n) :
    depth (hole insert T s t z x) ≤ 158 := by
  have := tagSmall 0 (by decide) 0 z.succ
  cases insert <;>
    simp only [hole,↓reduceIte,Bool.false_eq_true,depth,DecoderLookup.numberDepth,sameSize] <;>
    omega

theorem alignedSize (insert : Bool) (U T x z s t : Fin n) :
    depth (aligned insert U T x z s t) ≤ 180 := by
  have := holeSize insert T s t z x
  have := boundSize T s t z
  have := freeSize T s t
  simp only [aligned,depth_and,depth]
  omega

theorem payloadSize (form : Bool) (U T D s t a b : Fin n) :
    depth (payload form U T D s t a b) ≤ 194 := by
  cases form <;> simp only [payload,Bool.false_eq_true,↓reduceIte,sameSize,
    law,depth_and,depth,satDepth] <;> decide

theorem rowSize (insert form : Bool) (U T D x z a b : Fin n) :
    depth (row insert form U T D x z a b) ≤ 197 := by
  have := alignedSize insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0
  have := payloadSize form U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ
  simp only [row,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatch

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply
section


/-! # Introducing and applying the comparison rows and term equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Hub.CodeRowMPContext
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Hub.ClassCost
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

theorem rowUse (h : Pf Γ (row insert form U T D x z a b) d)
    (w : Pf Γ (aligned insert U T x z s t) e) :
    Pf Γ (payload form U T D s t a b) (max d e+10) := by
  have sz := rowSize insert form U T D x z a b
  have u := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [row,depth] at sz
  have v := (u.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,alignedMap,payloadMap] at v
  exact pad (ap v w) (by omega)

theorem rowIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t,
    Pf Δ (aligned insert (g U) (g T) (g x) (g z) s t) 0 →
    Pf Δ (payload form (g U) (g T) (g D) s t (g a) (g b)) d) :
    Pf Γ (row insert form U T D x z a b) (d+10) := by
  let P := aligned insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have a₁ := body j 1 0 (get List.mem_cons_self)
  have sz := rowSize insert form U T D x z a b
  apply a₁.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

theorem sameUse {j : Nat} (h : Pf Γ (same T s t a b) d)
    (r : Pf Γ (tripleF T a s u) e) (k : Pf Γ (tripleF T b t v) j) :
    Pf Γ (.eq u v) (max d (max e j)+10) := by
  have n := (h.allE u).enlarge (max_le le_rfl (fit ((sameSize T s t a b).le.trans (by decide)))) le_rfl
  rw [rename] at n
  have w := (n.allE v).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename,GuardRewrite.Lookup.tripleDepth];decide))) le_rfl
  rw [Line.rename_comp,rename,tripleMap,rename,tripleMap,rename] at w
  exact pad (ap (ap w r) k) (by omega)

theorem sameIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ u v,
    Pf Δ (tripleF (g T) (g a) (g s) u) 0 → Pf Δ (tripleF (g T) (g b) (g t) v) 0 →
    Pf Δ (.eq u v) d) :
    Pf Γ (same T s t a b) (d+12) := by
  let P := tripleF T.succ.succ a.succ.succ s.succ.succ 1
  let Q := tripleF T.succ.succ b.succ.succ t.succ.succ 0
  let H := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ H := by
    intro p hp
    rw [← Line.rename_comp]
    exact List.mem_map_of_mem (List.mem_map_of_mem hp)
  have j := Force.comp i (Force.comp (Force.addContext H P) (Force.addContext (P::H) Q))
  have h := body j 1 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [P,Q,price,Strong.K,depth,GuardRewrite.Lookup.tripleDepth]
  decide

theorem freeIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i a, Pf Δ (number i) 0 → Pf Δ (number a) 0 →
    Pf Δ (tagged 1 a i) 0 → Pf Δ (same (g T) (g s) (g t) a a) d) :
    Pf Γ (free T s t) (d+14) := by
  let P := number (0 : Fin (n+1))
  let Q := number (0 : Fin (n+2))
  let R := tagged 1 (0 : Fin (n+2)) 1
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have u := body e 1 0 (extra R (Strong.raise Q (get List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 1 (by decide) (0 : Fin (n+2)) 1
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem holeIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ a, Pf Δ (number a) 0 →
    Pf Δ (tagged 0 a (g z)) 0 → Pf Δ (same (g T) (g s) (g t) a (g x)) d) :
    Pf Γ (hole true T s t z x) (d+8) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 0 (0 : Fin (n+1)) z.succ
  let H := P :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.addContext H Q)
  have u := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 0 (by decide) (0 : Fin (n+1)) z.succ
  apply u.impI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem zeroBound (h : Pf Γ (empty z) 0) (T s t : Fin n) : Pf Γ (bound T s t z) 24 := by
  let B := HF.Formula.mem 0 z.succ
  let E := (variableAt 0 T.succ s.succ t.succ 0).imp .bot
  have eq : Pf (B :: Γ.map (rename Fin.succ)) (empty z.succ) 0 := Strong.raise B h
  have bad : Pf (B :: Γ.map (rename Fin.succ)) .bot 3 :=
    ((eq.allE 0).mp (Deriv.hyp (p:=B) List.mem_cons_self)).enlarge
      (of_decide_eq_true rfl) le_rfl
  have sz := varSize 0 (by decide) T.succ s.succ t.succ 0
  apply (extra E bad).impI.classical.impI.allI.enlarge _ (by decide)
  simp only [E,B,price,Strong.K,depth]
  omega

theorem zeroAlign (h : Pf Γ (empty z) 0)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (sameFree : Pf Γ (free T s t) d) (slot : Pf Γ (hole insert T s t z x) e) :
    Pf Γ (aligned insert U T x z s t) (max d e+8400) := by
  have out := (done l).and ((done r).and ((done sameFree).and
    ((done (zeroBound h T s t)).and (done slot))))
  exact pad (out (fit ((alignedSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply
