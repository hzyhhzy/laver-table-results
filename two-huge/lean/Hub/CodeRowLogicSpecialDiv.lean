import Hub.CodeRowLogicOpen
import Hub.CodeJointLocalRow
import Hub.CodeRowMPReachSyntax
import Hub.CodeSetBlock
import Hub.CodeAddSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialDiv
section


/-! # Inductive arithmetic for a finite congruence table -/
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

/-- M is divisible by all the positive integers through l. -/
def Common (l M : Fin n) :=
  HF.Formula.all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.imp (successor 1 0) (Div 0 M.succ.succ)))))

theorem Common.map (f : Fin n → Fin m) :
    rename f (Common l M) = Common (f l) (f M) := by
  simp only [Common,rename,Line.rename_number,divRename]
  rfl

theorem Common.size (l M : Fin n) : depth (Common l M) ≤ 220 := by
  have h := divSizeSmall 0 M.succ.succ
  simp only [Common,depth,AddAdvance.succDepth,AddAdvance.numDepth]
  omega

theorem Common.hit (h : Pf Γ (Common l M) d) (ni : Pf Γ (number i) 512)
    (il : Pf Γ (.mem i l) 0) (succ : Pf Γ (successor i s) 0) :
    Pf Γ (Div s M) (max d 512 + 16) := by
  have y := (h.allE i).enlarge (max_le le_rfl (fit ((Common.size l M).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,divRename] at y
  let U := HF.Formula.all (.imp (successor i.succ 0) (Div 0 M.succ))
  have x : Pf Γ U (max d 512 + 4) := pad (ap (ap y ni) il) (by omega)
  have c : price U ≤ AddSeed.K := by
    have := divSizeSmall 0 M.succ
    apply fit
    simp only [U,depth,AddAdvance.succDepth]
    omega
  have w := (x.allE s).enlarge (max_le le_rfl c) le_rfl
  simp only [rename,divRename] at w
  exact pad (ap w succ) (by omega)

theorem Common.intro (l M : Fin n)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i s, Pf Δ (number i) 0 → Pf Δ (.mem i (g l)) 0 →
        Pf Δ (successor i s) 0 → Pf Δ (Div s (g M)) d) : Pf Γ (Common l M) (d+32) := by
  let N := number (0 : Fin (n+1))
  let J := HF.Formula.mem 0 l.succ
  let S := successor (1 : Fin (n+2)) 0
  let e := Force.comp (Force.comp (Values.bind Γ N)
    (Force.addContext (N :: Γ.map (rename Fin.succ)) J))
    (Values.bind _ S)
  have a : Pf (J::N::Γ.map (rename Fin.succ)) N 0 := get (.tail _ List.mem_cons_self)
  have b : Pf (J::N::Γ.map (rename Fin.succ)) J 0 := get List.mem_cons_self
  have y := body e 1 0 (Values.num (Values.bind _ S) a) (carry (Values.bind _ S) b)
    (get List.mem_cons_self)
  apply y.impI.allI.impI.impI.allI.enlarge _ (by omega)
  have := divSizeSmall 0 M.succ.succ
  simp only [N,J,S,price,depth,AddAdvance.succDepth,AddAdvance.numDepth,AddSeed.K,
    GroundMatrix.Terms.Addition.cap,Function.comp_apply,id_eq]
  omega

/-- Multiplication cannot erase a bit that was already set. -/
theorem push (A : Base Γ) (p : Pf Γ (Div D v) 0) (t : Pf Γ (prodF B v w) 0) :
    Pf Γ (Div D w) (2^228) := by
  refine pad (divOpen (e:=2^227+512) p ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k x nx dx
  rw [divRename]
  have F := A.map k
  have t' := Unpair.prodMap k t
  have z := F.facts.data.mulAt (MP.Ring.input t') (pad nx (by decide))
  refine pad (Values.pick (e:=2^227+48) Values.mulSize z
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m' Δ' g h q nq prod
  rw [divRename]
  exact pad (divIntro (pad nq (by decide))
    (rotate (F.map h) (Unpair.prodMap h dx) (Unpair.prodMap h t') prod)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialDiv

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStep
section


/-! # Adjoining the next factor of a common multiple

If x belongs to i+1, either x was an old index or x=i. In the first
case the old factor persists. In the second case it is exactly the
new factor.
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

private theorem atEnd (A : Base Γ) (nm : Pf Γ (number M) 512)
    (sj : Pf Γ (successor i j) 24) (p : Pf Γ (prodF j M v) 0)
    (e : Pf Γ (.eq x i) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (Div y v) 4000 := by
  have E := A.facts.data.basis.env
  have u := Unpair.shiftSucc E (pad e (by decide)) (pad s (by decide))
  let S := successor i y
  have q := (AddAdvance.sameSucc (b:=y) (E.push S) (extra S sj)
    (get List.mem_cons_self)).inlineProof u
  have r := rewriteMul A (pad q (by decide)) (pad (E.refl M) (by decide))
    (pad (E.refl v) (by decide)) (pad p (by decide))
  exact pad (divIntro nm r) (by decide)

private theorem atEarlier (A : Base Γ) (h : Pf Γ (Common i M) 0)
    (p : Pf Γ (prodF j M v) 0) (nx : Pf Γ (number x) 0)
    (xi : Pf Γ (.mem x i) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (Div y v) (2^228+528) := by
  let D := Div y M
  have q := Common.hit h (pad nx (by decide)) xi s
  exact (push (D:=y) (A.map (Force.addContext Γ D))
    (get List.mem_cons_self) (extra D p)).inlineProof q

theorem Common.next (A : Base Γ) (nm : Pf Γ (number M) 512)
    (sj : Pf Γ (successor i j) 24) (h : Pf Γ (Common i M) 0)
    (p : Pf Γ (prodF j M v) 0) : Pf Γ (Common j v) (2^228 + 600) := by
  refine pad (Common.intro (d:=2^228+552) j v ?_) (by decide)
  intro m Δ f e x y nx member sy
  let P := HF.Formula.mem x (f i)
  let Q := HF.Formula.eq x (f i)
  have w := Values.succMap e sj
  have pp := Unpair.prodMap e p
  have u := carry e h
  rw [Common.map] at u
  have lr := ap (AddAdvance.successorTest (pad w (by decide)) x).1 member
  have l := atEarlier (x:=x) (A.map (Force.comp e (Force.addContext Δ P)))
    (extra P u) (extra P pp) (extra P nx) (get List.mem_cons_self) (extra P sy)
  have r := atEnd (x:=x) (A.map (Force.comp e (Force.addContext Δ Q)))
    (extra Q (Values.num e nm)) (extra Q w) (extra Q pp) (get List.mem_cons_self) (extra Q sy)
  exact Unpair.splitAt lr l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall ..)

theorem Common.empty (ez : Pf Γ (LaverWA0.VonNeumannArithmetic.empty i) 24) (M : Fin n) :
    Pf Γ (Common i M) 100 := by
  refine pad (Common.intro (d:=60) i M ?_) (by decide)
  intro m Δ f e x y _ hx _
  have u : Pf Δ ((HF.Formula.mem x (f i)).imp .bot) 26 :=
    ((carry e ez).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let R := Div y (f M)
  apply (extra (R.imp .bot) (ap u hx)).impI.classical.enlarge _ (by decide)
  have : depth R ≤ 200 := divSizeSmall ..
  change max (max AddSeed.K (price ((R.imp .bot).imp .bot))) (price R) ≤ _
  simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialPositive
section


/-! # Multiplying by a successor preserves positivity -/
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

open private MP.Witness.Reach.Pure.rightNumber from Hub.CodeRowLogicOpen

theorem positive (A : Base Γ) (ni : Pf Γ (number i) 512) (s : Pf Γ (successor i j) 24)
    (w : Pf Γ (prodF j M v) 0) (p : Pf Γ (.mem z M) 0) : Pf Γ (.mem z v) (2^227) := by
  have F := A.facts
  have n := MP.Witness.Reach.Pure.rightNumber w
  have t := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference n ni
    (pad s (by decide)) (pad w (by decide))
  exact pad (MP.Strict.strictWeak F n (Commutative.mulNumber (pad w (by decide))) p t)
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialPositive

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiplePayload
section



/-! # Existence of a positive common multiple through a given length

The induction assertion keeps a witness to positivity and all
divisibility statements together. We use 1 at length zero and multiply
by the next length at each successor.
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

def Nonzero (M : Fin n) : HF.Formula n := ex (andF (empty 0) (.mem 0 M.succ))

def existsCommon (l : Fin n) :=
  ex (andF (number 0) (andF (Nonzero 0) (Common l.succ 0)))

theorem Nonzero.map (f : Fin n → Fin m) :
    rename f (Nonzero M) = Nonzero (f M) := rfl

theorem Nonzero.size (M : Fin n) : depth (Nonzero M) ≤ 20 := of_decide_eq_true rfl

theorem existsCommon.map (f : Fin n → Fin m) :
    rename f (existsCommon l) = existsCommon (f l) := by
  rw [existsCommon,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Nonzero.map,Common.map]
  rfl

theorem existsCommon.size (l : Fin n) : depth (existsCommon l) ≤ 250 := by
  have hc := Common.size l.succ 0
  have hn := Nonzero.size (0 : Fin (n+1))
  rw [existsCommon,depth_ex,depth_and,depth_and,AddAdvance.numDepth]
  omega

theorem Nonzero.intro (h : Pf Γ (empty i) 24) (m : Pf Γ (.mem i M) d) :
    Pf Γ (Nonzero M) (max 24 d + 36) := by
  have b : Build Γ (Nonzero M) AddSeed.K (max 24 d + 36) := by
    unfold Nonzero
    apply Build.one (d:=max 24 d + 24) i
    rw [Line.rename_and]
    exact (done h).and (done m)
  exact b (fit ((Nonzero.size ..).trans (by decide)))

theorem existsCommon.intro (nm : Pf Γ (number M) 512) (b : Pf Γ (Nonzero M) d)
    (h : Pf Γ (Common i M) e) : Pf Γ (existsCommon i) (max 512 (max d e+24)+36) := by
  have t : Build Γ (existsCommon i) AddSeed.K (max 512 (max d e + 24) + 36) := by
    unfold existsCommon
    apply Build.one (d:=max 512 (max d e + 24)+24) M
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Nonzero.map,Common.map]
    exact (done nm).and ((done b).and (done h))
  exact t (fit ((existsCommon.size ..).trans (by decide)))

theorem existsCommon.start (A : Base Γ) (ez : Pf Γ (empty i) 24) (ni : Pf Γ (number i) 512) :
    Pf Γ (existsCommon i) 1000 := by
  refine pad (Values.pickSucc (p:=existsCommon i) (e:=700) A.facts.data ni
    ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k v nv t
  rw [existsCommon.map]
  have m := AddAdvance.selfMember (A.map k).facts.data.basis.env (pad t (by decide))
  have ez' : Pf Δ (empty (f i)) 24 := carry k ez
  exact pad (existsCommon.intro (pad nv (by decide)) (Nonzero.intro ez' m)
    (Common.empty ez' v)) (by decide)

private theorem remains (A : Base Γ) (ni : Pf Γ (number i) 512)
    (s : Pf Γ (successor i j) 24) (m : Pf Γ (Nonzero M) 0) (p : Pf Γ (prodF j M v) 0) :
    Pf Γ (Nonzero v) (2^227+160) := by
  let R := andF (empty 0) (.mem 0 M.succ)
  let Θ := R :: Γ.map (rename Fin.succ)
  let P := HF.Formula.mem 0 M.succ
  have e := Force.comp (bind Γ R) (Force.addContext Θ P)
  have w : Pf Θ R 0 := get List.mem_cons_self
  have t := positive (z:=0) (A.map e) (Values.num e ni) (Values.succMap e s)
    (Unpair.prodMap e p) (get List.mem_cons_self)
  have u := t.inlineProof (w.right (of_decide_eq_true rfl))
  have b := Nonzero.intro (w.left (of_decide_eq_true rfl)) u
  exact pad (m.exE (p:=R) (q:=Nonzero v) b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem advance (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) (s : Pf Γ (successor i j) 24)
    (nm : Pf Γ (number M) 512) (m : Pf Γ (Nonzero M) 0) (h : Pf Γ (Common i M) 0) :
    Pf Γ (existsCommon j) (2^228+1000) := by
  refine pad (Values.pick (p:=existsCommon j) (e:=2^228+850) Values.mulSize
    (A.facts.data.mulAt nj nm) ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro n' Δ f ext v nv t
  rw [existsCommon.map]
  let P := prodF (f j) (f M) v
  have r := Force.comp ext (Force.addContext Δ P)
  have u := carry r h
  rw [Common.map] at u
  have a : Pf (P::Δ) P 0 := get List.mem_cons_self
  have mm : Pf (P::Δ) (Nonzero (f M)) 0 := carry r m
  have b := remains (A.map r) (Values.num r ni) (Values.succMap r s) mm a
  have c := Common.next (A.map r) (Values.num r nm) (Values.succMap r s) u a
  exact pad ((existsCommon.intro (pad (extra P nv) (by decide)) b c).inlineProof t) (by decide)

theorem existsCommon.next (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) (s : Pf Γ (successor i j) 24)
    (w : Pf Γ (existsCommon i) 0) : Pf Γ (existsCommon j) (2^228+1300) := by
  let N := number (0 : Fin (n+1))
  let B := Nonzero (0 : Fin (n+1))
  let H := Common i.succ 0
  let R := andF N (andF B H)
  let Θ := R :: Γ.map (rename Fin.succ)
  have e := Force.comp (bind Γ R)
    (Force.comp (Force.addContext Θ B) (Force.addContext (B::Θ) H))
  have ur : Pf Θ R 0 := get List.mem_cons_self
  have db : depth B ≤ 20 := Nonzero.size ..
  have dh : depth H ≤ 220 := Common.size ..
  have r : price R ≤ AddSeed.K := fit (by rw [show R = andF N (andF B H) by rfl,
    depth_and,depth_and,show depth N = 19 by rfl]; omega)
  have rc : price (andF B H) ≤ AddSeed.K := fit (by rw [depth_and];omega)
  have v := advance (M:=0) (A.map e) (Values.num e ni) (Values.num e nj) (Values.succMap e s)
    (pad (extra H (extra B (ur.left r))) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have a := ur.right r
  have q := (v.inlineProof (extra B (a.right rc))).inlineProof (a.left rc)
  have use : Pf Θ (rename Fin.succ (existsCommon j)) (2^228+1096) := by
    rw [existsCommon.map]
    exact q
  exact pad (w.exE (p:=R) (q:=existsCommon j) use
    (room ((existsCommon.size ..).trans (by decide)))
    (room ((existsCommon.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiplePayload

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteParseMultiple
section


/-! # A common multiple from the inductive set available before parsing

The set witnessing infinity may have non-numerical members. Separate
the numerical indices that already have a common multiple, so the
successor step has the arithmetic guard it needs. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

def state (i : Fin n) := andF (number i) (existsCommon i)

def test := Values.test (state 0) (1 : Fin 5) 0

theorem testDepth : depth test ≤ 210 := by
  rw [test,Values.test,depth_rename]
  decide +kernel

private theorem stateDepth (i : Fin n) : depth (state i) ≤ 1000 := by
  have a := existsCommon.size i
  rw [state,depth_and,AddAdvance.numDepth]
  omega

private theorem testAt (x i : Fin n) : Values.test (state 0) x i = state i := by
  rw [Values.test,state,Line.rename_and,Line.rename_number,existsCommon.map]
  rfl

private theorem advance (A : Base Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (state i) 51) : Pf Γ (state j) (2^229) := by
  let H := number j
  let E := existsCommon i
  let t := Force.comp (Force.addContext Γ H) (Force.addContext (H::Γ) E)
  have ni := pad (h.left (fit ((stateDepth ..).trans (by decide)))) (by decide : 51+24 ≤ 512)
  have nj := AddAdvance.isSuccNumber A.facts.data.basis.env ni s
  have old := h.right (fit ((stateDepth ..).trans (by decide)))
  have new := existsCommon.next (i:=i) (j:=j) (A.map t) (extra E (extra H ni))
    (get (.tail _ List.mem_cons_self)) (extra E (extra H s)) (get List.mem_cons_self)
  have out := (new.inlineProof (extra H old)).inlineProof nj
  exact pad (nj.andI out (fit ((stateDepth j).trans (by decide)))) (by decide)

theorem multiple (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ)
    (nl : Pf Γ (number l) 512) : Pf Γ (existsCommon l) (2^230) := by
  have a : Values.Cases Γ (state 0) l (2^229) := by
    refine ⟨stateDepth _,?_,?_⟩
    · intro m Δ g e i z
      rw [testAt]
      have ni := pad (Commutative.emptyNumber (A.map e).facts.data.basis.env z)
        (by decide : 184 ≤ 512)
      exact pad (ni.andI (existsCommon.start (A.map e) z ni)
        (fit ((stateDepth i).trans (by decide)))) (by decide)
    intro m Δ g e i j s h
    rw [testAt] at h ⊢
    exact advance (A.map e) s h
  have h := a.induct A.facts.data.seed paid nl
  rw [testAt] at h
  exact pad (h.right (fit ((stateDepth l).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteParseMultiple

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedLaws
section


/-! The additional arithmetic laws requested at the decoding site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction

def extras : List (HF.Formula 1) :=
  [closedAtInput NumberSetup.seed, closedAtInput (RawSeparate.sepF DecoderLookup.mpTest),
   closedAtInput (RawSeparate.sepF test)]

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedLaws

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSeed
section



/-! # The arithmetic seed and the two extra separations at the chosen decoding site

The seed follows from the existing collection interpretation at every condition.
The two separation formulas use the same selected condition as the other
lookup tests, so their proofs can be appended directly to the local context. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Force.trRename from Hub.CodeSiteTagRank

namespace Prepared.Parse

theorem extrasSmall : ∀ u ∈ extras, depth u ≤ 2^246 := by
  intro u hu
  simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · rw [closedAtInput,depth_rename,NumberSetup.seedDepth]
    decide
  · rw [closedAtInput,depth_rename,DecoderLookup.mpClosed]
    decide
  · have e := Search.Reflection.Operation.Forward.Joint.Mono.Extra.depthSeparation test
    rw [Order.closed,depth_rename] at e
    rw [closedAtInput,depth_rename,e]
    have := testDepth
    omega
end Prepared.Parse

namespace Search.Reflection.Operation.Forward.Joint.Lookup
variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

theorem seedAt (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :
    Pf (Prepared.localAt (Operation.theory (Joint.full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput NumberSetup.seed)) floorHeight := by
  rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  let Λ := Operation.theory (Joint.full Ω)
  have i := Select.localExtension Λ R
  exact Force.pad (ForcedUnique.seed (collectionInputs (base (Joint.full Ω))) i 0) (by decide)

theorem seedFacts (o : Orders (Joint.augment (baseList Ω)))
    (mp : closedAtInput (Filter.law DecoderLookup.mpTest) ∈ Ω)
    (test : closedAtInput (Filter.law Prepared.Parse.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Prepared.Parse.extras, Pf (Prepared.localAt (target Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  have keep : ∀ u ∈ Ω, u ∈ Joint.augment (baseList Ω) :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h))))
  intro u hu
  simp only [Prepared.Parse.extras,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact seedAt (Joint.augment (baseList Ω)) R
  · exact Force.pad (o.separateLocal (DecoderLookup.mpDepth.le.trans (by decide)) (keep _ mp) sm) (by decide)
  · exact Force.pad (o.separateLocal (Prepared.Parse.testDepth.trans (by decide)) (keep _ test) sm) (by decide)

end Search.Reflection.Operation.Forward.Joint.Lookup
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSeed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase
section



/-! # Arithmetic available while reading a proof code

Re-index the closed arithmetic laws from the five-variable verifier row
into the one-variable parsing context. The parser's extra seed supplies
the inductive set that was provided by the rank in the verifier row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row
open Row.Rejection (rowOf)
open Row.MP.Witness.Reach (Base)
open Search.Reflection.Operation.Forward
open private Row.Input.liftClosed from Hub.CodeRowInputBook

private theorem ofClosed {Γ : List (HF.Formula 1)}
    (cl : ∀ p ∈ NumberSetup.seed :: MP.laws, Order.closed 1 p ∈ Γ) :
    Base Γ ∧ Unpair.Ground.Facts Γ := by
  have i : ∀ p ∈ Commutative.rowTheory 5, p ∈ rowOf MP.laws :=
    fun _ j => .tail _ (.tail _ j)
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented (rowOf MP.laws)) Γ := by
    intro p h
    change p ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 5) at h
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp h
    rw [Row.Input.liftClosed]
    exact cl u a
  have B := (Commutative.rowFacts i).map e
  have u : ∀ p ∈ Input.exchangeTheory 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ h))
  have prod : Unpair.LeftProof.Ind (Input.augmented (rowOf MP.laws)) :=
    .tail _ (u _ (.tail _ (.tail _ List.mem_cons_self)))
  have exch : Unpair.Interchange.Ind (Input.augmented (rowOf MP.laws)) :=
    .tail _ (u _ List.mem_cons_self)
  exact ⟨⟨B,cl⟩, B.data, C.map e, B.compare, Values.closedMap e prod, B.addInd,
    Values.closedMap e exch, Values.closedMap e (.tail _ sep)⟩

theorem basis {Λ : List (HF.Formula 1)} (inc : ∀ u ∈ extras, u ∈ Λ) :
    Base (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ) ∧
    Unpair.Ground.Facts (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ) := by
  apply ofClosed
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_right _ (inc _ List.mem_cons_self)
  change p ∈ RawSeparate.sepF DecoderLookup.mpTest :: Joint.Mono.laws at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_right _ (inc _ (.tail _ List.mem_cons_self))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
    (f:=closedAtInput) hp))

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementNumbers
section


/-! # The numerical cut is transitive and contains only numbers

Induction uses exactly the previously selected five-slot number test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

def transF (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.all (.imp (.mem 0 1) (.mem 0 i.succ.succ))))

def lowerF (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (number 0))

def good (i : Fin n) :=
  andF (number i) (andF (.imp (.mem i i) .bot) (andF (transF i) (lowerF i)))

theorem atNum (σ : Fin 4 → Fin n) (i : Fin n) :
    test DecoderLookup.numTest σ i = good i := rfl

private theorem split (x : Pf Γ (orF p q) d)
    (u : Pf (p :: Γ) t e) (v : Pf (q :: Γ) t e)
    (hp : depth p ≤ 100) (hq : depth q ≤ 100) (ht : depth t ≤ 100) :
    Pf Γ t (max d e + 24) := by
  let a := t.imp .bot
  have neg : Pf (a :: Γ) a 0 := get List.mem_cons_self
  have b := (extra p neg).mp ((u.impI.weaken (Θ:=p :: a :: Γ)
    (fun _ k => .tail _ (.tail _ k))).mp (Deriv.hyp List.mem_cons_self))
  have y := (extra _ x).mp b.impI
  have z := (v.impI.weaken (Θ:=a :: Γ) (fun _ k => .tail _ k)).mp y
  apply (neg.mp z).impI.classical.enlarge
  · simp only [a,price,depth,K]
    omega
  · omega

private theorem casesOf (s : Pf Γ (successor i j) 24) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x j).imp (orF (.mem x i) (.eq x i))) 50 ∧
    Pf Γ ((orF (.mem x i) (.eq x i)).imp (.mem x j)) 50 := by
  have t : Pf Γ (Superhuge.both (.mem x j) (orF (.mem x i) (.eq x i))) 26 :=
    (s.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ⟨t.left (of_decide_eq_true rfl),t.right (of_decide_eq_true rfl)⟩

private theorem old (s : Pf Γ (successor i j) 24) (x : Pf Γ (.mem b i) d) :
    Pf Γ (.mem b j) (d+64) := by
  let a := HF.Formula.imp (.mem b i) .bot
  have bad := ap (get (Γ:=a :: Γ) (d:=0) List.mem_cons_self) (extra _ x)
  have h : Pf Γ (orF (.mem b i) (.eq b i)) (d+13) :=
    (extra ((HF.Formula.eq b i).imp .bot) bad).impI.classical.impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  exact pad (ap (casesOf s b).2 h) (by omega)

private theorem member (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24) :
    Pf Γ (.mem i j) 51 := by
  have x : Pf Γ (orF (.mem i i) (.eq i i)) 4 :=
    (extra ((HF.Formula.mem i i).imp .bot)
      (Order.AtRank.refl (k:=K) (by decide) env i)).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (casesOf s i).2 x

theorem descend (v : Pf Γ (good i) d) (h : Pf Γ (.mem b i) e) (k : Pf Γ (.mem c b) 512) :
    Pf Γ (.mem c i) (max (max d e) 512 + 128) := by
  have t : Pf Γ (transF i) (d+72) := ((v.right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem b i).imp (.all (.imp (.mem 0 b.succ)
      (.mem 0 i.succ)))) (d+74) := (t.allE b).enlarge (of_decide_eq_true rfl) le_rfl
  have y : Pf Γ ((HF.Formula.mem c b).imp (.mem c i)) (max (d+74) e+3) :=
    ((ap u h).allE c).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap y k) (by omega)

theorem lower (v : Pf Γ (good i) d) (h : Pf Γ (.mem b i) e) :
    Pf Γ (number b) (max d e + 80) := by
  have t : Pf Γ (lowerF i) (d+72) := ((v.right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem b i).imp (number b)) (d+74) :=
    (t.allE b).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap u h) (by omega)

private theorem irr (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) : Pf Γ (.imp (.mem j j) .bot) 1024 := by
  let p := HF.Formula.mem j j
  have a := ap (extra p (casesOf s j).1) (get (d:=0) List.mem_cons_self)
  have t := member env s
  have l := descend (extra (.mem j i) (extra p v)) (b:=j)
    (get (d:=0) List.mem_cons_self) (extra _ (extra _ (pad t (by decide))))
  let u := HF.Formula.eq j i
  have r := ap (Order.AtRank.mem (k:=K) (by decide) ((env.push p).push u)
    (Order.AtRank.refl (by decide) ((env.push p).push u) i)
    (get (d:=0) List.mem_cons_self)) (extra _ (extra _ t))
  have z := split a l (pad r (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have h := (v.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  exact (ap (extra p h) z).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem transStep (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) : Pf Γ (transF j) 1024 := by
  let a := HF.Formula.mem 0 j.succ
  let b := HF.Formula.mem (0 : Fin (n+2)) 1
  let Θ := b :: (a :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let t := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let p := HF.Formula.eq (1 : Fin (n+2)) i.succ.succ
  have w : Pf Θ (successor i.succ.succ j.succ.succ) 24 := Strong.raise b (Strong.raise a s)
  have e := (env.next a).next b
  have z : Pf Θ b 512 := get List.mem_cons_self
  have q := ap (casesOf w 1).1 (get (d:=0) (.tail _ List.mem_cons_self))
  have m : Pf Θ (good i.succ.succ) 51 := Strong.raise b (Strong.raise a v)
  have l := descend (extra t m) (b:=1) (get (d:=0) List.mem_cons_self) (extra _ z)
  have r := ap (Order.AtRank.mem (k:=K) (by decide) (e.push p)
    (Order.AtRank.refl (by decide) (e.push p) 0) (get (d:=0) List.mem_cons_self))
    (extra p z)
  have d := split q l (pad r (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (old w d).impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem lowerStep (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) (ni : Pf Γ (number i) 512) : Pf Γ (lowerF j) 1024 := by
  let a := HF.Formula.mem 0 j.succ
  let Θ := a :: Γ.map (rename Fin.succ)
  let t := HF.Formula.mem (0 : Fin (n+1)) i.succ
  let p := HF.Formula.eq (0 : Fin (n+1)) i.succ
  have w : Pf Θ (successor i.succ j.succ) 24 := Strong.raise a s
  have q := ap (casesOf w 0).1 (get (d:=0) List.mem_cons_self)
  have m : Pf Θ (good i.succ) 51 := Strong.raise a v
  have l := lower (extra t m) (b:=0) (get (d:=0) List.mem_cons_self)
  have e := (env.next a).push p
  have f : Pf (p :: Θ) (number i.succ) 512 := extra _ (Strong.raise a ni)
  have u : Pf (p :: Θ) p 0 := get List.mem_cons_self
  have eq := Order.AtRank.symm (k:=K) (by decide) e u
  have z := Order.AtRank.congr e (number (0 : Fin 1)) (k:=K) (d:=5) (of_decide_eq_true rfl)
    (fun _ => i.succ) (fun _ => 0) (fun _ => ⟨eq,pad u (by decide)⟩) (by decide)
  have r : Pf (p :: Θ) (number 0) 513 := ap z f
  have d := split q (pad l (by decide)) r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact d.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem assemble (v : Pf Γ (number i) 512) (r : Pf Γ (.imp (.mem i i) .bot) 1024)
    (tr : Pf Γ (transF i) 1024) (l : Pf Γ (lowerF i) 1024) : Pf Γ (good i) 8192 := by
  have x := tr.andI l (of_decide_eq_true rfl)
  have y := r.andI x (of_decide_eq_true rfl)
  exact pad (v.andI y (of_decide_eq_true rfl)) (by decide)

private theorem vacuous {u : HF.Formula (n+1)} (h : depth u ≤ 100)
    (z : Pf Γ (empty i) 24) : Pf Γ (.all (.imp (.mem 0 i.succ) u)) 1024 := by
  let a := HF.Formula.mem 0 i.succ
  have neg : Pf (Γ.map (rename Fin.succ)) (a.imp .bot) 26 :=
    z.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (extra a neg) (get (d:=0) List.mem_cons_self)
  apply (extra (u.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [a,price,depth,K]; omega
  · omega

theorem numCases (env : Order.EqEnv Γ) (σ : Fin 4 → Fin n) :
    Cases Γ DecoderLookup.numTest σ 8192 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro k Ξ f ext x z nx
    rw [atNum]
    apply assemble nx
    · exact (z.allE x).enlarge (of_decide_eq_true rfl) (by decide)
    · exact vacuous (of_decide_eq_true rfl) z
    · exact vacuous (of_decide_eq_true rfl) z
  intro k Ξ f ext x y s nx ny v
  rw [atNum] at v ⊢
  have a := env.map ext
  exact assemble ny (irr a s v) (transStep a s v) (lowerStep a s v nx)

theorem goodCut (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) :
    Pf Γ (good i) (max (8192+648) e + 200) := by
  apply withDomain r (of_decide_eq_true rfl)
  intro k Ξ f ext X w
  have a := numCases (env.map ext) (fun _ => f i)
  have t : Pf Ξ (number (f i)) 512 := carry ext ni
  exact a.induct w (paid (Force.comp inputs ext)
    (P:=DecoderLookup.numTest) List.mem_cons_self) t

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementNumbers

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite
section


/-! # Rewriting under guards and quantifiers

The base rank k is unchanged. Each direction needs room for the
implication between the two endpoints, even at an identity leaf. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)

variable {n k d e : Nat} {Γ Δ : List (HF.Formula n)}
    {a b p q r s : HF.Formula n} {u v : HF.Formula (n+1)}

abbrev lift (Γ : List (HF.Formula n)) := Γ.map (rename Fin.succ)

def rank (k : Nat) (p q : HF.Formula n) := max k (price (.imp p q))

def neg (p : HF.Formula n) := p.imp .bot

structure Bi (Γ : List (HF.Formula n)) (p q : HF.Formula n) (k d : Nat) : Prop where
  forward : Deriv Γ (.imp p q) (rank k p q) d
  backward : Deriv Γ (.imp q p) (rank k p q) d

theorem rank_comm (k : Nat) (p q : HF.Formula n) : rank k p q = rank k q p := by
  simp only [rank,price,depth,max_comm]

theorem Bi.ofProofs (x : Deriv Γ (.imp p q) k d) (y : Deriv Γ (.imp q p) k d) :
    Bi Γ p q k d :=
  ⟨x.enlarge (le_max_left ..) le_rfl,y.enlarge (le_max_left ..) le_rfl⟩

theorem Bi.symm (x : Bi Γ p q k d) : Bi Γ q p k d :=
  ⟨x.backward.enlarge (rank_comm k p q).le le_rfl,
   x.forward.enlarge (rank_comm k p q).le le_rfl⟩

theorem Bi.refl (p : HF.Formula n) : Bi Γ p p k 2 := by
  have t : Deriv (p :: Γ) p k 0 := (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact ⟨t.impI,t.impI⟩

theorem Bi.pad (x : Bi Γ p q k d) (a : d ≤ e) : Bi Γ p q k e :=
  ⟨x.forward.enlarge le_rfl a,x.backward.enlarge le_rfl a⟩

theorem Bi.weaken (x : Bi Γ p q k d) (i : ∀ t ∈ Γ, t ∈ Δ) : Bi Δ p q k d :=
  ⟨x.forward.weaken i,x.backward.weaken i⟩

theorem Bi.push (x : Bi Γ p q k d) (a : HF.Formula n) : Bi (a :: Γ) p q k d :=
  x.weaken fun _ i => .tail _ i

theorem Bi.use (x : Bi Γ p q k d) (h : Deriv Γ p k e) (s : price (.imp p q) ≤ k) :
    Deriv Γ q k (max d e + 1) :=
  (x.forward.mp h).enlarge (max_le (max_le le_rfl s) le_rfl) le_rfl

private theorem implication (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Deriv Γ (.imp (.imp p r) (.imp q s)) (rank k (.imp p r) (.imp q s)) (max d e + 7) := by
  let t := HF.Formula.imp p r
  have f : Deriv (q :: t :: Γ) t 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (q :: t :: Γ) q 0 0 := .hyp List.mem_cons_self
  have a := f.mp (((x.push t).push q).backward.mp h)
  apply (((y.push t).push q).forward.mp a).impI.impI.enlarge
  · simp only [t,rank,price,depth]
    omega
  · omega

theorem Bi.imp (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (.imp p r) (.imp q s) k (max d e + 7) :=
  ⟨implication x y,(implication x.symm y.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem negate (x : Bi Γ p q k d) :
    Deriv Γ (.imp (neg p) (neg q)) (rank k (neg p) (neg q)) (d+6) := by
  have f : Deriv (q :: neg p :: Γ) (neg p) 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (q :: neg p :: Γ) q 0 0 := .hyp List.mem_cons_self
  apply (f.mp (((x.push (neg p)).push q).backward.mp h)).impI.impI.enlarge
  · simp only [neg,rank,price,depth]
    omega
  · omega

theorem Bi.not (x : Bi Γ p q k d) : Bi Γ (neg p) (neg q) k (d+6) :=
  ⟨negate x,(negate x.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem guarded (x : Bi (a :: Γ) p q k d) :
    Deriv Γ (.imp (.imp a p) (.imp a q)) (rank k (.imp a p) (.imp a q)) (d+6) := by
  let t := HF.Formula.imp a p
  have f : Deriv (a :: t :: Γ) t 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (a :: t :: Γ) a 0 0 := .hyp List.mem_cons_self
  have y : Bi (a :: t :: Γ) p q k d := by
    apply x.weaken
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i)
  apply (y.forward.mp (f.mp h)).impI.impI.enlarge
  · simp only [t,rank,price,depth]
    omega
  · omega

theorem Bi.guard (x : Bi (a :: Γ) p q k d) :
    Bi Γ (.imp a p) (.imp a q) k (d+6) :=
  ⟨guarded x,(guarded x.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem quantify (x : Bi (lift Γ) u v k d) :
    Deriv Γ (.imp (.all u) (.all v)) (rank k (.all u) (.all v)) (d+9) := by
  have f : Deriv (.all u :: Γ) (.all u) 0 0 := .hyp List.mem_cons_self
  have y := x.push (rename Fin.succ (.all u))
  apply ((y.forward.mp f.fresh).allI (Δ:=.all u :: Γ)).impI.enlarge
  · simp only [rank,price,depth]
    omega
  · omega

theorem Bi.all (x : Bi (lift Γ) u v k d) : Bi Γ (.all u) (.all v) k (d+9) :=
  ⟨quantify x,(quantify x.symm).enlarge (rank_comm ..).le le_rfl⟩

theorem Bi.ex (x : Bi (lift Γ) u v k d) :
    Bi Γ (VonNeumannArithmetic.ex u) (VonNeumannArithmetic.ex v) k (d+21) :=
  x.not.all.not

theorem Bi.and (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (andF p r) (andF q s) k (max d e + 19) :=
  (x.imp y.not).not.pad (by omega)

theorem Bi.or (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (orF p r) (orF q s) k (max d e + 13) :=
  (x.not.imp y).pad (by omega)

theorem Bi.guardAnd (x : Bi (a :: Γ) p q k d) :
    Bi Γ (andF a p) (andF a q) k (d+18) :=
  x.not.guard.not

theorem Bi.iff (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (andF (.imp p r) (.imp r p)) (andF (.imp q s) (.imp s q)) k (max d e + 26) :=
  ((x.imp y).and (y.imp x)).pad (by omega)

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreement
section



/-! # Local progress for agreement at a common cut

A history body has two extra slots, the output followed by the index.
The proof under each assignment may consult the old prefix for any
smaller index and any output, even under further binders. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open GuardRewrite (Bi lift)
open DecoderLookup (iffF)
open Source.Forcing (Decoder)
variable {P Q : HF.Formula (n+2)}

def slots (g f i : Fin n) : Fin 4 → Fin n := Decoder.four g f i i

def atPoint (g f b : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ b.succ 0) (entry f.succ b.succ 0))

def prior (g f i b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (.imp (.mem 0 i.succ) (atPoint g.succ f.succ 0)))

def Previous (Γ : List (HF.Formula n)) (g f b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m},
    Force.extend ρ Γ Δ → ∀ {c : Fin m}, Pf Δ (.mem c (ρ b)) 512 →
      ∀ z : Fin m, Bi Δ (entry (ρ g) c z) (entry (ρ f) c z) K 8192

theorem Previous.map (h : Previous Γ g f b) (v : Force.extend ρ Γ Δ) :
    Previous Δ (ρ g) (ρ f) (ρ b) := fun k => h (Force.comp v k)

theorem Previous.fresh (h : Previous Γ g f b) :
    Previous (lift Γ) g.succ f.succ b.succ :=
  h.map (ρ:=Fin.succ) fun _ k => List.mem_map_of_mem k

theorem Previous.push (h : Previous Γ g f b) (p : HF.Formula n) :
    Previous (p :: Γ) g f b := h.map (Force.addContext Γ p)

theorem atPointDepth (g f c : Fin n) : depth (atPoint g f c) = 29 := by
  rw [atPoint,depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth,DecoderLookup.entryDepth]
  rfl

theorem fromPoint (t : Pf Γ (atPoint g f c) 641) (x : Fin n) :
    Bi Γ (entry g c x) (entry f c x) K 8192 := by
  have e : Pf Γ (iffF (entry g c x) (entry f c x)) 643 :=
    (t.allE x).enlarge (max_le le_rfl (fit (p:=atPoint g f c) (by rw [atPointDepth]; decide))) le_rfl
  have h : price (iffF (entry g c x) (entry f c x)) ≤ K :=
    fit (by rw [DecoderLookup.iffDepth,DecoderLookup.entryDepth,DecoderLookup.entryDepth]; decide)
  exact Bi.ofProofs (pad (e.left h) (by decide)) (pad (e.right h) (by decide))

private theorem previous (v : Pf Γ (good i) 0) (t : Pf Γ (.mem b i) 0)
    (z : Pf Γ (prior g f i b) 51) : Previous Γ g f b := by
  intro m Δ ρ ext c l x
  have u : Pf Δ (good (ρ i)) 0 := carry ext v
  have q : Pf Δ (.mem (ρ b) (ρ i)) 0 := carry ext t
  have ci := descend u q l
  have h : Pf Δ (prior (ρ g) (ρ f) (ρ i) (ρ b)) 51 := carry ext z
  have r : Pf Δ ((HF.Formula.mem c (ρ b)).imp
      ((HF.Formula.mem c (ρ i)).imp (atPoint (ρ g) (ρ f) c))) 53 :=
    (h.allE c).enlarge (max_le le_rfl
      (fit (by simp only [depth,atPointDepth]; decide))) le_rfl
  exact fromPoint (ap (ap r l) ci) x

def history (g i : Fin n) (P : HF.Formula (n+2)) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.all (iffF (entry g.succ.succ 1 0) P)))

def Local (g f : Fin n) (P Q : HF.Formula (n+2)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} (ρ : Fin n → Fin m) (b y : Fin m),
    Previous Δ (ρ g) (ρ f) b →
    Bi Δ (rename (Fin.cases y (Fin.cases b ρ)) P)
      (rename (Fin.cases y (Fin.cases b ρ)) Q) K 16384

private theorem read (v : Pf Γ (history g i P) d) (sm : depth P ≤ 500)
    (ext : Force.extend ρ Γ Δ) (j x : Fin m) (l : Pf Δ (.mem j (ρ i)) 0) :
    Pf Δ (iffF (entry (ρ g) j x) (rename (Fin.cases x (Fin.cases j ρ)) P)) (d+5) := by
  have a := (carry ext v).specialise j
    (fit (by simp only [depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega))
  rw [rename,rename] at a
  have y := (ap a l).specialise x
    (fit (by simp only [depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega))
  exact y

private theorem combine {A B : HF.Formula n}
    (g : Pf Γ (iffF p A) d) (f : Pf Γ (iffF q B) d)
    (t : Bi Γ A B K 16384)
    (sp : depth p ≤ 100) (sq : depth q ≤ 100) (sa : depth A ≤ 500) (sb : depth B ≤ 500) :
    Pf Γ (iffF p q) (d+16450) := by
  have gr := fit (p:=iffF p A) (by rw [DecoderLookup.iffDepth]; omega)
  have fr := fit (p:=iffF q B) (by rw [DecoderLookup.iffDepth]; omega)
  have v : Pf Γ (.imp p q) (d+16420) := by
    have u := ap (extra p (g.left gr)) (get (d:=0) List.mem_cons_self)
    have b := (t.push p).use u (fit (by rw [depth]; omega))
    apply (ap (extra p (f.right fr)) b).impI.enlarge
    · exact max_le le_rfl (fit (by rw [depth]; omega))
    · omega
  have w : Pf Γ (.imp q p) (d+16420) := by
    have u := ap (extra q (f.left fr)) (get (d:=0) List.mem_cons_self)
    have a := (t.symm.push q).use u (fit (by rw [depth]; omega))
    apply (ap (extra q (g.right gr)) a).impI.enlarge
    · exact max_le le_rfl (fit (by rw [depth]; omega))
    · omega
  exact pad (v.andI w (fit (by simp only [depth_and,depth]; omega))) (by omega)

/-- Progress for the actual five-slot agreement test. The common cut is
fixed. The proof is uniform under all later extensions, including the
one that binds the index and the one that binds its arbitrary output. -/
theorem progress (v : Pf Γ (good i) 0)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Progressive Γ agrees (slots g f i) (d+32768) := by
  intro k Ξ ρ ext b _ old
  let h := HF.Formula.mem b (ρ i)
  let Θ := h :: Ξ
  rw [beforeAt,agreementAt] at old
  rw [agreementAt]
  have pre : Pf Ξ (prior (ρ g) (ρ f) (ρ i) b) 51 := old
  have bnd : Pf Θ h 0 := get List.mem_cons_self
  have outer : Pf Θ (good (ρ i)) 0 := extra h (carry ext v)
  have a : Previous Θ (ρ g) (ρ f) b := previous outer bnd (extra h pre)
  have e : Force.extend (Fin.succ ∘ ρ) Γ (lift Θ) :=
    fun _ k => by
      rw [← Line.rename_comp]
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ (ext _ k))
  have z : Pf (lift Θ) (.mem b.succ ((Fin.succ ∘ ρ) i)) 0 := bnd.subst Fin.succ
  have t := combine (read l sp e b.succ 0 z) (read r sq e b.succ 0 z)
    (loc (Fin.succ ∘ ρ) b.succ 0 a.fresh) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact sp) (by rw [depth_rename]; exact sq)
  have q : Pf Ξ (h.imp (atPoint (ρ g) (ρ f) b)) (d+32768) := by
    apply t.allI.impI.enlarge
    · simp only [h,price,depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth,K]; decide
    · omega
  exact q

/-- The paid agreement rule with its progress and number premises
derived from the region. The only variation between the two tables
is the local syntax of their one-step operations. -/
theorem compareAt (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (atPoint g f b) (max d e + 65536) := by
  let Θ := good i :: Γ
  have q : Pf Θ (good i) 0 := get List.mem_cons_self
  have z := extra (good i) bi
  have c : Progressive Θ agrees (slots g f i) (d+32768) := progress q (extra _ l) (extra _ r) sp sq loc
  have h := Strong.agreement c (env.push _) (extra _ region)
    (Force.comp inputs (Force.addContext Γ _)) (pad (lower q z) (by decide))
  have a : Pf Θ (atPoint g f b) (max (d+32768+16384) e + 201) := ap h z
  have x := goodCut env region inputs ni
  apply (x.cut a).enlarge
  · have small : depth (good i) ≤ 100 := of_decide_eq_true rfl
    simp only [price,depth,atPointDepth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreement

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementSyntax
section


/-! # Agreement of histories for term evaluation and the logical decoder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open GuardRewrite (Bi lift)
open DecoderLookup (stepF histF child onlyF)
open private Line.rename_ex from Hub.ClassCost
open SetArithmetic (two)
variable {L s : Fin n}

private theorem memChild (h : Pf Γ (rename (two b c) child) 0) :
    Pf Γ (.mem c b) 512 := by
  have z : price (rename (two b c) child) ≤ K := fit (by rw [depth_rename,DecoderLookup.childDepth]; decide)
  exact pad (h.left z) (by decide)

theorem termStep (pr : Previous Γ g f b) (L U s x : Fin n) :
    Bi Γ (stepF L U s g b x) (stepF L U s f b x) K 16384 := by
  let C := rename (two b.succ 0) child
  let Θ := C :: lift Γ
  have u : Pf Θ C 0 := get List.mem_cons_self
  have t := (Previous.push (Previous.fresh pr) C) (Force.sameContext Θ) (c:=0) (memChild u) x.succ
  let fallback := andF (.imp (ex C) .bot) (orF (onlyF L U s b x)
    (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ b.succ 0)) .bot)))
  exact ((Bi.refl (.mem x U)).and
    (t.guardAnd.ex.or (Bi.refl fallback))).pad (by decide)

open private Line.rename_or from Hub.ClassCost

theorem renameTerm (ρ : Fin n → Fin m) (L U s g b x : Fin n) :
    rename ρ (stepF L U s g b x) = stepF (ρ L) (ρ U) (ρ s) (ρ g) (ρ b) (ρ x) := by
  simp only [stepF,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map]
  rfl

def termBody (L U s g : Fin n) :=
  stepF L.succ.succ U.succ.succ s.succ.succ g.succ.succ 1 0

theorem termLocal (L U s g f : Fin n) :
    Local g f (termBody L U s g) (termBody L U s f) := by
  intro m Δ ρ b y prev
  rw [termBody,termBody,renameTerm,renameTerm]
  exact termStep prev (ρ L) (ρ U) (ρ s) y

theorem termAgreement (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (histF L U s g i) d) (r : Pf Γ (histF L U s f i) d) :
    Pf Γ (atPoint g f b) (max d e + 65536) :=
  compareAt env region inputs ni bi (g:=g) (f:=f)
    (P:=termBody L U s g) (Q:=termBody L U s f)
    l r (by rw [termBody,DecoderLookup.stepDepth]; decide)
    (by rw [termBody,DecoderLookup.stepDepth]; decide) (termLocal L U s g f)

/-! ## Agreement for the actual eight decoder clauses -/

open SetArithmetic (three)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
open private Q5Bounds.Frontend.Source.Forcing.Decoder.test from Hub.ClassCost
variable {D : Fin n}

private def unary (b : Fin n) (p : HF.Formula (n+1)) := andF (.mem 0 b.succ) p

private def binary (b : Fin n) (p : HF.Formula (n+2)) :=
  andF (.mem 1 b.succ.succ) (andF (.mem 0 b.succ.succ) p)

private theorem one (pr : Previous Γ g f b) (p : HF.Formula (n+1)) (sm : depth p ≤ 500) :
    ∀ x : Fin (n+1), Bi (unary b p :: lift Γ) (entry g.succ 0 x) (entry f.succ 0 x) K 8192 := by
  let Δ := unary b p :: lift Γ
  have v : Pf Δ (unary b p) 0 := get List.mem_cons_self
  have w := v.left (fit (by simp only [depth_and,depth]; omega))
  exact (Previous.push (Previous.fresh pr) (unary b p)) (Force.sameContext Δ) (c:=0) (pad w (by decide))

private theorem twoChildren (pr : Previous Γ g f b) (p : HF.Formula (n+2)) (sm : depth p ≤ 500)
    (x : Fin n) :
    let Δ := binary b p :: lift (lift Γ)
    Bi Δ (entry g.succ.succ 1 x.succ.succ) (entry f.succ.succ 1 x.succ.succ) K 8192 ∧
    Bi Δ (entry g.succ.succ 0 x.succ.succ) (entry f.succ.succ 0 x.succ.succ) K 8192 := by
  let Δ := binary b p :: lift (lift Γ)
  have v : Pf Δ (binary b p) 0 := get List.mem_cons_self
  have h : price (binary b p) ≤ K := fit (by simp only [binary,depth_and,depth]; omega)
  have l := v.left h
  have r := (v.right h).left (fit (by simp only [depth_and,depth]; omega))
  have prev : Previous Δ g.succ.succ f.succ.succ b.succ.succ := Previous.push (Previous.fresh (Previous.fresh pr)) (binary b p)
  exact ⟨prev (Force.sameContext Δ) (c:=1) (pad l (by decide)) _,
    prev (Force.sameContext Δ) (c:=0) (pad r (by decide)) _⟩

private theorem underStack (pr : Previous Γ g f b) (p : HF.Formula (n+1))
    (sm : depth p ≤ 500) :
    Bi (lift (lift (unary b p :: lift Γ)))
      (entry g.succ.succ.succ 2 0) (entry f.succ.succ.succ 2 0) K 8192 := by
  let Δ := unary b p :: lift Γ
  have v : Pf Δ (unary b p) 0 := get List.mem_cons_self
  have w := v.left (fit (by simp only [depth_and,depth]; omega))
  have k : Pf (lift (lift Δ)) (.mem 2 b.succ.succ.succ) 512 :=
    pad ((w.subst Fin.succ).subst Fin.succ) (by decide)
  have q : Previous (lift (lift Δ)) g.succ.succ.succ f.succ.succ.succ b.succ.succ.succ :=
    Previous.fresh (Previous.fresh (Previous.push (Previous.fresh pr) (unary b p)))
  exact q (Force.sameContext _) (c:=2) k 0

/-- All eight cases are rewrites of the actual decoder expression. -/
theorem formulaStep (pr : Previous Γ g f b) (U D x : Fin n) :
    Bi Γ (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U D g b x) (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U D f b x) K 16384 := by
  let p := three D.succ b.succ 0
  let q := Decoder.four D.succ.succ b.succ.succ 1 0
  have neg := one pr (rename p decoder.neg) (by rw [depth_rename]; decide +kernel) x.succ
  have a := twoChildren pr (rename q decoder.and) (by rw [depth_rename]; decide +kernel) x
  have o := twoChildren pr (rename q decoder.or) (by rw [depth_rename]; decide +kernel) x
  have i := twoChildren pr (rename q decoder.imp) (by rw [depth_rename]; decide +kernel) x
  have e := twoChildren pr (rename q decoder.iff) (by rw [depth_rename]; decide +kernel) x
  have u := underStack pr (rename p decoder.all) (by rw [depth_rename]; decide +kernel)
  have v := underStack pr (rename p decoder.some) (by rw [depth_rename]; decide +kernel)
  let ord := VonNeumannArithmetic.ordered (1 : Fin (n+3)) x.succ.succ.succ 0
  let mem := HF.Formula.mem 0 U.succ.succ
  have allR := ((Bi.refl mem).imp ((Bi.refl ord).imp u).all).all.guardAnd.ex
  have someR := ((Bi.refl mem).and ((Bi.refl ord).and v).ex).ex.guardAnd.ex
  have quants := allR.or someR
  have iffR := ((e.1.iff e.2).guardAnd.ex.ex).or quants
  have impR := ((i.1.imp i.2).guardAnd.ex.ex).or iffR
  have orR := ((o.1.or o.2).guardAnd.ex.ex).or impR
  have andR := ((a.1.and a.2).guardAnd.ex.ex).or orR
  have rest := neg.not.guardAnd.ex.or andR
  let atom := andF (rename (two D b) decoder.atomic) (rename (Decoder.four U D b x) decoder.value)
  exact ((Bi.refl (.mem x U)).and ((Bi.refl atom).or rest)).pad (by decide)

theorem renameFormula (ρ : Fin n → Fin m) (L : Decoder) (U D g b x : Fin n) :
    rename ρ (Q5Bounds.Frontend.Source.Forcing.Decoder.test L U D g b x) = Q5Bounds.Frontend.Source.Forcing.Decoder.test L (ρ U) (ρ D) (ρ g) (ρ b) (ρ x) := by
  simp only [Q5Bounds.Frontend.Source.Forcing.Decoder.test,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map]
  rfl

def formulaBody (U D g : Fin n) :=
  Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder U.succ.succ D.succ.succ g.succ.succ 1 0

theorem formulaLocal (U D g f : Fin n) :
    Local g f (formulaBody U D g) (formulaBody U D f) := by
  intro m Δ ρ b y prev
  rw [formulaBody,formulaBody,renameFormula,renameFormula]
  exact formulaStep prev (ρ U) (ρ D) y

theorem formulaSmall (U D g : Fin n) : depth (formulaBody U D g) ≤ 500 := by
  let ρ : Fin 5 → Fin (n+2) := Fin.cases U.succ.succ
    (Decoder.four D.succ.succ g.succ.succ 1 0)
  have h := depth_rename ρ (Q5Bounds.Frontend.Source.Forcing.Decoder.test decoder 0 1 2 3 4)
  rw [renameFormula] at h
  exact h.le.trans (by decide +kernel)

abbrev syntaxRec := decoder.recursion (fun _ _ : Unit => False)

theorem formulaAgreement (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (atPoint g f b) (max d e + 65536) :=
  compareAt env region inputs ni bi (g:=g) (f:=f)
    (P:=formulaBody U D g) (Q:=formulaBody U D f)
    l r (formulaSmall ..) (formulaSmall ..) (formulaLocal U D g f)

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementSyntax

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared
section



/-! # Using numerical agreement under the prepared decoder
The equality and Separation premises are obtained by the actual two
renamings of the supplied input list. The first table slot contains
the region, independently of the chosen rank property. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

structure Site (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  eq : Order.EqEnv Γ
  region : Pf Γ (rename (fun _ => U) Line.regionF) 120
  testInputs : ∃ θ, Force.extend θ DecoderLookup.inputs Γ

theorem Site.map (s : Site Γ U) (w : Force.extend ρ Γ Δ) : Site Δ (ρ U) := by
  have h := carry w s.region
  rw [Line.rename_comp] at h
  obtain ⟨t,i⟩ := s.testInputs
  exact ⟨s.eq.map w,h,_,Force.comp i w⟩

theorem eqInputs (h : Force.extend θ Search.Reflection.Operation.Forward.Joint.Mono.inputs Γ) :
    Order.EqEnv Γ := by
  have k : ∀ p ∈ Row.Input.sentences, Order.closed n p ∈ Γ := by
    intro p hp
    have l : p ∈ Search.Reflection.Operation.Forward.Joint.Mono.laws :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
    have t := h (closedAtInput p) (List.mem_map_of_mem l)
    rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  exact ⟨k _ List.mem_cons_self,k _ (.tail _ List.mem_cons_self),
    k _ (.tail _ (.tail _ List.mem_cons_self)),
    k _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩

private theorem inputsToHistory (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :
    Force.extend (Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3)
      Ω (Prepared.history Ω G) := by
  intro p hp
  rw [← Line.rename_comp]
  have t : p ∈ Prepared.inputs Ω := .tail _ (.tail _ hp)
  have h : rename (Prepared.shiftSlots 1 3) p ∈ Prepared.numbers Ω :=
    .tail _ (List.mem_map_of_mem t)
  exact .tail _ (List.mem_map_of_mem h)

private theorem narrow (q : HF.Formula n) (a : Pf Γ (andF p q) d)
    (h : depth (andF p q) ≤ 2000) :
    Pf Γ q (d+24) ∧ depth q ≤ 2000 := by
  refine ⟨a.right (fit (by omega)), ?_⟩
  rw [depth_and] at h
  omega

private theorem regionAt (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.history Ω G) (rename (fun _ => (0 : Fin 7)) Line.regionF) 120 := by
  have h : Pf (Prepared.history Ω G) (Prepared.tables G) 0 := get List.mem_cons_self
  have b : price (Prepared.tables G) ≤ K := by
    have x := Prepared.tablesSize sm
    unfold price K
    omega
  have w : Pf (Prepared.history Ω G) Prepared.records 24 := h.left b
  have k := Prepared.recordsSize
  unfold Prepared.records at w k
  obtain ⟨t,l⟩ := narrow _ w k
  obtain ⟨u,m⟩ := narrow _ t l
  obtain ⟨v,n⟩ := narrow _ u m
  rw [Line.closedF,Line.rename_and] at v n
  exact v.left (fit (by omega))

def background (Ω : List (HF.Formula 1)) :=
  DecoderLookup.inputs ++ Search.Reflection.Operation.Forward.Joint.Mono.inputs ++ Ω

theorem prepared (Ω : List (HF.Formula 1)) {G : HF.Formula 1} (sm : depth G ≤ 2^245) :
    Site (Prepared.history (background Ω) G) 0 := by
  have h := inputsToHistory (background Ω) G
  refine ⟨eqInputs (θ:=Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3) ?_,
    regionAt _ sm,Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3,?_⟩
  · exact fun p i => h p (List.mem_append_left _ (List.mem_append_right _ i))
  · exact fun p i => h p (List.mem_append_left _ (List.mem_append_left _ i))

theorem Site.formulas {D : Fin n} (s : Site Γ U)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (atPoint g f b) (max d 120 + 65536) := by
  obtain ⟨_,h⟩ := s.testInputs
  exact formulaAgreement s.eq s.region h ni bi l r

theorem Site.terms {L t : Fin n} (s : Site Γ U)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (DecoderLookup.histF L U t g i) d) (r : Pf Γ (DecoderLookup.histF L U t f i) d) :
    Pf Γ (atPoint g f b) (max d 120 + 65536) := by
  obtain ⟨_,h⟩ := s.testInputs
  exact termAgreement s.eq s.region h ni bi l r

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCut
section


/-! # Agreement below a cut and substitution at the cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open GuardRewrite (Bi lift)
open DecoderLookup (iffF)
variable {P Q : HF.Formula (n+2)}

def below (g f i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (atPoint g.succ f.succ 0))

def upTwo (ρ : Fin n → Fin m) : Fin (n+2) → Fin (m+2) :=
  Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ ρ))

theorem Local.map (h : Local g f P Q) (ρ : Fin n → Fin m) :
    Local (ρ g) (ρ f) (rename (upTwo ρ) P) (rename (upTwo ρ) Q) := by
  intro k Ξ ψ z x a
  have v : Fin.cases x (Fin.cases z ψ) ∘ upTwo ρ =
      Fin.cases x (Fin.cases z (ψ ∘ ρ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [Line.rename_comp,Line.rename_comp,v]
  exact h (ψ ∘ ρ) z x a

theorem Site.below (s : Site Γ U)
    (ni : Pf Γ (number i) 512)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (HistoryAgreement.below g f i) (max d 120 + 65542) := by
  let a := HF.Formula.mem 0 i.succ
  let e := Strong.bind Γ a
  have t := s.map e
  obtain ⟨_,h⟩ := t.testInputs
  have z := compareAt t.eq t.region h (i:=i.succ) (b:=0) (g:=g.succ) (f:=f.succ)
    (P:=rename (upTwo Fin.succ) P) (Q:=rename (upTwo Fin.succ) Q)
    (carry e ni) (get List.mem_cons_self) (carry e l) (carry e r)
    (by rw [depth_rename]; exact sp) (by rw [depth_rename]; exact sq) (loc.map Fin.succ)
  apply z.impI.allI.enlarge _ le_rfl
  simp only [a,price,depth,atPointDepth,K]
  decide

theorem belowPrevious (t : Pf Γ (below g f i) 0) : Previous Γ g f i := by
  intro m Δ ρ ext c l x
  have h : Pf Δ (below (ρ g) (ρ f) (ρ i)) 0 := carry ext t
  have r : Pf Δ ((HF.Formula.mem c (ρ i)).imp (atPoint (ρ g) (ρ f) c)) 2 :=
    (h.allE c).enlarge (max_le le_rfl (fit (by simp only [depth,atPointDepth]; decide))) le_rfl
  exact fromPoint (pad (ap r l) (by decide)) x

theorem compareBodies (h : Pf Γ (below g f i) d) (x : Fin n)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (iffF (rename (Fin.cases x (Fin.cases i id)) P)
      (rename (Fin.cases x (Fin.cases i id)) Q)) (max d 16408 + 3) := by
  let Θ := below g f i :: Γ
  let A := rename (Fin.cases x (Fin.cases i id)) P
  let B := rename (Fin.cases x (Fin.cases i id)) Q
  have a : depth A ≤ 500 := by unfold A; rw [depth_rename]; exact sp
  have b : depth B ≤ 500 := by unfold B; rw [depth_rename]; exact sq
  have t : Pf Θ (below g f i) 0 := get List.mem_cons_self
  have v : Bi Θ A B K 16384 := loc id i x (belowPrevious t)
  have c : GuardRewrite.rank K A B ≤ K := max_le le_rfl (fit (by rw [depth]; omega))
  have z := (v.forward.enlarge c le_rfl).andI (v.backward.enlarge c le_rfl)
    (fit (by simp only [depth_and,depth]; omega))
  apply (h.cut z).enlarge
  · simp only [below,price,depth,atPointDepth,depth_and,K]
    omega
  · omega

theorem Site.formulaCut {D : Fin n} (s : Site Γ U) (x : Fin n) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (iffF (syntaxRec.formula U D g i x) (syntaxRec.formula U D f i x)) (d+131072) := by
  have h : Local g f (formulaBody U D g) (formulaBody U D f) := formulaLocal U D g f
  have k := s.below (g:=g) (f:=f) (P:=formulaBody U D g) (Q:=formulaBody U D f)
    ni l r (formulaSmall ..) (formulaSmall ..) h
  have t := compareBodies k x (formulaSmall U D g) (formulaSmall U D f) h
  rw [formulaBody,formulaBody,renameFormula,renameFormula] at t
  exact pad t (by omega)

theorem Site.termCut {L σ : Fin n} (s : Site Γ U) (x : Fin n) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (DecoderLookup.histF L U σ g i) d) (r : Pf Γ (DecoderLookup.histF L U σ f i) d) :
    Pf Γ (iffF (DecoderLookup.stepF L U σ g i x) (DecoderLookup.stepF L U σ f i x)) (d+131072) := by
  have h : Local g f (termBody L U σ g) (termBody L U σ f) := termLocal L U σ g f
  have a : depth (termBody L U σ g) ≤ 500 := by rw [termBody,DecoderLookup.stepDepth]; decide
  have b : depth (termBody L U σ f) ≤ 500 := by rw [termBody,DecoderLookup.stepDepth]; decide
  have k := s.below (g:=g) (f:=f) (P:=termBody L U σ g) (Q:=termBody L U σ f) ni l r a b h
  have t := compareBodies k x a b h
  rw [termBody,termBody,renameTerm,renameTerm] at t
  exact pad t (by omega)

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCut

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPair
section



/-! # Decode the two components of a graph entry at the arithmetic rank

Reuse the small-rank arithmetic doubleton rules and the proof pattern
of CodeOrderDecode. The latter module uses a higher ambient rank.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open private orLeft from Hub.CodeAddSeedBase
open private scope scopeEnv scopeMem witnesses openOrdered partsOf
  from Hub.CodeAddSeedBase
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}

theorem Env.leftMem (a : Env Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem Env.back (a : Env Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z y) 80) :
    Pf Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

variable {s b t c : Fin n}

theorem Parts.graphFirst (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pf (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xs)
  have x₂ : Pf (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.graphUnion (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (orF (.eq y u) (.eq y v)) 160 := by
  have bw := doubletonOut j.outer (h.rightMem a.outer)
  have yb := h.rightMem a.both
  have y₁ : Pf (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have y₂ : Pf (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y v) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.graphSecond (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (.eq y v) 256 := by
  have yu := a.graphUnion j h
  have vx := j.graphUnion a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (get (d:=0) List.mem_cons_self)
    (extra _ (j.graphFirst a h))
  have x₁ : Pf (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Env.graphComponents (h : Env Γ) (a : Pf Γ (ordered x y w) 24) (b : Pf Γ (ordered u v w) 24) :
    Pf Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.graphFirst right k).andI (left.graphSecond right k) (of_decide_eq_true rfl)
  have i : Pf Δ (ordered u.succ.succ v.succ.succ w.succ.succ) 24 := AddSeed.raise _ (AddSeed.raise _ b)
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPair

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph
section


/-! # Reading the separated graph of numerical values

The result template takes the output, the index and four parameters.
Its extra slot under Separation is for the ordered pair code itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Hub.ClassCost
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Line.rename_ex from Hub.ClassCost
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

def args (σ : Fin 4 → Fin n) (i x : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (Fin.cases i σ)

def result (P : HF.Formula 6) (σ : Fin 4 → Fin n) (i x : Fin n) :=
  rename (args σ i x) P

def select (P : HF.Formula 6) :=
  DecoderLookup.graph (result P (fun j => j.succ.succ.succ) 1 0)

def point (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w i x : Fin n) :=
  andF (ordered i x w) (andF (number i) (result P σ i x))

def hits (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w : Fin n) :=
  ex (ex (point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0))

theorem resMap (ρ : Fin n → Fin m) (σ : Fin 4 → Fin n) (i x : Fin n) :
    rename ρ (result P σ i x) = result P (ρ ∘ σ) (ρ i) (ρ x) := by
  rw [result,Line.rename_comp,result]
  exact congrArg (fun f => rename f P)
    (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem shape (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w : Fin n) :
    test (select P) σ w = hits P σ w := by
  unfold test select DecoderLookup.graph hits point
  rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,resMap]
  rfl

theorem pointSize (sm : depth P ≤ 500) (σ : Fin 4 → Fin n) (w i x : Fin n) :
    depth (point P σ w i x) ≤ 550 := by
  simp only [point,depth_and,orderedDepth,numberDepth,result,depth_rename]
  omega

theorem selectSize (sm : depth P ≤ 500) : depth (select P) ≤ 1000 := by
  have v := pointSize sm (Fin.succ ∘ Fin.succ ∘ Fin.succ) (0 : Fin 5).succ.succ 1 0
  have t := congrArg depth (shape P (n:=5) Fin.succ 0)
  rw [test,depth_rename,hits,depth_ex,depth_ex] at t
  omega

private theorem equalPair (env : AddSeed.Env Γ) (a : Pf Γ (ordered b y w) 24)
    (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (andF (.eq b i) (.eq y x)) 500 := by
  let l := ordered b y w
  let k := ordered i x w
  have t := ((env.push l).push k).graphComponents (x:=b) (y:=y) (w:=w) (u:=i) (v:=x)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v : Pf (k :: l :: Γ) (andF (.eq b i) (.eq y x)) 472 := t.enlarge (by decide) le_rfl
  apply (a.cut ((extra l r).cut v)).enlarge _ (by decide)
  simp only [price,depth,orderedDepth,depth_and,K]
  decide

private theorem actual (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (point P σ w b y) 0) (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (result P σ i x) 8192 := by
  have k := fit ((pointSize sm σ w b y).trans (by decide))
  have eq := equalPair env (a.left k) r
  have t := env.toEqEnv
  have l := eq.left (of_decide_eq_true rfl)
  have h := eq.right (of_decide_eq_true rfl)
  have f : Order.AtRank.Agree K Γ (args σ b y) (args σ i x) 529 := by
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) j
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) t h⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) t l⟩
    · have y := pad (e:=529) (Order.AtRank.refl (k:=K) (by decide) t (σ j)) (by decide)
      exact ⟨y,y⟩
  have m := Order.AtRank.congr t P (by unfold K; omega) _ _ f (by decide)
  have v := (a.right k).right (fit (by simp only [depth_and,numberDepth,result,depth_rename]; omega))
  exact pad (ap m v) (by omega)

theorem readPair (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (hits P σ w) 51) (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (result P σ i x) 8288 := by
  let A := point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0
  let Θ := ex A :: Γ.map (rename Fin.succ)
  let Ξ := A :: Θ.map (rename Fin.succ)
  have b : depth A ≤ 550 := pointSize sm _ _ _ _
  have c : depth (result P σ i x) ≤ 500 := by rw [result,depth_rename]; exact sm
  have y : Pf Ξ (rename Fin.succ (rename Fin.succ (result P σ i x))) 8192 := by
    rw [resMap,resMap]
    exact actual ((env.next (ex A)).next A) sm (w:=w.succ.succ) (b:=1) (y:=0)
      (get List.mem_cons_self) (Strong.raise A (Strong.raise (ex A) r))
  have h : Pf Θ (ex A) 0 := get List.mem_cons_self
  have v := h.exE (q:=rename Fin.succ (result P σ i x)) y
    (room (by rw [depth_ex]; omega)) (room (by rw [depth_rename]; omega))
  exact (Deriv.exE (p:=ex A) (q:=result P σ i x) a v
    (room (by rw [depth_ex,depth_ex]; omega)) (room (by omega)))

theorem split (sm : depth P ≤ 500) (a : Pf Γ (law (select P) U g σ) 0) (w : Fin n) :
    Pf Γ ((HF.Formula.mem w g).imp (part (select P) U σ w)) 26 ∧
    Pf Γ ((part (select P) U σ w).imp (.mem w g)) 26 := by
  have b := rowSize (selectSize sm) U.succ g.succ (Fin.succ ∘ σ) 0
  have t := (a.allE w).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize (selectSize sm) U g σ w).trans (by decide))
  exact ⟨t.left r,t.right r⟩

theorem read (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (entry g i x) 0) :
    Pf Γ (result P σ i x) 8336 := by
  let A := andF (ordered i.succ x.succ 0) (.mem 0 g.succ)
  let Θ := A :: Γ.map (rename Fin.succ)
  have b : Pf Θ A 0 := get List.mem_cons_self
  have k := Strong.raise A a
  rw [renameLaw] at k
  have t := (ap (split sm k 0).1 (b.right (of_decide_eq_true rfl))).right
    (fit ((partSize (selectSize sm) _ _ _).trans (by decide)))
  rw [shape] at t
  have y : Pf Θ (rename Fin.succ (result P σ i x)) 8288 := by
    rw [resMap]
    exact readPair (env.next A) sm t (b.left (of_decide_eq_true rfl))
  exact h.exE (q:=result P σ i x) y (of_decide_eq_true rfl) (room (by rw [result,depth_rename]; omega))

theorem pointMap (ρ : Fin n → Fin m) (σ : Fin 4 → Fin n) (w i x : Fin n) :
    rename ρ (point P σ w i x) = point P (ρ ∘ σ) (ρ w) (ρ i) (ρ x) := by
  rw [point,Line.rename_and,Line.rename_and,resMap]
  rfl

theorem writePair (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (result P σ i x) 0)
    (ni : Pf Γ (number i) 512) (r : Pf Γ (ordered i x w) 24) (uw : Pf Γ (.mem w U) 24) :
    Pf Γ (entry g i x) 800 := by
  have v := ni.andI h (fit (by simp only [depth_and,numberDepth,result,depth_rename]; omega))
  have z : Pf Γ (point P σ w i x) 560 :=
    r.andI v (fit ((pointSize sm _ _ _ _).trans (by decide)))
  let A := point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0
  have b : depth A ≤ 550 := pointSize sm _ _ _ _
  have pair : Pf Γ (test (select P) σ w) 584 := by
    rw [shape]
    apply Deriv.exI (p:=ex A) i _ (fit (by rw [depth_ex,depth_ex]; omega))
    rw [Line.rename_ex]
    apply Deriv.exI x _ (fit (by rw [depth_ex,depth_rename]; omega))
    unfold A
    rw [pointMap,pointMap]
    exact z
  have hit := ap (split sm a w).2
    (uw.andI pair (fit ((partSize (selectSize sm) _ _ _).trans (by decide))))
  exact pad (Deriv.exI (p:=andF (ordered i.succ x.succ 0) (.mem 0 g.succ)) w
    (r.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

def within (U i x : Fin n) :=
  ex (andF (.mem 0 U.succ) (ordered i.succ x.succ 0))

theorem write (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (result P σ i x) 0)
    (ni : Pf Γ (number i) 512) (b : Pf Γ (within U i x) d) :
    Pf Γ (entry g i x) (max d 800 + 48) := by
  let A := andF (.mem 0 U.succ) (ordered i.succ x.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have v : Pf Θ A 0 := get List.mem_cons_self
  have k := Strong.raise A a
  have u := Strong.raise A h
  rw [renameLaw] at k
  rw [resMap] at u
  have z := writePair sm k u (Strong.raise A ni) (w:=0)
    (v.right (of_decide_eq_true rfl)) (v.left (of_decide_eq_true rfl))
  exact b.exE (q:=entry g i x) z (of_decide_eq_true rfl) (of_decide_eq_true rfl)

def pairClosure (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ) (within U.succ.succ 1 0))))

theorem close (r : Pf Γ (rename (fun _ => U) Line.closedF) 96)
    (ni : Pf Γ (number i) 512) (ux : Pf Γ (.mem x U) 128) :
    Pf Γ (within U i x) 520 := by
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (fit (by omega))
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have u : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have h : Pf Γ ((HF.Formula.mem i U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ i.succ 0)))) 146 :=
    (p.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U i x)) 516 :=
    ((ap h (ap u ni)).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k ux) (by decide)

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph
