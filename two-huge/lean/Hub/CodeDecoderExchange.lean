import Hub.CodeSetupArithmetic
import Hub.CodeNumericCheck
import Hub.CodeFamilyCheckFirst
import Hub.CodeDecideChecks
import Hub.CodeSearchProject
import Hub.CodePathSeparate
import Hub.CodeSetOrderPairs
import Hub.CodeGroundReflection

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchange
section


/-! # Addition at a successor in the first position

The iteration is already unique on its numerical domain. Align
the first witness with the given sum, then identify the second
witness by extensionality of successor sets. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Hub.ClassCost
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Hub.CodeAddSeedMul
open private Unpair.twoOpen Unpair.underTwo from Hub.CodeDecoderReachOpen
open GroundMatrix.Terms

variable {c : Fin n}

theorem moveOutput (E : Env Γ) (l : Pf Γ (.eq x y) 24000) (g : Pf Γ (plus i j x) 48) :
    Pf Γ (plus i j y) 26000 := by
  have h : AddAdvance.Agree Γ (three i j x) (three i j y) 25000 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun a => a.elim0))
    · exact ⟨pad (E.refl i) (by decide),pad (E.refl i) (by decide)⟩
    · exact ⟨pad (E.refl j) (by decide),pad (E.refl j) (by decide)⟩
    exact ⟨pad l (by decide),pad (E.symm l) (by decide)⟩
  have a := congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at a
  exact pad (ap a g) (by decide)

theorem nextEq (E : Env Γ) (l : Pf Γ (.eq t y) 22002)
    (a : Pf Γ (successor t u) 48) (b : Pf Γ (successor y c) 24) :
    Pf Γ (.eq u c) 24000 := by
  let p := HF.Formula.eq t y
  let q := successor t u
  let r := successor y u
  have g := shiftSucc (x:=t) (y:=y) (a:=u) ((E.push p).push q)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have h := (g.inlineProof (extra p a)).inlineProof l
  have e := sameSucc (x:=y) (a:=u) (b:=c) (E.push r)
    (get List.mem_cons_self) (extra r b)
  exact pad (e.inlineProof h) (by decide)

theorem leftAddSmall (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (sx : Pf Γ (successor x b) 24) (sy : Pf Γ (successor y c) 24)
    (p : Pf Γ (plus x i y) 48) : Pf Γ (plus b i c) 26096 := by
  have z : Pf Γ (AddAdvance.graph x i y) 48 := p
  have r : price (AddAdvance.graph x i y) ≤ K := by rw [price,AddAdvance.graphDepth]; decide
  have l := z.left r
  have ni := (z.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  have a := addSpecialize (adjacent A I (pad l (by decide)) (pad ni (by decide))) sx
  refine takeAddPair (p:=plus b i c) (e:=26000) a (by rw [Unpair.plusDepth]; decide) ?_
  intro k Δ f j t u l s g
  rw [Line.rename_plus]
  have E := (A.map j).basis.env
  have eq := sameAdd (A.map j) (closedMap j C) (pad l (by decide)) (plusMap j p)
  exact moveOutput E (nextEq E eq s (succMap j sy)) g

theorem leftAdd (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (sx : Pf Γ (successor x b) 24) (sy : Pf Γ (successor y c) 24)
    (p : Pf Γ (plus x i y) 48) : Pf Γ (plus b i c) (2^190) :=
  pad (leftAddSmall A C I sx sy p) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchange

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeRowExchangeInduction
section



/-! # Interchanging the two right summands by induction

The old graphs provide exactly the two output guards used for
successor choices. The source index can be any member of the
inductive set chosen for Separation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_comp
  from Hub.ClassCost
open private Unpair.plusDepth from Hub.CodeAddSeedMul
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {x y z w a b i j t u v r s : Fin n}

private theorem start (E : Env Γ) (e : Pf Γ (empty i) 24)
    (a : Pf Γ (plus t x v) 0) : Pf Γ (common t i x v) 4170 := by
  have g : Pf Γ (AddAdvance.graph t x v) 0 := a
  have nt := g.left (show price (plus t x v) ≤ K by rw [price,Unpair.plusDepth]; decide)
  exact emit (d:=4098) (sumZero E (pad nt (by decide)) e) (pad a (by decide))
    (sumZero E (pad (plusNumber a) (by decide)) e)

private theorem advance (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (s : Pf Γ (successor i j) 24) (l : Pf Γ (plus t i u) 48)
    (g : Pf Γ (plus u x z) 48) (r : Pf Γ (plus v i z) 48) :
    Pf Γ (common t j x v) 26264 := by
  apply Values.pickSucc (e:=26216) A (pad (plusNumber l) (by decide))
    (by rw [commonDepth]; decide)
  intro m Δ f k a _ sa
  rw [commonMap]
  apply Values.pickSucc (e:=26168) (A.map k) (pad (num k (plusNumber g)) (by decide))
    (by rw [commonDepth]; decide)
  intro m' Θ h q b _ sb
  rw [commonMap]
  have o := Force.comp k q
  have ns := succMap o s
  have su := succMap q sa
  have gg := plusMap o g
  have p := advanceSum (A.map o) (pad (plusMap o l) (by decide)) ns su
  have w := advanceSum (A.map o) (pad (plusMap o r) (by decide)) ns sb
  have c := LeftProof.leftAddSmall (A.map o) (closedMap o C) (closedMap o I)
    su sb gg
  exact emit (d:=26096) (pad p (by decide)) c (pad w (by decide))

private theorem step (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (s : Pf Γ (successor i j) 24) (h : Pf Γ (point t i) 51) :
    Pf Γ (point t j) 26370 := by
  have k := into Γ t
  have p := carry k h
  rw [pointMap] at p
  have row : Pf (branch Γ t) (plus t.succ.succ 1 0) 0 := get List.mem_cons_self
  refine close (t:=t) (i:=j) (d:=26360) ?_
  refine takeSums (p:=common t.succ.succ j.succ.succ 1 0) (e:=26264)
    (atValue p row) (by rw [commonDepth]; decide) ?_
  intro m Δ f l u z a b c
  rw [commonMap]
  have g := Force.comp k l
  have ns := succMap g s
  exact advance (A.map g) (closedMap g C) (closedMap g I) ns a b c

theorem induct (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (H : Ind Γ) (t : Fin n) (ni : Pf Γ (number i) 512) : Pf Γ (point t i) 27066 := by
  have c : Values.Cases Γ (point 1 0) t 26370 := by
    refine ⟨small,?_,?_⟩
    · intro m Δ f k x h
      rw [testAt]
      have g := into Δ (f t)
      have a := start (t:=(f t).succ.succ) (x:=1) (v:=0) (i:=x.succ.succ)
        ((A.map k).map g).basis.env (carry g h) (get List.mem_cons_self)
      exact pad (close (t:=f t) (i:=x) a) (by decide)
    intro m Δ f k x y s h
    rw [testAt] at h ⊢
    exact step (A.map k) (closedMap k C) (closedMap k I) s h
  rw [← testAt]
  exact c.induct A.seed H ni

theorem derive (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (H : Ind Γ) : LeftProof.Exchange Γ := by
  intro m Δ f k x b i j t u v w sx si a h z
  have c := closedMap k C
  have p := induct (A.map k) c (closedMap k I) (closedMap k H) t (indexNumber a)
  exact pad (finish (A.map k) c p sx si a h z) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeRowExchangeInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchSameStep
section



/-! # Membership induction for reflecting equality of checks

Given a member of one ground set, its check is available in the parent
graph. It is forced to be a member of the other check. At a refinement,
an active child checks an actual member of the other ground set. Apply
the induction hypothesis to these two children. The conclusion is ground
membership, independent of the refinement and both witnesses.

Use the same argument in reverse, with symmetry at the refinement, so
the induction hypothesis always applies at a member of the first set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

open private Decide.openChild from Hub.CodeDecideChecks
attribute [local irreducible] checkAt eqAt memAt

def Earlier (Γ : List (HF.Formula n)) (w : Site n) (a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c d z u p, Pf Δ (.mem c (f a)) 512 → Pf Δ (checkAt z c) 512 →
      Pf Δ (checkAt u d) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (eqAt (w.map f) p z u) T → Pf Δ (.eq c d) J

theorem Earlier.map (h : Earlier Γ w a) (i : Force.extend f Γ Δ) :
    Earlier Δ (w.map f) (f a) := fun j => h (Force.comp i j)

/-- Reflecting equality of checks uses the two extensionality laws and
the ability to activate a checked member of a checked set. It does not
need a set containing the checks of every natural number. -/
structure ChecksOnly (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  eq : Order.EqEnv Γ
  data : Foundation.Data Γ w
  realise : Realise Γ w

theorem ChecksOnly.map (r : ChecksOnly Γ w) (i : Force.extend f Γ Δ) :
    ChecksOnly Δ (w.map f) :=
  ⟨r.eq.map i,r.data.map i,fun j => r.realise (Force.comp i j)⟩

theorem ChecksOnly.ofNumeric (r : CheckRules Γ w) : ChecksOnly Γ w :=
  ⟨r.eq,r.data,r.realise⟩

private def Matches (Γ : List (HF.Formula n)) (w : Site n) (a b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c d z u p, Pf Δ (.mem c (f a)) 512 → Pf Δ (.mem d (f b)) 512 →
      Pf Δ (checkAt z c) 512 → Pf Δ (checkAt u d) 512 →
      Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (eqAt (w.map f) p z u) 512 →
      Pf Δ (.eq c d) (J+5)

private theorem Matches.map (h : Matches Γ w a b) (i : Force.extend f Γ Δ) :
    Matches Δ (w.map f) (f a) (f b) := fun j => h (Force.comp i j)

private theorem deny (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (u : Pf Γ (checkAt y b) 512)
    (m : Pf Γ (.mem c a) 512) (s : Pf Γ (checkAt z c) 512)
    (g : Pf Γ (memAt w p z y) (J+1000)) (no : Pf Γ (N (.mem c b)) 512) :
    Pf Γ .bot (J+1160) := by
  have h' := Force.self r.data.order (pad v (by decide))
  apply Foundation.witness (q:=p) (e:=T+1) (k:=J+100) g (pad v (by decide)) h'
  intro k Θ f i q t valid _ active same
  have o := Decide.children r.eq w i q (f y) (f b) t valid (carryCheck i u) active
  apply pad (Decide.openChild (P:=.bot) (d:=J+40) o (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ j mem chk
  have l := Force.comp i j
  have valid' := carryValid j valid
  have same' := carryEq j same
  have checked := carryCheck l s
  have eq := h (f:=Fin.succ ∘ f) l (f c).succ 0 (f z).succ t.succ q.succ
    (carry l m) (pad mem (by decide)) checked chk valid' same'
  have E := r.eq.map l
  have z' := ap (E.mem (E.symm eq) (E.refl (f b).succ)) mem
  have bad : Pf Λ (N (.mem (f c).succ (f b).succ)) 512 := carry l no
  exact pad (ap bad z') (by decide)

private theorem withCheck (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T)
    (m : Pf Γ (.mem c a) 512) (s : Pf Γ (checkAt z c) 512) :
    Pf Γ (.mem c b) (J+1170) := by
  have act := r.realise (sameContext Γ) p x a c z v l m s
  have mem := Decide.childMember r.data v act
  have refl := ap (r.data.here.refl p z) v
  have g := Decide.transport r.data v refl eq mem
  have i := addContext Γ (N (.mem c b))
  have bad := deny (r.map i) (Matches.map h i) (carryValid i v) (carryCheck i u)
    (carry i m) (carryCheck i s) (pad (Foundation.carryMem i g) (by decide))
    (get List.mem_cons_self)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) le_rfl

private theorem includeAt (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T) (m : Pf Γ (.mem c a) 512) :
    Pf Γ (.mem c b) (J+1218) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 c.succ)
  have t := withCheck (z:=0) (r.map i) (Matches.map h i) (carryValid i v)
    (carryCheck i l) (carryCheck i u) (carryEq i eq) (carry i m) (get List.mem_cons_self)
  have small := checkDepth 0 c.succ
  exact (familyChild l m).exE (q:=.mem c b) t
    (by rw [price,depth_ex]; unfold K; omega) (of_decide_eq_true rfl)

private theorem includeFresh (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) (.mem 0 b.succ)) (J+1220) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 a.succ)
  have t := includeAt (c:=0) (r.map i) (Matches.map h i) (carryValid i v)
    (carryCheck i l) (carryCheck i u) (carryEq i eq) (get List.mem_cons_self)
  exact t.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem stepOf (r : ChecksOnly Γ w) (e : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Earlier Γ w a) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (checkAt x a) 512) (u : Pf Γ (checkAt y b) 512)
    (eq : Pf Γ (eqAt w p x y) 512) : Pf Γ (.eq a b) (2^246) := by
  have fwd : Matches Γ w a b := by
    intro k Θ f i c d z t q m _ ck read valid same
    exact pad (h i c d z t q m ck read valid (pad same (by decide))) (by decide)
  have rev : Matches Γ w b a := by
    intro k Θ f i c d z t q _ m ck read valid same
    have s := (r.data.map i).symmetry valid same
    exact (r.eq.map i).symm (h i d c t z q m read ck valid s)
  have l' := includeFresh r fwd v l u (pad eq (by decide))
  have r' := includeFresh r rev v u l (r.data.symmetry v eq)
  have both := l'.andI r' (of_decide_eq_true rfl)
  have all := (Deriv.allI (Δ:=Γ) both).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact pad (ap (CheckUnique.extAt (get (d:=0) e) a b) all) (by decide)

theorem step (r : CheckRules Γ w) (e : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Earlier Γ w a) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (checkAt x a) 512) (u : Pf Γ (checkAt y b) 512)
    (eq : Pf Γ (eqAt w p x y) 512) : Pf Γ (.eq a b) (2^246) :=
  stepOf (ChecksOnly.ofNumeric r) e h v l u eq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchSameStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchSameInduction
section



/-! # Membership induction for equality of checks

The induction hypothesis quantifies over both check names and over the
condition, so it applies to the children chosen at a refinement.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_comp from Hub.ClassCost
attribute [local irreducible] checkAt eqAt memAt

private abbrev up (a : Fin n) := a.succ.succ.succ.succ

def test (w : Site n) (a b x y p : Fin n) :=
  (checkAt x a).imp ((checkAt y b).imp ((Force.valid w p).imp ((eqAt w p x y).imp (.eq a b))))

def claim (w : Site n) (a : Fin n) : HF.Formula n :=
  .all (.all (.all (.all (test (w.map up) (up a) 3 2 1 0))))

def earlier (w : Site n) (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) 0))

def stage (w : Site n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) 0) (claim (w.map Fin.succ) 0))

def allChecks (w : Site n) : HF.Formula n := .all (claim (w.map Fin.succ) 0)

theorem renTest (f : Fin n → Fin m) (w : Site n) (a b x y p : Fin n) :
    rename f (test w a b x y p) = test (w.map f) (f a) (f b) (f x) (f y) (f p) := by
  simp only [test,rename,renCheck,Force.valid,renEq]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (a : Fin n) :
    rename f (claim w a) = claim (w.map f) (f a) := by
  rw [claim,rename,rename,rename,rename,renTest]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (a : Fin n) :
    rename f (earlier w a) = earlier (w.map f) (f a) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem testDepth (w : Site n) (a b x y p : Fin n) : depth (test w a b x y p) ≤ 440 := by
  have c := checkDepth x a
  have d := checkDepth y b
  have e := eqDepth w p x y
  simp only [test,Force.valid,depth]
  omega

theorem claimDepth (w : Site n) (a : Fin n) : depth (claim w a) ≤ 444 := by
  have h := testDepth (w.map up) (up a) 3 2 1 0
  simp only [claim,depth]
  omega

private theorem room {P : HF.Formula n} (h : depth P ≤ 500) : price P ≤ K := by
  unfold price K
  omega

theorem useClaim (u : Pf Γ (claim w a) d) (l : Pf Γ (checkAt x a) T)
    (r : Pf Γ (checkAt y b) T) (vp : Pf Γ (Force.valid w p) T)
    (eq : Pf Γ (eqAt w p x y) T) : Pf Γ (.eq a b) (max d T+12) := by
  have m := ((((u.allE b).allE x).allE y).allE p)
  simp only [rename,renTest] at m
  have q : Pf Γ (test w a b x y p) (d+8) := by
    apply m.enlarge _ le_rfl
    refine max_le (max_le (max_le (max_le le_rfl ?_) ?_) ?_) ?_
    · exact room ((claimDepth w a).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (testDepth ..) 1) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right (testDepth ..) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (testDepth ..) 1).trans (by decide))
  exact pad (ap (ap (ap (ap q l) r) vp) eq) (by omega)

theorem useEarlier (h : Pf Γ (earlier w a) 512) : Earlier Γ w a := by
  intro m Δ f i c d z u p mem l r v e
  have t := carry i h
  rw [renEarlier] at t
  have s := claimDepth ((w.map f).map Fin.succ) 0
  have q := (t.allE c).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  have y : Pf Δ (claim (w.map f) c) 515 := ap q mem
  exact pad (useClaim y (pad l (by decide)) (pad r (by decide)) (pad v (by decide)) e) (by decide)

theorem progressOf (r : ChecksOnly Γ w)
    (s : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (stage w) (2^246+30) := by
  let w' := w.map Fin.succ
  let W := w'.map up
  let E := earlier w' 0
  let D := E :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let S := R.map (rename Fin.succ)
  let U := S.map (rename Fin.succ)
  let Θ := eqAt W 0 2 1 :: Force.valid W 0 :: checkAt 1 3 :: checkAt 2 4 :: U.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R S := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ S U := fun _ h => List.mem_map_of_mem h
  have t : Force.extend Fin.succ U Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h))))
  have h : Force.extend up D Θ := Force.comp j (Force.comp k (Force.comp l t))
  have old : Earlier D w' 0 := useEarlier (get List.mem_cons_self)
  have e := Force.comp i h
  have ext := e _ s
  rw [Order.closed,Line.rename_comp,
    show (up ∘ Fin.succ) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
      funext fun i => i.elim0] at ext
  have a := stepOf (a:=4) (b:=3) (x:=2) (y:=1) (p:=0)
    (r.map e) ext (Earlier.map old h)
    (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  change Pf Θ (.eq 4 3) (2^246) at a
  have b : Pf (U.map (rename Fin.succ)) (test W 4 3 2 1 0) (2^246+8) := by
    apply a.impI.impI.impI.impI.enlarge _ le_rfl
    have g := checkDepth (2 : Fin (n+5)) 4
    have y := checkDepth (1 : Fin (n+5)) 3
    have q := eqDepth W 0 2 1
    simp only [price,K,Force.valid,depth]
    omega
  have g : Pf D (claim w' 0) (2^246+24) := by
    apply b.allI.allI.allI.allI.enlarge _ le_rfl
    have u := testDepth W 4 3 2 1 0
    simp only [price,K,depth]
    omega
  apply g.impI.allI.enlarge _ le_rfl
  have u := claimDepth w' 0
  have v := claimDepth (w'.map Fin.succ) 0
  simp only [price,E,earlier,K,depth]
  omega

theorem progress (r : CheckRules Γ w) (s : GroundNaturals Γ) :
    Pf Γ (stage w) (2^246+30) := progressOf (ChecksOnly.ofNumeric r) s.ext

def predicate : HF.Formula 4 := claim ⟨1,2,3⟩ 0
def ax : HF.Formula 0 := close (inductionF predicate)
def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem predDepth : depth predicate ≤ 444 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (s : Background Ω) : Background (augment Ω) :=
  s.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem runOf (r : ChecksOnly Γ w)
    (s : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w) (2^246+31) := by
  let f := SetArithmetic.three w.carrier w.order w.names
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage w).imp (allChecks w)) 6 := h
  exact ap k (progressOf r s)

theorem run (r : CheckRules Γ w) (s : GroundNaturals Γ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w) (2^246+31) := runOf (ChecksOnly.ofNumeric r) s.ext law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchSameInduction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchSame
section



/-! # Equality of two numerical arguments on the verifier site

The upward implication uses uniqueness across arbitrary check graphs.
The downward implication uses the closed membership induction of Same.run.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

attribute [local irreducible] checkAt

theorem fromGround (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (l : Pf Γ (checkAt x a) T) (u : Pf Γ (checkAt y b) T) :
    Pf Γ ((HF.Formula.eq a b).imp (eqAt w p x y)) (2^247) := by
  let D := HF.Formula.eq a b :: Force.valid w p :: checkAt y b :: checkAt x a :: Γ
  have i : Force.extend id Γ D := Force.comp (addContext Γ (checkAt x a))
    (Force.comp (addContext _ (checkAt y b))
      (Force.comp (addContext _ (Force.valid w p)) (addContext _ (.eq a b))))
  have t : CheckRules D w := r.map i
  have e := checkedEqual (x:=x) (y:=y) (c:=a) (a:=b) t.eq t.unique
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have h := toForced (p:=p) t.eq t.data (get (.tail _ List.mem_cons_self)) e
  have k : Pf Γ ((checkAt x a).imp ((checkAt y b).imp
      ((Force.valid w p).imp ((HF.Formula.eq a b).imp (eqAt w p x y))))) (J+8008) := by
    apply h.impI.impI.impI.impI.enlarge _ le_rfl
    have c := checkDepth x a
    have d := checkDepth y b
    have b := eqDepth w p x y
    simp only [price,K,Force.valid,depth]
    omega
  exact pad (ap (ap (ap k l) u) v) (by decide)

theorem toGround (h : Pf Γ (allChecks w) (2^246+31)) (v : Pf Γ (Force.valid w p) T)
    (l : Pf Γ (checkAt x a) T) (u : Pf Γ (checkAt y b) T) :
    Pf Γ ((eqAt w p x y).imp (.eq a b)) (2^247) := by
  have d := claimDepth (w.map Fin.succ) 0
  have t := (h.allE a).enlarge
    (max_le le_rfl (show price (.all (claim (w.map Fin.succ) 0)) ≤ K by
      simp only [price,depth,K]; omega)) le_rfl
  rw [renClaim] at t
  change Pf Γ (claim w a) (2^246+33) at t
  let q := eqAt w p x y
  have b := useClaim (Order.extra q t) (Order.extra q l) (Order.extra q u)
    (Order.extra q v) (get List.mem_cons_self)
  apply b.impI.enlarge _ (by decide)
  have s := eqDepth w p x y
  simp only [price,depth,K,q]
  omega

theorem same (r : CheckRules Γ w) (s : GroundNaturals Γ) (law : Order.closed n ax ∈ Γ) :
    Agrees Γ w (HF.Formula.eq (0 : Fin 2) 1) := by
  have h := run r s law
  intro _ m Δ f i p σ τ v t
  have g := carry i h
  rw [allChecks,rename,renClaim] at g
  change Pf Δ (allChecks (w.map f)) (2^246+31) at g
  have above := fromGround (r.map i) v (t.check 0) (t.check 1)
  have below := toGround g v (t.check 0) (t.check 1)
  have e : 2^247 ≤ cost (HF.Formula.eq (0 : Fin 2) 1) := of_decide_eq_true rfl
  exact ⟨pad above e,pad below e⟩

variable {Ω : List (HF.Formula 1)}

theorem setup (i : Atoms.Equation.Instances Ω) (law : closedAtInput ax ∈ Ω) :
    Agrees (atSite (setupTheory Ω)) progressSite (HF.Formula.eq (0 : Fin 2) 1) :=
  same (setupChecks i (setupFamily Ω)) (setupGround Ω)
    (.tail _ (Order.Compose.source (k:=11) (setupKept law)))

/-- The one extra induction instance is provided by Same.insert. -/
theorem built (Ω : List (HF.Formula 1)) :
    Agrees (atSite (setupTheory (withCollection (augment Ω)))) progressSite
      (HF.Formula.eq (0 : Fin 2) 1) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchSame

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchFunction
section



/-! # Reversing the comparison of an operation on checks

Choose an output on the ground, give it a live check name, and compare
it with the forced output by uniqueness. Reflect equality of those
two checks. This never chooses an iteration graph from a forced
existential. The second input is unused for the successor test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

structure Test (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) : Prop where
  small : depth R ≤ 200
  rules : CheckRules Γ w
  eqs : Pf Γ (Same.allChecks w) (2^246+31)
  total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (number a) T → Pf Δ (number b) T → Pf Δ (value R a b) (2^250)
  forward : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
    Pf Δ (rename σ R) T → Pf Δ (tr (w.map f) p τ R) (96*T)
  unique : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p x y u v}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (named (w.map f) x) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (named (w.map f) u) T → Pf Δ (named (w.map f) v) T →
      Pf Δ (tr (w.map f) p (three x y u) R) (96*T) →
      Pf Δ (tr (w.map f) p (three x y v) R) T →
      Pf Δ (eqAt (w.map f) p u v) (2^251)

theorem Test.map (t : Test Γ w R) (i : Force.extend f Γ Δ) : Test Δ (w.map f) R := by
  have h := carry i t.eqs
  rw [Same.allChecks,rename,Same.renClaim] at h
  exact ⟨t.small,t.rules.map i,h,fun j => t.total (comp i j),fun j => t.forward (comp i j),
    fun j => t.unique (comp i j)⟩

private theorem slots (σ : Fin 3 → Fin n) :
    three (σ 0) (σ 1) (σ 2) = σ :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

private theorem checked (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24)
    (cz : Pf Γ (checkAt u z) 512) (l : Pf Γ (named w u) T) :
    Pf Γ (rename σ R) (2^251+3000) := by
  let ρ := three (σ 0) (σ 1) z
  let η := three (τ 0) (τ 1) u
  have a : Args Γ w ρ η := by
    constructor
    · exact Fin.cases (g.num 0) (Fin.cases (g.num 1) (Fin.cases (pad nz (by decide)) fun i => i.elim0))
    · exact Fin.cases (g.live 0) (Fin.cases (g.live 1) (Fin.cases l fun i => i.elim0))
    · exact Fin.cases (g.check 0) (Fin.cases (g.check 1) (Fin.cases (pad cz (by decide)) fun i => i.elim0))
  have m := t.forward (sameContext Γ) v a (pad b (by decide))
  have h' : Pf Γ (tr w p (three (τ 0) (τ 1) (τ 2)) R) T := by rwa [slots]
  have e := t.unique (sameContext Γ) v (g.live 0) (g.live 1) l (g.live 2) m h'
  have same := ap (Same.toGround t.eqs v (pad cz (by decide)) (g.check 2)) e
  have eqs : ∀ i, Pf Γ (.eq (ρ i) (σ i)) (2^251+1) :=
    Fin.cases (pad (t.rules.eq.refl (σ 0)) (by decide))
      (Fin.cases (pad (t.rules.eq.refl (σ 1)) (by decide)) (Fin.cases same fun i => i.elim0))
  have s := t.small
  exact pad (ap (t.rules.eq.substitute R (s.trans (by decide)) ρ σ eqs) b) (by omega)

private theorem withLive (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24)
    (cz : Pf Γ (checkAt u z) 512) : Pf Γ (rename σ R) (2^251+3010) := by
  have l := t.rules.live (sameContext Γ) z u (pad nz (by decide)) cz
  let A := named w u
  have i := addContext Γ A
  have a : Args (A :: Γ) w σ τ := g.map i
  have s : Pf (A :: Γ) (rename σ R) (2^251+3000) := checked (t.map i)
    (carryValid i v) a (Order.extra A h) (Order.extra A nz)
    (Order.extra A b) (Order.extra A cz) (get List.mem_cons_self)
  apply (l.cut s).enlarge _ (by decide)
  have k := t.small
  simp only [price,depth,depth_rename,K,named]; omega

open private CodeInduction.Line.rename_comp from Hub.ClassCost

private theorem withName (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T)
    (nz : Pf Γ (number z) 24) (b : Pf Γ (rel R (σ 0) (σ 1) z) 24) :
    Pf Γ (rename σ R) (2^251+3060) := by
  have m := t.rules.total (sameContext Γ) z (pad nz (by decide))
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 z.succ)
  have q := carry i nz
  rw [CodeInduction.Line.rename_number] at q
  have k := carry i b
  rw [renRel] at k
  have r := withLive (z:=z.succ) (u:=0) (t.map i) (carryValid i v) (g.map i)
    (carryTr i h) q k (get List.mem_cons_self)
  rw [← CodeInduction.Line.rename_comp] at r
  apply pad (m.exE (q:=rename σ R) r ?_ ?_) (by decide)
  · have := checkDepth 0 z.succ
    rw [price,depth_ex]; unfold K; omega
  · have := t.small
    rw [price,depth_rename]; unfold K; omega

theorem recover (t : Test Γ w R) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (h : Pf Γ (tr w p τ R) T) :
    Pf Γ (rename σ R) (2^251+3110) := by
  let r := andF (number 0) (rel R (σ 0).succ (σ 1).succ 0)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=r)
  have a : Pf (r :: Γ.map (rename Fin.succ)) r 0 := get List.mem_cons_self
  have k := valueSize t.small (σ 0) (σ 1)
  change depth (ex r) ≤ 220 at k
  rw [depth_ex] at k
  have m : price r ≤ K := by unfold price K; omega
  have out := withName (z:=0) (t.map i) (carryValid i v) (g.map i) (carryTr i h)
    (a.left m) (a.right m)
  rw [← CodeInduction.Line.rename_comp] at out
  have yes := t.total (sameContext Γ) (σ 0) (σ 1) (g.num 0) (g.num 1)
  change Pf Γ (ex r) (2^250) at yes
  apply pad (yes.exE (q:=rename σ R) out ?_ ?_) (by decide)
  · rw [price,depth_ex]; unfold K; omega
  · have := t.small
    rw [price,depth_rename]; unfold K; omega

theorem Test.agrees (t : Test Γ w R) : Agrees Γ w R := by
  intro z m Δ f i p σ τ v g
  have l := lowRename σ z
  have r := lowTr (w.map f) p τ z
  constructor
  · have j := addContext Δ (rename σ R)
    have a : Pf (rename σ R :: Δ) (tr (w.map f) p τ R) (96*T) :=
      t.forward (comp i j) (carryValid j v) (g.map j) (get List.mem_cons_self)
    exact pad (introPf a l r) (by unfold cost T; omega)
  · have j := addContext Δ (tr (w.map f) p τ R)
    have a : Pf (tr (w.map f) p τ R :: Δ) (rename σ R) (2^251+3110) :=
      recover (p:=p) (σ:=σ) (τ:=τ) ((t.map i).map j) (Order.extra _ v) (g.map j) (get List.mem_cons_self)
    exact pad (introPf a r l) (by unfold cost; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchFunction

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchSuccessor
section




/-! # The successor graph on check names

The second input is unused. Put the output before the predecessor
to reuse the forced successor law and its two membership inclusions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Successor
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt)
open private Force.trRename from Hub.CodeSiteTagRank
open private Decide.succAt from Hub.CodeNumericCheck
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
  {σ τ : Fin 3 → Fin n} {x y u v : Fin n}

attribute [local irreducible] Force.tr checkAt

def R : HF.Formula 3 := successor 0 2

private theorem asWitness (w : Site n) (p : Fin n) (τ : Fin 3 → Fin n) :
    tr w p τ R =
      tr w p (Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)) (successor 1 0) := by
  let f : Fin 4 → Fin 3 := Fin.cases 2 (fun _ => 0)
  have e : R = rename f (successor 1 0) := rfl
  rw [e,Force.trRename,show τ ∘ f = Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)
    from funext (Fin.cases rfl (fun _ => rfl))]

theorem low (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Args Γ w σ τ) (g : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (2^250) := by
  let D := successor (σ 0) (σ 2) :: checkAt (τ 0) (σ 0) ::
    checkAt (τ 2) (σ 2) :: Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ h)))
  have k : CheckRules D w := r.map i
  have step : Extension D w (τ 0) (τ 2) :=
    Decide.extension (a:=σ 0) (b:=σ 2) k.eq k.data (Decide.children k.eq w)
      k.realise k.unique (get (.tail _ List.mem_cons_self))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have vp : Pf D (Force.valid w p) 512 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have out := Decide.succAt (Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)) k.data vp step
  rw [asWitness]
  apply pad (out.supplyAll (e:=T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | hz
  · exact g
  · exact a.check 0
  · exact a.check 2
  · exact v
  · exact get hz

theorem forward (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Args Γ w σ τ) (g : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (96*T) :=
  pad (low r v a g) (by decide)

private theorem compare (r : CheckRules Γ w) (c : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hu : Pf Γ (named w u) 512) (hv : Pf Γ (named w v) 512)
    (l : Pf Γ (tr w p (three x y u) R) Fh)
    (h : Pf Γ (tr w p (three x y v) R) Fh) :
    Pf Γ (eqAt w p u v) (2^247+24) := by
  rw [asWitness] at l h
  exact equalByMembers r.data c vp hu hv
    (successorDetermines (fun _ => x) r.data vp l h)
    (successorDetermines (fun _ => x) r.data vp h l)

theorem unique (r : CheckRules Γ w) (c : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (_hx : Pf Γ (named w x) T)
    (_hy : Pf Γ (named w y) T) (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) R) (96*T))
    (h : Pf Γ (tr w p (three x y v) R) T) :
    Pf Γ (eqAt w p u v) (2^251) := by
  let D := tr w p (three x y u) R :: tr w p (three x y v) R ::
    named w u :: named w v :: Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ t =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ t))))
  have k : CheckRules D w := r.map i
  have b : Pf D (eqAt w p u v) (2^247+24) :=
    compare (x:=x) (y:=y) k (c.map i)
      (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply pad (b.supplyAll (e:=96*T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | hz
  · exact l
  · exact pad h (by decide)
  · exact pad hu (by decide)
  · exact pad hv (by decide)
  · exact pad vp (by decide)
  · exact get hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Successor
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchSuccessor

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueBase
section



/-! # Forcing the two arithmetic uniqueness laws

The source proofs have rank 2^240. The depth parameter 2^238 covers it,
and both descent and double-negation elimination start below 3*T there.
Cut the sum proof into the product proof before translating, so each
translation uses just the original eight closed facts.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

attribute [local irreducible] Force.tr

/-- The three set existence principles in the source proof's environment. -/
structure Inputs (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  seed : Pf Γ (tr w p Fin.elim0 NumberSetup.seed) h
  separate : Pf Γ (tr w p Fin.elim0 (RawSeparate.sepF Iteration.P)) h
  pairs : Pf Γ (tr w p Fin.elim0 (PureZFCore.sentence .pairing)) h

structure Equalities (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  refl : Pf Γ (tr w p Fin.elim0 Order.eqRefl) h
  symm : Pf Γ (tr w p Fin.elim0 Order.eqSymm) h
  trans : Pf Γ (tr w p Fin.elim0 Order.eqTrans) h
  mem : Pf Γ (tr w p Fin.elim0 Order.eqMem) h
  ext : Pf Γ (tr w p Fin.elim0 GroundMatrix.Equality.extF) h

structure Results (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  add : Pf Γ (tr w p Fin.elim0 Addition.uniqueF) h
  mul : Pf Γ (tr w p Fin.elim0 Multiplication.uniqueF) h

theorem addDepth : depth Addition.uniqueF = 83 := by decide +kernel

theorem productProof :
    Deriv Iteration.assumptions Multiplication.uniqueF Addition.cap 8659 := by
  apply ((Iteration.pureAdd Iteration.addNext).cut
    (Iteration.pureMul Iteration.mulNext)).enlarge _ le_rfl
  rw [price,depth,addDepth,Multiplication.uniqueDepth]
  exact of_decide_eq_true rfl

private theorem small : ∀ u ∈ Iteration.assumptions, depth u ≤ 2^238 := by
  intro u hu
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [NumberSetup.seedDepth]; decide
  · change depth (Atoms.Equation.closeFive (Iteration.separated 0 1 2 3)) ≤ 2^238
    simp only [Atoms.Equation.closeFive,depth,Iteration.sepDepth]
    decide
  all_goals exact of_decide_eq_true rfl

private theorem supply (a : Inputs Γ w p h) (e : Equalities Γ w p h) :
    ∀ u ∈ Iteration.assumptions, Pf Γ (tr w p Fin.elim0 u) h := by
  intro u hu
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.seed
  · exact a.separate
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext
  · exact a.pairs

theorem forceProof {φ : HF.Formula 0} (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (a : Inputs Γ w p h) (e : Equalities Γ w p h) (large : 3*T ≤ h)
    (t : Deriv Iteration.assumptions φ Addition.cap d) :
    Pf Γ (tr w p Fin.elim0 φ) (h+20*d) :=
  forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    t (by decide) small L vp (fun i => i.elim0) (supply a e) large

theorem translate (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (a : Inputs Γ w p h) (e : Equalities Γ w p h) (large : 3*T ≤ h) :
    Results Γ w p (h+173180) :=
  ⟨pad (forceProof L vp a e large (Iteration.pureAdd Iteration.addNext)) (by omega),
    forceProof L vp a e large productProof⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueEquality
section




/-! # Forcing the four closed equality laws

Each implication may select a different stronger condition. Descend the
earlier equalities before applying transitivity or membership substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open Atoms.EqLogic (eqAt carryEq)
open Decide (belowI forallI)

theorem refl (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) T) :
    Pf Γ (tr w p Fin.elim0 Order.eqRefl) (T+7) := by
  unfold Order.eqRefl
  refine forallI (d:=T+1) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  exact ap ((A.map i).here.refl (f p) x) (carryValid i vp)

theorem symm (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqSymm) (T+22) := by
  unfold Order.eqSymm
  refine forallI (d:=T+16) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+10) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine belowI (d:=T) (of_decide_eq_true rfl) ?_
  intro l Λ z s q v _ a
  exact (((A.map i).map j).map s).symmetry (x:=z (g x)) (y:=z y) v a

private theorem transAt (A : Foundation.Data Γ w) (p : Fin n) (σ : Fin 3 → Fin n) :
    Pf Γ (tr w p σ (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))) (T+26) := by
  refine belowI (d:=T+16) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ a
  refine belowI (d:=T+6) (of_decide_eq_true rfl) ?_
  intro k Θ g j t u e b
  have A' := (A.map i).map j
  have l : Pf Δ (eqAt (w.map f) q (f (σ 2)) (f (σ 1))) 512 := a
  have r := Foundation.descendEq A' (carryValid j v) u e (carryEq j l)
  exact Foundation.combineEq (z:=g (f (σ 0))) A' u r b

theorem trans (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqTrans) (T+44) := by
  unfold Order.eqTrans
  refine forallI (d:=T+38) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+32) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine forallI (d:=T+26) (of_decide_eq_true rfl) ?_
  intro l Λ z s t _
  exact transAt (((A.map i).map j).map s) _ _

private theorem memAtKey (A : Foundation.Data Γ w) (p : Fin n) (σ : Fin 4 → Fin n) :
    Pf Γ (tr w p σ (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))
      (T+688) := by
  refine belowI (d:=T+678) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ a
  refine belowI (d:=T+668) (of_decide_eq_true rfl) ?_
  intro k Θ g j t u e b
  have A' := (A.map i).map j
  have l : Pf Δ (eqAt (w.map f) q (f (σ 3)) (f (σ 2))) 512 := a
  have r := Foundation.descendEq A' (carryValid j v) u e (carryEq j l)
  have b' : Pf Θ (eqAt ((w.map f).map g) t (g (f (σ 1))) (g (f (σ 0)))) 512 := b
  refine belowI (d:=T+658) (of_decide_eq_true rfl) ?_
  intro l' Λ z s y h' m' c
  have D := A'.map s
  have xy := D.lowerEq (carryValid s u) h' m' (carryEq s r)
  have zt := Foundation.descendEq D (carryValid s u) h' m' (carryEq s b')
  exact pad (Decide.transport D h' xy zt c) (by decide)

theorem mem (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqMem) (T+712) := by
  unfold Order.eqMem
  refine forallI (d:=T+706) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+700) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine forallI (d:=T+694) (of_decide_eq_true rfl) ?_
  intro l Λ z s t _
  refine forallI (d:=T+688) (of_decide_eq_true rfl) ?_
  intro r Ξ b c u _
  exact memAtKey ((((A.map i).map j).map s).map c) _ _

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueEquality

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt
section


/-! # Extensionality for the graph comparison

At a stronger condition, specialize the forced membership equivalence to
each live name in the inclusion test. Each projected implication acts at
that condition. The active children are live by name closure.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open Decide (belowI forallI NameClosure InclusionTest)

private def forward : HF.Formula 3 := .imp (.mem 0 2) (.mem 0 1)
private def backward : HF.Formula 3 := .imp (.mem 0 1) (.mem 0 2)
private def same : HF.Formula 2 := .all (andF forward backward)

private theorem inclusions (A : Foundation.Data Γ w) (σ : Fin 2 → Fin n)
    (v : Pf Γ (Force.valid w p) 512) (t : Pf Γ (tr w p σ same) 512) :
    InclusionTest Γ w p (σ 1) (σ 0) ∧ InclusionTest Γ w p (σ 0) (σ 1) := by
  constructor
  · intro m Δ f i q x vq e live l
    let τ : Fin 3 → Fin m := Fin.cases x (f ∘ σ)
    have k := Force.allE (r:=2) (u:=andF forward backward) (of_decide_eq_true rfl)
      (carryTr i t) live
    have imp := Decide.firstAt (σ:=τ) (P:=forward) (Q:=backward) (A.map i).order (carryValid i v)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) k
    have left : Pf Δ (tr (w.map f) q τ (.mem 0 2)) Decide.H := l
    have out := Force.mp (r:=3) (σ:=τ) (a:=.mem 0 2) (b:=.mem 0 1) (e:=Decide.H)
      (of_decide_eq_true rfl) imp (pad vq (by decide)) (pad e (by decide)) left
    exact pad out (by decide)
  · intro m Δ f i q x vq e live r
    let τ : Fin 3 → Fin m := Fin.cases x (f ∘ σ)
    have k := Force.allE (r:=2) (u:=andF forward backward) (of_decide_eq_true rfl)
      (carryTr i t) live
    have imp := Decide.secondAt (σ:=τ) (P:=forward) (Q:=backward) (A.map i).order (carryValid i v)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) k
    have right : Pf Δ (tr (w.map f) q τ (.mem 0 1)) Decide.H := r
    have out := Force.mp (r:=3) (σ:=τ) (a:=.mem 0 1) (b:=.mem 0 2) (e:=Decide.H)
      (of_decide_eq_true rfl) imp (pad vq (by decide)) (pad e (by decide)) right
    exact pad out (by decide)

private theorem extAt (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (σ : Fin 2 → Fin n)
    (x : Pf Γ (named w (σ 1)) 512) (y : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (same.imp (.eq 1 0))) (2^247+34) := by
  refine belowI (d:=2^247+24) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ t
  obtain ⟨a,b⟩ := inclusions (A.map i) (f ∘ σ) v t
  exact Decide.equalByMembers (x:=f (σ 1)) (y:=f (σ 0)) (A.map i) (C.map i)
    v (carry i x) (carry i y) a b

attribute [local irreducible] Force.tr

private theorem extOne (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (σ : Fin 1 → Fin n) (l : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (.all (same.imp (.eq 1 0)))) (2^247+40) := by
  refine forallI (d:=2^247+34) (of_decide_eq_true rfl) ?_
  intro k Θ g j y r
  let τ : Fin 2 → Fin k := Fin.cases y (g ∘ σ)
  exact extAt (A.map j) (C.map j) (g p) τ (carry j l) r

theorem ext (A : Foundation.Data Γ w) (C : NameClosure Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 GroundMatrix.Equality.extF) (2^247+46) := by
  rw [show GroundMatrix.Equality.extF = .all (.all (same.imp (.eq 1 0))) from rfl]
  refine forallI (d:=2^247+40) (of_decide_eq_true rfl) ?_
  intro m Δ f i x l
  let τ : Fin 1 → Fin m := Fin.cases x (f ∘ Fin.elim0)
  exact extOne (A.map i) (C.map i) (f p) τ l

theorem equalities (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (large : 2^247+46 ≤ h) : Equalities Γ w p h :=
  ⟨pad (refl A vp) (le_trans (by decide) large),
    pad (symm A p) (le_trans (by decide) large),
    pad (trans A p) (le_trans (by decide) large),
    pad (mem A p) (le_trans (by decide) large),
    pad (ext A C p) large⟩

theorem run (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (a : Inputs Γ w p h) (large : 2^247+46 ≤ h) :
    Results Γ w p (h+173180) :=
  translate A.order vp a (equalities A C vp large) (le_trans (by decide) large)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeForcedUnique
section


/-! # Applying forced uniqueness to two arithmetic tests

The four universal binders are instantiated at live names. Both
implications are used at the original condition, so comparison of
outputs requires no choice of a graph witnessing either test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open SetArithmetic (three rename)
open GraphKit (depth_rename)
open GroundMatrix.Translation (S)
open Atoms.EqLogic (eqAt)
variable {x y u v : Fin n} {e : Nat}
attribute [local irreducible] Force.tr

private def unique (R : HF.Formula 3) : HF.Formula 0 :=
  .all (.all (.all (.all (.imp (rename (three 3 2 1) R)
    (.imp (rename (three 3 2 0) R) (.eq 1 0))))))

private theorem assign (R : HF.Formula 3) (τ : Fin 4 → Fin n) (a b c : Fin 4)
    (z : Pf Γ (tr w p (three (τ a) (τ b) (τ c)) R) d) :
    Pf Γ (tr w p τ (rename (three a b c) R)) d := by
  have l := CodeInduction.Line.Ground.translateRename R (three a b c)
    p w.carrier w.order w.names τ
  rw [SetArithmetic.three_map] at l
  unfold tr at z ⊢
  rw [l]
  exact z

private theorem atOutput (σ : Fin 4 → Fin n) :
    tr w p σ (.eq 1 0) = eqAt w p (σ 1) (σ 0) := by
  unfold eqAt tr
  rfl

private theorem bound {t a b c : Nat} :
    max (max (max (max (max (max a t + 3) t + 3) t + 3) t + 3) (max (t+1) b) + 5)
      (max (t+1) c) + 5 ≤ max (max a t) (max b c) + 22 := by
  let M := max (max a t) (max b c)
  have z : max a t ≤ M := le_max_left ..
  have v : t ≤ M := (le_max_right ..).trans z
  have r : max (t+1) b ≤ M+12 := by unfold M; omega
  have s : max (t+1) c ≤ M+17 := by unfold M; omega
  have f : max (max (max (max a t + 3) t + 3) t + 3) t + 3 ≤ M+12 := by
    omega
  exact Nat.add_le_add_right (max_le (Nat.add_le_add_right (max_le f r) 5) s) 5

private theorem applyUnique {R : HF.Formula 3} (sm : depth R ≤ 129)
    (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (law : Pf Γ (tr w p Fin.elim0 (unique R)) h)
    (l : Pf Γ (tr w p (three x y u) R) d) (r : Pf Γ (tr w p (three x y v) R) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) := by
  let τ : Fin 4 → Fin n := Fin.cases v (Fin.cases u (Fin.cases y (Fin.cases x Fin.elim0)))
  let a : HF.Formula 4 := rename (three 3 2 1) R
  let b : HF.Formula 4 := rename (three 3 2 0) R
  have s : depth (a.imp (b.imp (.eq 1 0))) ≤ 131 := by
    simp only [a,b,depth,depth_rename]; omega
  have t : depth (b.imp (.eq 1 0)) ≤ B+4 := by
    simp only [b,depth,depth_rename,B]; omega
  have f : Pf Γ (tr w p Fin.elim0 (.all (.all (.all (.all (a.imp (b.imp (.eq 1 0))))))))
      h := law
  have a₁ := Force.allE (by rw [depth,depth,depth,depth]; unfold B; omega) f hx
  have a₂ := Force.allE (by rw [depth,depth,depth]; unfold B; omega) a₁ hy
  have a₃ := Force.allE (by rw [depth,depth]; unfold B; omega) a₂ hu
  have a₄ := Force.allE (by rw [depth]; unfold B; omega) a₃ hv
  have e₁ := Force.mp (σ:=τ) (a:=a) (b:=b.imp (.eq 1 0)) (e:=max (T+1) d)
    (s.trans (by decide)) a₄ (pad vp (by omega)) (pad (Force.self L vp) (by omega))
    (pad (assign R τ 3 2 1 l) (by omega))
  have e₂ := Force.mp (σ:=τ) (a:=b) (b:=.eq 1 0) (e:=max (T+1) e)
    t e₁ (pad vp (by omega)) (pad (Force.self L vp) (by omega))
    (pad (assign R τ 3 2 0 r) (by omega))
  rw [atOutput] at e₂
  exact pad e₂ bound

theorem Results.addAt (a : Results Γ w p h) (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) S.add) d) (r : Pf Γ (tr w p (three x y v) S.add) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) :=
  applyUnique (R:=S.add) ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    L vp hx hy hu hv a.add l r

theorem Results.mulAt (a : Results Γ w p h) (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) S.mul) d) (r : Pf Γ (tr w p (three x y v) S.mul) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) :=
  applyUnique (R:=S.mul) (MulAdvance.productDepth (0 : Fin 3) 1 2).le L vp hx hy hu hv a.mul l r

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeForcedUnique

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchOutputs
section




/-! # Totality in the verifier and comparison of successors

The ground calculations may use a smaller rank and a fixed input proof
height. Substitution for the two number tests restores the verifier's
arbitrary arguments without repeating any graph inductions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Hub.ClassCost

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

open DecoderArithmetic.Values (successorAt)

private theorem supplyNumbers
    (a₀ : Data Γ) (na : Pf Γ (number a) T) (nb : Pf Γ (number b) T)
    (proveValue : ∀ {m} {Δ : List (HF.Formula m)} {x y : Fin m}, Data Δ →
      AddSeed.Pf Δ (number x) 512 → AddSeed.Pf Δ (number y) 512 →
      AddSeed.Pf Δ (value R x y) 3000) : Pf Γ (value R a b) (2^250) := by
  let D := number a :: number b :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have g := proveValue (x:=a) (y:=b) (a₀.map i) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  apply pad (g.supplyAll (e:=T) (by decide) ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact na
  · exact nb
  · exact get hz

theorem successor (A : Data Γ) (r : CheckRules Γ w)
    (c : NameClosure Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31)) :
    Agrees Γ w ArithmeticPath.canonical.succ := by
  have k : Test Γ w Successor.R := by
    refine ⟨of_decide_eq_true rfl,r,e,?_,?_,?_⟩
    · intro m Δ f i x y nx ny
      apply supplyNumbers (A.map i) nx ny
      intro l Ξ u v t nu _
      exact AddSeed.pad (successorAt t nu) (by decide)
    · intro m Δ f i
      exact Successor.forward (r.map i)
    · intro m Δ f i
      exact Successor.unique (r.map i) (c.map i)
  exact k.agrees.reindex (three 0 0 (1 : Fin 2))

def Above (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
    Pf Δ (rename σ R) T → Pf Δ (tr (w.map f) p τ R) (96*T)

def Uniqueness (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p}, Pf Δ (Force.valid (w.map f) p) T →
    ForcedUnique.Results Δ (w.map f) p (96*T)

theorem add (A : Data Γ) (r : CheckRules Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31))
    (l : Above Γ w symbols.add) (j : Uniqueness Γ w) : Agrees Γ w symbols.add := by
  apply Test.agrees
  refine ⟨DecoderArithmetic.Values.addSize,r,e,?_,l,?_⟩
  · intro m Δ f i x y nx ny
    exact supplyNumbers (A.map i) nx ny (fun k u v => AddSeed.pad (k.sum u v) (by decide))
  · intro m Δ f i p x y u v vp hx hy hu hv a b
    exact pad ((j i vp).addAt (r.map i).data.order vp hx hy hu hv a b) (by decide)

theorem mul (A : Data Γ) (r : CheckRules Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31))
    (l : Above Γ w symbols.mul) (j : Uniqueness Γ w) : Agrees Γ w symbols.mul := by
  apply Test.agrees
  refine ⟨DecoderArithmetic.Values.mulSize,r,e,?_,l,?_⟩
  · intro m Δ f i x y nx ny
    exact supplyNumbers (A.map i) nx ny (fun k u v => AddSeed.pad (k.mulAt u v) (by decide))
  · intro m Δ f i p x y u v vp hx hy hu hv a b
    exact pad ((j i vp).mulAt (r.map i).data.order vp hx hy hu hv a b) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchOutputs

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchFixed
section



/-! # The three numerical typing laws in both interpretations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}

open Force
variable {w : Site n} {p : Fin n} {φ : HF.Formula 0} {d : Nat}

private theorem ordinary (E : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (a : AddSeed.Pf Pure.theory φ d) (small : d ≤ 612) :
    Pf Γ (Order.closed n φ) (80*T) := by
  have h : ∀ u ∈ Pure.theory.map (rename (Fin.elim0 : Fin 0 → Fin n)), u ∈ Γ := by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact E.r
    · exact E.s
    · exact E.t
    · exact E.m
    · exact ext
  exact ((a.subst Fin.elim0).weaken h).enlarge (by decide) (small.trans (by decide))

theorem ground (E : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ) :
    Ground Γ :=
  ⟨ordinary E ext Pure.eqn (by decide),ordinary E ext Pure.base (by decide),
    ordinary E ext Pure.step le_rfl⟩

attribute [local irreducible] Force.tr

private theorem size : ∀ u ∈ Pure.theory, depth u ≤ 2^238 := by
  intro u hu
  simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl

private theorem supply (e : ForcedUnique.Equalities Γ w p (2^247+46)) :
    ∀ u ∈ Pure.theory, Pf Γ (tr w p Fin.elim0 u) (2^247+46) := by
  intro u hu
  simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext

private theorem translate (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (e : ForcedUnique.Equalities Γ w p (2^247+46))
    (a : AddSeed.Pf Pure.theory φ d) (small : d ≤ 612) :
    Pf Γ (tr w p Fin.elim0 φ) (80*T) := by
  apply pad (forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    a (by decide) size L vp (fun i => i.elim0) (supply e) (by decide))
  unfold T; omega

theorem forced (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) : Forced Γ w p := by
  have e := ForcedUnique.equalities A C vp le_rfl
  exact ⟨translate A.order vp e Pure.eqn (by decide),translate A.order vp e Pure.base (by decide),
    translate A.order vp e Pure.step le_rfl⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchFixed

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeStep
section



/-! # Bounded set proofs of the type of a term

The previous result is a hypothesis at a successor. Discharging it
before translation makes the cost of passing it to this proof independent
of the subterm. The two binary operations need no induction hypothesis. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open private Line.rename_number from Hub.ClassCost

def returns (G : HF.Formula (r+1)) : HF.Formula r :=
  .all (G.imp (number 0))

def unary (G : HF.Formula (r+1)) : HF.Formula (r+1) :=
  ex (andF (rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) G) (successor 0 1))

abbrev cap := T + 1024
abbrev rank := 4*cap
abbrev Step (r : Nat) (law : HF.Formula 0) (u : HF.Formula r) :=
  Deriv [Order.closed r law] u rank 256

theorem retSize {G : HF.Formula (r+1)} (h : depth G ≤ T) :
    depth (returns G) ≤ T+2 := by
  have a : depth (number (0 : Fin (r+1))) ≤ T := of_decide_eq_true rfl
  simp only [returns,depth]; omega

theorem param (i : Fin r) :
    Step r equal ((number i).imp (returns (.eq 0 i.succ))) := by
  have h : Deriv [Order.closed r equal] (.all
      ((number 0).imp (returns (.eq 0 (1 : Fin (r+2)))))) 0 0 :=
    Deriv.hyp List.mem_cons_self
  exact (h.allE i).enlarge (of_decide_eq_true rfl) (by decide)

theorem base (r : Nat) : Step r zero (returns (empty 0)) :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem apSmall {a b : HF.Formula n} {e : Nat}
    (f : Deriv Γ (a.imp b) rank d) (x : Deriv Γ a rank e) :
    Deriv Γ b rank (max d e+1) := (f.mp x).enlarge (max_le le_rfl le_rfl) le_rfl

theorem unaryStep {G : HF.Formula (r+1)} (h : depth (unary G) ≤ T) :
    Step r succ ((returns G).imp (returns (unary G))) := by
  let b := andF (rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) G)
    (successor (0 : Fin (r+2)) 1)
  have a : depth b ≤ T := by change depth (ex b) ≤ T at h; rw [depth_ex] at h; omega
  have g : depth G ≤ T := by unfold b at a; rw [depth_and,depth_rename] at a; omega
  let Θ := returns G :: [Order.closed r succ]
  let Ξ := ex b :: Θ.map (rename Fin.succ)
  let Λ := b :: Ξ.map (rename Fin.succ)
  have i : Deriv Λ b rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have j : Deriv Ξ (rename Fin.succ (returns G)) 0 0 :=
    Deriv.hyp (.tail _ List.mem_cons_self)
  have l : Deriv Θ (.all (.all ((number 0).imp
      ((successor 0 1).imp (number (1 : Fin (r+2))))))) 0 0 :=
    Deriv.hyp (.tail _ List.mem_cons_self)
  have z := l.fresh
  have w := (z.weaken (Θ:=Ξ) (fun _ i => .tail _ i)).fresh
  have step : Deriv Λ ((number 0).imp ((successor 0 1).imp (number 1))) rank 4 :=
    (w.weaken (fun _ u => .tail _ u)).enlarge (of_decide_eq_true rfl) le_rfl
  have bound : price b ≤ rank := by unfold price rank cap; omega
  have u : price (rename Fin.succ (returns G)) ≤ rank := by
    rw [price,depth_rename]; have := retSize g; unfold rank cap; omega
  rw [returns,rename,rename] at j u
  have ih := (j.fresh.weaken (Θ:=Λ) (fun _ v => .tail _ v)).enlarge
    (max_le (Nat.zero_le _) u) le_rfl
  have done₀ := apSmall ih (i.left bound)
  have out := apSmall (apSmall step done₀) (i.right bound)
  have v : Deriv Ξ (ex b) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have room : price (ex b)+64 ≤ rank := by rw [price,depth_ex]; unfold rank cap; omega
  have raw := v.exE (q:=number 0) (e:=27)
    (by rw [Line.rename_number]; exact out) room (of_decide_eq_true rfl)
  refine (raw.impI.allI (Δ:=Θ)).impI.enlarge ?_ (by decide)
  have c := retSize h
  have y := retSize g
  change depth (returns (ex b)) ≤ _ at c
  simp only [returns,depth] at c y
  simp only [price,returns,depth,rank,cap]; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeReplay
section


/-! # Passing an induction hypothesis into a short translated proof

The proof receiving the hypothesis is translated first. At the same
condition a single application costs five above the larger height. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open private Force.trRename from Hub.CodeSiteTagRank
attribute [local irreducible] Force.tr

variable {σ τ : Fin r → Fin n} {a b : HF.Formula r} {e : Nat}

structure State (Γ : List (HF.Formula n)) (w : Site n)
    (σ τ : Fin r → Fin n) : Prop where
  plain : Ground Γ
  translated : ∀ p, Pf Γ (Force.valid w p) T → Forced Γ w p
  site : Laws Γ w
  live : ∀ i, Pf Γ (named w (τ i)) T
  num : ∀ i, Pf Γ (number (σ i)) (80*T)
  checked : ∀ p, Pf Γ (Force.valid w p) T → ∀ i, Pf Γ (tr w p τ (number i)) (80*T)

structure Both (Γ : List (HF.Formula n)) (w : Site n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) (d : Nat) : Prop where
  plain : Pf Γ (rename σ a) d
  translated : ∀ p, Pf Γ (Force.valid w p) T → Pf Γ (tr w p τ a) d

theorem Both.pad (x : Both Γ w σ τ a d) (j : d ≤ e) :
    Both Γ w σ τ a e := ⟨Force.pad x.plain j, fun p v => Force.pad (x.translated p v) j⟩

variable (s : State Γ w σ τ)
include s

theorem applyAt (x : Both Γ w σ τ (.imp a b) d) (y : Both Γ w σ τ a e)
    (u : depth (.imp a b) ≤ B+4) (v : T+1 ≤ e) :
    Both Γ w σ τ b (max d e+5) :=
  ⟨pad (ap x.plain y.plain) (by omega),fun p t => Force.mp u (x.translated p t)
    (pad t (by omega)) (pad (Force.self s.site t) v) (y.translated p t)⟩

theorem replay {law : HF.Formula 0} (l : depth law ≤ cap)
    (g : Pf Γ (Order.closed n law) (80*T))
    (f : ∀ p, Pf Γ (Force.valid w p) T → Pf Γ (tr w p Fin.elim0 law) (80*T))
    (a₀ : Step r law a) : Both Γ w σ τ a (83*T) := by
  constructor
  · apply pad (d:=80*T+256) _ (by decide)
    apply a₀.supply (f:=σ) (by decide)
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [Order.closed,Line.rename_comp,
      show σ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]
    exact g
  · intro p vp
    have small : ∀ u ∈ [Order.closed r law], depth u ≤ cap := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [Order.closed,depth_rename]
      exact l
    have facts : ∀ u ∈ [Order.closed r law], Pf Γ (tr w p τ u) (82*T) := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [Order.closed,Force.trRename,
        show τ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]
      exact pad (f p vp) (by decide)
    exact pad (forceFromBound (cap:=cap) (base:=82*T) (by decide) (by decide)
      (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
      a₀ le_rfl small s.site vp s.live facts le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeReplay

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeBinary
section


/-! # The built-in output guard of a binary graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open private Line.rename_number from Hub.ClassCost

def bundle (p q tail : HF.Formula (r+3)) : HF.Formula (r+1) :=
  ex (ex (andF p (andF q (andF (number 1) (andF (number 0) (andF (number 2) tail))))))

private theorem inside {a b u : HF.Formula n} {e : Nat}
    (k : Deriv Γ (andF a b) rank d) (h : depth (andF a b) ≤ T)
    (next : depth b ≤ T → Deriv Γ b rank (d+24) → Deriv Γ u rank e) :
    Deriv Γ u rank e := by
  have priceCap : price (andF a b) ≤ rank := by unfold price rank cap; omega
  exact next (by rw [depth_and] at h; omega) (k.right priceCap)

theorem binaryStep {p q tail : HF.Formula (r+3)} (h : depth (bundle p q tail) ≤ T) :
    Step r zero (returns (bundle p q tail)) := by
  let u := andF p (andF q (andF (number 1) (andF (number 0) (andF (number 2) tail))))
  let Θ : List (HF.Formula r) := [Order.closed r zero]
  let Ξ := ex (ex u) :: Θ.map (rename Fin.succ)
  let Λ := ex u :: Ξ.map (rename Fin.succ)
  let Ψ := u :: Λ.map (rename Fin.succ)
  change depth (ex (ex u)) ≤ T at h
  have hs := retSize h
  rw [depth_ex,depth_ex] at h
  have a : Deriv Ψ u rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have v : Deriv Ψ (number 2) rank 120 := by
    refine inside a (by change depth u ≤ T; omega) fun h₁ b => inside b h₁ fun h₂ c =>
      inside c h₂ fun h₃ d => inside d h₃ fun h₄ e => ?_
    exact e.left (by unfold price rank cap; omega)
  have b : Deriv Λ (ex u) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have a₁ : Deriv Ξ (ex (ex u)) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have c := b.exE (q:=number 1) (e:=120) (by rw [Line.rename_number]; exact v) (by rw [price,depth_ex]; unfold rank cap; omega)
    (of_decide_eq_true rfl)
  have l := a₁.exE (q:=number 0) (e:=168) (by rw [Line.rename_number]; exact c) (by rw [price,depth_ex,depth_ex]; unfold rank cap; omega)
    (of_decide_eq_true rfl)
  refine (l.impI.allI (Δ:=Θ)).enlarge ?_ (by decide)
  simp only [returns,depth] at hs
  simp only [price,depth,rank,cap]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeBinary

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeGraph
section






/-! # All values of a numerical term are numbers in both interpretations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Hub.ClassCost
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private move reindex from Hub.CodeCheckSuccessor
open private LaverWA0.VonNeumannArithmetic.iterate from Q5Bounds.Theory.VonNeumannArithmetic
attribute [local irreducible] Force.tr

variable {σ τ : Fin r → Fin n} {B₀ : SortContext sig}

def budget (G : HF.Formula (r+1)) := 83*T+5*(depth G+1)

def Types (Γ : List (HF.Formula n)) (w : Site n) (σ τ : Fin r → Fin n)
    (G : HF.Formula (r+1)) : Prop :=
  depth G ≤ T → Both Γ w σ τ (returns G) (budget G)

section
variable (s : State Γ w σ τ)
include s

theorem variableType (i : Fin r) : Types Γ w σ τ (.eq 0 i.succ) := by
  intro _
  have l := replay s (of_decide_eq_true rfl) s.plain.eqn (fun p h => (s.translated p h).eqn)
    (param i)
  have k : Both Γ w σ τ (number i) (80*T) :=
    ⟨s.num i,fun p h => s.checked p h i⟩
  exact (applyAt s l k (of_decide_eq_true rfl) (by decide)).pad
    (by rw [budget]; omega)

theorem simpleType {G : HF.Formula (r+1)}
    (u : depth G ≤ T → Step r zero (returns G)) : Types Γ w σ τ G := by
  intro small
  exact (replay s (of_decide_eq_true rfl) s.plain.base
    (fun p h => (s.translated p h).base) (u small)).pad (Nat.le_add_right _ _)

theorem unaryType {G : HF.Formula (r+1)}
    (ih : Types Γ w σ τ G) : Types Γ w σ τ (unary G) := by
  intro h
  have d : depth G < depth (unary G) := by rw [unary,depth_ex,depth_and,depth_rename]; omega
  have a : depth G ≤ T := d.le.trans h
  have c := replay s (of_decide_eq_true rfl) s.plain.step
    (fun p h => (s.translated p h).step) (unaryStep h)
  have bound : depth ((returns G).imp (returns (unary G))) ≤ Force.B+4 := by
    have := retSize h
    have t := retSize a
    rw [depth]
    unfold T at *
    unfold Force.B
    omega
  exact (applyAt s c (ih a) bound (by unfold budget T; omega)).pad (by unfold budget; omega)

omit s in
private theorem skip (t : Slots B₀ [] r) (a : Arg B₀) :
    valueAt t.up.up 0 a =
      rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) (valueAt t.up 0 a) := by
  rw [move]
  rfl

open private Line.rename_number from Hub.ClassCost

private theorem bothArgs (p q : HF.Formula (r+3)) (u : HF.Formula 3) :
    Types Γ w σ τ (ex (ex (andF p (andF q
      (rename (three 1 0 2) (andF (number 0) (andF (number 1) (andF (number 2) u)))))))) := by
  rw [Line.rename_and,Line.rename_and,Line.rename_and,
    Line.rename_number,Line.rename_number,Line.rename_number]
  exact simpleType (G:=bundle p q (rename (three 1 0 2) u)) s binaryStep

theorem graphType (t : Slots B₀ [] r) :
    (a : Arg B₀) → Types Γ w σ τ (valueAt t.up 0 a)
  | .bvar i => by
    rw [valueAt,SetArithmetic.graph]
    exact variableType s (t.bound i)
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [valueAt,SetArithmetic.graph]
    exact simpleType (G:=empty 0) s (fun _ => base r)
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt,SetArithmetic.graph]
    change Types Γ w σ τ (ex (andF (valueAt t.up.up 0 a) (successor 0 1)))
    rw [skip]
    exact unaryType s (graphType t a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt,SetArithmetic.graph]
    let z : HF.Formula 3 := LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 0 1 2
    exact bothArgs s (valueAt t.up.up.up 1 a) (valueAt t.up.up.up 0 b) z
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt,SetArithmetic.graph]
    let z : HF.Formula 3 := LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 0 1 2
    exact bothArgs s (valueAt t.up.up.up 1 a) (valueAt t.up.up.up 0 b) z
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

end

open Decide Decide.Numericity
open private Force.trRename from Hub.CodeSiteTagRank

theorem readCheck {a x : Fin n} (h : Facts Γ w)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (chk : Pf Γ (checkAt x a) T) (l : Pf Γ (named w x) T) :
    Pf Γ (Decide.numeric w p x) (80*T) := by
  let D := Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ h
  have z : Facts D w := h.map i
  have u := Decide.Numericity.run (p:=p) z.data z.closed z.cases (get List.mem_cons_self) z.law
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (u.allE a).enlarge (max_le le_rfl (Decide.Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  change Pf D (claim w p a) (2^250+17+2) at q
  have b := atDepth (w.map Fin.succ) p.succ a.succ 0
  have j := ((ap q (na.weaken (fun _ j => .tail _ j))).allE x).enlarge
    (max_le le_rfl (Decide.Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renAt] at j
  have t := ap (ap j (chk.weaken (fun _ j => .tail _ j))) (l.weaken (fun _ j => .tail _ j))
  have b₀ : Pf D (Decide.numeric w p x) _ := t
  apply (v.cut b₀).enlarge _ (by decide)
  have u := numericDepth w p x
  simp only [price,depth,Force.valid,K]; omega

theorem state
    (eqs : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Facts Γ w) (args : Args Γ w σ τ) : State Γ w σ τ := by
  refine ⟨ground eqs ext, fun _ => forced h.data h.closed, h.data.order, args.live,
    fun i => pad (args.num i) (by decide), ?_⟩
  intro p v i
  have r := readCheck h v (args.num i) (args.check i) (args.live i)
  have t : tr w p τ (number i) = Decide.numeric w p (τ i) := by
    change tr w p τ (rename (fun _ : Fin 1 => i) (number 0)) = _
    rw [Force.trRename]
    rfl
  rw [t]
  exact r

theorem typedTerms (eqs : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Facts Γ w) : TypedTerms Γ w := by
  intro B₀ r t a small m Δ f i σ τ args
  have s := state (eqs.map i) (i _ ext) (h.map i) args
  have g := graphType s t a small
  let G := valueAt t.up 0 a
  have k : depth (returns G) ≤ T+2 := retSize small
  have z : budget (valueAt t.up 0 a) ≤ 88*T+5 := by
    unfold budget
    omega
  constructor
  · intro x v
    have b := g.plain.specialise x (by
      change price (returns G) ≤ K
      rw [price]
      unfold T at k
      unfold K; omega)
    exact pad (ap b v) (by unfold T at *; omega)
  · intro p x vp name v
    have size : depth (returns G) ≤ Force.B+4 := k.trans (by decide)
    have c := Force.allE (u:=G.imp (number 0)) size (g.translated p vp) name
    have d : depth (G.imp (number 0)) ≤ Force.B+4 := by
      rw [returns,depth] at size
      omega
    exact pad (Force.mp (e:=T+1) d c (pad vp (by omega)) (Force.self s.site vp)
      (pad v (by omega))) (by unfold T at *; omega)

/-- All the intermediate output typing obligations in arithmetic
    reflection follow from the common input theory. -/
theorem atSetup {Ω : List (HF.Formula 1)}
    (symbols : SymbolTests (atSite (setupTheory (withCollection Ω))) progressSite) :
    Equations (atSite (setupTheory (withCollection Ω))) progressSite := by
  let Λ := withCollection Ω
  have i : Force.extend (fun _ : Fin 1 => Fin.last 11)
      (setupTheory Λ) (atSite (setupTheory Λ)) :=
    fun _ t => .tail _ (List.mem_map_of_mem t)
  have e : Order.Equality (setupTheory Λ) := inputEquality _
  have eqs : Order.EqEnv (setupTheory Λ) := ⟨e.refl,e.symm,e.trans,e.mem⟩
  have a := setupChecks (collectionInputs Ω) (setupFamily Λ)
  have t : TypedTerms (atSite (setupTheory Λ)) progressSite := typedTerms (eqs.map i) (i _ (setupExt Λ)) (setupNumbers a)
  intro B₀ r s x y
  exact setupEquations (Ω:=Ω) t symbols s x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeGraph
