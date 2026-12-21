import Hub.CodeRecognizePacket
import Hub.CodeSetExtractInput

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks
section


/-! # Ground check laws shared by numeral decisions and numericity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Hub.ClassCost

abbrev J : Nat := 2^245

def childAt (y a : Fin n) := ex (andF (.mem 0 a.succ) (checkAt y.succ 0))

def Children (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p z a y, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (checkAt z a) 512 → Pf Δ (child (w.map f) p y z) 512 → Pf Δ (childAt y a) J

def Realise (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p z a b y, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (checkAt z a) 512 → Pf Δ (.mem b a) 512 → Pf Δ (checkAt y b) 512 →
      Pf Δ (child (w.map f) p y z) J

def Live (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a y, Pf Δ (number a) 512 → Pf Δ (checkAt y a) 512 →
      Pf Δ (named (w.map f) y) J

def Total (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 512 → Pf Δ (ex (checkAt 0 a.succ)) J

def Unique (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a y z, Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) J

theorem renCheck (f : Fin n → Fin m) (y a : Fin n) :
    rename f (checkAt y a) = checkAt (f y) (f a) := by
  rw [checkAt,Line.rename_comp,SetArithmetic.three_map]; rfl

theorem renChild (f : Fin n → Fin m) (y a : Fin n) :
    rename f (childAt y a) = childAt (f y) (f a) := by
  rw [childAt,Line.rename_ex,Line.rename_and,renCheck]; rfl

theorem carryCheck (i : Force.extend f Γ Δ) (h : Pf Γ (checkAt y a) d) :
    Pf Δ (checkAt (f y) (f a)) d := by
  rw [← renCheck]; exact carry i h

theorem checkDepth (y a : Fin n) : depth (checkAt y a) ≤ 430 :=
  (depth_rename _ _).le.trans GraphKit.Checks.small

theorem childDepth (y a : Fin n) : depth (childAt y a) ≤ 440 := by
  have := checkDepth y.succ 0
  rw [childAt,depth_ex,depth_and,depth]
  omega

theorem childPrice (y a : Fin n) : price (childAt y a) + 64 ≤ K := by
  have := childDepth y a
  unfold price K
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideGround
section


/-! # Comparing the children of two consecutive ground checks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Atoms.EqLogic (renEq eqDepth)
variable {b c u : Fin n}

theorem emptyCheck (C : Children Γ w) (chk : Pf Γ (checkAt y a) 512)
    (h : Pf Γ (empty a) 256) : EmptyAt Γ w y := by
  intro m Δ f i p z v act
  have q := C i p (f y) (f a) z v (carryCheck i chk) act
  let pair := andF (HF.Formula.mem 0 (f a).succ) (checkAt z.succ 0)
  have g : Pf (pair :: Δ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have r : price pair ≤ K := by
    have s := childPrice z (f a)
    rw [price,childAt,depth_ex] at s
    unfold pair price; omega
  have e : Pf Δ (empty (f a)) 256 := carry i h
  have n : Pf (Δ.map (rename Fin.succ)) (N (.mem 0 (f a).succ)) 258 :=
    e.fresh.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  have b := ap (n.weaken (fun _ h => .tail pair h)) (g.left r)
  exact pad (q.exE (q:=.bot) b (childPrice z (f a)) (by change 24+64 ≤ K; decide))
    (by decide)

theorem successorTest (s : Pf Γ (successor a b) 256) (c : Fin n) :
    Pf Γ ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a))) 282 ∧
    Pf Γ ((orF (.mem c a) (.eq c a)).imp (.mem c b)) 282 := by
  have k := (s.allE c).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have g : Pf Γ (andF ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a)))
      ((orF (.mem c a) (.eq c a)).imp (.mem c b))) 258 := k
  exact ⟨g.left (of_decide_eq_true rfl),g.right (of_decide_eq_true rfl)⟩

theorem selfMember (E : Order.EqEnv Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have k := (E.push (N (.mem a a))).refl a
    exact k.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

theorem oldMember (s : Pf Γ (successor a b) 256)
    (m : Pf Γ (.mem c a) 24) : Pf Γ (.mem c b) 512 := by
  let D := N (.eq c a) :: N (.mem c a) :: Γ
  have h : Pf D (N (.mem c a)) 0 := get (.tail _ List.mem_cons_self)
  have bad := ap h (m.weaken (fun _ i => .tail _ (.tail _ i)))
  have r : Pf Γ (orF (.mem c a) (.eq c a)) 37 := by
    apply bad.impI.classical.impI.enlarge _ le_rfl
    simp only [price,depth,K]; omega
  exact pad (ap (successorTest s c).2 r) (by decide)

private theorem substitutePair (E : Order.EqEnv Γ) (φ : HF.Formula 3) (b : depth φ ≤ 430)
    (c' : Pf Γ (rename (three x c c) φ) 512) (ca : Pf Γ (.eq c a) (J+10)) :
    Pf Γ (rename (three x a a) φ) (J+5500) := by
  have h : ∀ i, Pf Γ (.eq (three x c c i) (three x a a i)) (J+10) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (E.refl x) (by decide)
    · exact ca
    · exact ca
  have s := E.substitute φ (b.trans (by decide)) (three x c c) (three x a a) h
  exact pad (ap s c') (by unfold J; omega)

private theorem moveCheck (E : Order.EqEnv Γ) (c' : Pf Γ (checkAt x c) 512)
    (ca : Pf Γ (.eq c a) (J+10)) : Pf Γ (checkAt x a) (J+5500) :=
  substitutePair (x:=x) (c:=c) (a:=a) E _ GraphKit.Checks.small c' ca

attribute [local irreducible] checkAt

theorem checkedEqual (E : Order.EqEnv Γ) (u' : Unique Γ) (c' : Pf Γ (checkAt x c) 512)
    (a' : Pf Γ (checkAt y a) 512) (ca : Pf Γ (.eq c a) (J+10)) :
    Pf Γ (.eq x y) (J+6000) := by
  have chk := moveCheck E c' ca
  have i := addContext Γ (checkAt x a)
  have e := u' i a x y (get List.mem_cons_self) (carryCheck i a')
  apply (chk.cut e).enlarge _ (by omega)
  have r := checkDepth x a
  simp only [price,depth,K]; omega

theorem toForced (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (.eq x y) (J+6000)) : Pf Γ (eqAt w p x y) (J+8000) := by
  have eqs : ∀ i, Pf Γ (.eq (atSlot x i) (atSlot y i)) (J+6000) := by
    refine Fin.cases h (fun j => ?_)
    exact pad (E.refl j) (by decide)
  have b := eqDepth (w.map Fin.succ) p.succ x.succ 0
  have s := E.substitute _ (b.trans (by decide)) (atSlot x) (atSlot y) eqs
  rw [renEq,renEq] at s
  exact pad (ap s (ap (A.here.refl p x) v)) (by unfold J T; omega)

private theorem openChild {P : HF.Formula n} (a' : Pf Γ (childAt x b) J)
    (small : price P+64 ≤ K)
    (body : let Δ := andF (HF.Formula.mem 0 b.succ) (checkAt x.succ 0) ::
          Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ (.mem 0 b.succ) 24 →
        Pf Δ (checkAt x.succ 0) 512 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (max J d+48) := by
  let r := andF (HF.Formula.mem 0 b.succ) (checkAt x.succ 0)
  have v : price r ≤ K := by
    have h := childPrice x b
    rw [price,childAt,depth_ex] at h
    unfold r price; omega
  have h : Pf (r :: Γ.map (rename Fin.succ)) r 0 := get List.mem_cons_self
  exact a'.exE (body Atoms.Mem.bind (h.left v) (pad (h.right v) (by decide)))
    (childPrice x b) small

theorem carrySucc (i : Force.extend f Γ Δ) (s : Pf Γ (successor a b) d) :
    Pf Δ (successor (f a) (f b)) d := carry i s

private theorem splitLast (E : Order.EqEnv Γ) (A : Foundation.Data Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (v : Pf Γ (valid w p) 512) (cy : Pf Γ (checkAt y a) 512)
    (s : Pf Γ (successor a b) 256) (m : Pf Γ (.mem c b) 24)
    (chk : Pf Γ (checkAt x c) 512) :
    Pf Γ (orF (child w p x y) (eqAt w p x y)) (J+8010) := by
  let D := N (child w p x y) :: Γ
  have i := addContext Γ (N (child w p x y))
  let l := HF.Formula.mem c a
  have t := comp i (addContext D l)
  have negative : Pf D (N l) (J+3) := by
    have n : Pf (l :: D) (N (child w p x y)) 0 := get (.tail _ List.mem_cons_self)
    have pos := R t p y a c x (carryValid t v) (carryCheck t cy) (get List.mem_cons_self)
      (carryCheck t chk)
    apply (ap n pos).impI.enlarge _ (by decide)
    simp only [l,price,depth,K]; omega
  have m' := ap (successorTest s c).1 m
  have z : Pf D (orF (.mem c a) (.eq c a)) 283 :=
    m'.weaken fun _ h => .tail _ h
  have ca : Pf D (.eq c a) (J+10) := pad (ap z negative) (by decide)
  have eq := checkedEqual (E.map i) (fun j => U' (comp i j)) (carryCheck i chk)
    (carryCheck i cy) ca
  have a' : Pf D (eqAt w p x y) (J+8000) := toForced (E.map i) (A.map i) (carryValid i v) eq
  apply a'.impI.enlarge _ (by omega)
  have r := Atoms.EqLogic.activeDepth w p x y
  have e := eqDepth w p x y
  simp only [child,price,depth,K]; omega

theorem step (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (C : Children Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (cy : Pf Γ (checkAt y a) 512) (cz : Pf Γ (checkAt z b) 512)
    (s : Pf Γ (successor a b) 256) : Step Γ w y z where
  own p v := pad (R (sameContext Γ) p z b a y v cz (selfMember E s) cy) (by decide)
  incl p x v h := by
    have q := C (sameContext Γ) p y a x v cy h
    have sm : price (child w p x z)+64 ≤ K := by
      have := Atoms.EqLogic.activeDepth w p x z
      unfold price K child; omega
    apply pad (openChild (d:=J) q sm ?_) (by decide)
    intro Δ i m c
    exact R i p.succ z.succ b.succ 0 x.succ (carryValid i v) (carryCheck i cz)
      (oldMember (carrySucc i s) m) c
  split p x v h := by
    have q := C (sameContext Γ) p z b x v cz h
    have sm : price (orF (child w p x y) (eqAt w p x y))+64 ≤ K := by
      have := Atoms.EqLogic.activeDepth w p x y
      have e := eqDepth w p x y
      change price ((N (child w p x y)).imp (eqAt w p x y))+64 ≤ K
      simp only [child,price,depth,K]; omega
    apply pad (openChild (d:=J+8010) q sm ?_) (by decide)
    intro Δ i m c
    rw [orF,rename,renEq]
    exact splitLast (E.map i) (A.map i) (fun j => R (comp i j)) (fun j => U' (comp i j))
      (carryValid i v) (carryCheck i cy) (carrySucc i s) m c

theorem extension (E : Order.EqEnv Γ) (A : Foundation.Data Γ w) (C : Children Γ w)
    (R : Realise Γ w) (U' : Unique Γ)
    (cy : Pf Γ (checkAt y a) 512) (cz : Pf Γ (checkAt z b) 512)
    (s : Pf Γ (successor a b) 256) : Extension Γ w y z := by
  intro m Δ f i
  exact step (E.map i) (A.map i) (fun j => C (comp i j)) (fun j => R (comp i j))
    (fun j => U' (comp i j)) (carryCheck i cy) (carryCheck i cz) (carrySucc i s)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumberCasesBase
section


/-! # Removing a set and every set containing it from an inductive set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {s x a b z X Y : Fin n} {f : Fin n → Fin m}

namespace NumberCases

def avoid (s z : Fin n) := andF (N (.eq z s)) (N (.mem s z))
def keep (X s z : Fin n) := andF (.mem z X) (avoid s z)
def point (X s Y z : Fin n) :=
  andF ((HF.Formula.mem z Y).imp (keep X s z)) ((keep X s z).imp (.mem z Y))
def cutSet (X s Y : Fin n) := HF.Formula.all (point X.succ s.succ Y.succ 0)

def Separate (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X s : Fin m, Pf Δ (ex (cutSet X.succ s.succ 0)) 10

def baseAt (X : Fin n) := ex (andF (empty 0) (.mem 0 X.succ))
def nextAt (X x : Fin n) := ex (andF (successor x.succ 0) (.mem 0 X.succ))
def closedAt (X : Fin n) := HF.Formula.all (.imp (.mem 0 X.succ) (nextAt X.succ 0))
def induct (X : Fin n) := andF (baseAt X) (closedAt X)
def seed : HF.Formula n := ex (induct 0)

def prior (a : Fin n) := ex (andF (.mem 0 a.succ) (successor 0 a.succ))
def previous (a : Fin n) := ex (andF (.mem 0 a.succ) (andF (number 0) (successor 0 a.succ)))
def casesAt (a : Fin n) := orF (empty a) (previous a)

structure Exclude (Γ : List (HF.Formula n)) (X s : Fin n) : Prop where
  zero {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} :
    Force.extend f Γ Δ → ∀ z, Pf Δ (empty z) 24 → Pf Δ (.mem z (f X)) 24 →
      Pf Δ (N (.eq z (f s))) 602
  step {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} :
    Force.extend f Γ Δ → ∀ x z, Pf Δ (successor x z) 24 → Pf Δ (.mem z (f X)) 24 →
      Pf Δ (N (.eq z (f s))) 602

theorem Exclude.map (h : Exclude Γ X s) (i : Force.extend f Γ Δ) :
    Exclude Δ (f X) (f s) where
  zero j := h.zero (comp i j)
  step j := h.step (comp i j)

theorem atPoint (c : Pf Γ (cutSet X s Y) 0) (z : Fin n) :
    Pf Γ (point X s Y z) 2 :=
  (c.allE z).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

private theorem includeAt (c : Pf Γ (cutSet X s Y) 0)
    (m : Pf Γ (.mem z X) 24) (neq : Pf Γ (N (.eq z s)) 602) (no : Pf Γ (N (.mem s z)) 84) :
    Pf Γ (.mem z Y) 651 :=
  ap ((atPoint c z).right (of_decide_eq_true rfl))
    (m.andI (neq.andI no (of_decide_eq_true rfl)) (of_decide_eq_true rfl))

private theorem keepEmpty (h : Exclude Γ X s) (c : Pf Γ (cutSet X s Y) 0)
    (u : Pf Γ (baseAt X) 24) : Pf Γ (baseAt Y) 735 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := t.left (of_decide_eq_true rfl)
  have m := t.right (of_decide_eq_true rfl)
  have l := h.zero i 0 e m
  have r : Pf (P :: Γ.map (rename Fin.succ)) (N (.mem s.succ 0)) 84 :=
    (e.allE s.succ).enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)
  have c' : Pf (P :: Γ.map (rename Fin.succ)) (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have k := e.andI (includeAt c' m l r) (of_decide_eq_true rfl)
  exact u.exE (k.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

private theorem lacks (E : Order.EqEnv Γ) (q : Pf Γ (avoid s x) 51)
    (u : Pf Γ (successor x z) 24) : Pf Γ (N (.mem s z)) 84 := by
  have g : Pf Γ (andF ((HF.Formula.mem s z).imp (orF (.mem s x) (.eq s x)))
      ((orF (.mem s x) (.eq s x)).imp (.mem s z))) 26 :=
    (u.allE s).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  let p := HF.Formula.mem s z
  have l := Order.extra p (g.left (of_decide_eq_true rfl))
  have k := ap l (get (d:=0) List.mem_cons_self)
  have sx := ap k (Order.extra p (q.right (of_decide_eq_true rfl)))
  have bad := ap (Order.extra p (q.left (of_decide_eq_true rfl))) ((E.push p).symm sx)
  exact bad.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

private theorem keepStep (E : Order.EqEnv Γ) (h : Exclude Γ X s)
    (c : Pf Γ (cutSet X s Y) 0) (u : Pf Γ (closedAt X) 24)
    (m : Pf Γ (.mem x Y) 0) : Pf Γ (nextAt Y x) 735 := by
  have k := ap ((atPoint c x).left (of_decide_eq_true rfl)) m
  have r : Pf Γ ((HF.Formula.mem x X).imp (nextAt X x)) 26 :=
    (u.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have old := ap r (k.left (of_decide_eq_true rfl))
  let P := andF (successor x.succ 0) (HF.Formula.mem 0 X.succ)
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have b : Pf D P 0 := get List.mem_cons_self
  have a := b.left (of_decide_eq_true rfl)
  have v := b.right (of_decide_eq_true rfl)
  have neq := h.step i x.succ 0 a v
  have q : Pf D (avoid s.succ x.succ) 51 := carry i (k.right (of_decide_eq_true rfl))
  have c' : Pf D (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have z := a.andI (includeAt c' v neq (lacks (E.map i) q a)) (of_decide_eq_true rfl)
  exact old.exE (z.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

theorem retain (E : Order.EqEnv Γ) (h : Exclude Γ X s) (c : Pf Γ (cutSet X s Y) 0)
    (u : Pf Γ (induct X) 0) : Pf Γ (induct Y) 765 := by
  have z := keepEmpty h c (u.left (of_decide_eq_true rfl))
  let p := HF.Formula.mem 0 Y.succ
  let D := p :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have c' : Pf D (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have old : Pf D (closedAt X.succ) 24 := carry i (u.right (of_decide_eq_true rfl))
  have t := keepStep (x:=0) (E.map i) (h.map i) c' old (get List.mem_cons_self)
  have f : Pf Γ (closedAt Y) 741 := by
    refine t.impI.allI.enlarge ?_ le_rfl
    exact max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact z.andI f (of_decide_eq_true rfl)

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumberCasesBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumberCases
section


/-! # A number is empty or the successor of a number belonging to it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {s x a b z X Y : Fin n} {f : Fin n → Fin m}

namespace NumberCases

theorem Separate.map (h : Separate Γ) (i : Force.extend f Γ Δ) : Separate Δ :=
  fun j => h (comp i j)

private theorem contradiction (E : Order.EqEnv Γ) (h : Exclude Γ X s) (S : Separate Γ)
    (u : Pf Γ (induct X) 0) (num : Pf Γ (number a) 512)
    (bad : Pf Γ (.eq a s) 512 ∨ Pf Γ (.mem s a) 512) : Pf Γ .bot 864 := by
  let P := cutSet X.succ s.succ 0
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have c : Pf D P 0 := get List.mem_cons_self
  have ix : Pf D (induct X.succ) 0 := carry i u
  have iy := retain (E.map i) (h.map i) c ix
  have n : Pf D (number a.succ) 512 := carry i num
  have k : Pf D ((induct 0).imp (.mem a.succ 0)) 514 :=
    (n.allE 0).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have l := ap ((atPoint c a.succ).left (of_decide_eq_true rfl)) (ap k iy)
  have q := l.right (of_decide_eq_true rfl)
  have r : Pf D .bot 816 := by
    rcases bad with b | b
    · exact ap (q.left (of_decide_eq_true rfl)) (carry i b)
    · exact ap (q.right (of_decide_eq_true rfl)) (carry i b)
  exact (S (sameContext Γ) X s).exE (q:=.bot) r (of_decide_eq_true rfl)
    (by change 24+64 ≤ K; decide)

private theorem different (E : Order.EqEnv Γ) (n : Pf Γ (N (.mem b X)) 0)
    (m : Pf Γ (.mem z X) 24) : Pf Γ (N (.eq z b)) 602 := by
  let p := HF.Formula.eq z b
  have e : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have v := ap ((E.push p).mem e ((E.push p).refl X)) (Order.extra p m)
  exact (ap (Order.extra p n) v).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

theorem memberNumber (E : Order.EqEnv Γ) (S : Separate Γ)
    (num : Pf Γ (number a) 512) (m : Pf Γ (.mem b a) 512) :
    Pf Γ (number b) 880 := by
  let P := induct (0 : Fin (n+1))
  let q := N (HF.Formula.mem b.succ 0)
  let D := q :: P :: Γ.map (rename Fin.succ)
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=P)) (addContext _ q)
  have no : Pf D q 0 := get List.mem_cons_self
  have h : Exclude D 0 b.succ := {
    zero j _ _ t := different ((E.map i).map j) (carry j no) t
    step j _ _ _ t := different ((E.map i).map j) (carry j no) t }
  have old : Pf D P 0 := get (.tail _ List.mem_cons_self)
  have k := contradiction (a:=a.succ) (E.map i) h (S.map i) old (carry i num) (.inr (carry i m))
  refine k.impI.classical.impI.allI.enlarge ?_ le_rfl
  exact max_le (max_le (max_le (max_le le_rfl (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem notEmptyAt (E : Order.EqEnv Γ) (no : Pf Γ (N (empty a)) 0)
    (h : Pf Γ (empty z) 24) : Pf Γ (N (.eq z a)) 602 := by
  let p := HF.Formula.eq z a
  have e : Pf (p :: Γ) p 2 := get List.mem_cons_self
  have l := (E.push p).substitute (empty (0 : Fin 1)) (by decide)
    (fun _ => z) (fun _ => a) (fun _ => e)
  have g : Pf (p :: Γ) (empty a) 96 := ap l (Order.extra p h)
  exact (ap (Order.extra p no) g).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem notStepAt (E : Order.EqEnv Γ) (no : Pf Γ (N (prior a)) 0)
    (h : Pf Γ (successor x z) 24) : Pf Γ (N (.eq z a)) 602 := by
  let p := HF.Formula.eq z a
  have e : Pf (p :: Γ) p 2 := get List.mem_cons_self
  have eqs : ∀ i, Pf (p :: Γ) (.eq (two x z i) (two x a i)) 2 :=
    Fin.cases ((E.push p).refl x) (Fin.cases e (fun i => i.elim0))
  have l := (E.push p).substitute (successor (0 : Fin 2) 1) (by decide)
    (two x z) (two x a) eqs
  have g : Pf (p :: Γ) (successor x a) 256 := pad (ap l (Order.extra p h)) (by decide)
  have r : Pf (p :: Γ) (prior a) 548 := by
    refine Deriv.exI x ?_ (of_decide_eq_true rfl)
    exact (selfMember (E.push p) g).andI g (of_decide_eq_true rfl)
  exact (ap (Order.extra p no) r).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem predecessor (E : Order.EqEnv Γ) (S : Separate Γ)
    (i : Pf Γ seed 0) (num : Pf Γ (number a) 512)
    (h : Pf Γ (N (empty a)) 0) : Pf Γ (prior a) 922 := by
  let q := N (prior a)
  let P := induct (0 : Fin (n+1))
  let D := P :: (q :: Γ).map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=q :: Γ) (a:=P)
  have k := comp (addContext Γ q) j
  have r : Pf D (N (prior a.succ)) 0 := carry j (get (u:=q) List.mem_cons_self)
  have v : Pf D (N (empty a.succ)) 0 := carry k h
  have t : Exclude D 0 a.succ := {
    zero g _ e _ := notEmptyAt ((E.map k).map g) (carry g v) e
    step g _ _ s _ := notStepAt ((E.map k).map g) (carry g r) s }
  have b := contradiction (a:=a.succ) (E.map k) t (S.map k) (get List.mem_cons_self)
    (carry k num) (.inl (pad ((E.map k).refl a.succ) (by decide)))
  have m := (Order.extra q i).exE (q:=.bot) b (of_decide_eq_true rfl) (by change 24+64 ≤ K; decide)
  refine m.impI.classical.enlarge ?_ le_rfl
  exact max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem decompose (E : Order.EqEnv Γ) (S : Separate Γ)
    (i : Pf Γ seed 0) (n : Pf Γ (number a) 512) : Pf Γ (casesAt a) 990 := by
  let q := N (empty a)
  let P := andF (HF.Formula.mem 0 a.succ) (successor 0 a.succ)
  let D := P :: (q :: Γ).map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=q :: Γ) (a:=P)
  have k := comp (addContext Γ q) j
  have p := predecessor (E.push q) (S.map (addContext Γ q)) (Order.extra q i)
    (Order.extra q n) (get List.mem_cons_self)
  have r : Pf D P 0 := get List.mem_cons_self
  have m := r.left (of_decide_eq_true rfl)
  have b := memberNumber (a:=a.succ) (b:=0) (E.map k) (S.map k) (carry k n) (pad m (by decide))
  have u := b.andI (r.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have v := m.andI u (of_decide_eq_true rfl)
  have e : Pf (q :: Γ) (previous a) 988 := p.exE (v.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact e.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumberCases

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralWitness
section


/-! # Ground witnesses for the two clauses of inductiveness

The seed supplies a single inductive set. Its empty member and each
successor it supplies can also be used in all other inductive sets. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

namespace NumberCases

theorem includeNumber (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (.mem a X) 515 := by
  have g : Pf Γ ((induct X).imp (.mem a X)) 514 :=
    (t.allE X).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap g k

theorem nextMember (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (nextAt X a) 516 := by
  have step := k.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem a X).imp (nextAt X a)) 26 :=
    (step.allE a).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap g (includeNumber t k)

private theorem extractZero (k : Pf Γ (induct X) 0) :
    Pf Γ (ex (empty 0)) 84 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := p.left (of_decide_eq_true rfl)
  exact (k.left (of_decide_eq_true rfl)).exE (z.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem obtainZero (s : Pf Γ seed 0) : Pf Γ (ex (empty 0)) 512 := by
  let P := induct (0 : Fin (n+1))
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  exact pad (s.exE (q:=ex (empty 0)) (extractZero k) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem extractSucc (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (ex (successor a.succ 0)) 564 := by
  let P := andF (successor a.succ 0) (HF.Formula.mem 0 X.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := p.left (of_decide_eq_true rfl)
  exact (nextMember t k).exE (z.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem obtainSucc (s : Pf Γ seed 0) (t : Pf Γ (number a) 512) :
    Pf Γ (ex (successor a.succ 0)) 612 := by
  let P := induct (0 : Fin (n+1))
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have v : Pf (P :: Γ.map (rename Fin.succ)) (number a.succ) 512 :=
    carry Atoms.Mem.bind t
  exact s.exE (extractSucc v k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideGraph
section


/-! # Recovering a child from a single good check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Q5Bounds.Theory
open private Q5Bounds.Theory.StructuralRecursion.goodFormula
  from Q5Bounds.Theory.StructuralRecursion

namespace Graph
variable {g b c u : Fin n}

def op : HF.Formula 2 := ex (andF (empty 0) (ordered 2 0 1))

def good (g : Fin n) := Q5Bounds.Theory.StructuralRecursion.goodFormula op g

def tag (u t : Fin n) := ex (andF (empty 0) (ordered u.succ 0 t.succ))

def value (g b t : Fin n) := ex (andF (entry g.succ b.succ 0) (tag 0 t.succ))

def reason (g a t : Fin n) := ex (andF (.mem 0 a.succ) (value g.succ 0 t.succ))

def firstRow (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (reason g.succ a.succ 0))

def secondRow (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (ex (andF (entry g.succ.succ 1 0)
    (.all (.imp (tag 1 0) (.mem 0 z.succ.succ.succ))))))

def rows (g a z : Fin n) := andF (firstRow g a z) (secondRow g a z)

theorem goodEq (g : Fin n) : good g =
    .all (.all (.imp (entry g.succ.succ 1 0) (rows g.succ.succ 1 0))) := rfl

theorem entryEq (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (entry g a z) = entry (f g) (f a) (f z) := rfl

theorem orderedEq (f : Fin n → Fin m) (a b t : Fin n) :
    rename f (ordered a b t) = ordered (f a) (f b) (f t) := rfl

theorem goodMap (f : Fin n → Fin m) (g : Fin n) :
    rename f (good g) = good (f g) := rfl

open private Line.rename_ex Line.rename_and Line.rename_comp
  from Hub.ClassCost

theorem checkEq (y a : Fin n) :
    checkAt y a = ex (andF (good 0) (entry 0 a.succ y.succ)) := by
  rw [checkAt,GraphKit.Checks.formula,GraphKit.computation,Line.rename_comp,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.two_map]
  change rename (two a y) (ex (andF (good 0) (entry 0 1 2))) = _
  rw [Line.rename_ex,Line.rename_and,goodMap,entryEq]
  rfl

end Graph

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideGraph

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideRows
section


/-! # Reading and relabelling a row of a good check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_and from Hub.ClassCost

namespace Graph
variable {g b c u : Fin n}

def one (g a : Fin n) : HF.Formula n :=
  .all (.imp (entry g.succ a.succ 0) (rows g.succ a.succ 0))

theorem oneMap (f : Fin n → Fin m) (g a : Fin n) :
    rename f (one g a) = one (f g) (f a) := rfl

theorem rowsMap (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (rows g a z) = rows (f g) (f a) (f z) := rfl

theorem reasonMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (reason g a t) = reason (f g) (f a) (f t) := rfl

private theorem specialise {u : HF.Formula (n+1)} (x : Fin n)
    (h : Pf Γ (.all u) d) (s : price (.all u) ≤ K) :
    Pf Γ (rename (atSlot x) u) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl s) le_rfl

theorem goodDepth (g : Fin n) : depth (good g) ≤ 430 := by
  have e := depth_rename (fun _ : Fin 1 => g) (good 0)
  rw [goodMap] at e
  exact e.le.trans (by decide +kernel)

theorem oneDepth (g a : Fin n) : depth (one g a) ≤ 430 := by
  have e := depth_rename (two g a) (one 0 1)
  rw [oneMap] at e
  exact e.le.trans (by decide +kernel)

theorem rowsDepth (g a z : Fin n) : depth (rows g a z) ≤ 430 := by
  have e := depth_rename (three g a z) (rows 0 1 2)
  rw [rowsMap] at e
  exact e.le.trans (by decide +kernel)

theorem ordDepth (y c t : Fin n) : depth (ordered y c t) ≤ 60 := by
  have e := depth_rename (three y c t) (ordered 0 1 2)
  rw [orderedEq] at e
  exact e.le.trans (by decide +kernel)

theorem entDepth (g a z : Fin n) : depth (entry g a z) ≤ 60 := by
  have e := depth_rename (three g a z) (entry 0 1 2)
  rw [entryEq] at e
  exact e.le.trans (by decide +kernel)

theorem room {r : HF.Formula n} (h : depth r ≤ 500) : price r ≤ K := by
  unfold price K; omega

theorem justify (h : Pf Γ (good g) 512) (r : Pf Γ (entry g a z) 512)
    (m : Pf Γ (.mem t z) 512) : Pf Γ (reason g a t) 550 := by
  rw [goodEq] at h
  change Pf Γ (.all (one g.succ 0)) 512 at h
  have b := specialise a h (room ((goodDepth g).trans (by decide)))
  rw [oneMap] at b
  change Pf Γ (one g a) 514 at b
  unfold one at b
  have c := specialise z b (room ((oneDepth g a).trans (by decide)))
  rw [rename,entryEq,rowsMap] at c
  change Pf Γ ((entry g a z).imp (rows g a z)) 516 at c
  have k : Pf Γ (firstRow g a z) 541 := (ap c r).left (room ((rowsDepth g a z).trans (by decide)))
  unfold firstRow at k
  have sm := rowsDepth g a z
  rw [rows,depth_and] at sm
  have ss : depth (firstRow g a z) ≤ 500 := by omega
  have t' := specialise t k (room ss)
  rw [rename,rename,reasonMap] at t'
  exact pad (ap t' m) (by decide)

theorem checkIntro (h : Pf Γ (good g) 512) (r : Pf Γ (entry g b y) 1000) :
    Pf Γ (checkAt y b) 1036 := by
  rw [checkEq]
  refine Deriv.exI g ?_ ?_
  case refine_2 => exact room ((checkDepth y b).trans (by decide))
  rw [Line.rename_and,goodMap,entryEq]
  have b1 := goodDepth g
  have b2 := entDepth g b y
  exact h.andI r (room (by rw [depth_and]; omega))

theorem childIntro (h : Pf Γ (good g) 512) (r : Pf Γ (entry g b y) 1000)
    (m : Pf Γ (.mem b a) 512) : Pf Γ (childAt y a) 1072 := by
  refine Deriv.exI b ?_ ?_
  case refine_2 => exact room ((childDepth y a).trans (by decide))
  rw [Line.rename_and,rename,renCheck]
  have b1 := checkDepth y b
  exact m.andI (checkIntro h r) (room (by rw [depth_and,depth]; omega))

theorem replace (h : Order.EqEnv Γ) (l : Pf Γ (ordered y c t) 512)
    (r : Pf Γ (ordered u x t) 512) (e : Pf Γ (entry g b u) 512) :
    Pf Γ (entry g b y) 1000 := by
  let D := ordered u x t :: ordered y c t :: Γ
  have H' : Order.EqEnv D := (h.push (ordered y c t)).push (ordered u x t)
  have a := (H'.injective (x:=u) (y:=x) (u:=y) (v:=c) (w:=t)
    List.mem_cons_self (.tail _ List.mem_cons_self)).1
  have eq : Pf Γ (.eq u y) 520 := by
    refine ((a.impI.impI.mp l).mp r).enlarge ?_ (by decide)
    have l1 := ordDepth u x t
    have l2 := ordDepth y c t
    simp only [price,depth,K]; omega
  have k : ∀ i, Pf Γ (.eq (three g b u i) (three g b y i)) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (h.refl g) (by decide)
    · exact pad (h.refl b) (by decide)
    · exact eq
  have s := h.substitute (entry (0 : Fin 3) 1 2) (by decide +kernel)
    (three g b u) (three g b y) k
  rw [entryEq,entryEq] at s
  exact pad (ap s e) (by decide +kernel)
end Graph

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows
section


/-! # Comparing check graphs at a common child

Given t in the first output, the first graph supplies b in the input
and a checked child u tagged by t. Specializing the second row of the
other graph at this b gives a checked child v whose every tag belongs
to the second output. Equality of the two children moves this particular
tag from u to v. No choice of an empty set or uniqueness of tags is needed.

The good graph and its entry are both projections of open hypotheses,
so each costs 24. Reusing the graph checks a child in 60 steps, inside
the 512 allowed by the induction hypothesis. The latter yields equality
at height 1024. Substitution in the tag and one application of the
second row then give membership within height 2049. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open private Line.rename_and from Hub.ClassCost

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {g a z b u v t : Fin n}

theorem CheckUnique.extAt (ext : Pf Γ (rename Fin.elim0 (PureZFCore.sentence .extensionality)) d)
    (y z : Fin n) :
    Pf Γ (.imp (.all (andF (.imp (.mem 0 y.succ) (.mem 0 z.succ))
      (.imp (.mem 0 z.succ) (.mem 0 y.succ)))) (.eq y z)) (d+4) :=
  ((ext.allE y).allE z).enlarge (of_decide_eq_true rfl) le_rfl

namespace Graph


def contributes (u z : Fin n) : HF.Formula n :=
  .all (.imp (tag u.succ 0) (.mem 0 z.succ))

theorem tagMap (f : Fin n → Fin m) (u t : Fin n) :
    rename f (tag u t) = tag (f u) (f t) := rfl

theorem contributesMap (f : Fin n → Fin m) (u z : Fin n) :
    rename f (contributes u z) = contributes (f u) (f z) := rfl

theorem contributesDepth (u z : Fin n) : depth (contributes u z) ≤ 100 := by
  have h := depth_rename (two u z) (contributes 0 1)
  rw [contributesMap] at h
  exact h.le.trans (by decide +kernel)

theorem supplies (h : Pf Γ (good g) 512) (r : Pf Γ (entry g a z) 512)
    (m : Pf Γ (.mem b a) 512) :
    Pf Γ (ex (andF (entry g.succ b.succ 0) (contributes 0 z.succ))) 550 := by
  rw [goodEq] at h
  change Pf Γ (.all (one g.succ 0)) 512 at h
  have p := specialise a h (room ((goodDepth g).trans (by decide)))
  rw [oneMap] at p
  change Pf Γ (one g a) 514 at p
  unfold one at p
  have q := specialise z p (room ((oneDepth g a).trans (by decide)))
  rw [rename,entryEq,rowsMap] at q
  change Pf Γ ((entry g a z).imp (rows g a z)) 516 at q
  have s : Pf Γ (secondRow g a z) 541 :=
    (ap q r).right (room ((rowsDepth g a z).trans (by decide)))
  have sm := rowsDepth g a z
  rw [rows,depth_and] at sm
  have ss : depth (secondRow g a z) ≤ 500 := by omega
  unfold secondRow at s
  have l := specialise b s (room ss)
  exact pad (ap l m) (by decide)

theorem childCheck (h : Pf Γ (good g) 24) (r : Pf Γ (entry g b u) 24) :
    Pf Γ (checkAt u b) 512 := by
  rw [checkEq]
  refine pad (Deriv.exI (d:=48) g ?_ ?_) (by decide)
  case refine_2 => exact room ((checkDepth u b).trans (by decide))
  rw [Line.rename_and,goodMap,entryEq]
  have hg := goodDepth g
  have hr := entDepth g b u
  exact h.andI r (room (by rw [depth_and]; omega))

theorem actTag (c : Pf Γ (contributes u z) 512) (h : Pf Γ (tag u t) d) :
    Pf Γ (.mem t z) (max 514 d + 1) := by
  unfold contributes at c
  have s := specialise t c (room ((contributesDepth u z).trans (by decide)))
  rw [rename,tagMap,rename] at s
  exact ap s h

theorem moveTag (E : Order.EqEnv Γ) (e : Pf Γ (.eq u v) d) (h : Pf Γ (tag u t) k) :
    Pf Γ (tag v t) (max d k + 1024) := by
  have he : ∀ i, Pf Γ (.eq (two u t i) (two v t i)) (d+2) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact pad e (by omega)
    · exact pad (E.refl t) (by omega)
  have bound : depth (tag (0 : Fin 2) 1) ≤ 60 := by decide +kernel
  have s := E.substitute (tag (0 : Fin 2) 1) (bound.trans (by decide))
    (two u t) (two v t) he
  rw [tagMap,tagMap] at s
  exact pad (ap s h) (by omega)

end Graph
end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround
section



/-! # The empty set and the successor of a number belong to every inductive set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open NumberCases
open private Line.rename_comp from Hub.ClassCost

structure GroundNaturals (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ
  seed : Pf Γ NumberCases.seed 0

namespace GroundNaturals

theorem map (s : GroundNaturals Γ) (i : Force.extend f Γ Δ) : GroundNaturals Δ := by
  have e := i _ s.ext
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at e
  exact ⟨s.eq.map i,e,carry i s.seed⟩

private theorem emptyIncl (t : Pf Γ (empty a) 24) (b y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 64 := by
  have h : Pf Γ (N (.mem y a)) 26 :=
    (t.allE y).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have u := Order.extra (N (.mem y b)) (ap (Order.extra w h) m)
  refine u.impI.classical.impI.enlarge ?_ (by decide)
  simp only [price,depth,K,w]; omega

private theorem succIncl (t : Pf Γ (successor x a) 24)
    (u : Pf Γ (successor x b) 24) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 300 := by
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have l := Order.extra w (successorTest (pad t (by decide)) y).1
  have r := Order.extra w (successorTest (pad u (by decide)) y).2
  exact (ap r (ap l m)).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem byMembers (s : GroundNaturals Γ)
    (l : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 a.succ).imp (.mem 0 b.succ)) 300)
    (r : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 b.succ).imp (.mem 0 a.succ)) 300) :
    Pf Γ (.eq a b) 340 := by
  have u := l.andI r (of_decide_eq_true rfl)
  have k := u.allI (Δ:=Γ)
  have ext := CheckUnique.extAt (get (d:=0) s.ext) a b
  exact pad (ap ext (k.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)) (by decide)

theorem sameZero (s : GroundNaturals Γ) (l : Pf Γ (empty a) 24) (r : Pf Γ (empty b) 24) :
    Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (empty a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (empty b.succ) 24 := r.subst Fin.succ
  exact s.byMembers (pad (emptyIncl l' b.succ 0) (by decide))
    (pad (emptyIncl r' a.succ 0) (by decide))

theorem sameSucc (s : GroundNaturals Γ) (l : Pf Γ (successor x a) 24)
    (r : Pf Γ (successor x b) 24) : Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (successor x.succ a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (successor x.succ b.succ) 24 := r.subst Fin.succ
  exact s.byMembers (succIncl l' r' 0) (succIncl r' l' 0)

theorem isZeroNumber (s : GroundNaturals Γ) (t : Pf Γ (empty a) 24) :
    Pf Γ (number a) 512 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (empty (0 : Fin (n+2))) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=Q)) (Atoms.Mem.bind (a:=P))
  have p : Pf D P 0 := get List.mem_cons_self
  have u := s.map i
  have l := u.sameZero (p.left (of_decide_eq_true rfl)) (a:=0) (b:=a.succ.succ) (carry i t)
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.eq.mem l (u.eq.refl 1)) (p.right (of_decide_eq_true rfl))
  have b := (k.left (of_decide_eq_true rfl)).exE (q:=.mem a.succ 0) w
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem isSuccNumber (s : GroundNaturals Γ) (t : Pf Γ (number x) 512)
    (g : Pf Γ (successor x a) 24) : Pf Γ (number a) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have j := Atoms.Mem.bind (Γ:=Γ) (a:=Q)
  have i := comp j (Atoms.Mem.bind (a:=P))
  have p : Pf D P 0 := get List.mem_cons_self
  have u := s.map i
  have g' : Pf D (successor x.succ.succ a.succ.succ) 24 := carry i g
  have l := u.sameSucc (p.left (of_decide_eq_true rfl)) g'
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.eq.mem l (u.eq.refl 1)) (p.right (of_decide_eq_true rfl))
  have v := nextMember (a:=x.succ) (carry j t) k
  have b := v.exE (q:=.mem a.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end GroundNaturals

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder
section


/-! # Decoding a child of the check of the numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_number Line.rename_and from Hub.ClassCost
open private small from Hub.CodeRecognizePacket

variable {Ω : List (HF.Formula 1)}

theorem numbersDepth (a : Fin n) : depth (numbers a) ≤ 1010 := by
  have d : depth (number (0 : Fin (n+1))) ≤ 1000 := by
    have l := depth_rename (fun _ : Fin 1 => (0 : Fin (n+1))) (number 0)
    rw [Line.rename_number] at l
    exact l.le.trans (by decide +kernel)
  simp only [numbers,depth,depth_and]
  omega

theorem familyFields (Ω : List (HF.Formula 1)) :
    Pf (scope Ω) (numbers 1) 48 ∧ Pf (scope Ω) (checkAt 0 1) 48 := by
  have b : Pf (scope Ω) checked 0 := get List.mem_cons_self
  have a : price checked ≤ K ∧ price (andF (numbers (1 : Fin 18)) (checkAt 0 1)) ≤ K := by
    have l := familyDepth
    rw [family,Prepared.telescopeDepth] at l
    simp only [checked,price,K,depth_and] at l ⊢
    omega
  have c := b.right a.1
  exact ⟨c.left a.2,c.right a.2⟩

theorem carryNumbers (i : Force.extend f Γ Δ) (h : Pf Γ (numbers a) d) :
    Pf Δ (numbers (f a)) d := by
  have b := carry i h
  simp only [numbers,rename,Line.rename_and,Line.rename_number] at b
  exact b

theorem testNumber (h : Pf Γ (numbers a) 48) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (number y)) 74 ∧
    Pf Γ ((number y).imp (.mem y a)) 74 := by
  have r : price (numbers a) ≤ K := by
    have := numbersDepth a
    unfold price K; omega
  have t := (h.allE y).enlarge (max_le le_rfl r) le_rfl
  have c : price (rename (atSlot y) (andF (.imp (.mem 0 a.succ) (number 0))
      (.imp (number 0) (.mem 0 a.succ)))) ≤ K := by
    rw [price,depth_rename]
    rw [price,numbers,depth] at r
    omega
  simp only [Line.rename_and,rename,Line.rename_number] at c t
  exact ⟨t.left c, t.right c⟩

theorem openLabel (l : Live Γ w) (h : Pf Γ (numbers a) 48)
    (a' : Pf Γ (childAt y a) J) : Pf Γ (label w y) H := by
  let pair := andF (HF.Formula.mem 0 a.succ) (checkAt y.succ 0)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=pair)
  have g : Pf (pair :: Γ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have r : price pair ≤ K := by
    have t := childPrice y a
    rw [price,childAt,depth_ex] at t
    unfold pair price; omega
  have num := ap (testNumber (carryNumbers i h) 0).1 (g.left r)
  have chk := g.right r
  have nm := l i 0 y.succ (pad num (by decide)) (pad chk (by decide))
  have c : price (label w y)+64 ≤ K := by
    have b := small w y
    unfold K price; omega
  have cp : price (andF (number (0 : Fin (n+1)))
      (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ))) ≤ K ∧
      price (andF (checkAt y.succ 0) (named (w.map Fin.succ) y.succ)) ≤ K := by
    simp only [label,price,depth_ex,depth_and] at c ⊢
    omega
  have b := num.andI (chk.andI nm cp.2) cp.1
  have u := b.exFresh ((Nat.le_add_right _ 64).trans c)
  exact pad (a'.exE (q:=label w y) u (childPrice y a) c) (by decide)

theorem decoderOf (c : Children (scope Ω) site) (l : Live (scope Ω) site) :
    Decoder (scope Ω) site 0 := by
  intro m Δ f i t y v act
  obtain ⟨nums,chk⟩ := familyFields Ω
  have a := c i t (f 0) (f 1) y v (pad (carryCheck i chk) (by decide)) act
  exact openLabel (fun j => l (comp i j)) (carryNumbers i nums) a

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
section



/-! # The direct active-child law, obtained without a check uniqueness theorem -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

namespace Graph
variable {g b c u : Fin n}

private theorem openRow {l r : HF.Formula (n+1)}
    (a' : Pf Γ (ex (andF l r)) d) (k : price (ex (andF l r))+64 ≤ K)
    (body : let Δ := andF l r :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ l 512 → Pf Δ r 512 →
      Pf Δ (childAt y.succ a.succ) e) :
    Pf Γ (childAt y a) (max d e+48) := by
  have t : price (andF l r) ≤ K := by
    rw [price,depth_ex] at k
    unfold price; omega
  have h : Pf (andF l r :: Γ.map (rename Fin.succ)) (andF l r) 0 := get List.mem_cons_self
  apply a'.exE _ k (childPrice y a)
  rw [renChild]
  exact body Atoms.Mem.bind (pad (h.left t) (by decide)) (pad (h.right t) (by decide))

private theorem cost {v : HF.Formula n} (b : depth v ≤ 500) :
    price v + 64 ≤ K := by unfold K price; omega

private theorem tagDepth (u t : Fin n) : depth (tag u t) ≤ 100 := by
  have h := ordDepth u.succ 0 t.succ
  rw [tag,depth_ex,depth_and]
  have b : depth (empty (0 : Fin (n+1))) ≤ 10 := of_decide_eq_true rfl
  omega

private theorem valDepth (g b t : Fin n) : depth (value g b t) ≤ 150 := by
  have h := tagDepth 0 t.succ
  have e := entDepth g.succ b.succ 0
  rw [value,depth_ex,depth_and]
  omega

private theorem reasonDepth (g a t : Fin n) : depth (reason g a t) ≤ 200 := by
  have h := valDepth g.succ 0 t.succ
  rw [reason,depth_ex,depth_and,depth]
  omega

private theorem fromTag (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem b a) 512)
    (row : Pf Γ (entry g b u) 512) (v : Pf Γ (tag u t) 512) :
    Pf Γ (childAt y a) 1120 := by
  apply openRow (e:=1072) v (cost ((tagDepth u t).trans (by decide)))
  intro Δ i _ r
  have h' := carry i h
  have l' := carry i l
  have e' := carry i row
  rw [goodMap] at h'
  rw [orderedEq] at l'
  rw [entryEq] at e'
  exact childIntro h' (replace (eqs.map i) l' r e') (carry i m)

private theorem fromValue (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem b a) 512)
    (v : Pf Γ (value g b t) 512) :
    Pf Γ (childAt y a) 1168 := by
  apply openRow (e:=1120) v (cost ((valDepth g b t).trans (by decide)))
  intro Δ i row t'
  have h' := carry i h
  have l' := carry i l
  rw [goodMap] at h'
  rw [orderedEq] at l'
  exact fromTag (eqs.map i) h' l' (carry i m) row t'

private theorem fromReason (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (r : Pf Γ (reason g a t) 550) :
    Pf Γ (childAt y a) 1216 := by
  apply openRow (e:=1168) r (cost ((reasonDepth g a t).trans (by decide)))
  intro Δ i mem v
  have h' := carry i h
  have l' := carry i l
  rw [goodMap] at h'
  rw [orderedEq] at l'
  exact fromValue (eqs.map i) h' l' mem v

private theorem fromPair (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem t z) 512) :
    Pf Γ (childAt y a) 1264 := by
  rw [checkEq] at h
  apply openRow (e:=1216) h (cost ((checkDepth z a).trans (by decide)))
  intro Δ i g r
  have l' := carry i l
  rw [orderedEq] at l'
  exact fromReason (eqs.map i) g l' (justify g r (carry i m))

private theorem fromEntry (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (e : Pf Γ (entry z y c) 512) : Pf Γ (childAt y a) 1312 := by
  apply openRow (e:=1264) e (cost ((entDepth z y c).trans (by decide)))
  intro Δ i l m
  exact fromPair (eqs.map i) (carryCheck i h) l m

theorem decode (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (u : Pf Γ (child w p y z) 512) : Pf Γ (childAt y a) 1360 := by
  apply openRow (e:=1312) u (cost ((Atoms.EqLogic.activeDepth w p y z).trans (by decide)))
  intro Δ i row _
  exact fromEntry (eqs.map i) (carryCheck i h) row

end Graph

theorem children (eqs : Order.EqEnv Γ) (w : Site n) : Children Γ w := by
  intro m Δ f i p z a y _ chk act
  exact pad (Graph.decode (eqs.map i) chk act) (by decide)

variable {Ω : List (HF.Formula 1)}

theorem scopeEquality (h : Order.Equality Ω) : Order.EqEnv (scope Ω) := by
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (Prepared.shiftSlots 16 2) (Atoms.context Ω) (scope Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  exact (((h.atBase 11).push Prepare.site).map i).map j

theorem decoder (eqs : Order.Equality Ω) (live : Live (scope Ω) site) :
    Decoder (scope Ω) site 0 :=
  decoderOf (children (scopeEquality eqs) site) live

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase
section


/-! # Pointwise reflection of a numerical matrix

The input, output, and search bound are ordinary natural numbers. A site
supplies live check names for them. For each arithmetic subformula compare
its set interpretation on the numbers with its forcing translation on
the names, at every valid condition. This comparison has two directions
because implication reverses the direction required for its premise.

A universal numerical quantifier has an easy direction. A ground
number has a live check name forced numeric. Instantiate the forced
universal at that name. In the other direction take any name forced
numeric and work below an arbitrary further condition. Decide the name
to be equal to a check name. The ground universal supplies the instance
on that number. The induction hypothesis forces it on the check name
and substitution transfers it to the original name. Stability converts
this dense conclusion to a forced instance. The existential encoding
has a double negation under the universal. Stability and classical
elimination remove it on the respective sides.

The remaining atomic comparison concerns the set formula for equality
of two numerical terms. Its intermediate graph variables range over
sets, so elementary equality of two check names alone does not establish
this input. Neither the search predicate nor an evaluation table enters
the definition of an atomic comparison.

The baseline height is 2^252 and each extra level in the set formula
can use 192 steps. The depth bound 2^244 on both matrices leaves room
inside 2^253 for opening the four check witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Hub.ClassCost
open private Line.Ground.depth_bound from Hub.ClassCost
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

def cost (a : HF.Formula r) := 2^252 + 192 * depth a

/-- An indexed list of ground numbers and their live check names. -/
structure Args (Γ : List (HF.Formula n)) (w : Site n) (σ τ : Fin r → Fin n) : Prop where
  num (i : Fin r) : Pf Γ (number (σ i)) T
  live (i : Fin r) : Pf Γ (named w (τ i)) T
  check (i : Fin r) : Pf Γ (checkAt (τ i) (σ i)) T

theorem Args.map (h : Args Γ w σ τ) (j : Force.extend f Γ Δ) :
    Args Δ (w.map f) (f ∘ σ) (f ∘ τ) := by
  constructor
  · intro i
    have a := carry j (h.num i)
    rw [Line.rename_number] at a
    exact a
  · intro i
    exact carry j (h.live i)
  · intro i
    have a := carry j (h.check i)
    rw [checkAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a

theorem Args.bind (h : Args Γ w σ τ) (a : Pf Γ (number x) T)
    (b : Pf Γ (named w y) T) (c : Pf Γ (checkAt y x) T) :
    Args Γ w (Fin.cases x σ) (Fin.cases y τ) where
  num := Fin.cases a h.num
  live := Fin.cases b h.live
  check := Fin.cases c h.check

/-- A single check name for a new numerical argument. -/
def representative (w : Site n) (p x y : Fin n) :=
  andF (checkAt y x) (andF (named w y) (tr w p (fun _ : Fin 1 => y) (number 0)))

def cover (w : Site n) (p x : Fin n) :=
  ex (representative (w.map Fin.succ) p.succ x.succ 0)

def Coverage (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (number x) T →
    Pf Δ (cover (w.map f) p x) (2^252)

structure SiteRules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  laws : Laws Γ w
  eqs : Congruence Γ w
  decide : Decisions Γ w
  numbers : Coverage Γ w

theorem SiteRules.map (h : SiteRules Γ w) (j : Force.extend f Γ Δ) :
    SiteRules Δ (w.map f) :=
  ⟨Laws.map h.laws j,Congruence.map h.eqs j,Decisions.map h.decide j,by
    intro m Δ f i
    exact h.numbers (Force.comp j i)⟩

structure Compare (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) : Prop where
  up : Pf Γ ((rename σ a).imp (tr w p τ a)) (cost a)
  down : Pf Γ ((tr w p τ a).imp (rename σ a)) (cost a)

def Agrees (Γ : List (HF.Formula n)) (w : Site n) (a : HF.Formula r) : Prop :=
  depth a ≤ 2^244 →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p : Fin m} {σ τ : Fin r → Fin m}, Pf Δ (Force.valid (w.map f) p) T →
      Args Δ (w.map f) σ τ → Compare Δ (w.map f) p σ τ a

theorem Agrees.map (h : Agrees Γ w a) (j : Force.extend f Γ Δ) :
    Agrees Δ (w.map f) a :=
  by
    intro z m Δ f i
    exact h z (Force.comp j i)

theorem Agrees.use (h : Agrees Γ w a) (z : depth a ≤ 2^244)
    (v : Pf Γ (Force.valid w p) T) (i : Args Γ w σ τ) : Compare Γ w p σ τ a :=
  h z (sameContext Γ) v i

theorem lowTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (z : depth a ≤ 2^244) : depth (tr w p σ a) ≤ 2^248 := by
  have h : depth (tr w p σ a) ≤ 86+4*depth a := by unfold tr; exact Line.Ground.depth_bound ..
  omega

theorem lowRename (σ : Fin r → Fin n) (z : depth a ≤ 2^244) :
    depth (rename σ a) ≤ 2^248 := by rw [depth_rename]; omega

theorem introPf (h : Pf (P :: Γ) Q d) (x : depth P ≤ 2^248)
    (y : depth Q ≤ 2^248) : Pf Γ (P.imp Q) (d+2) := by
  apply h.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold K
  omega

theorem bot : Agrees Γ w (HF.Formula.bot : HF.Formula r) := by
  intro z m Δ f j p σ τ v i
  have h := get (Γ:=HF.Formula.bot :: Δ) (d:=0) List.mem_cons_self
  have b := pad (introPf h (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl : 2 ≤ cost (HF.Formula.bot : HF.Formula r))
  constructor <;> unfold tr <;> exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericLogic
section


/-! # Projections and existential use at a forcing site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {P Q : HF.Formula r}

/-- Use stability with the height of the individual formula. -/
theorem smallStable (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (a : Pf Γ (tr w p σ (N (N P))) d) :
    Pf Γ (tr w p σ P) (max d T + 80100) := by
  have h : depth (N (N P)) ≤ B+4 := by simp only [depth,B]; omega
  have i : depth P ≤ B := s.trans (by decide)
  apply pad (feed (σ:=σ) L (pad v (by decide)) h (i.trans (by omega)) a
    (fun laws live test => Force.stable laws live i test)) (by omega)

private theorem limit (s : depth P ≤ 1000) (t : depth Q ≤ 1000) :
    depth (N (P.imp (N Q))) ≤ B+3 := by simp only [depth,B]; omega

theorem firstAt (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (t : depth Q ≤ 1000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ P) (max d T + 81000) := by
  have h := limit s t
  apply pad (smallStable L v s (d:=max d T + 100) ?_) (by omega)
  apply pad (belowI (a:=N P) (b:=.bot) (d:=max d T+80)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+60) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+40)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r yes
    have bad := contradict s vz r (carryTr j no) yes
    apply pad (belowI (a:=Q) (b:=.bot) (d:=517)
      (by simp only [depth,B]; omega) ?_) (by unfold T; omega)
    intro _ _ _ k' _ _ _ _
    exact carry k' bad
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

theorem secondAt (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (t : depth Q ≤ 1000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ Q) (max d T + 91000) := by
  have h := limit s t
  apply pad (smallStable L v t (d:=max d T + 10200) ?_) (by omega)
  apply pad (belowI (a:=N Q) (b:=.bot) (d:=max d T+10180)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+10100) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+10000)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r _
    have cap : depth (N Q) ≤ B+3 := by simp only [depth,B]; omega
    exact pad (down (Force.Laws.map L (comp i j)) cap
      (pad (carryValid j vq) (by decide)) (pad vz (by decide))
      (pad r (by decide)) (carryTr j no)) (by simp only [depth,T]; omega)
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericLogic

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericNames
section


/-! # Extensionality on names closed under active children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Atoms.EqLogic (included lower liftLower introLower selectChild liftChild introChild)

/-- A name in the domain brings its active children into that domain. -/
def NameClosure (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (valid (w.map f) p) 512 → Pf Δ (named (w.map f) x) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p y x) 512 → Pf Δ (named (w.map f) y) H

theorem NameClosure.map (h : NameClosure Γ w) (i : Force.extend f Γ Δ) :
    NameClosure Δ (w.map f) := fun j => h (comp i j)

/-- Test inclusion only at live names in the actual stronger condition. -/
def InclusionTest (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q b, Pf Δ (valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (named (w.map f) b) H → Pf Δ (memAt (w.map f) q b (f x)) H →
      Pf Δ (memAt (w.map f) q b (f y)) (2^247)

theorem InclusionTest.inclusion (h : InclusionTest Γ w p x y)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (l : Pf Γ (named w x) 512) :
    Pf Γ (included w p x y) (2^247+14) := by
  have i := liftLower Γ w p
  have j := liftChild (lower Γ w p) (w.map Fin.succ) 0 x.succ
  have v : Pf (lower Γ w p) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (lower Γ w p) (edge (w.map Fin.succ) 0 p.succ) 512 := get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (lower Γ w p) (w.map Fin.succ) 0 x.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have c := C k (Fin.succ 0) x.succ.succ 0 v' (carry k l) act
  have b := h k (Fin.succ 0) 0 v' (carryEdge j r) c
    (pad (childMember (A.map k) v' act) (by decide))
  have body := introChild (Γ:=lower Γ w p) (w:=w.map Fin.succ) (q:=0) (x:=x.succ)
    (y:=y.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=y) body

theorem equalByMembers (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (r : Pf Γ (named w y) 512)
    (a : InclusionTest Γ w p x y) (b : InclusionTest Γ w p y x) :
    Pf Γ (eqAt w p x y) (2^247+24) := by
  let D := included w p y x :: included w p x y :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf D (eqAt w p x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=x) (y:=y) (w:=w) (A.map i).expand (carryValid i v)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp (a.inclusion A C l)).mp (b.inclusion A C r)).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p x y
  have k := Atoms.EqLogic.inclDepth w p y x
  have s := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,K]; omega

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericNames

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeNumericCompare
section



/-! # Uniqueness of the forced empty set and of a forced successor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

abbrev Fh : Nat := H + 500000

variable {r : Nat} {σ : Fin r → Fin n}

/-- The first argument of the matrix is the chosen witness. -/
def Determines (P : HF.Formula (r+1)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n} (σ : Fin r → Fin n),
    Foundation.Data Γ w → Pf Γ (valid w p) 512 →
    Pf Γ (tr w p (Fin.cases x σ) P) Fh → Pf Γ (tr w p (Fin.cases y σ) P) Fh →
    InclusionTest Γ w p x y

theorem emptyDetermines : Determines (empty (0 : Fin 3)) := by
  intro n Γ w p x y σ A v hx _ m Δ f i q b vq l live mem
  have law := Force.allE (u:=N (.mem 0 (Fin.succ 0))) (by decide +kernel)
    (carryTr i hx) live
  have bad := Force.mp (a:=.mem 0 (Fin.succ 0)) (b:=.bot) (by decide +kernel)
    law (e:=H) (pad vq (by decide)) (pad l (by decide)) mem
  apply pad (regular (u:=.mem 0 1) (σ:=two b (f y)) (A.map i) vq
    (.mem 0 1) (by decide) (d:=Fh+10) ?_) (by decide)
  intro _ _ _ j _ _ _ _
  exact pad (carry j bad) (by decide)

private def atom : HF.Formula 5 := .mem 0 1
private def casesF : HF.Formula 5 := orF (.mem 0 2) (.eq 0 2)
private def equivF := andF (atom.imp casesF) (casesF.imp atom)

private theorem equivAt (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (tr w p σ (successor 1 0)) Fh)
    (i : Force.extend f Γ Δ) (q b : Fin m)
    (vq : Pf Δ (valid (w.map f) q) 512) (l : Pf Δ (edge (w.map f) q (f p)) 512)
    (live : Pf Δ (named (w.map f) b) H) :
    Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ σ)) equivF) (Fh+5000) := by
  have u : Pf Γ (tr w p σ (.all equivF)) Fh := h
  have a := Force.allE (u:=equivF) (by decide +kernel) (carryTr i u) live
  have d := down (A.map i).order (a:=equivF) (by decide +kernel)
    (pad (carryValid i v) (by decide)) (pad vq (by decide)) (pad l (by decide)) a
  exact pad d (by decide +kernel)

private theorem readAtom (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ atom = memAt w p (σ 0) (σ 1) := rfl

private theorem readCases (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ casesF = either w p (σ 0) (σ 2) := by
  have r : casesF = rename (two 0 2) (orF (.mem 0 1) (.eq 0 1)) := rfl
  rw [r,tr,Line.Ground.translateRename,SetArithmetic.two_map]; rfl

attribute [local irreducible] Force.tr
set_option maxHeartbeats 65000 in
theorem successorDetermines : Determines (successor (1 : Fin 4) 0) := by
  intro n Γ w p x y σ A v hx hy m Δ f i q b vq l live mem
  have L : Laws Δ (w.map f) := (A.map i).order
  have toCases := firstAt (P:=atom.imp casesF) (Q:=casesF.imp atom)
    L vq (by decide +kernel) (by decide +kernel)
    (equivAt (Fin.cases x σ) A v hx i q b vq l live)
  have fromCases := secondAt (P:=atom.imp casesF) (Q:=casesF.imp atom)
    L vq (by decide +kernel) (by decide +kernel)
    (equivAt (Fin.cases y σ) A v hy i q b vq l live)
  have r := self L (pad vq (by decide))
  have input : Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ Fin.cases x σ)) atom) H := by
    rw [readAtom]
    exact mem
  have s := Force.mp (σ:=Fin.cases b (f ∘ Fin.cases x σ)) (a:=atom) (b:=casesF) (by decide +kernel) toCases (e:=H)
    (pad vq (by decide)) (pad r (by decide)) input
  rw [readCases] at s
  have s' : Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ Fin.cases y σ)) casesF)
      (Fh+110000) := by
    rw [readCases]
    exact pad s (by decide)
  have u := Force.mp (σ:=Fin.cases b (f ∘ Fin.cases y σ)) (a:=casesF) (b:=atom) (by decide +kernel) fromCases
    (e:=Fh+110000) (pad vq (by decide)) (pad r (by decide)) s'
  rw [readAtom] at u
  exact pad u (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeNumericCompare
