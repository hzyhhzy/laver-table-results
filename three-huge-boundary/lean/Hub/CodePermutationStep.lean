import Hub.ForcingCrossStep
import Hub.CodeJointProjectedRank
import Hub.CodeComposeCut
import Hub.ForcingHierarchyGuard
import Hub.CodeFamilyCleanValue
import Hub.CodePathSeparate
import Hub.CodeUnionQuotient
import Hub.CodeSetBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationStep
section



/-! # Uniqueness by matching each member twice -/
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

/-- Uniqueness at one member, before or after opening any witnesses. -/
def Determinate (Γ : List (HF.Formula n)) (t : Target) (G T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v w u, Pf Δ (layer 4 (f G) v) 1024 →
    Pf Δ (member t (f G) (f T) v w) 24 →
    Pf Δ (member t (f G) (f T) v u) 24 → Pf Δ (.eq w u) (2^203)

theorem Determinate.map (h : Determinate Γ t G T) (j : Force.extend f Γ Δ) :
    Determinate Δ t (f G) (f T) := fun k => h (comp j k)

private theorem smallHit (t : Target) (G T v w u y : Fin n) :
    depth (andF (.mem u y) (member t G T v w)) ≤ 5000 ∧
      price (andF (.mem u y) (member t G T v w)) ≤ K := by
  have := depMember t G T v w
  simp only [price,K,depth_and,depth]; omega

private theorem send (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x z) 13248)
    (l : Pf Γ (layer 4 G v) 1024) (r : Pf Γ (member t G T v w) 24)
    (m : Pf Γ (.mem v x) 24) : Pf Γ (.mem w z) (2^203 + 100) := by
  have a := forward c (pad m (by decide))
  apply pad (openAt (Q:=.mem w z) a (smallHit ..).1 (of_decide_eq_true rfl)
    (e:=2^203+50) ?_) (by decide)
  intro Θ i pair
  have ar := carry i r
  have al := carry i l
  rw [renMember] at ar
  rw [renLayer] at al
  have eq := u i v.succ w.succ 0 al ar
    (pair.right (smallHit ..).2)
  have e := E.map i
  exact pad (ap (e.mem (e.symm eq) (e.refl z.succ))
    (pair.left (smallHit ..).2)) (by decide)

private theorem across (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x y) 13248) (c' : Pf Γ (covers t G T x z) 13248)
    (old : Pf Γ (before 4 G x) 0) (m : Pf Γ (.mem w y) 512) :
    Pf Γ (.mem w z) (2^203+160) := by
  have a := backward c m
  apply pad (openAt (Q:=.mem w z) a (smallHit ..).1 (of_decide_eq_true rfl)
    (e:=2^203+100) ?_) (by decide)
  intro Θ i pair
  have o := carry i old
  have r := carry i c'
  rw [renBefore] at o
  rw [renCovers] at r
  have f := pair.left (smallHit ..).2
  have l := descend (by decide) o f
  exact send (E.map i) (u.map i) r (pad l (by decide))
    (pair.right (smallHit ..).2) f

private theorem inclusion (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x y) 13248) (c' : Pf Γ (covers t G T x z) 13248)
    (old : Pf Γ (before 4 G x) 0) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 z.succ)) (2^203+162) := by
  have i := Order.added (.mem 0 y.succ) Γ
  have o := carry i old
  have r := carry i c
  have s := carry i c'
  rw [renBefore] at o
  rw [renCovers] at r s
  have a := across (E.map i) (u.map i) r s o (w:=0) (get List.mem_cons_self)
  exact a.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem uniqueStep (E : EqEnv Γ) (ext : Ext Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Determinate Γ t G T) : UniqueStep Γ G := by
  intro m Δ f i x y z old l r
  have a := carryGraph i h
  have e := E.map i
  have v : Determinate Δ t (f G) (f T) := u.map i
  have c := readCovers e a l
  have b := readCovers e a r
  have p := (inclusion e v c b old).andI (inclusion e v b c old) (of_decide_eq_true rfl)
  have ax : Deriv Δ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp (ext.map i)
  exact (((ax.allE y).allE z).mp (Deriv.allI (Δ:=Δ) p)).enlarge
    (of_decide_eq_true rfl) (by decide)

/-- No assumption about totality or the levels of the outputs occurs
in the step. The remaining local test is determinacy of the action on
a single member, given uniqueness down the four membership paths. -/
theorem functionalIf (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ)
    (h : Pf Γ (graph t G M T) 0) (u : Determinate Γ t G T) :
    Pf Γ (functional G) (2^205) :=
  closeUnique (uniqueStep E ext h u) law
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationParts
section


/-! # Equality and descent through components of ordered pairs -/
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

variable {i j r s : Fin n}

private theorem included (a : Pf Γ (doubleton x y z) d) (b : Pf Γ (doubleton x y w) e) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 z.succ) (.mem 0 w.succ)) (max d e+31) := by
  have p := a.fresh.enlarge (max_le le_rfl (show _ ≤ K from of_decide_eq_true rfl)) le_rfl
  have q := b.fresh.enlarge (max_le le_rfl (show _ ≤ K from of_decide_eq_true rfl)) le_rfl
  have l := p.left (of_decide_eq_true rfl)
  have k := q.right (of_decide_eq_true rfl)
  let A := HF.Formula.mem 0 z.succ
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  exact (ap (extra A k) (ap (extra A l) m)).impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem doubles (E : EqEnv Γ) (ext : Ext Γ)
    (a : Pf Γ (doubleton x y z) 48) (b : Pf Γ (doubleton u v w) 48)
    (l : Pf Γ (.eq x u) d) (k : Pf Γ (.eq y v) d) :
    Pf Γ (.eq z w) (d+12500) := by
  have a' : Pf Γ (doubleton u v z) (max d 48+12200) :=
    changeTwo E (doubleton (0 : Fin 3) 1 2) (by decide) (fun _ => z) l k a
  have p := (included a' b).andI (included b a') (of_decide_eq_true rfl)
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE z).allE w).mp (Deriv.allI (Δ:=Γ) p)).enlarge (of_decide_eq_true rfl) (by omega)

theorem byParts (a : Pf Γ (ordered x y z) d) (q : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+96) := by
  apply openPair a (of_decide_eq_true rfl) q
  intro Θ u h
  have k := h.right (of_decide_eq_true rfl)
  exact body u 1 0 ⟨pad (h.left (of_decide_eq_true rfl)) (by decide),
    k.left (of_decide_eq_true rfl), k.right (of_decide_eq_true rfl)⟩

theorem carryParts (h : Order.Parts Γ x y z i j) (k : Force.extend f Γ Δ) :
    Order.Parts Δ (f x) (f y) (f z) (f i) (f j) :=
  ⟨carry k h.singleton,carry k h.both,carry k h.outer⟩

theorem pairsEq (E : EqEnv Γ) (ext : Ext Γ)
    (a : Pf Γ (ordered x y z) 512) (b : Pf Γ (ordered u v w) 512)
    (l : Pf Γ (.eq x u) d) (k : Pf Γ (.eq y v) d) :
    Pf Γ (.eq z w) (d+25500) := by
  apply pad (byParts (Q:=.eq z w) a (of_decide_eq_true rfl) (e:=d+25200) ?_) (by omega)
  intro m Δ f i a₁ a₂ p
  have h : Pf Δ (ordered (f u) (f v) (f w)) 512 := carry i b
  apply pad (byParts (Q:=.eq (f z) (f w)) h (of_decide_eq_true rfl) (e:=d+25000) ?_) (by omega)
  intro o Θ g j b₁ b₂ q
  have e := E.map (comp i j)
  have v' := ext.map (comp i j)
  have r := carryParts p j
  have l' := carry (comp i j) l
  have k' := carry (comp i j) k
  have s := doubles e v' r.singleton q.singleton l' l'
  have t := doubles e v' r.both q.both l' k'
  exact doubles e v' r.outer q.outer s t

theorem descendParts {a : Nat} (s : a ≤ 2) (E : EqEnv Γ)
    (h : Pf Γ (layer (a+2) G z) (1024+d)) (o : Pf Γ (ordered x y z) 512) :
    Pf Γ (layer a G x) (1024+d+300) ∧ Pf Γ (layer a G y) (1024+d+300) := by
  have b : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (layer (a+1) (f G) j) (1024+d+108) := by
    intro m Δ f k i j q
    have r := carry k h
    rw [renLayer] at r
    exact pad (dropOne (i:=a+1) (by omega) r ((E.map k).rightMem q.outer)) (by omega)
  constructor
  · apply pad (byParts (Q:=layer a G x) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).leftMem q.both)) (by omega)
  · apply pad (byParts (Q:=layer a G y) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).rightMem q.both)) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationParts

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseLayer
section


/-! # Reversal through four literal membership edges -/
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

namespace Reverse
open Line.Ground (inductionF progressiveF beforeF)
def reverseAt (G x : Fin n) : HF.Formula n :=
  .all ((entry G.succ x.succ 0).imp (entry G.succ 0 x.succ))

def symmetric (G : Fin n) : HF.Formula n := .all (reverseAt G.succ 0)

def layer : {r : Nat} → Nat → Fin r → Fin r → HF.Formula r
  | _, 0, G, x => reverseAt G x
  | _, j+1, G, x => andF (reverseAt G x)
      (.all ((HF.Formula.mem 0 x.succ).imp (layer j G.succ 0)))

def before (i : Nat) (G x : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 x.succ).imp (layer i G.succ 0))

def reverseTest : HF.Formula 2 := layer 4 1 0
def reverseAx : HF.Formula 0 := Foundation.close (inductionF reverseTest)

theorem renLayer (i : Nat) (f : Fin n → Fin m) :
    rename f (layer i G x) = layer i (f G) (f x) := by
  induction i generalizing n m with
  | zero => rfl
  | succ j ih =>
    rw [layer,Line.rename_and,rename,rename,ih]; rfl

theorem renBefore (i : Nat) (f : Fin n → Fin m) :
    rename f (before i G x) = before i (f G) (f x) := by
  rw [before,rename,rename,renLayer]; rfl

theorem depLayer (i : Nat) (G x : Fin n) : depth (layer i G x) = 26 + 5*i := by
  induction i generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [layer,depth_and,depth,depth,depth,ih]
    have h : depth (reverseAt G x) = 26 := rfl
    omega

theorem depBefore (i : Nat) (G x : Fin n) : depth (before i G x) = 28 + 5*i := by
  simp only [before,depth,depLayer]; omega

theorem register {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput reverseAx :: Ω) :=
  h.consClosed (Foundation.ordinary reverseTest (by decide)
    (by unfold reverseTest; rw [depLayer]; decide)) le_rfl le_rfl

variable {i : Nat}

theorem descend (s : i ≤ 4) (h : Pf Γ (before i G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+2) e + 1) := by
  have k : price (before i G x) ≤ K := by rw [price,depBefore]; unfold K; omega
  have a := (h.allE v).enlarge (max_le le_rfl k) le_rfl
  rw [rename,renLayer] at a
  exact ap a m

theorem takeReverse (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (reverseAt G x) (d+24) := by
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
  | zero => exact takeReverse s h
  | succ i ih =>
    have u := takeReverse s h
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

theorem reverseUse (h : Pf Γ (reverseAt G x) d) (u : Pf Γ (entry G x y) e) :
    Pf Γ (entry G y x) (max d e+3) := by
  have p : Pf Γ ((entry G x y).imp (entry G y x)) (d+2) :=
    (h.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap p u) (by omega)

private theorem du (G x : Fin n) : depth (reverseAt G x) = 26 := rfl

private theorem de (G x y : Fin n) : depth (entry G x y) = 24 := rfl

def ReverseStep (Γ : List (HF.Formula n)) (G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (before 4 (f G) x) 0 → Pf Δ (entry (f G) x y) 512 →
      Pf Δ (entry (f G) y x) (2^204)

theorem closeReverse (h : ReverseStep Γ G) (law : Order.closed n reverseAx ∈ Γ) :
    Pf Γ (symmetric G) (2^205) := by
  let A := before 4 G.succ 0
  let D := A :: Γ.map (rename Fin.succ)
  let B := entry G.succ.succ 1 0
  let Q := B :: D.map (rename Fin.succ)
  have i := Order.added A Γ
  have j := Order.added B D
  have p : Pf D (before 4 G.succ 0) 0 := get List.mem_cons_self
  have u := carry j p
  rw [renBefore] at u
  have t : Pf Q (entry G.succ.succ 0 1) (2^204) := h (comp i j) 1 0 u (get List.mem_cons_self)
  have a : Pf D (reverseAt G.succ 0) (2^204+12) := by
    unfold Q B at t
    apply t.impI.allI.enlarge _ (by decide)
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
  have atG := Foundation.reopenAt (p:=inductionF reverseTest) (fun _ => G)
    (by rw [Line.Ground.depth_induction,reverseTest,depLayer]; decide) law
  simp only [inductionF,progressiveF,beforeF,reverseTest,rename,renLayer] at atG
  have r : Pf Γ (.all (layer 4 G.succ 0)) (2^204+43) := ap atG progress
  have k : price (.all (layer 4 G.succ 0)) ≤ K := by rw [price,depth,depLayer]; decide
  have w := takeReverse (i:=3) (by decide) (r.fresh.enlarge (max_le le_rfl k) le_rfl)
  apply w.allI.enlarge _ (by decide)
  simp only [price,depth,du,K]; omega

theorem descendParts {a : Nat} (s : a ≤ 2) (E : EqEnv Γ)
    (h : Pf Γ (layer (a+2) G z) (1024+d)) (o : Pf Γ (ordered x y z) 512) :
    Pf Γ (layer a G x) (1024+d+300) ∧ Pf Γ (layer a G y) (1024+d+300) := by
  have b : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (layer (a+1) (f G) j) (1024+d+108) := by
    intro m Δ f k i j q
    have r := carry k h
    rw [renLayer] at r
    exact pad (dropOne (i:=a+1) (by omega) r ((E.map k).rightMem q.outer)) (by omega)
  constructor
  · apply pad (byParts (Q:=layer a G x) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).leftMem q.both)) (by omega)
  · apply pad (byParts (Q:=layer a G y) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).rightMem q.both)) (by omega)
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseLayer

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseCover
section


/-! # Reversing both covers using the very same witnesses -/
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

namespace Reverse
open Order.Compose (Hit Goal done)

def Member (Γ : List (HF.Formula n)) (t : Target) (G T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v w, Pf Δ (layer 4 (f G) v) 1024 →
    Pf Δ (member t (f G) (f T) v w) 24 → Pf Δ (member t (f G) (f T) w v) (2^203)

theorem Member.map (h : Member Γ t G T) (i : Force.extend f Γ Δ) :
    Member Δ t (f G) (f T) := fun j => h (comp i j)

private theorem someBound (t : Target) (G T v w x : Fin n) :
    depth (ex (andF (.mem 0 x.succ) (member t G.succ T.succ v.succ 0))) ≤ 430 ∧
    depth (ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))) ≤ 430 := by
  have := depMember t G.succ T.succ v.succ 0
  have := depMember t G.succ T.succ 0 w.succ
  simp only [depth_ex,depth_and,depth]; omega

private theorem toRight (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0)
    (m : Pf Γ (.mem v x) 0) :
    Goal Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ 0 v.succ))) (2^203+84) := by
  have p := Hit.mk (forward c (pad m (by decide))) (someBound t G T v v y).1
  have i := Order.added (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0)) Γ
  have a := carry i (descend (by decide) b m)
  rw [renLayer] at a
  have r := u i v.succ 0 (pad a (by decide)) p.opened.right.pf
  refine p.elim (e:=2^203+36) ?_
  rw [Line.rename_ex]
  apply Goal.witness 0 (d:=2^203+24)
  simp only [Line.rename_and,rename,renMember]
  exact (done p.opened.left.pf).leftRight (done r)

private theorem toLeft (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0)
    (m : Pf Γ (.mem w y) 0) :
    Goal Γ (ex (andF (.mem 0 x.succ) (member t G.succ T.succ w.succ 0))) (2^203+84) := by
  have p := Hit.mk (backward c (pad m (by decide))) (someBound t G T w w x).2
  have i := Order.added (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ)) Γ
  have a := carry i b
  rw [renBefore] at a
  have d := descend (by decide) a p.opened.left.pf
  have r := u i 0 w.succ (pad d (by decide)) p.opened.right.pf
  refine p.elim (e:=2^203+36) ?_
  rw [Line.rename_ex]
  apply Goal.witness 0 (d:=2^203+24)
  simp only [Line.rename_and,rename,renMember]
  exact (done p.opened.left.pf).leftRight (done r)

theorem swapCovers (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0) :
    Pf Γ (covers t G T y x) (2^203+114) := by
  have i := Order.added (.mem 0 y.succ) Γ
  have j := Order.added (.mem 0 x.succ) Γ
  have c₁ := carry i c
  have c₂ := carry j c
  have b₁ := carry i b
  have b₂ := carry j b
  rw [renCovers] at c₁ c₂
  rw [renBefore] at b₁ b₂
  have l := toLeft (w:=0) c₁ (u.map i) b₁ (get List.mem_cons_self)
  have r := toRight (v:=0) c₂ (u.map j) b₂ (get List.mem_cons_self)
  exact l.imp.all.leftRight r.imp.all ((depCovers t G T y x).trans (by decide))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseCover

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep
section




/-! # Closing the two permutation reversals at the actual high rank -/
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

namespace Reverse
open Order.Compose (Hit Goal done)
open Decide
open private Search.Reflection.Operation.Forward.Joint.Symmetry.Image.atLevel
  from Hub.CodeJointProjectedRank

def pairClosure (M : Fin n) : HF.Formula n :=
  .all (.all (.all ((ordered 2 1 0).imp ((HF.Formula.mem 2 M.succ.succ.succ).imp
    ((HF.Formula.mem 1 M.succ.succ.succ).imp (.mem 0 M.succ.succ.succ))))))

theorem pairClosureAt (h : Pf Γ (pairClosure M) 0) (o : Pf Γ (ordered x y z) 0)
    (l : Pf Γ (.mem x M) 13248) (r : Pf Γ (.mem y M) 13248) : Pf Γ (.mem z M) 13250 := by
  have a : Hit Γ (pairClosure M) 0 := ⟨h,of_decide_eq_true rfl⟩
  have b : Hit Γ ((ordered x y z).imp ((HF.Formula.mem x M).imp
      ((HF.Formula.mem y M).imp (.mem z M)))) 6 := ((a.atSlot x).atSlot y).atSlot z
  exact (((b.ap o).ap l).ap r).pf

theorem pairClosureOf (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) : Pf Γ (pairClosure M) (2^220+80) := by
  refine pad (openAt (Q:=pairClosure M) (e:=2^220+18) e (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i o
  change Pf Θ (pairClosure M.succ) _
  suffices g : Goal Θ (pairClosure M.succ) (2^220+18) from g (of_decide_eq_true rfl)
  unfold pairClosure
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  have u := comp (Order.Compose.up Θ) (Order.Compose.up _)
  have v := comp u (Order.added (ordered 2 1 0) _)
  have w := comp v (Force.addContext _ (.mem 2 (up4 M)))
  have l := comp w (Force.addContext _ (.mem 1 (up4 M)))
  have k := comp i l
  exact done (Search.Reflection.Operation.Forward.Joint.Symmetry.Image.atLevel (x:=3) (t:=2) (r:=1) (j:=0)
    (a.map k) (Graph.carryPair k pair) (carry l o)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self))))

theorem reverseStep (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Member Γ t G T) (k : Pf Γ (pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) : ReverseStep Γ G := by
  intro m Δ f i x y old l
  have a := carryGraph i h
  have q := Hit.mk (readEntry (E.map i) a l) ((reportSmall ..).trans (by decide))
  have m₁ := q.right.left.pf
  have m₂ := pad q.left.pf (show _ ≤ 13248 by decide)
  have c := swapCovers q.right.right.pf (u.map i) old
  have r : Pf Δ (report t (f G) (f M) (f T) y x) (2^203+162) :=
    (done m₁).leftRight ((done m₂).leftRight (done c)) ((reportSmall ..).trans (by decide))
  refine pad (openAt (Q:=entry (f G) y x) (e:=2^203+412)
    (Order.makePairs (Graph.carryPair i pair) y x) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j p
  have t' := carry j r
  rw [renReport] at t'
  have z := pairClosureAt (M:=(f M).succ) (carry (comp i j) k) p (carry j m₁) (carry j m₂)
  exact insertEntry (carryGraph j a) (pad p (by decide)) z t'

theorem symmetricIf (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Member Γ t G T) (law : Order.closed n reverseAx ∈ Γ)
    (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) : Pf Γ (symmetric G) (2^220+83) := by
  have i := Force.addContext Γ (pairClosure M)
  exact cite (pairClosureOf a pair e) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (closeReverse (reverseStep (E.map i) (carryGraph i h) (u.map i)
      (get List.mem_cons_self) (.tail _ pair)) (.tail _ law))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalInterface
section



/-! # Local obligations for the two totality inductions -/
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

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Decide
variable {ν α β : Fin n}

def value (G α x : Fin n) := ex (andF (inLevelF 0 α.succ) (entry G.succ x.succ 0))

def image (t : Target) (G T ν v : Fin n) :=
  ex (andF (inLevelF 0 ν.succ) (member t G.succ T.succ v.succ 0))

/-- The induction hypothesis restricted to levels strictly below ν. -/
def Below (Γ : List (HF.Formula n)) (G ν : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ β x, Pf Δ (.mem β (f ν)) (2^140) → Pf Δ (inLevelF x β) (2^140) →
      Pf Δ (value (f G) β x) (2^190)

theorem Below.map (s : Below Γ G ν) (i : Force.extend f Γ Δ) :
    Below Δ (f G) (f ν) := fun j => s (comp i j)

theorem valueSize (G α x : Fin n) : depth (value G α x) ≤ 70 := by
  have := dep_in (0 : Fin (n+1)) α.succ
  simp only [value,depth_ex,depth_and,entryDepth]; omega

theorem imageSize (t : Target) (G T ν v : Fin n) : depth (image t G T ν v) ≤ 230 := by
  have := dep_in (0 : Fin (n+1)) ν.succ
  have := depMember t G.succ T.succ v.succ 0
  simp only [image,depth_ex,depth_and]; omega

theorem renValue (f : Fin n → Fin m) :
    rename f (value G α x) = value (f G) (f α) (f x) := by
  unfold value
  rw [Line.rename_ex,Line.rename_and,renIn,Graph.entryEq]
  rfl

theorem renImage (f : Fin n → Fin m) :
    rename f (image t G T ν v) = image t (f G) (f T) (f ν) (f v) := by
  unfold image
  rw [Line.rename_ex,Line.rename_and,renIn,renMember]
  rfl

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalInterface

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalLevels
section



/-! # The common induction predicate for both actions -/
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

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Line.Ground (inductionF progressiveF beforeF)
open Q5Bounds.Theory (ordinalFormula)

def atLevel (G α : Fin n) : HF.Formula n :=
  .all ((inLevelF 0 α.succ).imp (value G.succ α.succ 0))

def stepAt (G b α : Fin n) : HF.Formula n := (HF.Formula.mem α b).imp (atLevel G α)

def previous (G b α : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 α.succ).imp (stepAt G.succ b.succ 0))

def allLevels (G b : Fin n) : HF.Formula n := .all (stepAt G.succ b.succ 0)

def test : HF.Formula 3 := stepAt 1 2 0

theorem atSize (G α : Fin n) : depth (atLevel G α) ≤ 72 := by
  have := dep_in (0 : Fin (n+1)) α.succ
  have := valueSize G.succ α.succ 0
  simp only [atLevel,depth]; omega

theorem stepSize (G b α : Fin n) : depth (stepAt G b α) ≤ 73 := by
  have := atSize G α
  simp only [stepAt,depth]; omega

theorem prevSize (G b α : Fin n) : depth (previous G b α) ≤ 75 := by
  have := stepSize G.succ b.succ 0
  simp only [previous,depth]; omega

theorem allSize (G b : Fin n) : depth (allLevels G b) ≤ 74 := by
  have := stepSize G.succ b.succ 0
  simp only [allLevels,depth]; omega

theorem testSmall : depth test ≤ 73 := stepSize ..

theorem renAt (f : Fin n → Fin m) :
    rename f (atLevel G α) = atLevel (f G) (f α) := by
  rw [atLevel,rename,rename,renIn,renValue]; rfl

theorem renStepAt (f : Fin n → Fin m) :
    rename f (stepAt G b α) = stepAt (f G) (f b) (f α) := by
  rw [stepAt,rename,rename,renAt]; rfl

theorem renPrev (f : Fin n → Fin m) :
    rename f (previous G b α) = previous (f G) (f b) (f α) := by
  rw [previous,rename,rename,rename,renStepAt]; rfl

theorem renAll (f : Fin n → Fin m) :
    rename f (allLevels G b) = allLevels (f G) (f b) := by
  rw [allLevels,rename,renStepAt]; rfl

theorem useAt (h : Hit Γ (atLevel G α) d) (l : Pf Γ (inLevelF x α) e) :
    Pf Γ (value G α x) (max (d+2) e + 1) := by
  have u := h.atSlot x
  rw [rename,renIn,renValue] at u
  exact (u.ap l).pf

theorem useAll (a : Pf Γ (allLevels G b) 0) : Below Γ G b := by
  intro m Δ f i β x e l
  have k := carry i a
  rw [renAll] at k
  have u := (Hit.mk k ((allSize ..).trans (by decide))).atSlot β
  rw [renStepAt] at u
  exact pad (useAt (u.ap e) l) (by decide)

theorem usePrev (a : Pf Γ (previous G b α) 0) (k : Layer Γ α)
    (high : CheckRank.Frame Γ b M) (u : Pf Γ (.mem ν α) 24) (v : Pf Γ (.mem ν b) 24) :
    Below Γ G ν := by
  intro m Δ f i β x e l
  have p := carry i a
  rw [renPrev] at p
  have h := (Hit.mk p ((prevSize ..).trans (by decide))).atSlot β
  rw [rename,rename,renStepAt] at h
  have r := Order.Compose.trans (k.map i).ordinal (carry i u) e
  have s := Order.Compose.trans (Order.Compose.ordOfReg (high.map i).reg) (carry i v) e
  exact pad (useAt ((h.ap r).ap s) l) (by decide)

theorem topPrior (a : Pf Γ (allLevels G b) 0) :
    Pf Γ (previous G b b) 12 := by
  have k := (Hit.mk a ((allSize ..).trans (by decide))).fresh
  have v := k.under (.mem 0 b.succ)
  exact pad ((done v.pf).imp.all ((prevSize ..).trans (by decide))) (by decide)

def inductRule : GroundRules.Rule := GroundRules.Rule.induct test (by decide)
  (testSmall.trans (by decide))

theorem inductAt (law : Order.closed n inductRule.sentence ∈ Γ)
    (p : Pf Γ (.all ((previous G.succ b.succ 0).imp (stepAt G.succ b.succ 0))) d) :
    Pf Γ (allLevels G b) (max 4 d+1) := by
  have r := Foundation.reopenAt (p:=inductionF test) (two G b)
    (by rw [Line.Ground.depth_induction]; have := testSmall; omega) law
  simp only [inductionF,progressiveF,beforeF,test,rename,renStepAt] at r
  exact ap r p

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalLevels

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalStage
section



/-! # Taking the totality step below the high level and at the top -/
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

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Order.Compose (memOfIn mono trans ordOfReg)

/-- Only the middle stages require the induction hypothesis. At the
top we apply the same step once more to the complete initial segment. -/
structure Stage (Γ : List (HF.Formula n)) (b M α : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  layer : Layer Γ α
  smaller : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ ν, Pf Δ (.mem ν (f α)) 24 → Pf Δ (.mem ν (f b)) 128
  inside : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x, Pf Δ (inLevelF x (f α)) (2^232) → Pf Δ (.mem x (f M)) (2^233)

theorem Stage.map (s : Stage Γ b M α) (i : Force.extend f Γ Δ) :
    Stage Δ (f b) (f M) (f α) := by
  refine ⟨s.high.map i,s.layer.map i,?_,?_⟩
  · intro l Θ g j
    exact s.smaller (comp i j)
  · intro l Θ g j
    have u := s.inside (comp i j)
    simp only [Function.comp_apply] at u
    exact u

theorem Stage.middle (h : CheckRank.Frame Γ b M) (p : Pf Γ (.mem α b) 24) :
    Stage Γ b M α := by
  refine ⟨h,h.below p,?_,?_⟩
  · intro m Δ f i ν v
    exact pad (trans (ordOfReg (h.map i).reg) (carry i p) v) (by decide)
  · intro m Δ f i x u
    have k := h.map i
    have o := ordOfReg k.reg
    have a := mono k.ground o k.layer.existsLevel (carry i p) u
    exact pad (memOfIn (k.ground.uniformAt o) k.lev a) (by decide)

theorem Stage.top (h : CheckRank.Frame Γ b M) : Stage Γ b M b := by
  refine ⟨h,h.layer,?_,?_⟩
  · intro m Δ f i ν v
    exact pad v (by decide)
  · intro m Δ f i x u
    have k := h.map i
    exact pad (memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev u) (by decide)

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalStage

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalSeparate
section



/-! # Forming the image set inside a prescribed level

Separate the matched values of members of x on U. Each input only has
to admit one match at the given level. The separated set supplies both
covers even before the uniqueness proof for the action is available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF Hit Goal done Ground level bounded boundedDepth inOfMem
  memOfIn renLevel renUniform)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Hub.ClassCost

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T U ν x y v w : Fin n} {t : Target} {Q : HF.Formula n}

private def matched (t : Target) (G T x w : Fin n) :=
  ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))

/-- Slot order is w, G, T, x. The bounding set U is provided by Separation. -/
def imagePredicate (t : Target) : HF.Formula 4 := matched t 1 2 3 0

private def selected (t : Target) (G T x U y : Fin n) :=
  HF.Formula.all (iffF (.mem 0 y.succ)
    (andF (.mem 0 U.succ) (matched t G.succ T.succ x.succ 0)))

private theorem renMatched (f : Fin n → Fin m) :
    rename f (matched t G T x w) = matched t (f G) (f T) (f x) (f w) := by
  simp only [matched,Line.rename_ex,Line.rename_and,rename,renMember]
  rfl

private theorem renSelected (f : Fin n → Fin m) :
    rename f (selected t G T x U y) = selected t (f G) (f T) (f x) (f U) (f y) := by
  simp only [selected,iffF,Line.rename_and,rename,renMatched]
  rfl

private theorem matchedDepth (t : Target) (G T x w : Fin n) :
    depth (matched t G T x w) ≤ 210 := by
  have := depMember t G.succ T.succ 0 w.succ
  simp only [matched,depth_ex,depth_and,depth]
  omega

theorem imageDepth (t : Target) : depth (imagePredicate t) ≤ 1000 :=
  (matchedDepth t (1 : Fin 4) 2 3 0).trans (by decide)

private theorem selectedDepth (t : Target) (G T x U y : Fin n) :
    depth (selected t G T x U y) ≤ 230 := by
  have := matchedDepth t G.succ T.succ x.succ 0
  simp only [selected,iffF,depth_and,depth]
  omega

private theorem atSelection (h : Pf Γ (selected t G T x U y) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w y) (andF (.mem w U) (matched t G T x w))) 2 := by
  have q := (Hit.mk h ((selectedDepth ..).trans (by decide))).atSlot w
  simp only [iffF,Line.rename_and,rename,renMatched] at q
  exact q

private theorem separateImage (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (G T x U : Fin n) :
    Pf Γ (ex (selected t G.succ T.succ x.succ U.succ 0)) 8 := by
  have r := PathSeparate.reopen (imagePredicate t) (by decide) (imageDepth t) U (three G T x) sep
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at r
  rw [imagePredicate,renMatched] at r
  exact r

private theorem putMatch (h : Pf Γ (.mem v x) 0)
    (a : Pf Γ (member t G T v w) 24) : Pf Γ (matched t G T x w) 60 := by
  refine Goal.witness v ?_ ((matchedDepth ..).trans (by decide))
  rw [Line.rename_and,rename,renMember]
  exact (done h).leftRight (done a)

private theorem chosen (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24) (a : Pf Γ (selected t G T x U y) 0)
    (vIn : Pf Γ (.mem v x) 0) (u : Pf Γ (image t G T ν v) (2^230)) :
    Goal Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0))) (2^230+48) := by
  have z := Hit.mk u ((imageSize ..).trans (by decide))
  have i := Order.added (andF (GraphKit.Orders.inLevelF 0 ν.succ)
    (member t G.succ T.succ v.succ 0)) Γ
  have h := carry i a
  have l := carry i lev
  have s := (k.uniformAt o).map i
  rw [renSelected] at h
  rw [renLevel] at l
  rw [renUniform] at s
  have b : Pf _ (.mem 0 U.succ) (2^140) :=
    pad (memOfIn s l z.opened.left.pf) (by decide)
  have p := putMatch (v:=v.succ) (x:=x.succ) (w:=0) (carry i vIn) z.opened.right.pf
  have q := (atSelection h 0).right.ap ((done b).leftRight (done p) (by
    have := matchedDepth t G.succ T.succ x.succ 0
    rw [depth_and,depth]
    omega))
  refine z.elim (e:=2^140+61) ?_
  rw [Line.rename_ex]
  refine Goal.witness 0 ?_
  simp only [Line.rename_and,rename,renMember]
  exact (done q.pf).leftRight (done z.opened.right.pf)

private theorem properties (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24) (h : Pf Γ (selected t G T x U y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f x)) 0 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (bounded y ν) (2^231) ∧ Pf Γ (covers t G T x y) (2^231) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have j := Order.added (.mem 0 y.succ) Γ
  have a := (Hit.mk h ((selectedDepth ..).trans (by decide))).fresh.left.start
  have l := carry j lev
  rw [renLevel] at l
  have r := inOfMem l a.left.pf
  have u := go i 0 (get List.mem_cons_self)
  have b := carry i h
  have c := carry i lev
  rw [renSelected] at b
  rw [renLevel] at c
  have f := chosen (v:=0) (ν:=ν.succ) (k.map i) (carry i o) c b (get List.mem_cons_self) u
  exact ⟨pad ((done r).imp.all ((boundedDepth ..).trans (by decide))) (by decide),
    pad (f.imp.all.leftRight (done a.right.pf).imp.all ((depCovers ..).trans (by decide)))
      (by decide)⟩

theorem bySeparation (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f x)) 0 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230))
    (s : depth Q ≤ 400)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (bounded y (f ν)) (2^231) → Pf Δ (covers t (f G) (f T) (f x) y) (2^231) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^231)+500) := by
  refine pad (openAt (e:=d) (Q:=Q) (separateImage sep G T x U)
    ((selectedDepth ..).trans (by decide)) (s.trans (by decide)) ?_) (by omega)
  intro Θ i h
  have l := carry i lev
  rw [renLevel] at l
  have r := properties (ν:=ν.succ) (k.map i) (carry i o) l h (fun j => go (comp i j))
  exact body i 0 r.1 r.2

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalSeparate

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalBuild
section



/-! # Inserting the separated image into the graph at the original stage

The lower bound on x supplies hypotheses for each of its members.
The image Y is separated at that bound and therefore belongs to the
same stage as x. Pair closure is used only at the enclosing level M.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit Goal done bounded boundedDepth renBounded lowerOfBound
  levelDepth fromLower renIn)
open Order.Compose.Rank (carryIn)
open Decide
open private Line.rename_and Line.rename_comp
  from Hub.ClassCost

variable {n : Nat} {Γ : List (HF.Formula n)} {G T M x y b α ν : Fin n} {t : Target}

private theorem codeAt (a : Pf Γ (graph t G M T) 0) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (l : Pf Γ (.mem x M) 13248)
    (r : Pf Γ (.mem y M) 13248) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (entry G x y) (2^231+346) := by
  have u : Pf Γ (report t G M T x y) (2^231+48) :=
    (done l).leftRight ((done r).leftRight (done c)) ((reportSmall ..).trans (by decide))
  refine openAt (Q:=entry G x y) (e:=2^231+298) (Order.makePairs pairs x y) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Θ i h
  have w := carry i u
  rw [renReport] at w
  have z := Reverse.pairClosureAt (M:=M.succ) (carry i p) h (carry i l) (carry i r)
  exact insertEntry (carryGraph i a) (pad h (by decide)) z w

private theorem codeIn (a : Pf Γ (graph t G M T) 0) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (l : Pf Γ (.mem x M) (2^233))
    (r : Pf Γ (.mem y M) (2^233)) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (entry G x y) (2^233+6) := by
  let L := HF.Formula.mem x M
  let R := HF.Formula.mem y M
  have z : Pf (R :: L :: Γ) (entry G x y) (2^231+346) :=
    codeAt (extra R (extra L a)) (extra R (extra L p)) (.tail _ (.tail _ pairs))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (extra R (extra L c))
  exact cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (extra L r) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)

private theorem atImage (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (bd : Pf Γ (bounded y ν) (2^231)) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (value G α x) (2^233+42) := by
  have k := s.layer
  have h : Pf Γ (inLevelF y α) (2^232) :=
    pad (fromLower k.ground k.ordinal k.existsLevel (lowerOfBound vα bd)) (by decide)
  have l := s.inside (Force.sameContext Γ) x (pad xα (by decide))
  have r := s.inside (Force.sameContext Γ) y h
  have e := codeIn a p pairs l r c
  refine Goal.witness y ?_ ((valueSize ..).trans (by decide))
  rw [Line.rename_and,renIn,Graph.entryEq]
  exact (done h).leftRight (done e)

private theorem byLevel (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (bounded x ν) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (inLevelF v (f ν)) 24 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (value G α x) (2^233+590) := by
  have k := s.high.below vb
  refine openAt (e:=2^233+542) k.existsLevel.pf ((levelDepth ..).trans (by decide))
    ((valueSize ..).trans (by decide)) ?_
  intro Θ i l
  have law := i _ sep
  rw [Order.closed,Line.rename_comp,show (Fin.succ : Fin n → Fin (n+1)) ∘
    (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0] at law
  rw [renValue]
  have k' := k.map i
  refine bySeparation (d:=2^233+42) (G:=G.succ) (T:=T.succ) (U:=0) (x:=x.succ)
    k'.ground k'.ordinal (pad l (by decide)) law ?_ ((valueSize ..).trans (by decide)) ?_
  · intro m Δ f j v h
    have z := carry (comp i j) bd
    rw [renBounded] at z
    have w := (Hit.mk z ((boundedDepth ..).trans (by decide))).atSlot v
    rw [rename,renIn] at w
    exact go (comp i j) v (pad (w.ap h).pf (by decide))
  · intro m Δ f j y bnd c
    rw [renValue]
    have u := comp i j
    have h := atImage (ν:=(f ∘ Fin.succ) ν) (s.map u) (carryGraph u a)
      (carry u p) (Graph.carryPair u pairs) (carryIn u xα) (carry u vα) bnd c
    exact h

/-- Use the pointwise action on the lower level without any uniform
    choice of the individual matches. -/
theorem build (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (bounded x ν) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (inLevelF v (f ν)) 24 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (value G α x) (2^234) := by
  let H := bounded x ν
  have i := Force.addContext Γ H
  have z := byLevel (s.map i) (extra H a) (extra H p) (.tail _ pairs) (.tail _ sep)
    (extra H xα) (extra H vα) (extra H vb) (get List.mem_cons_self) (fun j => go (comp i j))
  exact pad (cite bd ((boundedDepth ..).trans (by decide)) ((valueSize ..).trans (by decide)) z)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalBuild

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeBoundedWitness
section



/-! # Existential elimination with a retained guard

The witness and its two receipts share one substitution. A later extension
renames the witness and both receipts at once. The proof leaving the scope
has to be a renaming of the original goal, which excludes the fresh slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get carry)
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open GraphKit.Orders (inLevelF)
open private Line.rename_comp from Hub.ClassCost
open private renameId from Hub.CodeSetBlock

/-- Slot zero is the witness in both formulas. -/
structure Witness {r n : Nat} (Γ : List (HF.Formula n))
    (B P : HF.Formula (r+1)) (σ : Fin r → Fin n) (y : Fin n) (d : Nat) : Prop where
  bound : Pf Γ (rename (Fin.cases y σ) B) d
  fact : Pf Γ (rename (Fin.cases y σ) P) d

namespace Witness

variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {σ : Fin r → Fin n} {B P : HF.Formula (r+1)}
    {y : Fin n} {Q : HF.Formula r}

theorem map (a : Witness Γ B P σ y d) (i : Force.extend f Γ Δ) :
    Witness Δ B P (f ∘ σ) (f y) d := by
  have h : f ∘ Fin.cases y σ = Fin.cases (f y) (f ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  have l := carry i a.bound
  have t := carry i a.fact
  rw [Line.rename_comp,h] at l t
  exact ⟨l,t⟩

/-- Eliminate the existential at the actual price bounds of the calculus.
Both projections are available at height 24 in the open body. -/
theorem useWithin {Ξ : List (HF.Formula r)} (h : Pf Ξ (ex (andF B P)) d)
    (s : price (ex (andF B P)) + 64 ≤ K) (q : price Q + 64 ≤ K)
    (body : ∀ {n} {Γ : List (HF.Formula n)} {σ : Fin r → Fin n},
      Force.extend σ Ξ Γ → ∀ y, Witness Γ B P σ y 24 → Pf Γ (rename σ Q) e) :
    Pf Ξ Q (max d e+48) := by
  let A := andF B P
  let Θ := A :: Ξ.map (rename Fin.succ)
  have cost : price A ≤ K := by
    rw [price,depth_ex] at s
    unfold A price
    omega
  have u : Pf Θ A 0 := get List.mem_cons_self
  have a : Witness Θ B P Fin.succ 0 24 := by
    have l : (Fin.cases (0 : Fin (r+1)) Fin.succ) = id := funext (Fin.cases rfl fun _ => rfl)
    constructor
    · rw [l,renameId]; exact u.left cost
    · rw [l,renameId]; exact u.right cost
  exact h.exE (body (Order.added A Ξ) 0 a) s q

/-- Convenience bounds for the small formulas in the forcing argument. -/
theorem use {Ξ : List (HF.Formula r)} (h : Pf Ξ (ex (andF B P)) d)
    (s : depth (andF B P) ≤ 2^250) (q : depth Q ≤ 2^250)
    (body : ∀ {n} {Γ : List (HF.Formula n)} {σ : Fin r → Fin n},
      Force.extend σ Ξ Γ → ∀ y, Witness Γ B P σ y 24 → Pf Γ (rename σ Q) e) :
    Pf Ξ Q (max d e+48) :=
  useWithin h (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega) body

theorem rank {α : Fin r} (a : Witness Γ (inLevelF 0 α.succ) P σ y d) :
    Pf Γ (inLevelF y (σ α)) d := by
  have k := a.bound
  rw [Order.Compose.renIn] at k
  exact k

theorem mem {α : Fin r} (a : Witness Γ (.mem 0 α.succ) P σ y d) :
    Pf Γ (.mem y (σ α)) d := a.bound

theorem bounded {x : Fin r}
    (a : Witness Γ B (Order.Compose.bounded x.succ 0) σ y d) :
    Pf Γ (Order.Compose.bounded (σ x) y) d := by
  have k := a.fact
  rw [Order.Compose.renBounded] at k
  exact k

theorem entryAt {G x : Fin r} (a : Witness Γ B (entry G.succ x.succ 0) σ y d) :
    Pf Γ (entry (σ G) (σ x) y) d := a.fact

end Witness
end Q5Bounds.Frontend.SetProof
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeBoundedWitness

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalStep
section



/-! # One common step, including the final application at the high level -/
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

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Order.Compose (lowerOfIn lowerBound lowerDepth)
variable {L : Fin n}

structure Inputs (Γ : List (HF.Formula n)) (t : Target) (b M G T : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  law : Pf Γ (graph t G M T) 0
  closed : Pf Γ (Reverse.pairClosure M) 0
  pairs : Order.pairLaw n ∈ Γ
  sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ
  matchesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ ν, Pf Δ (.mem ν (f b)) 24 → Below Δ (f G) ν →
      ∀ v, Pf Δ (inLevelF v ν) 24 → Pf Δ (image t (f G) (f T) ν v) (2^230)

theorem Inputs.map (a : Inputs Γ t b M G T) (i : Force.extend f Γ Δ) :
    Inputs Δ t (f b) (f M) (f G) (f T) := by
  have r : Pf Δ (Reverse.pairClosure (f M)) 0 := carry i a.closed
  refine ⟨a.high.map i,carryGraph i a.law,r,Graph.carryPair i a.pairs,?_,?_⟩
  · have h := i _ a.sep
    rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun j => j.elim0)] at h
    exact h
  · intro l Θ g j
    have u := a.matchesAt (comp i j)
    simp only [Function.comp_apply] at u
    exact u

private theorem Inputs.advance (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0)
    (l : Pf Γ (inLevelF x α) 0) (va : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (Order.Compose.bounded x ν) 24) :
    Pf Γ (value G α x) (2^234) := by
  refine build s a.law a.closed a.pairs a.sep l va vb bd ?_
  intro m Δ f i v h
  have u : Below Γ G ν := by
    intro r Θ g j
    exact usePrev prev s.layer a.high va vb j
  exact a.matchesAt i (f ν) (carry i vb) (u.map i) v h

/-- Open the rank bound once. Even the extra cut on ν∈b transports
both receipts from that opening by the same context map. -/
theorem Inputs.step (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0)
    (l : Pf Γ (inLevelF x α) 0) : Pf Γ (value G α x) (2^234+51) := by
  have u := lowerOfIn (s.layer.ground.uniformAt s.layer.ordinal) l
  refine pad (Witness.use (Q:=value G α x) (e:=2^234+3) u ?_
    ((valueSize ..).trans (by decide)) ?_) (by decide)
  · have k := lowerDepth x α
    rw [lowerBound,depth_ex] at k
    omega
  intro m Δ f i ν w
  rw [renValue]
  have b₀ := s.smaller i ν w.mem
  have j := Force.addContext Δ (.mem ν (f b))
  have r := w.map j
  have p := carry i prev
  rw [renPrev] at p
  have e := (a.map i).map j
  refine cite (Q:=value (f G) (f α) (f x)) (e:=2^234) b₀ (of_decide_eq_true rfl) ((valueSize ..).trans (by decide)) ?_
  exact e.advance ((s.map i).map j) (extra _ p)
    (extra _ (Order.Compose.Rank.carryIn i l)) r.mem (get List.mem_cons_self) r.bounded

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalStep

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodeTotalInduct
section


/-! # Closing one ground induction on levels -/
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

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Order.Compose (inOfMem)

theorem Inputs.atStage (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0) :
    Pf Γ (atLevel G α) (2^234+57) := by
  have i := Order.added (inLevelF 0 α.succ) Γ
  have h := carry i prev
  rw [renPrev] at h
  have u := (a.map i).step (s.map i) h (x:=0) (get List.mem_cons_self)
  exact (done u).imp.all ((atSize ..).trans (by decide))

theorem Inputs.induction (a : Inputs Γ t b M G T)
    (law : Order.closed n inductRule.sentence ∈ Γ) :
    Pf Γ (allLevels G b) (2^234+66) := by
  let R := previous G.succ b.succ 0
  let E := HF.Formula.mem (0 : Fin (n+1)) b.succ
  have i := comp (Order.added R Γ) (Force.addContext _ E)
  have z := a.map i
  have p := z.atStage (Stage.middle (α:=0) z.high (get List.mem_cons_self))
    (get (.tail _ List.mem_cons_self))
  refine inductAt (d:=2^234+65) law ?_
  refine (done p).imp.imp.all ?_
  have := prevSize G.succ b.succ 0
  have := atSize G.succ 0
  simp only [R,E,depth,Function.comp_apply,id]
  omega

theorem Inputs.top (a : Inputs Γ t b M G T)
    (law : Order.closed n inductRule.sentence ∈ Γ) :
    Pf Γ (atLevel G b) (2^234+69) := by
  have i := Force.addContext Γ (allLevels G b)
  have j := Force.addContext (allLevels G b :: Γ) (previous G b b)
  have z := a.map (comp i j)
  have p := z.atStage (Stage.top z.high) (get List.mem_cons_self)
  have h := topPrior (get (Γ:=allLevels G b :: Γ) (u:=allLevels G b) List.mem_cons_self)
  have k := (atSize G b).trans (show 72 ≤ 1000 by decide)
  have r := cite h ((prevSize ..).trans (by decide)) k p
  exact cite (a.induction law) ((allSize ..).trans (by decide)) k r

theorem result (h : CheckRank.Frame Γ b M) (a : Pf Γ (atLevel G b) (2^235))
    (l : Pf Γ (.mem x M) 0) : Pf Γ (ex (entry G.succ x.succ 0)) (2^235+51) := by
  have v := useAt (Hit.mk a ((atSize ..).trans (by decide))) (inOfMem h.lev l)
  refine Witness.use (Q:=ex (entry G.succ x.succ 0)) (e:=36) v ?_ ?_ ?_
  · have := valueSize G b x
    rw [value,depth_ex] at this
    omega
  · rw [depth_ex,entryDepth]; decide
  intro m Δ f i y u
  rw [Line.rename_ex,Graph.entryEq]
  refine Goal.witness y ?_ (by rw [depth_ex,entryDepth]; decide)
  rw [Graph.entryEq]
  exact done u.entryAt

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodeTotalInduct

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationRows
section


/-! # Recovering strict descendants of a syntactic condition row -/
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
variable {τ τ' i i' j k a' b' y' p' q' : Fin n}

structure Row (Γ : List (HF.Formula n)) (v τ i y a p q : Fin n) : Prop where
  root : Pf Γ (ordered p q v) 48
  left : Pf Γ (ordered τ i p) 48
  right : Pf Γ (ordered y a q) 48

theorem Row.map (h : Row Γ v τ i y a p q) (r : Force.extend f Γ Δ) :
    Row Δ (f v) (f τ) (f i) (f y) (f a) (f p) (f q) :=
  ⟨carry r h.root,carry r h.left,carry r h.right⟩

theorem openRow (r : Pf Γ (rowF v τ i y a) d) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p q, Row Δ (f v) (f τ) (f i) (f y) (f a) p q → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+96) := by
  refine openPair r (by simp only [depth_and,orderedDepth]; decide) s ?_
  intro Θ u p
  have ph := Order.Compose.Hit.mk p (by simp only [depth_and,orderedDepth]; decide)
  exact body u 1 0 ⟨ph.right.right.pf,pad ph.left.pf (by decide),ph.right.left.pf⟩

private theorem sameParts (E : EqEnv Γ) (r : Pf Γ (ordered x y p) 48)
    (s : Pf Γ (ordered u v q) 48) (eq : Pf Γ (.eq p q) 560) :
    Pf Γ (.eq x u) 2048 ∧ Pf Γ (.eq y v) 2048 := by
  let P := ordered (0 : Fin 3) 1 2
  have c : depth P ≤ 2^252 := by rw [show depth P = 19 from rfl]; decide
  have m : ∀ j, Pf Γ (.eq (three x y p j) (three x y q j)) 560 := by
    exact Fin.cases (pad (E.refl x) (by decide)) (Fin.cases (pad (E.refl y) (by decide))
      (Fin.cases eq (fun i => i.elim0)))
  have a : Pf Γ (ordered x y q) 900 := by
    have l := E.substitute P c (three x y p) (three x y q) m
    have g : Pf Γ ((ordered x y p).imp (ordered x y q)) (560+69+12*19) := l
    exact pad (ap g r) (by decide)
  have out := pairInj E a s
  exact ⟨pad out.1 (by decide),pad out.2 (by decide)⟩

theorem Row.compare (l : Row Γ v τ i y a p q) (r : Row Γ v τ' i' y' a' p' q')
    (E : EqEnv Γ) : Pf Γ (.eq τ τ') 2048 ∧ Pf Γ (.eq i i') 2048 ∧
      Pf Γ (.eq y y') 2048 ∧ Pf Γ (.eq a a') 2048 := by
  have k := pairInj E l.root r.root
  have m := sameParts E l.left r.left k.1
  exact ⟨m.1,m.2,sameParts E l.right r.right k.2⟩

theorem Row.recursiveAt (l : Row Γ v τ i y a p q) (E : EqEnv Γ)
    (L : Pf Γ (layer 4 G v) 1024) : Pf Γ (uniqueAt G a) 4096 := by
  have b := (descendParts (a:=2) (d:=0) (by decide) E L (pad l.root (by decide))).2
  have c := (descendParts (a:=0) (d:=300) (by decide) E b (pad l.right (by decide))).2
  exact pad c (by decide)

theorem rowsEq (E : EqEnv Γ) (ext : Ext Γ)
    (l : Pf Γ (rowF v τ i y a) 48) (r : Pf Γ (rowF w τ' i' y' a') 48)
    (lt : Pf Γ (.eq τ τ') d) (li : Pf Γ (.eq i i') d)
    (ly : Pf Γ (.eq y y') d) (la : Pf Γ (.eq a a') d) :
    Pf Γ (.eq v w) (d+52000) := by
  refine pad (openRow (Q:=.eq v w) l (e:=d+51500) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f u p q a₀
  have r' : Pf Δ (rowF (f w) (f τ') (f i') (f y') (f a')) 48 := carry u r
  refine pad (openRow (Q:=.eq (f v) (f w)) r' (e:=d+51000)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro s Θ g j p' q' b₀
  have x := a₀.map j
  have z := comp u j
  have k := E.map z
  have h := ext.map z
  have b₁ := pairsEq k h (pad x.left (by decide)) (pad b₀.left (by decide)) (carry z lt) (carry z li)
  have b₂ := pairsEq k h (pad x.right (by decide)) (pad b₀.right (by decide)) (carry z ly) (carry z la)
  exact pairsEq k h (pad x.root (by decide)) (pad b₀.root (by decide)) b₁ b₂
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationRows

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationBlock
section


/-! # Opening the four and six existential witnesses in the member predicates -/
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

theorem openFour {A : HF.Formula (n+4)} (h : Pf Γ (ex (ex (ex (ex A)))) d)
    (ha : depth A ≤ 2000) (hq : depth Q ≤ 2000)
    (body : ∀ {Δ : List (HF.Formula (n+4))}, Force.extend up4 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up4 Q) e) :
    Pf Γ Q (max d e+192) := by
  refine pad (openPair (Q:=Q) h (by rw [depth_ex,depth_ex]; omega)
    (hq.trans (by decide)) (e:=e+96) ?_) (by omega)
  intro Θ i p
  refine pad (openPair (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Ξ j b
  rw [Line.rename_comp]
  exact body (comp i j) b

theorem openSix {A : HF.Formula (n+6)} (h : Pf Γ (ex (ex (ex (ex (ex (ex A)))))) d)
    (ha : depth A ≤ 1000) (hq : depth Q ≤ 1000)
    (body : ∀ {Δ : List (HF.Formula (n+6))}, Force.extend up6 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up6 Q) e) :
    Pf Γ Q (max d e+288) := by
  refine pad (openPair (Q:=Q) h (by simp only [depth_ex]; omega)
    (hq.trans (by decide)) (e:=e+192) ?_) (by omega)
  intro Θ i p
  refine pad (openFour (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Ξ j b
  rw [Line.rename_comp]
  exact body (comp i j) b
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationBlock

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationChoice
section


/-! # Matching two alternatives with the same default value -/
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

open private renameId from Hub.CodeSetBlock

theorem selfExtension (Γ : List (HF.Formula n)) : Force.extend id Γ Γ :=
  fun p h => by rwa [renameId]

theorem plusHyp (Γ : List (HF.Formula n)) (p : HF.Formula n) :
    Force.extend id Γ (p :: Γ) := fun _ h => .tail _ (selfExtension Γ _ h)

def Determines (Γ : List (HF.Formula n)) (t : Target) (T : Fin n) : Prop :=
  match t with
  | .condition =>
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {τ i j k}, Pf Δ (swap (f T) τ i j) 512 → Pf Δ (swap (f T) τ i k) 512 →
        Pf Δ (.eq j k) (2^200)
  | .name =>
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {p j k}, Pf Δ (entry (f T) p j) 512 → Pf Δ (entry (f T) p k) 512 →
        Pf Δ (.eq j k) (2^200)

theorem Determines.map (u : Determines Γ t T) (i : Force.extend f Γ Δ) :
    Determines Δ t (f T) := by
  cases t <;> intro r Θ g j <;> exact u (comp i j)

theorem Determines.ofFunctional (h : Pf Γ (functional T) 0) : Determines Γ .name T := by
  intro m Δ f i p j k l r
  have a : Pf Δ (functional (f T)) 0 := carry i h
  have b : Pf Δ (uniqueAt (f T) p) 2 := (a.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (uniqueUse b l r) (by decide)

def unchanged (P : HF.Formula n) (x y : Fin n) := andF (.eq x y) (P.imp .bot)

theorem branch (E : EqEnv Γ) (a : depth P ≤ 1000) (b : depth Q ≤ 1000)
    (c : depth R ≤ 990) (u : Pf Γ (orF P (unchanged R x y)) 24)
    (v : Pf Γ (orF Q (unchanged R x z)) 24)
    (left : Pf (P :: Γ) R 1024) (right : Pf (Q :: Γ) R 1024)
    (both : Pf (Q :: P :: Γ) (.eq y z) d) :
    Pf Γ (.eq y z) (d+2048) := by
  have sy : depth (unchanged R x y) ≤ 994 := by
    simp only [unchanged,depth_and,depth]; omega
  have sz : depth (unchanged R x z) ≤ 994 := by
    simp only [unchanged,depth_and,depth]; omega
  have ry : price (unchanged R x y) ≤ K := by unfold price K; omega
  have rz : price (unchanged R x z) ≤ K := by unfold price K; omega
  have v1 : Pf (P :: Γ) (.eq y z) (d+1200) := by
    apply pad (readOr (x:=y) (y:=z) (extra P v) b (show depth (unchanged R x z) ≤ 1000 from sz.trans (by decide))
      (e:=d+1100) (pad both (by omega)) ?_) (by omega)
    have p : Pf (unchanged R x z :: P :: Γ) (unchanged R x z) 0 := get List.mem_cons_self
    have bad := ap (p.right rz) (extra _ left)
    exact (extra ((HF.Formula.eq y z).imp .bot) bad).impI.classical.enlarge
      (of_decide_eq_true rfl) (by omega)
  have v2 : Pf (unchanged R x y :: Γ) (.eq y z) (d+1200) := by
    apply pad (readOr (x:=y) (y:=z) (extra (unchanged R x y) v) b (sz.trans (by decide))
      (e:=d+1100) ?_ ?_) (by omega)
    · have p : Pf (Q :: unchanged R x y :: Γ) (unchanged R x y) 0 :=
        get (.tail _ List.mem_cons_self)
      have r := right.weaken (Θ:=Q :: unchanged R x y :: Γ) (by
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact .tail _ (.tail _ h))
      have bad := ap (p.right ry) r
      exact (extra ((HF.Formula.eq y z).imp .bot) bad).impI.classical.enlarge
        (of_decide_eq_true rfl) (by omega)
    · have l : Pf (unchanged R x z :: unchanged R x y :: Γ) (unchanged R x y) 0 :=
        get (.tail _ List.mem_cons_self)
      have r : Pf (unchanged R x z :: unchanged R x y :: Γ) (unchanged R x z) 0 :=
        get List.mem_cons_self
      have e := (E.push (unchanged R x y)).push (unchanged R x z)
      exact pad (e.trans (e.symm (l.left ry)) (r.left rz)) (by omega)
  exact pad (readOr u a (sy.trans (by decide)) v1 v2) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationChoice

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationLabel
section



/-! # The action on singleton and nonsingleton labels -/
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

abbrev tagged (F d b p q : Fin n) :=
  andF (doubleton p p d) (andF (doubleton q q b) (entry F p q))
abbrev taggedAt (F d b : Fin n) :=
  ex (ex (tagged F.succ.succ d.succ.succ b.succ.succ 1 0))

theorem tagDepth (F d b p q : Fin n) : depth (tagged F d b p q) = 30 := by
  simp only [tagged,depth_and,doubleDepth,entryDepth]; rfl

theorem tagAtDepth (F d b : Fin n) : depth (taggedAt F d b) = 36 := by
  simp only [taggedAt,depth_ex,tagDepth]

theorem labelDepth (F d b : Fin n) : depth (label F d b) = 38 := by
  change depth (orF (taggedAt F d b) (unchanged (ex (doubleton 0 0 d.succ)) d b)) = 38
  simp only [Switch.orDepth,unchanged,depth_and,depth,depth_ex,doubleDepth]; rfl

theorem entryChange (E : EqEnv Γ) (same : Pf Γ (.eq p q) d)
    (a : Pf Γ (entry T p y) 512) : Pf Γ (entry T q y) (max d 512 + 12200) :=
  changeFirst E (entry (1 : Fin 3) 0 2) (by decide) (two T y) same a

theorem seenTag (a : Pf Γ (taggedAt T x y) 0) :
    Pf Γ (ex (doubleton 0 0 x.succ)) 1024 := by
  refine pad (openPair (Q:=ex (doubleton 0 0 x.succ)) a (by rw [tagDepth];decide)
    (of_decide_eq_true rfl) (e:=36) ?_) (by decide)
  intro Δ i p
  rw [Line.rename_ex]
  apply Deriv.exI 1 (d:=24) _ (by rw [price,depth_ex,depth_rename,doubleDepth]; decide)
  have r : price (tagged T.succ.succ x.succ.succ y.succ.succ 1 0) ≤ K := by
    rw [price,tagDepth]; decide
  exact p.left r

theorem labelAgree {p' q' : Fin n} (E : EqEnv Γ) (ext : Ext Γ)
    (D : Determines Γ .name T)
    (l : Pf Γ (tagged T x y p q) 0) (r : Pf Γ (tagged T x z p' q') 0) :
    Pf Γ (.eq y z) (2^200+30000) := by
  have pl : price (tagged T x y p q) ≤ K := by rw [price,tagDepth]; decide
  have pr : price (tagged T x z p' q') ≤ K := by rw [price,tagDepth]; decide
  have l' := l.right pl
  have r' := r.right pr
  have lp := E.leftMem (pad (l.left pl) (by decide))
  have eq := Order.singletonOut (pad (r.left pr) (by decide)) lp
  have a := entryChange E eq (T:=T) (y:=q) (pad (l'.right (of_decide_eq_true rfl)) (by decide))
  have b : Pf (entry T p' q :: Γ) (.eq q q') (2^200) :=
    D (plusHyp Γ (entry T p' q)) (p:=p') (j:=q) (k:=q') (get List.mem_cons_self)
      (extra _ (pad (r'.right (of_decide_eq_true rfl)) (by decide)))
  have c := cite (Q:=.eq q q') a (by rw [entryDepth]; decide) (of_decide_eq_true rfl) b
  exact pad (doubles E ext (l'.left (of_decide_eq_true rfl)) (r'.left (of_decide_eq_true rfl))
    c c) (by decide)

theorem labels (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .name T)
    (u : Pf Γ (label T x y) 24) (v : Pf Γ (label T x z) 24) :
    Pf Γ (.eq y z) (2^201) := by
  let P := taggedAt T x y
  let Q := taggedAt T x z
  apply pad (branch E (P:=P) (Q:=Q) (R:=ex (doubleton 0 0 x.succ)) (x:=x) (d:=2^200+30400)
    (by unfold P; rw [tagAtDepth]; decide) (by unfold Q;rw [tagAtDepth]; decide) (of_decide_eq_true rfl) u v
    (seenTag (T:=T) (y:=y) (get List.mem_cons_self)) (seenTag (T:=T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Δ := Q :: P :: Γ
  have i := comp (plusHyp Γ P) (plusHyp (P :: Γ) Q)
  have a : Pf Δ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Δ Q 0 := get List.mem_cons_self
  refine pad (openPair (Q:=.eq y z) a (e:=2^200+30200) (by rw [tagDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j l
  have b' : Pf Θ (taggedAt T.succ.succ x.succ.succ z.succ.succ) 0 := carry j b
  refine pad (openPair (Q:=.eq y.succ.succ z.succ.succ) b' (e:=2^200+30000)
    (by rw [tagDepth]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k r
  have m := comp i (comp j k)
  exact labelAgree (y:=up4 y) (z:=up4 z) (E.map m) (ext.map m) (D.map m)
    (p:=3) (q:=2) (p':=1) (q':=0) (x:=up4 x) (carry k l) r

theorem matchEntry {x' : Fin n} (E : EqEnv Γ) (l : Pf Γ (uniqueAt G x) 4096)
    (a : Pf Γ (entry G x y) 512) (b : Pf Γ (entry G x' z) 512)
    (eq : Pf Γ (.eq x x') 4096) : Pf Γ (.eq y z) 20000 := by
  have c := entryChange E (E.symm eq) b
  exact pad (uniqueUse l (pad a (by decide)) c) (by decide)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationLabel

-- BEGIN Q5Bounds.Q5.Lower.Frontend.CodePermutationName
section



/-! # Functionality of the full name graph from the condition graph -/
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

private abbrev success (G T x y : Fin n) :=
  ex (ex (ex (ex (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0))))

private abbrev isPair (v : Fin n) := ex (ex (ordered 1 0 v.succ.succ))

theorem depNameMatch (G T x y u p a b : Fin n) :
    depth (nameMatch G T x y u p a b) = 47 := by
  simp only [nameMatch,depth_and,orderedDepth,entryDepth,labelDepth]; rfl

private theorem depSuccess (G T x y : Fin n) : depth (success G T x y) = 59 := by
  simp only [success,depth_ex,depNameMatch]

private theorem seenPair (h : Pf Γ (success G T x y) 0) :
    Pf Γ (isPair x) 1024 := by
  refine pad (openFour h (by rw [depNameMatch]; decide)
    (Q:=isPair x) (of_decide_eq_true rfl) (e:=48) ?_) (by decide)
  intro Δ i p
  have k : price (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0) ≤ K := by
    rw [price,depNameMatch]; decide
  unfold isPair
  rw [Line.rename_ex]
  apply Deriv.exI 3 (d:=36) _ (by rw [price,depth_ex,depth_rename,depth_ex,orderedDepth];decide)
  rw [Line.rename_ex,Line.rename_ex]
  apply Deriv.exI 2 (d:=24) _ (by rw [price,depth_ex,depth_rename,depth_rename,orderedDepth];decide)
  exact p.left k

open Order.Compose (Hit)
private theorem agree {u' a' b' p' : Fin n} (E : EqEnv Γ) (ext : Ext Γ)
    (D : Determines Γ .name T) (L : Pf Γ (layer 4 G x) 1024)
    (l : Pf Γ (nameMatch G T x y u p a b) 0)
    (r : Pf Γ (nameMatch G T x z u' p' a' b') 0) :
    Pf Γ (.eq y z) (2^201+60000) := by
  have hl := Hit.mk l ((depNameMatch ..).le.trans (by decide))
  have hr := Hit.mk r ((depNameMatch ..).le.trans (by decide))
  obtain ⟨uu,pp⟩ := pairInj E hl.left.pf hr.left.pf
  have k := (descendParts (a:=2) (d:=0) (by decide) E L (pad hl.left.pf (by decide))).1
  have aa := matchEntry (G:=G) (x:=u) (x':=u') (y:=a) (z:=a') E
    (pad (takeUnique (i:=1) (by decide) k) (by decide))
    (pad hl.right.right.left.pf (by decide))
    (pad hr.right.right.left.pf (by decide)) (pad uu (by decide))
  have nb : Pf Γ (label T p b') (max (max 24 24+512+5) 72+12200) :=
    changeFirst E (label (1 : Fin 3) 0 2) (by rw [labelDepth];decide) (two T b')
      (E.symm pp) hr.right.right.right.pf
  let A := label T p b
  let B := label T p b'
  have j := comp (plusHyp Γ A) (plusHyp (A::Γ) B)
  have la : Pf Γ A 72 := hl.right.right.right.pf
  have bb := cite (Q:=.eq b b') la (by unfold A;rw [labelDepth]; decide) (of_decide_eq_true rfl)
    (cite (Q:=.eq b b') (extra A nb) (by rw [labelDepth]; decide) (of_decide_eq_true rfl)
      (labels (x:=p) (E.map j) (ext.map j) (D.map j)
        (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)))
  exact pad (pairsEq E ext (pad hl.right.left.pf (by decide))
    (pad hr.right.left.pf (by decide)) (pad aa (by decide)) bb) (by decide)

theorem nameDeterminate (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .name T) :
    Determinate Γ .name G T := by
  intro m Δ f i x y z L l r
  let P := success (f G) (f T) x y
  let Q := success (f G) (f T) x z
  refine pad (branch (E.map i) (P:=P) (Q:=Q) (R:=isPair x) (x:=x) (d:=2^201+61000)
    ((depSuccess ..).le.trans (by decide)) ((depSuccess ..).le.trans (by decide))
    (of_decide_eq_true rfl) l r
    (seenPair (G:=f G) (T:=f T) (y:=y) (get List.mem_cons_self))
    (seenPair (G:=f G) (T:=f T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Θ := Q :: P :: Δ
  have j := comp (plusHyp Δ P) (plusHyp (P :: Δ) Q)
  have a : Pf Θ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Θ Q 0 := get List.mem_cons_self
  refine pad (openFour (Q:=.eq y z) a (e:=2^201+60300) (by rw [depNameMatch]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k left
  have b' : Pf Ξ (success (up4 (f G)) (up4 (f T)) (up4 x) (up4 z)) 0 := carry k b
  refine pad (openFour (Q:=.eq (up4 y) (up4 z)) b' (e:=2^201+60000)
    (by rw [depNameMatch]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ u right
  have v := comp j (comp k u)
  have w := comp i v
  have s := carry v L
  rw [renLayer] at s
  exact agree (E.map w) (ext.map w) (D.map w) s
    (y:=up4 (up4 y)) (z:=up4 (up4 z))
    (u:=7) (p:=6) (a:=5) (b:=4) (u':=3) (p':=2) (a':=1) (b':=0) (carry u left) right

/-- Cut the already proved functionality of the condition graph into
the name argument. Its proof height enters only at the final cut. -/
theorem functionalName (E : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .name G M T) 0)
    (cond : Pf Γ (functional T) d) : Pf Γ (functional G) (max d (2^205) + 3) := by
  have i := plusHyp Γ (functional T)
  have localD : Determines (functional T :: Γ) .name T :=
    Determines.ofFunctional (get List.mem_cons_self)
  exact cite cond (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (functionalIf (E.map i) (ext.map i) (.tail _ law) (extra _ h)
      (nameDeterminate (E.map i) (ext.map i) localD))
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
end
-- END Q5Bounds.Q5.Lower.Frontend.CodePermutationName
