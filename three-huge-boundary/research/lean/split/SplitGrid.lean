import SplitAlign
/-! The budget row need only cross G²(r), at an arbitrary input k. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem gridSplit {u : Nat → Nat} {s n R C k M r D Y₀ G₀ p b q w v : Nat}
    (gen : f 1 0 = 1) (lo : 2 ≤ s) (hi : s < n)
    (ysig : σ Y₀ = p) (pb : p < b) (bq : b < q) (qw : q < w)
    (wv : w < v) (vr : v < r) (rd : r < D)
    (e0 : f Y₀ p = b) (eb : f Y₀ b = q) (eq : f Y₀ q = v) (ew : f Y₀ w = r)
    (gsig : σ G₀ = r) (jump : D ≤ f G₀ r) (hit : f Y₀ r = D)
    (dp : 0 < D) (kp : 0 < k) (m0 : f M 0 = D)
    (cross : f G₀ D ≤ f M k)
    (r0 : f R 0 = 1) (r1 : f R 1 = k+1) (r2 : f M (k+1) < f R 2)
    (c0 : f C 0 = 1) (c1 : f C 1 = k+1) (gap : f C (k+1) < f R 2)
    (g : GridSeed F m (n+4) u) (rcap : f R (u (n+4)) < m) : DiagramS F m n s := by
  let t := fun i => if i = 0 then 0 else f R (u (i-1))
  have gt : Grid F m (n+4+1) t := g.pushGrid R C r0 c0 (c1.trans r1.symm)
    (by rw [r1];exact gap) rcap
  have inc (i j : Nat) (ij : i < j) (jn : j ≤ n+4) : t i < t j :=
    gt.strict ij (by omega)
  have tm (i : Nat) (h : i ≤ n+4) : t i < m := gt.live (by omega)
  have t0 : t 0 = 0 := rfl
  have tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i) := by intro i _; simp [t]
  obtain ⟨I,i0,i1,i2⟩ := g.interp (j:=s-1) (k:=s) (by omega) (by omega)
  obtain ⟨e,es,e1,e2,_⟩ := g.four (i:=s) (j:=n+1) (k:=n+2) (l:=n+3) (by omega)
    (by omega) (by omega) (by omega)
  let A := R ⋆ I
  let B := R ⋆ e
  have a0 : f A 0 = 0 := by
    apply fixes_below_signature
    unfold A
    rw [signature_mul]
    have q := act_mono F m R (Nat.zero_le (σ I))
    omega
  have a1 : f A 1 = t s := by
    have w := act_application F m R I 0
    rw [r0,i0,←tr (s-1) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ s)] at w
    exact w
  have a2 : f A (k+1) = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A (f M (k+1)) < t (n+2) := by
    have ucap := tm (s+2) (by omega)
    have l := inc (s+2) (n+2) (by omega) (by omega)
    rw [tr (s+1) (by omega)] at ucap l
    have sm := act_strict_below_cap F m R _ _ i2 ucap
    have sm' : f A (f R 2) = f R (f I 2) := act_application ..
    exact Nat.lt_trans (act_strict_below_cap F m A _ _ r2 (by omega)) (by omega)
  have bs : σ B = t (s+1) := by unfold B;rw [signature_mul,es,tr s (by omega)]
  have bc : f B (t (s+1)) = t (n+2) := by
    unfold B
    rw [tr s (by omega),tr (n+1) (by omega),act_application,e1]
  have bd : f B (t (n+2)) = t (n+3) := by
    unfold B
    rw [tr (n+1) (by omega),tr (n+2) (by omega),act_application,e2]
  let H := B ⊚ A
  have paid : f M (k+1) < m := r2.trans_le (act_le ..)
  have km : k+1 < m := by
    have sm := tm 1 (by omega)
    by_contra! hh
    have h1 : f R 1 ≤ m := act_le ..
    have bad := r2.trans_le (act_le ..)
    have e : k+1 = m := by omega
    rw [e] at bad
    exact (Nat.not_le_of_lt bad) (le_act F m M m le_rfl)
  obtain ⟨hz,h1,h2,hv,short⟩ := splitFlexible gen kp km a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega))
  have room : f H (f M (k+1)) < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H (k+1) = t (n+2) := h2
  have hone : f H 1 = t s := h1
  let Y := H ⋆ Y₀
  let G := H ⋆ G₀
  let Z := H ⋆ M
  let r' := f H r
  have gs : σ G = r' := by unfold G; rw [signature_mul,gsig]
  have z0 : f Z 0 = f H D := (application_at F m H M hz m0)
  have gr : f Z 0 ≤ f G r' := by
    unfold G r'
    rw [act_application,z0]
    exact act_mono F m H jump
  have live : f G₀ D < m := cross.trans_lt
    ((act_mono F m M (Nat.le_succ k)).trans_lt paid)
  obtain ⟨W,U,hW,us,wd,ud⟩ := separate (wv.trans vr) rd ew hit gsig jump live
  have yr : f Y r' = f Z 0 := by unfold Y;unfold r';rw [act_application,hit,z0]
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H (k+1) := by rw [htwo]; exact inc _ _ (by omega) (by omega)
  have common := alignSplit gen hz kp km wd ud dp m0 cross paid room below (by rw [hone];exact short)
  have top : f Z (f H (k+1)) < m := by unfold Z; rw [act_application]; exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H (k+1) := by rw [htwo];exact inc _ _ (by omega) (by omega)
    exact Nat.lt_trans (act_strict_below_cap F m Z _ _ v top) top
  have start : z 0 = f Z 0 := by unfold z skip;rw [if_pos (by omega : 0 < s),t0]
  have sel (i j : Nat) (lt : i < j) : skip s i < skip s j := by
    unfold skip;split <;> split <;> omega
  have last (i : Nat) (a : i ≤ n) : skip s i ≤ n+1 := by unfold skip;split <;> omega
  have zfour : Four F m n z := by
    intro i j k l ij jk kl ln
    obtain ⟨a,sa,x,y,w⟩ := gt.four (sel _ _ ij) (sel _ _ jk) (sel _ _ kl) ((last _ ln).trans (by omega))
    unfold z
    exact ⟨Z ⋆ a,by rw [signature_mul,sa],by rw [act_application,x],
      by rw [act_application,y],by rw [act_application,w]⟩
  have hd : f H D < m := by
    rw [← z0,←start]
    exact lift _ (last 0 (Nat.zero_le _))
  have liftlt {x y : Nat} (lt : x < y) (le : y ≤ D) : f H x < f H y :=
    act_strict_below_cap F m H _ _ lt (Nat.lt_of_le_of_lt (act_mono F m H le) hd)
  refine ⟨z,f H p,f H b,f H q,f H w,f H v,r',Y,G,H ⋆ W,H ⋆ U,⟨?_,lift _ (last _ (Nat.le_refl _)),
    fun {i j k t} => zfour i j k t⟩,liftlt pb (by omega),liftlt bq (by omega),
    liftlt qw (by omega),liftlt wv (by omega),liftlt vr rd.le,?_,?_,?_,?_,?_,?_,gs,?_,?_,?_,?_,?_⟩
  · intro i j ij jl
    exact act_strict_below_cap F m Z _ _ (inc _ _ (sel _ _ ij) (by have := last _ jl;omega))
      (lift _ (last _ jl))
  · rw [start,z0]
    exact liftlt rd le_rfl
  · unfold Y; rw [signature_mul,ysig]
  · unfold Y; rw [act_application,e0]
  · unfold Y; rw [act_application,eb]
  · unfold Y; rw [act_application,eq]
  · unfold Y r'; rw [act_application,ew]
  · rw [start];exact gr
  · rw [start];exact yr
  · unfold G Y r'
    rw [← (F m).mul_distrib,act_application]
    exact congruent_transport F m hW H
  · rw [start,z0,signature_mul]
    exact act_mono F m H us
  · intro i lowI
    obtain ⟨first,second,lt⟩ := common (t i)
      (by rw [hone]; exact inc _ _ lowI (by omega))
    unfold z skip
    rw [if_pos lowI,if_neg (Nat.lt_irrefl s)]
    exact ⟨first,second,lt⟩

open Two.Small Q5Bounds.FiniteTable.LowProducts

def SplitPaid (F : BinaryFamily) (m : Nat) : Prop :=
  ∀ {n s : Nat}, n ≤ gridLimit → 2 ≤ s → s < n → DiagramS F m n s

theorem paySplit {Y G M R p b q w v r D : Nat}
    (hm : PeriodAtLeast32 (F m))
    (ysig : σ Y = p) (pb : p < b) (bq : b < q) (qw : q < w)
    (wv : w < v) (vr : v < r)
    (e0 : f Y p = b) (eb : f Y b = q) (eq : f Y q = v) (ew : f Y w = r)
    (gsig : σ G = r) (jump : D ≤ f G r) (hit : f Y r ≤ D)
    (m0 : f M 0 = D) (cross : f G D ≤ f M 1)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : f M 2 < f R 2)
    (rcap : f R (f 9 3) < m) : SplitPaid F m := by
  have l := liftRows hm
  have paid := r2.trans_le (act_le F m R 2)
  have dc : D < m := by rw [←m0]; exact (act_mono F m M (Nat.zero_le 2)).trans_lt paid
  have ry : r < f Y r := by
    have z := act_strict_below_cap F m Y w r (wv.trans vr) (hit.trans_lt dc)
    rwa [ew] at z
  have rd := ry.trans_le hit
  obtain ⟨J,jsig,correct,fix⟩ := raiseWindow ry hit dc (by omega)
  have n9 := l.large
  have large : 4 < f R 2 := by
    have qd := ry.trans_le hit
    have dd := act_mono F m M (Nat.zero_le 2)
    omega
  intro n s hn lo hi
  obtain ⟨u,g,hu⟩ := getSeed hm hn
  exact gridSplit (M:=M) (k:=1) (C:=1) l.j0 lo hi (jsig.trans ysig) pb bq qw wv vr rd
    ((fix p (by omega) (by omega)).trans e0)
    ((fix b (by omega) (by omega)).trans eb)
    ((fix q (by omega) (by omega)).trans eq)
    ((fix w (by omega) (by omega)).trans ew)
    gsig jump correct (by omega) (by decide) m0 cross r0 r1 r2 l.j0 l.j1
    (l.j2.trans_lt large) g ((act_mono F m R hu).trans_lt rcap)

#print axioms gridSplit
#print axioms paySplit
end Q5Bounds.Q5.Lower.Third
