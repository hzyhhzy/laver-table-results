import Two.SmallProject
import Two.SmallSeed
import Two.SmallRelay

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Q5Bounds.Q5.Lower.Two.Small
open Q5Bounds.FiniteTable
variable {F : BinaryFamily} {m cut n s : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

variable (p : Core F m cut)

theorem splitLow {A B a b c d ν : Nat}
    (a0 : f A 0 = 0) (a1 : f A 1 = a) (a2 : f A p.a = b)
    (sm : b < m) (ab : a < b) (ac : f A ν < c) (bs : σ B = b) (bc : f B b = c)
    (bd : f B c = d) (dm : d < m)  :
    let H := B ⊚ A
    f H 0 = 0 ∧ f H 1 = a ∧ f H p.a = c ∧ f H ν < d ∧
    ∀ x, x < a → f (H ⋆ p.g) x < b := by
  intro H
  have g := act_strict_below_cap F m B _ _ ac (by omega)
  have j : f (A ⋆ p.g) a = b := by rw [←a1,act_application,p.g1,a2]
  unfold H
  simp only [act_composition,a0,a1,a2,bc,(F m).comp_mul]
  refine ⟨fixes_below_signature F m B _ (by omega),fixes_below_signature F m B _ (by omega),
    trivial,by omega,?_⟩
  intro x hx
  have u := act_strict_below_cap F m (A ⋆ p.g) _ _ hx (by omega)
  have eq := act_application F m B (A ⋆ p.g) x
  rw [fixes_below_signature F m B x (by omega),
    fixes_below_signature F m B _ (by omega : f (A ⋆ p.g) x < σ B)] at eq
  omega

theorem windowLow (H : Nat) (hz : f H 0 = 0) (live : f H p.ν < m) :
    let Y := H ⋆ p.K
    let v := f H 1
    let q := f H p.a
    let w := f H p.b
    let τ := f H p.ξ
    let r := f Y (f Y v)
    0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < f Y τ ∧
    f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = r ∧ σ Y = 0 := by
  intro Y v q w τ r
  obtain ⟨xt,tu,uc⟩ := p.bounds
  have cm := p.lastν
  have ab := p.ad.trans p.db
  have bx := p.bx
  have lo := p.lo
  have inc (i j : Nat) (ij : i < j) (cap : j ≤ p.ν) :=
    act_strict_below_cap F m H i j ij ((act_mono F m H cap).trans_lt live)
  have y0 : f Y 0 = q := application_at F m _ _ hz p.k0
  have t : f Y v = w := by unfold Y v;rw [act_application,p.k1]
  have t2 : f Y q = τ := by unfold Y q;rw [act_application,p.ka]
  have t3 : f Y w = r := by unfold r;rw [t]
  have eq : r = f H (mid p) := by rw [←t3];exact act_application ..
  have yτ : f Y τ = f H (upper p) := act_application ..
  have pos := inc 0 1 (by decide) (by omega)
  rw [hz] at pos
  refine ⟨pos,inc 1 p.a (by omega) (by omega),inc _ _ ab (by omega),
    inc _ _ bx (by omega),?_,?_,y0,t,t2,t3,?_⟩
  · rw [eq]; exact inc _ _ xt (by omega)
  · rw [eq,yτ];exact inc _ _ tu (by omega)
  · unfold Y;rw [signature_mul,p.ks,hz]

theorem gridLow {u t : Nat → Nat} {R : Nat} (lo : 2 ≤ s) (hi : s < n)
    (r0 : f R 0 = 1) (r1 : f R 1 = p.a) (r2 : p.ν < f R 2)
    (t0 : t 0 = 0) (tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i))
    (inc : ∀ i j, i < j → j ≤ n+4 → t i < t j)
    (cap : t (n+4) < m) (four : Four F m (n+1) t)
    (orbit : Four F m (n+3) u)
    (interp : ∃ I, f I 0 = u (s-1) ∧ f I 1 = u s ∧ f I 2 < u (s+1)) :
    ∃ (z : Nat → Nat) (v q w τ r Y G : Nat),
      (∀ i j, i < j → j ≤ n → z i < z j) ∧ z n < t (n+4) ∧ Four F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      σ Y = 0 ∧ f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = r ∧
      σ G = r ∧ f G r = z 0 ∧ f Y r = z 0 ∧
      ∀ i, i < s → f (G ⋆ Y) (z i) = f G (z i) ∧
        f (G ⋆ G) (z i) = f G (z i) ∧ f G (z i) < z s := by
  obtain ⟨I,i0,i1,i2⟩ := interp
  obtain ⟨e,es,e1,e2,_⟩ := orbit s (n+1) (n+2) (n+3) (by omega)
    (by omega) (by omega) (by omega)
  have tm (i : Nat) (d : i ≤ n+4) : t i < m := by
    rcases Nat.eq_or_lt_of_le d with eq|lt
    · rwa [eq]
    · exact Nat.lt_trans (inc i _ lt (Nat.le_refl _)) cap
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
  have a2 : f A p.a = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A p.ν < t (n+2) := by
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
  have g := splitLow p a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega))
  obtain ⟨hz,h1,h2,hv,short⟩ := g
  have room : f H p.ν < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H p.a = t (n+2) := h2
  have hone : f H 1 = t s := h1
  obtain ⟨V,L,k,h⟩ := p.relays
  let Y := H ⋆ p.K
  let G := Y ⋆ (Y ⋆ (H ⋆ V))
  let Z := (H ⋆ p.X) ⊚ (H ⋆ L)
  let r := f Y (f Y (f H 1))
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H p.a := by rw [htwo];exact inc _ _ (by omega) (by omega)
  have core := dual p h H (t (s+1)) hz room below (by rw [hone];exact short)
  obtain ⟨gs,gr,yr,endpt,common⟩ := core
  have top : f Z (f H p.a) < m := by rw [show f Z (f H p.a) = f H p.ν from endpt];exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H p.a := by rw [htwo];exact inc _ _ (by omega) (by omega)
    exact Nat.lt_trans (act_strict_below_cap F m Z _ _ v top) top
  have start : z 0 = f Z 0 := by unfold z skip;rw [if_pos (by omega : 0 < s),t0]
  have sel (i j : Nat) (lt : i < j) : skip s i < skip s j := by
    unfold skip;split <;> split <;> omega
  have last (i : Nat) (a : i ≤ n) : skip s i ≤ n+1 := by unfold skip;split <;> omega
  have zfour : Four F m n z := by
    intro i j k l ij jk kl ln
    obtain ⟨a,sa,x,y,w⟩ := four _ _ _ _ (sel _ _ ij) (sel _ _ jk) (sel _ _ kl) (last _ ln)
    unfold z
    exact ⟨Z ⋆ a,by rw [signature_mul,sa],by rw [act_application,x],
      by rw [act_application,y],by rw [act_application,w]⟩
  obtain ⟨v0,vq,qw,wτ,τr,rL,y0,yv,yq,yw,ys⟩ := windowLow p H hz room
  have ly : f Y (f H p.ξ) < f Y r := act_strict_below_cap F m Y _ _ τr
    (by rw [show f Y r = f Z 0 from yr,←start]; exact lift _ (last 0 (Nat.zero_le _)))
  have topn : z n < t (n+4) := by
    have le := last n (Nat.le_refl _)
    have i : t (skip s n) < f H p.a := by
      rw [htwo]; exact inc _ _ (by omega) (by omega)
    have i' : f Z (f H p.a) < t (n+3) := by
      rw [show f Z (f H p.a) = f H p.ν from endpt]; exact hv
    exact (act_strict_below_cap F m Z _ _ i top).trans
      (i'.trans (inc _ _ (by omega) (by omega)))
  refine ⟨z,_,_,_,_,r,Y,G,?_,topn,zfour,v0,vq,qw,wτ,τr,
    ?_,ys,y0,yv,yq,yw,gs,?_,?_,?_⟩
  · intro i j ij jl
    exact act_strict_below_cap F m Z _ _ (inc _ _ (sel _ _ ij) (by have := last _ jl;omega))
      (lift _ (last _ jl))
  · rw [start,←show f Y r = f Z 0 from yr]
    exact Nat.lt_trans rL ly
  · rw [start];exact gr
  · rw [start];exact yr
  · intro i lowI
    obtain ⟨first,second,_,lt,_⟩ := common (t i)
      (by rw [hone]; exact inc _ _ lowI (by omega))
    unfold z skip
    rw [if_pos lowI,if_neg (Nat.lt_irrefl s)]
    exact ⟨first,second,lt⟩




def roof := f p.R (last p)

theorem Core.roofLt : roof p < cut :=
  (act_mono F m p.R p.lastν.le).trans_lt p.rn

theorem Core.projectAt {c : Nat} (cm : c ≤ m) (lc : roof p ≤ c)
    (hn : n ≤ bill (2^budget (p.ξ+1))) (lo : 2 ≤ s) (hi : s < n) : Diagram F c n s := by
  obtain ⟨u,g,sm⟩ := p.seedAt hn
  have z := p.lastν
  have l := p.live
  have b := p.bx.trans p.xn
  have gap : f p.g (f p.R 1) < f p.R 2 := by rw [p.r1,p.ga];exact b.trans p.r2
  have live := (act_mono F m p.R (sm.trans z).le).trans_lt (p.rn.trans p.cm)
  have t := (g.pushGrid p.R p.g p.r0 p.g0 (p.g1.trans p.r1.symm) gap live).restrict
    (Nat.le_succ (n+4))
  have inp := g.interp (j := s-1) (k := s) (by omega) (by omega)
  let y := fun i => if i = 0 then 0 else f p.R (u (i-1))
  have move : ∀ i, i ≤ n+3 → y (i+1) = f p.R (u i) := by intro i _; simp [y]
  have L : Four F m (n+1) y :=
    fun _ _ _ _ i j k h => t.four i j k (by omega)
  have U : Four F m (n+3) u :=
    fun _ _ _ _ i j k h => g.four i j k (by omega)
  obtain ⟨z,v,q,w,τ,r,Y,G,inc,cap,orbit,rest⟩ := gridLow p lo hi p.r0 p.r1 p.r2
    (show y 0 = 0 from rfl) move (fun _ _ i j => t.strict i j) t.cap L U inp
  have liveR := p.roofLt.trans p.cm
  have low : y (n+4) < roof p := by
    rw [move (n+3) (by omega)]
    exact act_strict_below_cap F m p.R _ _
      ((g.mono (by omega : n+3 ≤ n+4) le_rfl).trans_lt sm) liveR
  exact downWindow cm hi z v q w τ r Y G ((cap.trans low).trans_le lc)
    ⟨fun {i j} => inc i j, cap.trans (low.trans liveR), fun {i j k l} => orbit i j k l⟩ rest

theorem Core.project {c : Nat} (cm : c ≤ m) (lc : roof p ≤ c)
    (hn : n ≤ gridLimit) (lo : 2 ≤ s) (hi : s < n) : Diagram F c n s :=
  p.projectAt cm lc (hn.trans p.coversFixed) lo hi

include p in
theorem Core.diagram (hn : n ≤ gridLimit) (lo : 2 ≤ s) (hi : s < n) : Diagram F m n s :=
  p.project le_rfl (p.roofLt.trans p.cm).le hn lo hi

theorem belowBound (h9 : 9 ≤ m) (hb : bound F m < m) :
    ∃ c, c < bound F m ∧ (∀ {n s}, n ≤ gridLimit → 2 ≤ s → s < n → Diagram F c n s) := by
  obtain ⟨p⟩ := makeCore F m h9 hb
  exact ⟨roof p, p.roofLt, fun hn lo hi =>
    p.project (p.roofLt.trans hb).le le_rfl hn lo hi⟩

theorem diagramFromBound (h9 : 9 ≤ m) (hb : bound F m < m) (hn : n ≤ gridLimit)
    (lo : 2 ≤ s) (hi : s < n) : Diagram F m n s := by
  obtain ⟨p⟩ := makeCore F m h9 hb
  exact p.diagram hn lo hi

#print axioms diagramFromBound
end Q5Bounds.Q5.Lower.Two.Small
