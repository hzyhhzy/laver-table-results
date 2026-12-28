import ThirdDual

/-! A single order pays for every six-edge diagram through gridLimit. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem grid3 {u t : Nat → Nat} {s n R : Nat} (hm : PeriodAtLeast32 (F m)) (lo : 2 ≤ s) (hi : s < n)
    (r0 : f R 0 = 1) (r1 : f R 1 = 2) (r2 : (pivot F m) < f R 2)
    (t0 : t 0 = 0) (tr : ∀ i, i ≤ n+3 → t (i+1) = f R (u i))
    (inc : ∀ i j, i < j → j ≤ n+4 → t i < t j)
    (cap : t (n+4) < m) (four : Four F m (n+1) t)
    (orbit : Four F m (n+3) u)
    (interp : ∃ I, f I 0 = u (s-1) ∧ f I 1 = u s ∧ f I 2 < u (s+1)) :
    ∃ (z : Nat → Nat) (v q w τ l ρ r Y G : Nat),
      (∀ i j, i < j → j ≤ n → z i < z j) ∧ z n < m ∧ Four F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < l ∧ l < ρ ∧ ρ < r ∧ r < z 0 ∧
      σ Y = 0 ∧ f Y 0 = q ∧ f Y v = w ∧ f Y q = τ ∧ f Y w = l ∧ f Y τ = ρ ∧ f Y l = r ∧
      σ G = r ∧ f G r = z 0 ∧ f Y r = z 0 ∧
      ∀ i, i < s → f (G ⋆ Y) (z i) = f G (z i) ∧
        f (G ⋆ G) (z i) = f G (z i) ∧ f G (z i) < z s := by
  have h := concrete hm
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
  have a2 : f A 2 = t (s+1) := by
    have w := act_application F m R I 1
    rw [r1,i1,←tr s (by omega)] at w
    exact w
  have ac : f A (pivot F m) < t (n+2) := by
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
  have g := splitInterpolation a0 a1 a2 (tm _ (by omega))
    (inc _ _ (by omega) (by omega)) ac bs bc bd (tm _ (by omega)) h.j1
  obtain ⟨hz,h1,h2,hv,short⟩ := g
  have room : f H (pivot F m) < m := Nat.lt_trans hv (tm _ (by omega))
  have htwo : f H 2 = t (n+2) := h2
  have hone : f H 1 = t s := h1
  let Y := H ⋆ 7
  let G := Y ⋆ (Y ⋆ (Y ⋆ (H ⋆ 14)))
  let L := (14 ⋆ 14) - 1
  let Z := Y ⊚ (Y ⊚ (Y ⊚ (H ⋆ L)))
  let r := f Y (f Y (f Y (f H 1)))
  let z (i : Nat) := f Z (t (skip s i))
  have below : t (s+1) < f H 2 := by rw [htwo];exact inc _ _ (by omega) (by omega)
  have core := dual3 hm H (t (s+1)) hz room below (by rw [hone];exact short)
  obtain ⟨gs,gr,yr,endpt,common⟩ := core
  have top : f Z (f H 2) < m := by rw [show f Z (f H 2) = f H (pivot F m) from endpt];exact room
  have lift (i : Nat) (l : i ≤ n+1) : f Z (t i) < m := by
    have v : t i < f H 2 := by rw [htwo];exact inc _ _ (by omega) (by omega)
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
  have cy : f Y r = f Z 0 := yr
  have full : f Y r < m := by
    rw [cy,←start]
    exact lift _ (last 0 (Nat.zero_le _))
  have h3 : f H 3 < m := by
    have hlow := (liftRows hm).lower
    have low : f 7 2 ≤ pivot F m :=
      (le_act F m 7 _ (act_le ..)).trans ((le_act F m 7 _ (act_le ..)).trans
        (le_act F m 7 _ (act_le ..)))
    exact Nat.lt_of_le_of_lt (act_mono F m H (by omega : 3 ≤ pivot F m)) room
  have sy : σ Y = 0 := by
    unfold Y
    rw [signature_mul,signature_from_nine m 7 0 h.m17 (by decide) (by decide),hz]
  have y0 : f Y 0 = f H 3 := by
    have zt := act_application F m H 7 0
    rw [hz,act_from_low F m 7 0 8 3 h.m17 (v7_1 (F 9)) (by decide) (by decide)] at zt
    exact zt
  have lo' : f H 1 < f Y 0 := by rw [y0]; exact act_strict_below_cap F m H 1 3 (by decide) h3
  have pos : 0 < f H 1 := by rw [hone,←t0]; exact inc _ _ (by omega) (by omega)
  obtain ⟨a1,a2',a3,a4,a5,a6⟩ := interleave pos lo' full
  refine ⟨z,f H 1,f Y 0,f Y (f H 1),f Y (f Y 0),f Y (f Y (f H 1)),
    f Y (f Y (f Y 0)),r,Y,G,?_,lift _ (last _ (Nat.le_refl _)),zfour,pos,lo',a1,a2',a3,
    a4,a5,?_,sy,rfl,rfl,rfl,rfl,rfl,rfl,gs,?_,?_,?_⟩
  · intro i j ij jl
    exact act_strict_below_cap F m Z _ _ (inc _ _ (sel _ _ ij) (by have := last _ jl;omega))
      (lift _ (last _ jl))
  · rw [start,←cy]
    exact a6
  · rw [start];exact gr
  · rw [start];exact yr
  · intro i lowI
    obtain ⟨first,second,_,lt,_⟩ := common (t i)
      (by rw [hone]; exact inc _ _ lowI (by omega))
    unfold z skip
    rw [if_pos lowI,if_neg (Nat.lt_irrefl s)]
    exact ⟨first,second,lt⟩

def Diagram3 (F : BinaryFamily) (m n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (v q w τ l ρ r Y G : Nat), Grid F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < l ∧ l < ρ ∧ ρ < r ∧ r < z 0 ∧
      signature m Y = 0 ∧ act F m Y 0 = q ∧ act F m Y v = w ∧ act F m Y q = τ ∧ act F m Y w = l ∧
      act F m Y τ = ρ ∧ act F m Y l = r ∧
      signature m G = r ∧ act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s

variable {n s : Nat}

theorem scale3 (h : 9 ≤ m) (live : cut F m < m)
    {u : Nat → Nat} (g : GridSeed F m (n+4) u)
    (small : u (n+4) ≤ f 9 3) (lo : 2 ≤ s) (hi : s < n) : Diagram3 F m n s := by
  obtain ⟨R,r0,r1,r2,rv⟩ := relay h live
  obtain ⟨hm,under,_⟩ := gate h live
  have l := liftRows hm
  have d := higherData F m hm
  have u9 : f 9 3 < f 1 4 := (upperWindowData F m hm).nu_eight.trans d.eight_lt_upper
  have big : 4 < f R 2 := Nat.lt_trans (Nat.lt_of_lt_of_le
    (by decide : 4 < 9) l.lower) (l.mu_lt.trans (d.five_lt_six.trans (d.six_lt_seven.trans
      (d.seven_lt_eight.trans (d.eight_lt_upper.trans (under.trans r2))))))
  have cap := Nat.lt_of_le_of_lt (act_mono F m R (small.trans (u9.trans under).le)) rv
  have t := g.prepend (by omega) R r0 r1 big cap l.j0 l.j1 l.j2
  have inp := g.interp (j := s-1) (k := s) (by omega) (by omega)
  let a := fun i => if i = 0 then 0 else f R (u (i-1))
  have move : ∀ i, i ≤ n+3 → a (i+1) = f R (u i) := by intro i _; simp [a]
  have L : Four F m (n+1) a :=
    fun _ _ _ _ i j k h => t.four i j k (by omega)
  have U : Four F m (n+3) u :=
    fun _ _ _ _ i j k h => g.four i j k (by omega)
  obtain ⟨z,v,q,w,τ,b,ρ,r,Y,G,inc,cap,orbit,rest⟩ := grid3 hm lo hi
    r0 r1 r2 (show a 0 = 0 from rfl) move
    (fun _ _ i j => t.strict i j) t.cap L U inp
  exact ⟨z,v,q,w,τ,b,ρ,r,Y,G,⟨fun {i j} => inc i j, cap, fun {i j k l} => orbit i j k l⟩, rest⟩

open private Q5Bounds.Q5.Lower.pay from Q5Bounds.Q5.Lower.Epsilon

theorem funded3 (h : 9 ≤ m) (live : cut F m < m) (hn : n ≤ gridLimit)
    (lo : 2 ≤ s) (hi : s < n) : Diagram3 F m n s := by
  have hm := (gate h live).1
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have paid := Q5Bounds.Q5.Lower.pay g small
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by decide : 2 < 515) (by decide)
  have liv := cap.trans ((g.mono (by decide) le_rfl).trans hx.le)
  obtain ⟨y,gg,hy⟩ := liftLowLine hm line liv
  have gap : x 509 + 4 ≤ x 515 := by
    have h₁ := g.strict (by decide : 509 < 510) (by decide)
    have h₂ := g.strict (by decide : 510 < 511) (by decide)
    have h₃ := g.strict (by decide : 511 < 512) (by decide)
    have h₄ := g.strict (by decide : 512 < 515) (by decide)
    omega
  have fit : n+4 ≤ t :=
    (Nat.add_le_add_right (hn.trans paid) 4).trans (gap.trans room.le)
  exact scale3 h live (gg.trim fit) ((gg.mono fit le_rfl).trans hy.le) lo hi


/-- A graph window with a free coordinate u. Neither a preimage of u nor
    a preimage of that preimage is required. -/
def DiagramU (F : BinaryFamily) (m n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (p b q u v r Y G : Nat), Grid F m n z ∧
      p < b ∧ b < q ∧ q < u ∧ u < v ∧ v < r ∧ r < z 0 ∧
      signature m Y = p ∧ act F m Y p = b ∧ act F m Y b = q ∧
      act F m Y q = v ∧ act F m Y u = r ∧
      signature m G = r ∧ act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s

theorem weaken3 {n s : Nat} (h : Diagram3 F m n s) : DiagramU F m n s := by
  obtain ⟨z,l,b,w,q,u,v,r,J,G,g,pl,lb,bw,wq,qu,uv,vr,rz,crit,b0,_,b1,_,rest⟩ := h
  exact ⟨z,0,b,q,u,v,r,J,G,g,pl.trans lb,bw.trans wq,qu,uv,vr,rz,crit,b0,b1,rest⟩

/-- Independent comparison and return rows. -/
def DiagramS (F₁ : BinaryFamily) (m₁ n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (p b q u v r Y G W U : Nat), Grid F₁ m₁ n z ∧
      p < b ∧ b < q ∧ q < u ∧ u < v ∧ v < r ∧ r < z 0 ∧
      signature m₁ Y = p ∧ act F₁ m₁ Y p = b ∧ act F₁ m₁ Y b = q ∧
      act F₁ m₁ Y q = v ∧ act F₁ m₁ Y u = r ∧
      signature m₁ G = r ∧ z 0 ≤ act F₁ m₁ G r ∧ act F₁ m₁ Y r = z 0 ∧
      congruent m₁ (act F₁ m₁ ((F₁ m₁).mul G Y) r) ((F₁ m₁).mul G Y) W ∧ z 0 ≤ signature m₁ U ∧
      ∀ i, i < s → act F₁ m₁ W (z i) = act F₁ m₁ G (z i) ∧
        act F₁ m₁ U (z i) = act F₁ m₁ G (z i) ∧ act F₁ m₁ G (z i) < z s

theorem weakenU {n s : Nat} (h : DiagramU F m n s) : DiagramS F m n s := by
  obtain ⟨z,p,b,q,u,v,r,J,G,g,pb,bq,qu,uv,vr,rz,crit,first0,first,step,second,gsig,jump,rd,agree⟩ := h
  exact ⟨z,p,b,q,u,v,r,J,G,G ⋆ J,G ⋆ G,g,pb,bq,qu,uv,vr,rz,crit,first0,first,step,second,
     gsig,jump.ge,rd,congruent_refl ..,by rw [signature_mul,gsig,jump],agree⟩

#print axioms funded3
end Q5Bounds.Q5.Lower.Third
