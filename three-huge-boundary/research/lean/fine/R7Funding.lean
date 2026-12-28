import R7Relay
import Two.Endpoint

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Q5Bounds.Q5.Lower.Third
open FiniteTable Two Two.Small Q5Bounds.FiniteTable.JWindow
variable {F : BinaryFamily} {m n s : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul
local infixl:65 " ⊚ " => (F m).comp

theorem scaleR7 (h : 17 ≤ m) (live : f 6 (f 3 7) < m)
    {u : Nat → Nat} (g : GridSeed F m (n+4) u)
    (small : u (n+4) ≤ f 9 3) (lo : 2 ≤ s) (hi : s < n) : Diagram3 F m n s := by
  obtain ⟨R,r0,r1,r2,rv⟩ := relayR7 h live
  obtain ⟨hm,under,_⟩ := r7gate h live
  have l := liftRows hm
  have d := higherData F m hm
  have u9 : f 9 3 < f 1 4 := (upperWindowData F m hm).nu_eight.trans d.eight_lt_upper
  have big : 4 < f R 2 := Nat.lt_trans (Nat.lt_of_lt_of_le
    (by decide : 4 < 9) l.lower) (l.mu_lt.trans (d.five_lt_six.trans (d.six_lt_seven.trans
      (d.seven_lt_eight.trans (d.eight_lt_upper.trans (under.trans r2))))))
  have cap := Nat.lt_of_le_of_lt (act_mono F m R small) rv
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

theorem fundedR7 (h : 17 ≤ m) (live : f 6 (f 3 7) < m) (hn : n ≤ gridLimit)
    (lo : 2 ≤ s) (hi : s < n) : Diagram3 F m n s := by
  have hm := (r7gate h live).1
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
  exact scaleR7 h live (gg.trim fit) ((gg.mono fit le_rfl).trans hy.le) lo hi


def r7word (m : Nat) : Nat := (tables m).mul 6 ((tables m).mul 3 128)

theorem r7test (d m : Nat) (h : d ≤ m) :
    d ≤ act tables m 6 (act tables m 3 7) ↔ r7word d = 0 := by
  have eq : signature m (r7word m) = act tables m 6 (act tables m 3 7) := by
    unfold r7word
    rw [signature_mul]
    rfl
  rw [← eq, le_signature _ _ _ h]
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  unfold r7word
  rw [p,← (tables d).mul_mod_right 6 ((tables m).mul 3 128),p]

theorem r7first {m : Nat} (h : act tables m 6 (act tables m 3 7) < m) :
    IsLeast {i | r7word i ≠ 0} (act tables m 6 (act tables m 3 7)+1) := by
  refine ⟨fun he => Nat.not_succ_le_self _ ((r7test _ m h).mpr he), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge fun v => hi ((r7test i m (v.trans h.le)).mp v)

theorem r7funding {d : Nat} (hit : r7word d ≠ 0) : Two.Funded d := by
  have g : act tables (d+17) 6 (act tables (d+17) 3 7) < d :=
    lt_of_not_ge fun h => hit ((r7test d (d+17) (by omega)).mp h)
  have h : 17 ≤ d+17 := by omega
  have t := act_mono tables (d+17) 3 (by decide : 6 ≤ 7)
  rw [(sixThroughThree h).1] at t
  have s := le_act tables (d+17) 6 _ (act_le tables (d+17) 3 7)
  have k : 17 ≤ act tables (d+17) 1 8 := by
    apply (le_act_iff tables (d+17) 1 8 17 h).2
    exact (A17.correct (tables 17) A17.verified 1 (by decide) (by decide) 256).trans (by decide +kernel)
  have hd := k.trans (t.trans (s.trans g.le))
  have l : act tables d 6 (act tables d 3 7) < d :=
    lt_of_not_ge fun v => hit ((r7test d d le_rfl).mp v)
  intro n s hn lo hi
  exact fundedR7 hd l hn lo hi

#print axioms r7funding
end Q5Bounds.Q5.Lower.Third
