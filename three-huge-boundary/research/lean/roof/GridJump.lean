import NSeed
import FiveLimit
import PureFive
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k z : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
local notation "K" => j 4
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

open Q5Bounds.Q5.Lower Q5Bounds.Q5.Lower.Hierarchy
namespace Reserve
variable {N D G t : Nat} {x : Nat → Nat}

theorem diagon (g : GridSeed F m N x) (fit : 4*D+130 ≤ N) :
    fastEpsilon D < x N := by
  let p := fun i : Nat => if i < 2 then i else i+D
  have step {i l : Nat} (h : i < l) : p i < p l := by unfold p; split <;> split <;> omega
  let n := idx (D+2)
  have lim : p n ≤ N := by simp only [p,n,idx]; split <;> omega
  have seed : GridSeed F m n (fun i => x (p i)) := by
    refine ⟨g.toGrid.select p (fun h _ => step h) lim, g.zero, ?_, ?_⟩
    · exact fun _ => g.one (by omega)
    intro i l ij jn
    obtain ⟨I,hI,hJ,hK⟩ := g.interp (step ij) ((step jn).trans_le lim)
    have hle : p (l+1) ≤ p n := by
      rcases Nat.eq_or_lt_of_le jn with eq|lt
      · exact (congrArg p eq).le
      exact (step lt).le
    exact ⟨I,hI,hJ,hK.trans_le (g.mono (step (Nat.lt_succ_self l)) (hle.trans lim))⟩
  have low : D < coords (fun i => x (p i)) 0 := by
    have h : p 124 ≤ N := (step (by change 124 < n; unfold n idx; omega)).le.trans lim
    exact (show D < p 124 by simp [p]).trans_le (g.index_le h)
  rw [← level_eq]
  exact (level_lt seed (i:=D) (by exact le_rfl) low).trans_le (g.mono lim le_rfl)

theorem length_gap (g : GridSeed F m 65535 x) (hD : D ≤ x 65520) :
    4*D+130 ≤ x 65531 := by
  have space : D + 9 ≤ x 65529 := by
    suffices ∀ i, i ≤ 9 → D + i ≤ x (65520+i) from this 9 le_rfl
    intro i hi
    induction i with
    | zero => exact hD
    | succ i ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega))
        (g.strict (Nat.lt_succ_self _) (by omega))
  have power : 4*D+130 ≤ 2^(D+9) := by
    rw [Nat.pow_add]
    have : D < 2^D := Nat.lt_two_pow_self
    rw [show (2:Nat)^9 = 512 by decide]
    omega
  exact power.trans ((Nat.pow_le_pow_right (by decide) space).trans
    (g.gap (i:=65528) (by decide) (by decide)))

theorem grow (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ σ G)
    (live : f G (theta F m 7) < m) (g : GridSeed F m N x)
    (hx : x N ≤ f G (theta F m 6)) (h : 2 < t) (room : t+1 ≤ N) :
    ∃ v y, x t < v ∧ GridSeed F m v y ∧ y v < f G (theta F m 7) := by
  obtain ⟨u,z,line,size,hz⟩ := g.lowLine h room
  have lim := hz.trans ((g.mono room le_rfl).trans hx)
  obtain ⟨E,e0,e1,e6⟩ := lineTransport hm
  have fix (i : Nat) (lo : i < 3) := fixes_below_signature F m G i (lo.trans_le sig)
  let U := G ⋆ E
  have u0 : f U 0 = 2 := (application_at F m G E (fix 0 (by decide)) e0).trans (fix 2 (by decide))
  have u1 : f U 1 = f G (theta F m 6) := application_at F m G E (fix 1 (by decide)) e1
  have u6 : f U (f G (theta F m 6)) < f G (theta F m 7) := by
    unfold U
    rw [act_application]
    exact act_strict_below_cap F m G _ _ e6 live
  have le := (act_mono F m U lim).trans_lt u6
  have up := line.map U (le.trans live)
  rw [u0,u1] at up
  have a := higherData F m hm
  have lo := (a.mu_lt_five.trans a.five_lt_six).trans_le (le_act F m G _ (act_le ..))
  obtain ⟨y,gy,hy⟩ := gridOfLine hm up lo
  exact ⟨u,y,size,gy,hy.trans le⟩

theorem jump (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ σ G)
    (live : f G (theta F m 7) < m) (hD : D ≤ f G 65520) :
    fastEpsilon D < f G (theta F m 7) := by
  obtain ⟨x,g,hx,_⟩ := before_six hm
  have h := higherData F m hm
  have h6 : x 65535 < theta F m 7 := hx.trans h.six_lt_seven
  have fix (i : Nat) (lo : i < 3) := fixes_below_signature F m G i (lo.trans_le sig)
  have gg := g.image G (fix 0 (by decide)) (fix 1 (by decide))
    ((act_mono F m G h6.le).trans_lt live)
  have price := length_gap gg (hD.trans (act_mono F m G (g.index_le (by decide))))
  obtain ⟨v,y,sz,gy,hy⟩ := grow hm sig live gg (act_mono F m G hx.le)
    (t:=65531) (by decide) (by decide)
  exact (diagon gy (price.trans sz.le)).trans hy

theorem jumpK (hm : PeriodAtLeast32 (F m)) (sig : 3 ≤ σ G)
    (live : f G K < m) (hD : D ≤ f G 65520) :
    fastEpsilon D < f G K := by
  have h := higherData F m hm
  have h7 : theta F m 7 < K := h.seven_lt_eight.trans h.eight_lt_upper
  have high := act_strict_below_cap F m G _ _ h7 live
  exact (jump hm sig (high.trans live) hD).trans high
#print axioms jumpK

end Reserve
end Q5Bounds.FiniteTable.JWindow
