import Rich.H4
import Q5Bounds.Q5.Lower.AtlasDyadic

/-! Compatibility with every ordinary table entry, before assigning points. -/
noncomputable section
set_option autoImplicit false
namespace ThreeHuge.Falling
universe u
variable {X : Type u} (S : Falling X) (g : X)
open private ThreeHuge.Falling.row_before ThreeHuge.Falling.shift from ThreeHuge.Finite

theorem orbitMod {n : Nat} (hn : S.orbit g n = S.e) (i : Nat) :
    S.orbit g (i % n) = S.orbit g i := by
  have add (r : Nat) : S.orbit g (n+r) = S.orbit g r := by
    induction r with
    | zero => simpa using hn
    | succ r ih => rw [← Nat.add_assoc,orbit,orbit,ih]
  have mul (t i : Nat) : S.orbit g (i+n*t) = S.orbit g i := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ n,add,ih]
  exact (mul (i/n) (i%n)).symm.trans (congrArg _ (Nat.mod_add_div i n))

def OrderAt (m : Nat) : Prop :=
  ∀ i, S.orbit g i = S.e ↔ i % (2^m) = 0

theorem orderAt : ∃ m, S.OrderAt g m := by
  obtain ⟨l,h,e,min⟩ := S.returns g
  obtain ⟨m,rfl⟩ := S.length_pow g h e min
  refine ⟨m,fun i => ?_⟩
  rw [← S.orbitMod g e i]
  exact ⟨fun q => Classical.byContradiction fun z => min _ (Nat.pos_of_ne_zero z) (Nat.mod_lt i h) q,
    fun q => by rw [q,orbit_zero]⟩

variable {S g} {m : Nat}
theorem OrderAt.endpt (h : S.OrderAt g m) : S.orbit g (2^m) = S.e :=
  (h _).mpr (Nat.mod_self _)

theorem OrderAt.mul (h : S.OrderAt g m) (a b : Nat) :
    S.mul (S.orbit g a) (S.orbit g b) = S.orbit g ((Q5Bounds.tables m).mul a b) := by
  let T := Q5Bounds.tables m
  have aux : ∀ k i, 2^m-i = k → i < 2^m → ∀ j,
      S.mul (S.orbit g i) (S.orbit g j) = S.orbit g (T.mul i j) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k lower =>
      intro i hi l j
      induction j with
      | zero => rw [orbit_zero,S.zero,T.mul_zero,orbit_zero]
      | succ j ih =>
        rw [orbit,S.ld,ih,T.row_recurrence,← orbit]
        rcases T.row_grows i j l with e|e
        · rw [e,orbit_zero,S.unit,T.zero_mul,S.orbitMod g h.endpt]
        · have v := T.mul_lt i j
          exact lower _ (show 2^m - T.mul i j < k from by omega) (T.mul i j) rfl v (i+1)
  rw [← S.orbitMod g h.endpt a,← (Q5Bounds.tables m).mul_mod_left a b]
  exact aux _ _ rfl (Nat.mod_lt _ (Nat.two_pow_pos _)) b

/-- A terminal block of size 2^j supplies a row that kills 2^j but
does not kill 2^i. This precludes accidental equality of critical points. -/
theorem OrderAt.separate (h : S.OrderAt g m) {i j : Nat} (ij : i < j) (jm : j ≤ m) :
    ∃ a, S.mul (S.orbit g a) (S.orbit g (2^j)) = S.e ∧
      S.mul (S.orbit g a) (S.orbit g (2^i)) ≠ S.e := by
  cases j with
  | zero => omega
  | succ j =>
    let r := 2^m-2^(j+1)
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) jm
    have eq : r + 2^(j+1) = 2^m := Nat.sub_add_cancel le
    have f : 2^j ∣ r := Nat.dvd_sub (Nat.pow_dvd_pow _ (by omega : j ≤ m))
      (Nat.pow_dvd_pow _ (by omega : j ≤ j+1))
    have e := S.row_before g f (show S.orbit g (r + 2^(j+1)) = S.e by rw [eq,h.endpt])
    have ip : 0 < 2^i := Nat.two_pow_pos _
    have l : 2^i < 2^(j+1) := Nat.pow_lt_pow_right (by decide) ij
    refine ⟨r,?_,?_⟩
    · rw [e,Nat.mod_self,ThreeHuge.Falling.shift,if_pos rfl]
    · rw [e,Nat.mod_eq_of_lt l,ThreeHuge.Falling.shift,if_neg ip.ne',ne_eq,h,
        Nat.mod_eq_of_lt (show r+2^i < 2^m by omega)]
      omega

end ThreeHuge.Falling
