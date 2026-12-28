import IndexBarrier
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Q5Bounds.FiniteTable.JWindow
open LowProducts A17
variable {F : BinaryFamily} {m a b i k : Nat}
local notation "f" => act F m
local notation "j" => act F m 1
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

variable {n N : Nat}
theorem triple_last (hn : N = 2^n) (cap : 3*N ≤ m)
    (hr : a % 2^N = 2^N-1) (big : 2^N < a % 2^(2*N)) :
    3*N ≤ f a N := by
  have pos : 0 < N := by rw [hn]; exact Nat.two_pow_pos n
  have hp := Nat.two_pow_pos N
  have h0 : N ≤ f a 0 := by
    apply (le_act_iff F m a 0 N (by omega)).mpr
    rw [Nat.pow_zero, (F N).mul_one, ← Nat.mod_add_mod, hr]
    have he : 2 ^ N - 1 + 1 = 2 ^ N := by omega
    rw [he, Nat.mod_self]
  by_cases live : f a N < m
  · by_contra! small
    have d := act_distance F m a (Nat.zero_le N) live
    have h1 : f a (N-1) < 2*N := by
      by_contra! bad
      have e : 2*N = 2^(n+1) := by rw [hn,Nat.pow_succ,Nat.mul_comm]
      have h2 : f a 0 < 2^(n+1) := by omega
      rw [e,hn] at bad
      rw [hn] at live
      have t := forceCross h2 bad live
      rw [hn] at small
      rw [hn] at e
      omega
    have hlive : f a (N-1) < m := by omega
    have affine : ∀ i, i < N → f a i = N + i := by
      intro i hi
      have low := act_distance F m a (Nat.zero_le i)
        ((act_mono F m a hi.le).trans_lt live)
      have up := act_distance F m a (show i ≤ N-1 by omega) hlive
      omega
    have residues : ∀ i, i ≤ N → a % 2 ^ (N+i) = a % 2 ^ N := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
          intro hi
          have ha := affine i hi
          have hb := act_residue_lt F m a i (by omega)
          rw [ha] at hb
          have hm := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show N+i ≤ N+i+1 by omega))
          rw [Nat.mod_eq_of_lt hb] at hm
          simpa only [Nat.add_assoc] using hm.trans (ih (by omega))
    have h := residues N le_rfl
    rw [← Nat.two_mul,hr] at h
    omega
  · by_contra! h
    have low := act_mono F m a (show 0 ≤ N by omega)
    omega

theorem triple_from_anchors (family : BinaryFamily) (m n : Nat)
    (htr : 3 * 2 ^ n ≤ m) (anchors : DyadicAnchors family m n) :
    ∀ a, a % 2 ^ (2^n) ≠ 0 →
      2 * 2^n ≤ act family m a (2^n) ∧
       (2 ^ (2^n) < a % 2 ^ (2 * 2^n) → 3 * 2^n ≤ act family m a (2^n)) := by
  let N := 2 ^ n
  let p := 2 ^ N
  have hN : 0 < N := Nat.two_pow_pos n
  have hcap : 2 * 2 ^ n < m := by omega
  have hp : 0 < p := Nat.two_pow_pos N
  have hNm : N ≤ m := by omega
  have h2Nm : 2 * N ≤ m := by omega
  suffices main : ∀ v a, p - a % p = v → a % p ≠ 0 →
      2 * N ≤ act family m a N ∧
        (p < a % 2 ^ (2 * N) → 3 * N ≤ act family m a N) by
    intro a ha
    exact main (p - a % p) a rfl ha
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro a hv hnonzero
      have hreslt : a % p < p := Nat.mod_lt _ hp
      by_cases hlast : a % p = p - 1
      · exact ⟨(full_low_block family m a N hN hcap hlast).1,
        triple_last (n:=n) rfl htr hlast⟩
      · have hres : a % p < p - 1 := by omega
        have hzero : act family m a 0 < N := act_zero_lt_of_residue family m a N hNm hres
        have hsig : signature m a < N := by
          by_cases hs : N ≤ signature m a
          · exact False.elim (hnonzero ((le_signature m a N hNm).mp hs))
          · omega
        have hhigh : N ≤ act family m a (N - 1) := by
          have he := act_gt_input family m a (N - 1) (by omega) (by omega)
          omega
        obtain ⟨i, hi, hstart, hroot⟩ := adjacent_crossing
          (fun i => act family m a (N - 2 ^ i)) n N
          (by simpa only [Nat.pow_zero] using hhigh)
          (by simpa only [N, Nat.sub_self] using hzero)
        obtain ⟨e, esig, eroot, enext⟩ := anchors i hi
        let b := (family m).mul a e
        have bsig : signature m b < N := by
          dsimp [b]
          rw [signature_mul, esig]
          exact hroot
        have bnz : b % p ≠ 0 := by
          intro hz
          have he := (le_signature m b N hNm).mpr hz
          omega
        have bres : a % p < b % p := by
          have hg := (family N).row_grows (a := a % p) (b := e) hreslt
          rw [(family N).mul_mod_left,
            ← (family m).projection (family N) (Nat.pow_dvd_pow 2 hNm)] at hg
          rcases hg with hz | hgt
          · exact False.elim (bnz hz)
          · exact hgt
        have hb := ih (p - b % p) (by omega) b rfl bnz
        have acted : act family m b (act family m a (N - 2 ^ i)) = act family m a N := by
          have he := act_application family m a e (N - 2 ^ i)
          rw [enext] at he
          exact he
        have hmono := act_mono family m b hstart
        rw [acted] at hmono
        refine ⟨Nat.le_trans hb.1 hmono, ?_⟩
        intro hbig
        have bnz2 : b % 2 ^ (2 * N) ≠ 0 := by
          intro hz
          have he := congrArg (fun z => z % p) hz
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show N ≤ 2 * N by omega)), Nat.zero_mod] at he
          exact bnz he
        have bres2 : a % 2 ^ (2 * N) < b % 2 ^ (2 * N) := by
          have hg := (family (2 * N)).row_grows (a := a % 2 ^ (2 * N)) (b := e)
            (Nat.mod_lt _ (Nat.two_pow_pos _))
          rw [(family (2 * N)).mul_mod_left,
            ← (family m).projection (family (2 * N)) (Nat.pow_dvd_pow 2 h2Nm)] at hg
          rcases hg with hz | hgt
          · exact False.elim (bnz2 hz)
          · exact hgt
        exact Nat.le_trans (hb.2 (Nat.lt_trans hbig bres2)) hmono


#print axioms triple_from_anchors

end Q5Bounds.FiniteTable.JWindow
