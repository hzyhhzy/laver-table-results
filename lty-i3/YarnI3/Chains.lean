import YarnI3.Transport

/-! A supply of power columns at prescribed finite heights.
Each adaptive transition can discard one final column while keeping
every earlier column, all edges and the original alignment. -/
namespace YarnI3.Dyadic
open F1PA F1PA.Machine F1PA.Machine.Ray LTF.HUGE.Finite
noncomputable section
set_option maxHeartbeats 1800000

variable {H : Periods} {a b : Stage} {h n j k : Nat}

def Fan (H : Periods) (a : Stage) (h n : Nat) (V : Nat → Nat → Nat) :=
  (∀ i, i ≤ n → Usable H h a.t a.cap (V i)) ∧
  (∀ i j, i < j → j ≤ n → Ray.Edge a.cap h (V i) (V j))

namespace Fan
variable {V : Nat → Nat → Nat} (p : Fan H a h n V)

theorem truncate (p : Fan H a h n V) (g : k ≤ n) : Fan H a h k V :=
  ⟨fun i l => p.1 i (Nat.le_trans l g),
   fun i j l m => p.2 i j l (Nat.le_trans m g)⟩

theorem below (p : Fan H a h n V) {i : Nat} (l : i ≤ j) (m : j ≤ n) : V i h ≤ V j h := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  have e := p.2 i j l m
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le e.gap (pa_le.mp (e.right.high (pa_le.mpr (Nat.zero_le _)))))

theorem map (p : Fan H a h n V) (u : Total) (g : h < a.t) (D : Dir H a b)
    (l : D.go (V n h) < b.cap) : Fan H b h n (fun i => D.go ∘ V i) := by
  have s i (hi : i ≤ n) := Nat.lt_of_le_of_lt (D.go_mono (p.below hi (Nat.le_refl _))) l
  exact ⟨fun i hi => D.usable u g (p.1 i hi) (s i hi),
    fun i j ij hj => D.carry u (p.2 i j ij hj) (s j hj)⟩

theorem drop (p : Fan H a h (n+1) V) (u : Total) (g : h < a.t) (D : Dir H a b)
    (l : D.go (V (n+1) 1) < b.cap) (h₁ : 1 ≤ h) :
    Fan H b h n (fun i => D.go ∘ V i) := by
  have e := p.2 n (n+1) (Nat.lt_succ_self _) (Nat.le_refl _)
  have below : V n h < V (n+1) 1 :=
    Nat.lt_trans e.gap (e.right.ordered 0 1 (Nat.zero_lt_succ _) (pa_le.mpr h₁))
  exact (p.truncate (Nat.le_succ n)).map u g D (Nat.lt_trans (D.go_strict below l) l)

end Fan

def powerColumn (H : Periods) (h k j : Nat) := Ray.col (c H) h (k+1+j)

theorem power_first (H : Periods) (h k j) :
    powerColumn H h k j 0 = c H (time h k+j*stride h) := by
  have q : idx h (k+1+j) 0 = h+1+(k+1+j)*stride h := idx_first ..
  unfold powerColumn Ray.col
  rw [q,Nat.add_mul (k+1) j,← Nat.add_assoc (h+1)]
  rfl

theorem power_last (H : Periods) (h k j) :
    powerColumn H h k j h = c H (h+(k+1+(j+1))*stride h) := by
  have q : idx h (k+1+j) h = h+(k+1+j+1)*stride h := idx_last ..
  unfold powerColumn Ray.col
  rw [q,Nat.add_assoc (k+1) j]

theorem power_usable (a₀ : Total) (i : Nat) (t : a.t = time h k)
    (r : powerColumn H h k i h < a.cap) :
    Usable H h a.t a.cap (powerColumn H h k i) := by
  apply Usable.root
  · have e : c H = critical a₀ := funext (c_eq_v30 H a₀)
    unfold powerColumn at *
    rw [e] at r ⊢
    exact available a₀ r
  rw [t,power_first]
  exact c_mono H (Nat.le_add_right ..)

def width (h n : Nat) := (n+1) * stride h

theorem width_pos (h n : Nat) : 0 < width h n := Nat.mul_pos (Nat.zero_lt_succ _) (stride_pos _)

theorem powers (u : Total) (t : a.t = time h k) (room : c H (a.t + width h n) ≤ a.cap) :
    Fan H a h n (powerColumn H h k) := by
  have low i (l : i ≤ n) : powerColumn H h k i h < a.cap := by
    rw [power_last,Nat.add_mul]
    apply Nat.lt_of_lt_of_le _ room
    apply c_strict H
    rw [t,time,width]
    have q : (i+1)*stride h ≤ (n+1)*stride h := Nat.mul_le_mul_right (stride h) (Nat.succ_le_succ l)
    omega
  refine ⟨fun i hi => power_usable u i t (low i hi),?_⟩
  intro i j ij hj
  have e : c H = critical u := funext (c_eq_v30 H u)
  have v := low j hj
  unfold powerColumn at v ⊢
  rw [e] at v ⊢
  exact any_edge u (Nat.add_lt_add_left ij (k+1)) v

namespace Trial
variable {D : Presentation} {s b₀ : Nat} (A : Trial H D h s b₀)

theorem many_times (a₀ : Total) (g : 2 ≤ h) (clock : time h 0 ≤ s)
    {i : Nat} (l : i ≤ A.L) {V : Nat → Nat → Nat} (p : Fan H (A.atStage i) h n V) :
    i + (n+1) < A.L := by
  induction n generalizing i V with
  | zero =>
    have k := p.1 0 (Nat.le_refl _)
    have live : i < A.L := by
      rcases Nat.eq_or_lt_of_le l with rfl|l
      · exact (Nat.not_lt_of_ge A.stop (Nat.lt_of_le_of_lt k.large
          (k.column.inRange (pa_le.mpr (Nat.zero_le _))))).elim
      exact l
    exact (A.usable_next a₀ g clock live k).1
  | succ n ih =>
    have k := p.1 (n+1) (Nat.le_refl _)
    have live : i < A.L := by
      rcases Nat.eq_or_lt_of_le l with rfl|l
      · exact (Nat.not_lt_of_ge A.stop (Nat.lt_of_le_of_lt k.large
          (k.column.inRange (pa_le.mpr (Nat.zero_le _))))).elim
      exact l
    obtain ⟨m,q⟩ := A.usable_next a₀ g clock live k
    let r := A.reach (Nat.le_succ i) (Nat.le_of_lt m)
    have good : (Dir.pure r).go (V (n+1) 1) < (A.atStage (i+1)).cap := by
      rw [Dir.go_pure a₀ r]
      exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) q
    have t : h < (A.atStage i).t :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (show h < time h 0 by unfold time; omega) clock)
        (A.run.starts l)
    have e := ih (Nat.le_of_lt m) (p.drop a₀ t (Dir.pure r) good (by omega))
    omega

theorem long (a₀ : Total) (g : 2 ≤ h) (t : s = time h k)
    (r : c H (s+width h n) ≤ b₀) : n+1 < A.L := by
  have first : (A.atStage 0).t = s := A.run.first
  have cap : (A.atStage 0).cap = b₀ := A.run.init
  have bound : c H ((A.atStage 0).t + width h n) ≤ (A.atStage 0).cap := by rwa [first,cap]
  have clock : time h 0 ≤ s := by
    rw [t,time,time]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
  have q := A.many_times a₀ g clock (Nat.zero_le _) (powers a₀ (first.trans t) bound)
  rwa [Nat.zero_add] at q

end Trial
end
end YarnI3.Dyadic
