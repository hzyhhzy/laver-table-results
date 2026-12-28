import ScaleStretch
/-! A general short-row theorem, without a restriction to a specific width. -/
set_option autoImplicit false
namespace Gamma11.SquareWidth
open LaverLowerBounds LaverLowerBounds.FiniteTable

def Mixed (N : Nat) : Prop := ∀ m, 0<m →
  let b := 2^m.log2
  let v := N^b
  let k := N^(m-b)
  ∀ x, 1 ≤ x → x < 2^(N^m)-2 →
    (¬ ∃ u, u<2^k ∧ x=repeatBits v k u) →
    entry (N*N^m) x (2^(N^m))=0

private theorem mixed_block_or_repeat (v k x : Nat) (vp : 0<v) (fit : x<2^(k*v)) :
    (∃ u, u<2^k ∧ x=repeatBits v k u) ∨
    ∃ j, j<k ∧ 0<(x/2^(j*v))%2^v ∧ (x/2^(j*v))%2^v<2^v-1 := by
  induction k generalizing x with
  | zero =>
    have xz : x=0 := by simpa using fit
    exact Or.inl ⟨0,by decide,xz⟩
  | succ k ih =>
    let q := 2^v
    let r := x%q
    let h := x/q
    have qp : 1<q := Nat.one_lt_two_pow (by omega : v≠0)
    have rp : r<q := Nat.mod_lt x (by omega : 0<q)
    have div : q*h+r=x := Nat.div_add_mod x q
    by_cases mixed : 0<r ∧ r<q-1
    · exact Or.inr ⟨0,Nat.zero_lt_succ _,by simpa using mixed⟩
    have hf : h<2^(k*v) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr
      rwa [Nat.succ_mul,Nat.pow_add] at fit
    rcases ih h hf with ⟨u,uf,hu⟩|⟨j,jk,low,top⟩
    · rw [Nat.pow_succ]
      by_cases empty : r=0
      · exact Or.inl ⟨2*u,by omega,by rw [repeatBits,if_pos (by omega : 2*u%2=0),
          Nat.zero_add,show 2*u/2=u by omega,← hu]; change x=q*h; omega⟩
      · exact Or.inl ⟨2*u+1,by omega,by rw [repeatBits,if_neg (by omega : (2*u+1)%2≠0),
          show (2*u+1)/2=u by omega,← hu]; change x=q-1+q*h; omega⟩
    · have align : h/2^(j*v)=x/2^((j+1)*v) := by
        dsimp [h,q]; rw [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.succ_mul,Nat.add_comm v]
      rw [align] at low top
      exact Or.inr ⟨j+1,by omega,low,top⟩

private theorem filled_word (a s v : Nat) :
    fillLow a s%2^(s+v)=2^s*((a/2^s)%2^v)+(2^s-1) := by
  have ps := Nat.two_pow_pos s
  have hit := (aligned_add_residue (Nat.le_add_right s v) (show 2^s ∣ 2^s*(a/2^s) from Nat.dvd_mul_right ..)
    (by omega : 2^s-1<2^s)).1
  unfold fillLow; rw [hit,Nat.pow_add,Nat.mul_mod_mul_left]

theorem mixed {N : Nat} (sq : SquareWidth N) : Mixed N := by
  have np := sq.positive
  have two := sq.two
  intro m mp
  dsimp only
  intro x _ upper nonuniform
  let b := 2^m.log2
  let v := N^b
  let k := N^(m-b)
  let w := N^m
  let d := N*w
  have bm : b≤m := Nat.log2_self_le (by omega)
  have bound := Nat.lt_log2_self (n:=m)
  rw [Nat.pow_succ] at bound
  change m<b*2 at bound
  have width : k*v=w := by dsimp [k,v,w]; rw [← Nat.pow_add,Nat.sub_add_cancel bm]
  have bpos : 0<b := Nat.two_pow_pos _
  have vp : 2≤v := (sq.power m.log2).two
  have kpos : 1≤k := Nat.pow_pos np
  have strict : w<d := by
    have wp := Nat.pow_pos (n:=m) np
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<N from two) wp
  have wd : w≤d := Nat.le_of_lt strict
  have lower : v≤w := width ▸ (show v≤k*v by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v kpos)
  have dmax : d≤v*v := by
    dsimp [d,w,v]; rw [Nat.mul_comm N,← Nat.pow_succ,← Nat.pow_add]
    exact Nat.pow_le_pow_right np (by omega)
  have xFit : x<2^(k*v) := by rw [width]; change x<2^(N^m); omega
  obtain ⟨j,jk,lo,hi⟩ := (mixed_block_or_repeat v k x (by omega) xFit).resolve_left nonuniform
  let s := j*v
  have sv : s+v≤w := by
    have mlt := Nat.mul_le_mul_right v jk
    change (j+1)*v≤k*v at mlt; rw [Nat.succ_mul,width] at mlt; exact mlt
  have sp : SquareWidth v := sq.power m.log2
  have dy : IsDyadic v := sp.dyadic
  have div : v ∣ s := Nat.dvd_mul_left .. 
  have room : v<d := Nat.lt_of_le_of_lt lower strict
  have br := sp.bridges d room
  have start := shifted_period_bound finite_blocks vp dy div (Nat.le_trans sv wd) room (Nat.le_refl d)
    (by omega : d≤s+v*v+1) br (fillLow x s) _ lo (by omega) (filled_word x s v) (by intro high; omega)
  have eqStart := Nat.le_antisymm (act_le ..) start
  have raised := restore_tail Backward.finite_restoration s v (by omega : s≤d) ⟨v,dy,Nat.le_refl _,div⟩ eqStart
  have full := Nat.le_trans (Nat.le_of_eq raised.symm) (act_mono tables d x (by omega : v+s≤w))
  exact (canonical_mul _ _ _).symm.trans ((le_act_iff tables d x w d (Nat.le_refl _)).mp full)

theorem short_periods {N : Nat} (sq : SquareWidth N) :
    ∀ m, 0<m → ∀ x, 1 ≤ x → x ≤ 2^(N^m)-2 →
    entry (N*N^m) x (2^(N^m))=0 := by
  have np := sq.positive
  have mt := sq.two
  have finalRow (m : Nat) (pos : 0<m) : entry (N*N^m) (2^(N^m)-2) (2^(N^m))=0 := by
    have le : N ≤ N^m := by simpa using Nat.pow_le_pow_right np (show 1≤m from pos)
    rw [←canonical_mul]
    exact zero_increase le (((sq.readings m pos).2.zero_iff _).mpr (Nat.le_refl _))
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro mp x positive upper
    let b := 2^m.log2
    let v := N^b
    let k := N^(m-b)
    let w := N^m
    have bpos : 0<b := Nat.two_pow_pos _
    have bm : b ≤ m := Nat.log2_self_le (by omega)
    have small := Nat.lt_log2_self (n := m)
    rw [Nat.pow_succ] at small
    change m < b*2 at small
    have width : k*v=w := by
      dsimp [k,v,w]; rw [← Nat.pow_add, Nat.sub_add_cancel bm]
    have degree : (N*k)*v = N*w := by rw [Nat.mul_assoc,width]
    have vpos : 0<v := Nat.pow_pos np
    have kp : 0<k := Nat.pow_pos np
    by_cases last : x=2^w-2
    · subst x
      exact finalRow m mp
    · have interior : x < 2^w-2 := by change x≤2^w-2 at upper; omega
      by_cases uniform : ∃ u, u < 2^k ∧ x=repeatBits v k u
      · obtain ⟨u,fit,rfl⟩ := uniform
        have up : 1 ≤ u := by
          apply Nat.le_of_not_gt
          intro fail
          have eqv : u=0 := by omega
          rw [eqv,repeatBits_zero] at positive
          omega
        have uBound : u ≤ 2^k-2 := by
          apply Nat.le_of_not_gt
          intro larger
          have pos := Nat.two_pow_pos k
          have eqv : u=2^k-1 := by omega
          rw [eqv,repeatBits_last,width] at interior
          omega
        have mb : 0 < m-b := by
          apply Nat.lt_of_not_ge
          intro no
          have eqv : m-b=0 := by omega
          have one : k=1 := by dsimp [k]; rw [eqv,Nat.pow_zero]
          rw [one] at uBound
          omega
        have smaller : m-b < m := by omega
        have previous := ih (m-b) smaller mb u up uBound
        have permitted : N*k ≤ v := by
          change N*N^(m-b) ≤ N^b
          rw [Nat.mul_comm,← Nat.pow_succ]
          exact Nat.pow_le_pow_right np (by omega)
        have nk : k < N*k := by
          simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<N from mt) kp
        have good := stretch_period_zero vpos (((sq.power m.log2).caps (N*k) permitted).1)
          (Nat.lt_trans fit (Nat.pow_lt_pow_right (by decide) nk)) nk previous
        rw [repeatBits_padding v k (N*k) u (Nat.le_of_lt nk) fit,degree,width] at good
        exact good
      · exact sq.mixed m mp x positive interior uniform


theorem guard {N : Nat} (sq : SquareWidth N) {m : Nat} (mp : 0<m) :
    NativeBound (N*N^m) (N^m) (2^(N^m)-2-1) := by
  intro i lo hi
  rw [canonical_mul]
  exact sq.short_periods m mp i lo (by omega)

#print axioms mixed
#print axioms guard
end Gamma11.SquareWidth
