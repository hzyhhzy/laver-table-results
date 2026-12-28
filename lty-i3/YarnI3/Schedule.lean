import YarnI3.Reserve

/-! Eliminate the changing prefixes from the inductive trace.
There is a single finite schedule and a single common table of input values.
No assumption on the continuation of the input after the last query is made. -/
namespace YarnI3.Tower.Budget
variable {T : Tower} {P : T.Budget} {X : Type} {r : X → X → Prop}
  {need : Nat → X → X → Nat} {s b₀ t b n : Nat} {f : Nat → X}

structure Tape where
  stage : Nat → Nat
  cap : Nat → Nat

structure Segment (P : T.Budget) (r : X → X → Prop) (need : Nat → X → X → Nat)
    (s b₀ : Nat) (f : Nat → X) (L : Nat) (u : Tape) : Prop where
  first : u.stage 0 = s
  init : u.cap 0 = b₀
  live : ∀ i, i < L → P.floor (u.stage i) < u.cap i
  good : ∀ i, i < L → ∀ j, j ≤ P.depth (u.stage i) → r (f (j+1)) (f j)
  tick : ∀ i, i < L → P.Legal need f (u.stage i) (u.stage (i+1))
  move : ∀ i, i < L → u.cap (i+1) = P.next (u.stage i) (u.cap i) (u.stage (i+1))

namespace Segment
variable {L i j : Nat} {u : Tape}
    (p : P.Segment r need s b₀ f L u)

include p

theorem stage_mono (l : i ≤ j) (g : j ≤ L) : u.stage i ≤ u.stage j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step k ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (p.tick _ g).1)

theorem depth_mono (l : i ≤ j) (g : j ≤ L) :
    P.depth (u.stage i) ≤ P.depth (u.stage j) := by
  induction l with
  | refl => exact Nat.le_refl _
  | step k ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (p.tick _ g).2.1)

theorem starts (l : i ≤ L) : s ≤ u.stage i := by
  rw [← p.first]
  exact p.stage_mono (Nat.zero_le _) l

theorem bound (l : i ≤ j) (g : j ≤ L) :
    u.cap j ≤ T.push (u.stage i) (u.stage j) (u.cap i) := by
  induction l with
  | refl => rw [T.push_refl]; exact Nat.le_refl _
  | @step j k ih =>
    have q : u.stage j ≤ u.stage (j+1) := Nat.le_of_lt (p.tick _ g).1
    have h : j ≤ L := Nat.le_of_lt g
    rw [p.move j g,← T.push_comp (p.stage_mono k h) q]
    exact T.push_mono _ _ (Nat.le_trans (Nat.sub_le ..) (ih h))

theorem renew {g : Nat → X} (small : ∀ i, i < L → P.cost (u.stage i) ≤ n)
    (ag : ∀ j, j ≤ n → f j = g j) : P.Segment r need s b₀ g L u := by
  have eq i (hi : i < L) j (hj : j ≤ P.depth (u.stage i)) :
      f j = g j ∧ f (j+1) = g (j+1) := by
    have a := small i hi
    unfold cost at a
    exact ⟨ag j (by omega),ag _ (by omega)⟩
  refine ⟨p.first,p.init,p.live,?_,?_,p.move⟩
  · intro i hi j hj
    obtain ⟨x,y⟩ := eq i hi j hj
    rw [← x,← y]
    exact p.good i hi j hj
  intro i hi
  obtain ⟨x,y,z⟩ := p.tick i hi
  refine ⟨x,y,fun j hj => ?_⟩
  obtain ⟨a,b⟩ := eq i hi j hj
  rw [← a,← b]
  exact z j hj

theorem append {v : Nat} (live : P.floor (u.stage L) < u.cap L)
    (good : ∀ j, j ≤ P.depth (u.stage L) → r (f (j+1)) (f j))
    (legal : P.Legal need f (u.stage L) v) :
    ∃ w, P.Segment r need s b₀ f (L+1) w ∧ w.stage (L+1) = v ∧
      w.cap (L+1) = P.next (u.stage L) (u.cap L) v ∧
      ∀ i, i < L+1 → P.cost (w.stage i) ≤ P.cost (u.stage L) := by
  let w : Tape := ⟨fun i => if i ≤ L then u.stage i else v,
    fun i => if i ≤ L then u.cap i else P.next (u.stage L) (u.cap L) v⟩
  have e i (g : i ≤ L) : w.stage i = u.stage i := ite_eq_left g
  have c i (g : i ≤ L) : w.cap i = u.cap i := ite_eq_left g
  have t : w.stage (L+1) = v := ite_eq_right (by omega)
  have b : w.cap (L+1) = P.next (u.stage L) (u.cap L) v := ite_eq_right (by omega)
  refine ⟨w,⟨(e _ (Nat.zero_le _)).trans p.first,(c _ (Nat.zero_le _)).trans p.init,
    ?_,?_,?_,?_⟩,t,b,?_⟩
  · intro i l
    rw [e _ (by omega),c _ (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · exact live
    exact p.live i g
  · intro i l
    rw [e _ (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · exact good
    exact p.good i g
  · intro i l
    rw [e i (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · rwa [t]
    rw [e _ g]; exact p.tick i g
  · intro i l
    rw [e i (by omega),c i (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · rw [t,b]
    rw [e _ g,c _ g]; exact p.move i g
  intro i l
  rw [e _ (by omega)]
  exact Nat.succ_le_succ (p.depth_mono (Nat.le_of_lt_succ l) (Nat.le_refl _))

theorem trace (l : i ≤ L) :
    ∃ n, P.Trace r need s b₀ (u.stage i) (u.cap i) n f := by
  induction i with
  | zero => rw [p.first,p.init]; exact ⟨_,.start _⟩
  | succ i ih =>
    obtain ⟨n,tr⟩ := ih (by omega)
    rw [p.move i l]
    exact ⟨_,tr.extend (p.live i l) (fun _ _ => rfl) (p.good i l) (p.tick i l)⟩

end Segment

theorem Trace.realize (p : P.Trace r need s b₀ t b n f) :
    ∃ L u, P.Segment r need s b₀ f L u ∧ u.stage L = t ∧ u.cap L = b ∧
      ∀ i, i < L → P.cost (u.stage i) ≤ n := by
  induction p with
  | start =>
    exact ⟨0,⟨fun _ => s,fun _ => b₀⟩,
      ⟨rfl,rfl,by simp,by simp,by simp,by simp⟩,rfl,rfl,by simp⟩
  | extend _ live agree good advance ih =>
    obtain ⟨L,u,v,rfl,rfl,sm⟩ := ih
    exact ⟨L+1,(v.renew sm agree).append live good advance⟩

theorem terminal_iff :
    P.Terminal r need s b₀ ↔
      ∃ f L u, P.Segment r need s b₀ f L u ∧ u.cap L ≤ P.floor (u.stage L) := by
  constructor
  · rintro ⟨t,b,n,f,p,l⟩
    obtain ⟨L,u,v,rfl,rfl,_⟩ := p.realize
    exact ⟨f,L,u,v,l⟩
  rintro ⟨f,L,u,p,l⟩
  obtain ⟨n,k⟩ := p.trace (Nat.le_refl _)
  exact ⟨_,_,_,_,k,l⟩

end YarnI3.Tower.Budget
