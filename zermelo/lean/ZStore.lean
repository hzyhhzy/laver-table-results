import ZLow
/-! Two-way use of the low guard. The two stored tests are of the
    SAME variance. An anchor might move, but its entire lower domain is fixed. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {w : Frame} {x y : Obj w} {t u : SeqN} {j : w.s.M} {b : Bool}

abbrev Deny (x : Obj w) (b : Bool) (y : Obj w) (t : SeqN) :=
  (¬ₜ atom b).holds w (x,y) t

theorem denyBack (st : Stops j (cell x)) (h : Deny x b y t) :
    Deny (send j x) b y t := by
  intro k a
  apply h k
  have q : Read (send k (send j x)) b (send k y) (onSeq k t) := a
  rw [← send_mul,← w.s.square,send_mul] at q
  exact Read.back q (st.square k)

theorem shiftedStops (st : Stops j (cell x)) (k : w.s.M) :
    send k (send j x) = send (w.s.app k j) (send k x) ∧
    Stops (w.s.app k j) (cell (send k x)) :=
  ⟨by rw [←send_mul,←send_mul,w.s.square],st.square k⟩

theorem moreExcl (st : Stops j (cell x)) (h : (exclusion low).holds w x t) :
    (exclusion low).holds w (send j x) t := by
  intro k y hy d
  obtain ⟨e,l⟩ := shiftedStops st k
  change (scope low ⊓ₜ (atom true ⊓ₜ atom false)).holds w (send k (send j x),y) _ at d
  rw [e] at d
  exact h k y hy ⟨⟨l.keep.mp d.1.1,d.1.2⟩,Read.back d.2.1 l,Read.back d.2.2 l⟩

theorem probeBack (st : Stops j (cell x)) (h : (probe low b).holds w (send j x) t) :
    (probe low b).holds w x t := by
  cases b
  · intro k y hy d
    obtain ⟨e,l⟩ := shiftedStops st k
    apply h k y hy
    change (scope low ⊓ₜ (¬ₜ atom true ⊓ₜ ¬ₜ atom false)).holds w
      (send k (send j x),y) _
    rw [e]
    exact ⟨⟨l.keep.mpr d.1.1,d.1.2⟩,denyBack l d.2.1,denyBack l d.2.2⟩
  · intro k d
    obtain ⟨e,l⟩ := shiftedStops st k
    apply h k
    change (exclusion low).holds w (send k (send j x)) _
    rw [e]
    exact moreExcl l d

theorem put (ne : cell x ≠ []) (h : Active w (cell x) t) (e : w.edge t u)
    (large : 9 ≤ w.h) (a : (probe low b).holds w x t) :
    Saved w low b x (u 0) := by
  obtain ⟨d,l,hd⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨_,q,qf,m,hq⟩ := h d (by rw [hd];simp)
  have h9 : w.s.pt q d.hi = t 9 := m ⟨9,by decide⟩
  refine .inr ⟨d,l,hd,q,qf,by rw [h9];exact (w.hop _ _ e).1 _ large,?_⟩
  apply (probe low b).same _ a
  intro i hi
  have eq := (ranks (g:=low) (Nat.le_refl _)).2.2 b
  have h : i ≤ 9 := by omega
  unfold onSeq
  rw [stream_short d h]
  exact (m ⟨i,Nat.lt_succ_of_le h⟩).symm

theorem get (ne : cell x ≠ []) (a : Active w (cell x) t) (hx : size x < t 0)
    (v : Saved w low b x (t 0)) (d : (¬ₜ probe low b).holds w x t) :
    w.C (t 10) := by
  rcases v with ⟨e,_⟩|⟨A,l,hd,m,hf,lo,p⟩
  · exact (ne e).elim
  obtain ⟨_,q,qf,z,hq⟩ := a A (by rw [hd];simp)
  have st : Stops q (cell x) := by
    intro a s ha
    have eq : A = a := (List.cons.inj (hd.symm.trans ha)).1
    rwa [←eq]
  have pv : (probe low b).holds w x (onSeq q (onSeq m (stream A))) :=
    probeBack st (((probe low b).reg w).cov x _ q p)
  let I := w.s.app q m
  have q0 : w.s.pt q A.lo = t 0 := z ⟨0,by decide⟩
  have fi : Fix w.s I (t 0) := q0 ▸ w.s.transport q m _ hf
  have eq (i) (hi : i ≤ 9) :
      w.s.pt I (t i) = w.s.pt q (w.s.pt m (stream A i)) := by
    have u : w.s.pt q (stream A i) = t i := by
      rw [stream_short A hi];exact z _
    rw [←u,←w.s.pt_mul,w.s.square,w.s.pt_mul]
  have kr := (ranks (g:=low) (Nat.le_refl _)).2.2 b
  have c : w.C (w.s.pt I (t ((probe low b).r+2))) := by
    apply d I
    change (probe low b).holds w (send I x) _
    rw [sFix I x fi hx]
    exact (probe low b).same (fun i hi => (eq i (by omega)).symm) pv
  rw [kr] at c
  change w.C (w.s.pt I (t 9)) at c
  rw [eq 9 (by decide)] at c
  have cmp : t 0 < t 9 := by
    have b' := w.s.strict q (A.asc ⟨0,by decide⟩ ⟨9,by decide⟩ (by decide))
    rw [z,z] at b'
    exact b'
  exact w.up _ _ (Nat.le_trans (Nat.le_of_lt (w.s.strict q (Nat.lt_trans lo cmp))) hq) c

abbrev Out (w : Frame) (x : Obj w) (t : SeqN) :=
  ∀ (k : w.s.M) (y : Obj w), size y < w.s.pt k (t 0) →
    (Under (cell y) (cell (send k x)) ∧ low.holds w y (onSeq k t)) ∧
      Read (send k x) true y (onSeq k t) ∧ Read (send k x) false y (onSeq k t) →
    w.C (w.s.pt k (t 5))

abbrev Full (w : Frame) (x : Obj w) (t : SeqN) :=
  ∀ (k : w.s.M) (y : Obj w), size y < w.s.pt k (t 0) →
    (Under (cell y) (cell (send k x)) ∧ low.holds w y (onSeq k t)) ∧
      Deny (send k x) true y (onSeq k t) ∧ Deny (send k x) false y (onSeq k t) →
    w.C (w.s.pt k (t 7))

theorem outCall (d : Out w x t) (h : size y < t 0) (a : Under (cell y) (cell x))
    (l : low.holds w y t) (p : Read x true y t) (n : Read x false y t) : w.C (t 5) := by
  have k := d w.s.e y
  rw [send_id,eqOn, w.s.pt_e,w.s.pt_e] at k
  exact k h ⟨⟨a,l⟩,p,n⟩

theorem fullCall (d : Full w x t) (h : size y < t 0) (a : Under (cell y) (cell x))
    (l : low.holds w y t) (p : Deny x true y t) (n : Deny x false y t) : w.C (t 7) := by
  have k := d w.s.e y
  rw [send_id,eqOn, w.s.pt_e,w.s.pt_e] at k
  exact k h ⟨⟨a,l⟩,p,n⟩

theorem literalD1 (hy : size y < t 0) (e : Under (cell y) (cell x))
    (g : low.holds w y t) (p : Read x true y t) (n : Read x false y t) (l : t 5 ≤ t 7) :
    (probe low true).holds w x t := by
  intro k d
  change Out w (send k x) (onSeq k t) at d
  have a := outCall (x:=send k x) (y:=send k y) d
    (Nat.lt_of_le_of_lt (sBound k _) (w.s.strict k hy)) (e.act k)
    ((low.reg w).cov _ _ k g) (p.cov k) (n.cov k)
  exact w.up _ _ (ptMono k l) a

theorem literalKD2 (hy : size y < t 0) (e : Under (cell y) (cell x))
    (g : low.holds w y t) (p : Deny x true y t) (n : Deny x false y t)
    (l : t 7 ≤ t 9) : (¬ₜ probe low false).holds w x t := by
  intro k d
  change Full w (send k x) (onSeq k t) at d
  have a := fullCall (x:=send k x) (y:=send k y) d
    (Nat.lt_of_le_of_lt (sBound k _) (w.s.strict k hy)) (e.act k)
    ((low.reg w).cov _ _ k g)
    (((¬ₜ atom true).reg w).cov _ _ k p) (((¬ₜ atom false).reg w).cov _ _ k n)
  exact w.up _ _ (ptMono k l) a
end Zerm
