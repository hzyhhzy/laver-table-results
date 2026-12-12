import ZWrite
/-! Alignment using two different maps. The first also transports the
    ten-coordinate activation test for the unshifted input. -/
set_option autoImplicit false
namespace Zerm
open LaverCPS LaverCPS.InnerInduction
variable {P : Dom} {w : Frame} {n d : Nat}
  {A : Signs (P ⋄ Lab)} {G : Ty P} {p : El P w} {o : Slice d} {t : SeqN}
  {q : w.s.M} {x : Obj w} {c : Cell} {b : Bool}

theorem readAligned (inc : Varies A) (pay : Compare.Pays G (A.side b) n)
    (hn : n ≤ w.h) (hp : (P w).supp p < o.lo) (cp : ∀ a ∈ c, a.hi < o.lo)
    (hq : Fix w.s q o.lo) (eq : Matches (w:=w) o q t)
    (dg : G.r ≤ d) (dx : 10 ≤ d) (da : (A.side b).r+2 ≤ d)
    (g : G.holds w p t) (hx : Av Lab w x t) (sub : Under (cell x) c)
    (gx : guardTy.holds w x t)
    (hr : record A n p o c b x t)
    (hk : (¬ₜ (A.side b)).holds w (p,x) t) :
    w.C (w.s.pt q (t 3)) := by
  obtain ⟨m,Y,hm0,hm,hb,hl,a⟩ := hr
  let I := w.s.app q m
  let R := w.s.app q q
  let U := Y.lift q
  have iq (j : w.s.M) (i : Nat) (hi : i ≤ d) :
      w.s.pt (w.s.app q j) (t i) =
        w.s.pt q (w.s.pt j (o.val ⟨i,Nat.lt_succ_of_le hi⟩)) := by
    have he : w.s.pt q (o.val ⟨i,Nat.lt_succ_of_le hi⟩) = t i := eq _
    rw [←he,←w.s.pt_mul,w.s.square,w.s.pt_mul]
  have ie (i : Nat) (hi : i ≤ d) : onSeq I t i = U.y 0 i :=
    (iq m i hi).trans (congrArg (w.s.pt q) (hm _))
  have re (i : Nat) (hi : i ≤ 2) : onSeq R t i = U.y 0 i := by
    refine (iq q i (by omega)).trans (congrArg (w.s.pt q) ?_)
    exact (eq _).trans (hb i (by omega)).symm
  have et : w.s.pt q o.lo = t 0 := eq ⟨0,by omega⟩
  have rf : Fix w.s R (t 0) := et ▸ w.s.transport q q o.lo hq
  have qc : shift q c = c := shift_fixed q (fun a ha i hi =>
    hq _ (Nat.lt_of_lt_of_le hi (cp _ ha)))
  have si : Stops I c := by
    have h := hm0.square q
    rw [qc] at h
    exact h
  have pi : Av P w ((P w).go I p) (U.y 0) := by
    have ht : (P w).supp p < t 0 :=
      Nat.lt_of_lt_of_le hp (Nat.le_trans (ptInfl q o.lo) (Nat.le_of_eq et))
    rw [Av,←ie 0 (by omega)]
    exact Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict I ht)
  have xi : Av Lab w (send I x) (U.y 0) := by
    rw [Av,←ie 0 (by omega)]
    exact Nat.lt_of_le_of_lt (sBound I x) (w.s.strict I hx)
  have xr : Av Lab w x (U.y 0) := by
    rw [Av,←re 0 (by omega)]
    exact Nat.lt_of_lt_of_le hx (ptInfl R _)
  have gi := G.same (fun i hi => ie i (Nat.le_trans hi dg)) ((G.reg w).cov _ _ I g)
  have gxi : guardTy.holds w (send I x) (U.y 0) :=
    guardTy.same (fun i hi => ie i (Nat.le_trans hi dx)) ((guardTy.reg w).cov _ _ I gx)
  have gxr : guardTy.holds w x (U.y 0) := by
    have h : low.holds w (send R x) (U.y 0) := low.same re ((low.reg w).cov _ _ R gx.2)
    rw [sFix R x rf hx] at h
    have act : Active w (cell (send I x)) (U.y 0) := gxi.1
    rw [cell_send,si.fix_lower sub] at act
    exact ⟨act,h⟩
  have ki := (¬ₜ (A.side b)).same (fun i hi => ie i (Nat.le_trans hi da))
    (((¬ₜ (A.side b)).reg w).cov (p,x) _ I hk)
  have v := ((A.side b).reg w).cov ((P w).go m p,x) _ q a
  have pe : (P w).go I p = (P w).go q ((P w).go m p) := by
    rw [←Space.comp,←w.s.square,Space.comp,Space.fix _ _ _ _ hq hp]
  change (A.side b).holds w ((P w).go q ((P w).go m p),send q x) (U.y 0) at v
  rw [←pe] at v
  have u := inc b w _ _ _ _ (rollUnder (stopAt hq cp) sub) v
  exact w.up _ _ (Nat.le_of_lt (w.s.strict q hl))
    (pay w hn U _ x (send I x) pi xr xi gi gxr gxi (rollUnder si sub) u ki)
#print axioms readAligned
end Zerm
