import BuildNames

/-! The two alignments. Q*W agrees through the full reading depth while
    Q*Q fixes the original input and agrees through the guard rank. -/
set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P : Dom} {X : Stage} {w : Frame} {n d : Nat}
  {A : Signs (P ⋄ X.P)} {G : Ty P} {p : El P w} {o : Slice d} {t v : SeqN}
  {q : w.s.M} {x : El X.P w} {b : Bool}

theorem pack (hp : (P w).supp p < o.lo)
    (hq : Fix w.s q o.lo) (eq : Matches (w:=w) o q t)
    (h : w.s.M) (hf : Fix w.s h (t 0)) (hb : Before (onSeq h t) v (X.g.r+1))
    (hl : w.s.pt h (v 0) ≤ v (X.g.r+1))
    (Y : Path w n) (st : Y.y 0 = t) (endlt : Y.y n w.h < v 0)
    (hx : Av X.P w x t) (ha : (A.side b).holds w (p,x) t) :
    (form (X:=X) A n p o).rd w.s.e b x v := by
  have lt : o.lo ≤ t 0 := by
    have he : w.s.pt q o.lo = t 0 := eq ⟨0,by omega⟩
    exact Nat.le_trans (ptInfl q o.lo) (Nat.le_of_eq he)
  refine ⟨w.s.mul h q,Y.lift h,?_,?_,Nat.lt_of_lt_of_le (w.s.strict h endlt) hl,?_⟩
  · rw [mv_e]
    intro i
    change _ = w.s.pt h (Y.y 0 i.val)
    rw [w.s.pt_mul, eq, st]
  · rw [show (Y.lift h).y 0 = onSeq h t by rw [←st];rfl]
    exact hb
  · rw [Space.unit,Space.comp,Space.fix _ _ _ _ hq hp,
      Space.fix _ _ _ _ hf (Nat.lt_of_lt_of_le hp lt)]
    have a := ((A.side b).reg w).cov (p,x) t h ha
    change (A.side b).holds w ((P w).go h p,(X.P w).go h x) _ at a
    rw [Space.fix _ _ _ _ hf (Nat.lt_of_lt_of_le hp lt),Space.fix _ _ _ _ hf hx] at a
    change (A.side b).holds w (p,x) (onSeq h (Y.y 0))
    rw [st]
    exact a

theorem unpack (inc : Increasing X A) (pay : Test.Pays G X (A.side b) n)
    (hn : n ≤ w.h) (hp : (P w).supp p < o.lo) (hq : Fix w.s q o.lo)
    (eq : Matches (w:=w) o q t)
    (dg : G.r ≤ d) (dx : X.g.r+1 ≤ d) (da : (A.side b).r+2 ≤ d)
    (g : G.holds w p t) (hx : Av X.P w x t) (gx : X.g.holds w x t)
    (hr : (form (X:=X) A n p o).rd w.s.e b x t)
    (hk : (¬ₜ (A.side b)).holds w (p,x) t) :
    w.C (w.s.pt q (t (X.g.r+1))) := by
  obtain ⟨m,Y,hm,hb,hl,a⟩ := hr
  rw [mv_e] at hm
  rw [Space.unit] at a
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
  have re (i : Nat) (hi : i ≤ X.g.r) : onSeq R t i = U.y 0 i := by
    refine (iq q i (by omega)).trans (congrArg (w.s.pt q) ?_)
    exact (eq _).trans (hb i (by omega)).symm
  have et : w.s.pt q o.lo = t 0 := eq ⟨0,by omega⟩
  have rf : Fix w.s R (t 0) := et ▸ w.s.transport q q o.lo hq
  have pi : Av P w ((P w).go I p) (U.y 0) := by
    have ht : (P w).supp p < t 0 :=
      Nat.lt_of_lt_of_le hp (Nat.le_trans (ptInfl q o.lo) (Nat.le_of_eq et))
    rw [Av, ←ie 0 (by omega)]
    exact Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict I ht)
  have xi : Av X.P w ((X.P w).go I x) (U.y 0) := by
    rw [Av, ←ie 0 (by omega)]
    exact Nat.lt_of_le_of_lt ((X.P w).bound ..) (w.s.strict I hx)
  have xr : Av X.P w x (U.y 0) := by
    rw [Av, ←re 0 (by omega)]
    exact Nat.lt_of_lt_of_le hx (ptInfl R _)
  have gi := G.same (fun i hi => ie i (Nat.le_trans hi dg)) ((G.reg w).cov _ _ I g)
  have gxi := X.g.same (fun i hi => ie i (by omega)) ((X.g.reg w).cov _ _ I gx)
  have gxr := X.g.same re ((X.g.reg w).cov _ _ R gx)
  rw [Space.fix _ _ _ _ rf hx] at gxr
  have ki := (¬ₜ (A.side b)).same (fun i hi => ie i (Nat.le_trans hi da))
    (((¬ₜ (A.side b)).reg w).cov _ _ I hk)
  have c := ((A.side b).reg w).cov _ _ q a
  have pe : (P w).go I p = (P w).go q ((P w).go m p) := by
    rw [←Space.comp,←w.s.square,Space.comp,Space.fix _ _ _ _ hq hp]
  change (A.side b).holds w ((P w).go q ((P w).go m p),(X.P w).go q x) (U.y 0) at c
  rw [←pe] at c
  have u := inc b w _ _ _ _ (X.below w q x) c
  exact w.up _ _ (Nat.le_of_lt (w.s.strict q hl))
    (pay w hn U _ _ _ pi xr xi gi gxr gxi (X.below w I x) u ki)

#print axioms unpack
end LaverCPS
