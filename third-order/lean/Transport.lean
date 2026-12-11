import BuildNames

set_option autoImplicit false
namespace LaverCPS
open InnerInduction
variable {P X Y : Dom}

theorem lateBind {A : Ty (P ⋄ X)} {w : Frame} {p : El P w} {t v : SeqN} {u : Nat}
    (hr : A.r+2 ≤ w.h) (e : w.edge t v) (hp : Av P w p t) (hu : u < v 0)
    (f : ∀ j x, Av X w x (onSeq j t) →
      A.holds w ((P w).go j p,x) (onSeq j t) → w.C (w.s.pt j u)) :
    A.bind.holds w p v := by
  intro j x hx ha
  obtain ⟨q,hq,he,hl⟩ := (w.hop _ _ e).2 (A.r+2) (by omega) hr
  let m := w.s.mul j q
  have ee : Before (onSeq m t) (onSeq j v) (A.r+2) :=
    fun i hi => (w.s.pt_mul _ _ _).trans (congrArg (w.s.pt j) (he i hi))
  have hpm : (P w).go m p = (P w).go j p := by
    rw [show m = w.s.mul j q from rfl, Space.comp, Space.fix _ _ _ p hq hp]
  have ha' := earlier (A.reg w) _ ee (by omega) ha
  rw [← hpm] at ha'
  have hc := f m x (by
    change (X w).supp x < onSeq m t 0
    rw [ee _ (by omega : 0 < A.r+2)];exact hx) ha'
  rw [show m = w.s.mul j q from rfl, w.s.pt_mul] at hc
  exact w.up _ _ (ptMono j (Nat.le_trans (Nat.le_of_lt (w.s.strict q hu)) hl)) hc

def arrow (a b : Ty (P ⋄ X)) := (a ⊓ₜ ¬ₜ b).bind
def equivT (a b : Ty (P ⋄ X)) := arrow a b ⊓ₜ arrow b a
def equivS (A B : Signs (P ⋄ X)) := equivT A.a B.a ⊓ₜ equivT A.b B.b

theorem Frame.weak {w : Frame} {t : SeqN} (h : w.useCol t)
    {i j} (hij : i ≤ j) (hj : j ≤ w.h) : t i ≤ t j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (w.asc _ h _ _ lt hj)

theorem realise {G : Ty P} {A : Signs (P ⋄ X)} {L : Signs (P ⋄ Y ⋄ X)}
    (s : Sat G) (h : Creates A L) :
    Sat (G.wk Y ⊓ₜ equivS (A.sub (dropY P X Y)) L) := by
  apply s.moveOn 3 (G.r+depth A+depth L+5)
  intro w hw Z p hp g
  have hd : depth A + 1 ≤ w.h := by omega
  let o := slice w (Z.y 0) (Z.good 0 (by decide)) (depth A) (by omega)
  obtain ⟨y,hy,c⟩ := h w o p hp
  have ht := Z.step 0 1 (by decide) (by decide)
  have hv := Z.step 1 2 (by decide) (by decide)
  have hs := Z.step 1 3 (by decide) (by decide)
  have gap := Z.gap (i:=2) (j:=3) (by decide) (by decide) (Nat.le_refl _)
  have ha : Av (P ⋄ Y) w (p,y) (Z.y 1) := avPair.mpr
    ⟨hp.pass ht,Nat.lt_of_le_of_lt hy (Z.gap (i:=0) (j:=1) (r:=depth A)
      (by decide) (by decide) (by omega))⟩
  have conv (b : Bool) : equivT ((A.side b).sub (dropY P X Y)) (L.side b) |>.holds w (p,y) (Z.y 3) := by
    have ra := side_le A b
    have rl := side_le L b
    have dd : 2 ≤ depth A + 1 := by omega
    have dirs (j : w.s.M) :=
      (w.hop _ _ (w.edgeMap j _ _ ht)).2 (depth A+1) dd hd
    constructor
    · apply lateBind (u:=Z.y 2 w.h) (by change max (A.side b).r ((L.side b).r+2)+2 ≤ _; omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,_⟩ := dirs j
      have cc := c j q (onSeq j (Z.y 1)) x b hq (fun i => he i.val i.isLt) hx
      have cv := w.edgeMap j _ _ hv
      have hl := cc.1 (onSeq j (Z.y 2)) (by
        change onSeq q (onSeq j (Z.y 0)) (depth A) < _
        rw [he _ (Nat.lt_succ_self _)]
        exact (w.hop _ _ cv).1 _ (by omega)) a.1
      have hz : Av (P ⋄ Y) w ((P ⋄ Y) w |>.go j (p,y)) (onSeq j (Z.y 1)) :=
        Nat.lt_of_le_of_lt (((P ⋄ Y) w).bound ..) (w.s.strict j ha)
      have hk := Ty.pass (A:=¬ₜ (L.side b)) (by change (L.side b).r+2 ≤ _;omega)
        cv (avPair.mpr ⟨hz,hx⟩) a.2
      exact w.up _ _ (ptMono j (Frame.weak (Z.good 2 (by decide))
        (by show (L.side b).r+2 ≤ w.h; omega) (Nat.le_refl _))) (Ty.close hk hl)
    · apply lateBind (u:=Z.y 2 w.h) (by change max (L.side b).r ((A.side b).r+2)+2 ≤ _; omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,hq'⟩ := dirs j
      have cc := c j q (onSeq j (Z.y 1)) x b hq (fun i => he i.val i.isLt) hx
      exact w.up _ _ (Nat.le_trans hq' (ptMono j (Nat.le_trans
        (Nat.le_of_lt ((w.hop _ _ hv).1 _ hd)) (Z.first (by decide : 2 ≤ 3)))))
        (cc.2 a.1 (unSubK _ (dropY P X Y) a.2))
  exact ⟨(p,y),ha.pass hs,Ty.pass (A:=G) (by omega) (Z.step 0 3 (by decide) (by decide)) hp g,
    conv true,conv false⟩
end LaverCPS
