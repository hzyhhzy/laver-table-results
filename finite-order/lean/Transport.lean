import Aligned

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
  exact w.up _ _ (ptMono j (Nat.le_trans (Nat.le_of_lt (w.s.strict q hu)) (hl 0 (by omega)))) hc

def arrow (g : Ty X) (a b : Ty (P ⋄ X)) :=
  (g.sub (snd P X) ⊓ₜ (a ⊓ₜ ¬ₜ b)).bind
def equivT (g : Ty X) (a b : Ty (P ⋄ X)) := arrow g a b ⊓ₜ arrow g b a
def equivS (g : Ty X) (A B : Signs (P ⋄ X)) := equivT g A.a B.a ⊓ₜ equivT g A.b B.b

theorem Frame.weak {w : Frame} {t : SeqN} (h : w.useCol t)
    {i j} (hij : i ≤ j) (hj : j ≤ w.h) : t i ≤ t j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | lt
  · exact Nat.le_refl _
  exact Nat.le_of_lt (w.asc _ h _ _ lt hj)


namespace Realisation
variable {X : Stage} {G : Ty P} {A : Signs (P ⋄ X.P)}

def depth (G : Ty P) (X : Stage) (A : Signs (P ⋄ X.P)) :=
  G.r + X.g.r + A.a.r + A.b.r + 2

theorem realise (s : Sat G) (good : Signs.Good (guarded G X.g) A) (inc : Increasing X A) :
    Sat (G.wk (Power X) ⊓ₜ equivS X.g (A.sub (dropY P X.P (Power X))) (literals P X)) := by
  obtain ⟨n,pay⟩ := Test.both good inc
  let d := depth G X A
  apply s.moveOn (n+3) (d+n+6)
  intro w hw Z p hp g
  have dn : n ≤ w.h := by omega
  have hd : d+1 ≤ w.h := by omega
  have dg : G.r ≤ d := by unfold d depth;omega
  have dx : X.g.r+1 ≤ d := by unfold d depth;omega
  let o := slice w (Z.y 0) (Z.good 0 (by omega)) d (by omega)
  let z : Object X w := ⟨form (X:=X) A n p o,form_valid inc n p o hp⟩
  have ht := Z.step 0 1 (by omega) (by omega)
  have hv := Z.step 1 (n+2) (by omega) (by omega)
  have hs := Z.step 1 (n+3) (by omega) (by omega)
  have gap := Z.gap (i:=n+2) (j:=n+3) (by omega) (by omega) (Nat.le_refl _)
  have ha : Av (P ⋄ Power X) w (p,z) (Z.y 1) :=
    avPair.mpr ⟨hp.pass ht,Z.gap (i:=0) (j:=1) (r:=d) (by omega) (by omega) (by omega)⟩
  have gt := Ty.pass (A:=G) (by omega) ht hp g
  have conv (b : Bool) :
      (equivT X.g ((A.side b).sub (dropY P X.P (Power X))) (lit P X b)).holds
        w (p,z) (Z.y (n+3)) := by
    have da : (A.side b).r + 2 ≤ d := by unfold d depth Signs.side;split <;> omega
    have dirs (j : w.s.M) :=
      (w.hop _ _ (w.edgeMap j _ _ ht)).2 (d+1) (by omega) hd
    have moved (j : w.s.M) :
        (move j z).val = form (X:=X) A n ((P w).go j p) (mv j o) :=
      form_shift A n p o j
    have hpj (j : w.s.M) : (P w).supp ((P w).go j p) < (mv j o).lo :=
      Nat.lt_of_le_of_lt ((P w).bound ..) (w.s.strict j hp)
    constructor
    · apply lateBind (u:=Z.y (n+2) w.h)
        (by change max X.g.r (max (A.side b).r (X.g.r+1+2))+2 ≤ _;omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,_⟩ := dirs j
      have cv := w.edgeMap j _ _ hv
      obtain ⟨h,hf,hb,hl⟩ := (w.hop _ _ cv).2 (X.g.r+1) (by omega) (by omega)
      let U := (Z.lift j).part 1 n (by omega)
      have lt : U.y n w.h < onSeq j (Z.y (n+2)) 0 :=
        w.s.strict j (Z.gap (i:=1+n) (j:=n+2) (by omega) (by omega) (Nat.le_refl _))
      have hz : Av (P ⋄ Power X) w (((P ⋄ Power X) w).go j (p,z)) (onSeq j (Z.y 1)) :=
        Nat.lt_of_le_of_lt (((P ⋄ Power X) w).bound ..) (w.s.strict j ha)
      have hk := Ty.pass (A:=¬ₜ (lit P X b)) (by change X.g.r+1+2 ≤ _;omega)
        cv (avPair.mpr ⟨hz,hx⟩) a.2.2
      apply w.up _ _ (ptMono j (Frame.weak (Z.good (n+2) (by omega))
        (by show X.g.r+1+2 ≤ w.h;omega) (Nat.le_refl _)))
      apply Ty.close (A:=lit P X b) hk
      change (move j z).val.rd _ _ _ _
      rw [moved]
      exact pack (A:=A) (X:=X) (hpj j) hq (fun i => he i.val i.isLt)
        h hf hb (hl 0 (by omega)) U rfl lt hx a.2.1
    · apply lateBind (u:=Z.y (n+2) w.h)
        (by change max X.g.r (max (X.g.r+1) ((A.side b).r+2))+2 ≤ _;omega) hs ha gap
      intro j x hx a
      obtain ⟨q,hq,he,hl⟩ := dirs j
      have hr : (move j z).val.rd w.s.e b x (onSeq j (Z.y 1)) := a.2.1
      rw [moved] at hr
      have ans := unpack inc (pay b) dn (hpj j) hq
        (t:=onSeq j (Z.y 1)) (fun i => he i.val i.isLt) dg dx da
        ((G.reg w).cov _ _ j gt) hx a.1 hr (unSubK _ (dropY P X.P (Power X)) a.2.2)
      exact w.up _ _ (Nat.le_trans (hl (X.g.r+1) (by omega))
        (ptMono j (Nat.le_trans (Nat.le_of_lt ((w.hop _ _ hv).1 _ hd))
          (Z.first (by omega : n+2 ≤ n+3))))) ans
  exact ⟨(p,z),ha.pass hs,Ty.pass (A:=G) (by omega)
    (Z.step 0 (n+3) (by omega) (by omega)) hp g,conv true,conv false⟩

end Realisation
end LaverCPS
