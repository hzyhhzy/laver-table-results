import Placed
import FactorWalk
set_option maxHeartbeats 3400000

noncomputable section
open Cardinal Set
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ThreeHuge.Tree
universe u
variable {O : Type u} [LinearOrder O] [OrderTop O] [OrderBot O] [WellFoundedLT O]
variable {a b : Tree O} {x z t : O}

open Q5Bounds.FiniteTable
namespace Chart
variable (C : Chart O)
local notation "J" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m
local notation "j" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 1
local notation "B" => Q5Bounds.FiniteTable.act Q5Bounds.tables C.m 2
set_option quotPrecheck false

open Q5Bounds.FiniteTable.JWindow
local infixl:70 " ⋆ " => (Q5Bounds.tables C.m).mul
local notation "H" => (J 1 15)
local notation "σ" => signature C.m


local infixl:65 " ⊚ " => (Q5Bounds.tables C.m).comp

theorem activeStep {i b x y d : Nat} (lo : 1 ≤ i) (hi : i ≤ 32)
    (xy : x < y) (yd : y < d) (dh : d ≤ H) (fit : J (i ⋆ b) d ≤ H)
    (sh : C.Active x y d) :
    C.Active (J (i ⋆ b) x) (J (i ⋆ b) y) (J (i ⋆ b) d) := by
  have up : d ≤ J (i ⋆ b) d := le_act Q5Bounds.tables C.m _ d (dh.trans C.belowH.le)
  rcases sh with ⟨l,h⟩|⟨l,h⟩|⟨p,h⟩
  · have q := C.holds8 lo hi ((act_mono Q5Bounds.tables C.m _ h).trans fit)
    exact .inl ⟨(fixes_below_signature Q5Bounds.tables C.m _ _ (l.trans_le q)).trans_lt l,h.trans up⟩
  · have q := C.holds12 lo hi ((act_mono Q5Bounds.tables C.m _ h).trans fit)
    exact .inr (.inl ⟨(fixes_below_signature Q5Bounds.tables C.m _ _ (l.trans_le q)).trans_lt l,h.trans up⟩)
  exact .inr (.inr ⟨C.placeStep (b:=b) lo hi rfl xy (xy.trans yd) yd h dh p fit, h.trans up⟩)

theorem classifyWalk {c : Nat} (path : Walk Q5Bounds.tables C.m c)
    (cut : J c C.K ≤ H) : C.Classifies c := by
  induction path with
  | nil =>
    left
    intro t l
    exact fixes_below_signature Q5Bounds.tables C.m _ _ ((l.trans_lt (C.earlier (by decide))).trans_eq
      (signature_zero _).symm)
  | @step i b c l h _ ih =>
    rw [act_composition] at cut
    have grow := le_act Q5Bounds.tables C.m (i ⋆ b) _ (act_le Q5Bounds.tables C.m c C.K)
    have cap := grow.trans cut
    have ord4 : 4 < 8 := by decide
    have ord8 : 8 < C.K := lt_trans (by decide : 8 < 16) C.kTop
    have c8 := act_strict_below_cap Q5Bounds.tables C.m c _ _ ord8 (cap.trans_lt C.belowH)
    have c4 := act_strict_below_cap Q5Bounds.tables C.m c _ _ ord4 (c8.trans (cap.trans_lt C.belowH))
    have e := le_act Q5Bounds.tables C.m c C.K C.hK.le
    have a := (act_mono Q5Bounds.tables C.m (i ⋆ b) e).trans cut
    have eq (t : Nat) : J ((i ⋆ b) ⊚ c) t = J (i ⋆ b) (J c t) :=
      act_composition Q5Bounds.tables C.m _ _ _
    rcases ih cap with fix |⟨expensive,sh⟩
    · rcases C.single l h rfl a with fix' |⟨big,w⟩
      · exact .inl fun t ht => by rw [eq,fix t ht,fix' t ht]
      right
      rw [eq,eq,eq,eq,fix 4 (by decide),fix 8 le_rfl]
      have t := le_act Q5Bounds.tables C.m c (j 8) (act_le ..)
      refine ⟨big.trans_le (act_mono Q5Bounds.tables C.m _ t),?_⟩
      have u := act_mono Q5Bounds.tables C.m (i ⋆ b) e
      exact w.imp (fun k => ⟨k.1,k.2.trans u⟩)
        (Or.imp (fun k => ⟨k.1,k.2.trans u⟩) (fun k => ⟨k.1,k.2.trans u⟩))
    right
    rw [eq,eq,eq,eq]
    exact ⟨expensive.trans_le (le_act Q5Bounds.tables C.m _ _ (act_le ..)),
      C.activeStep l h c4 c8 cap cut sh⟩

#print axioms classifyWalk

theorem activeObstruct {a i y x d b r : Nat} (lo : 1 ≤ i) (hi : i ≤ 32)
    (ps : C.Active x y a) (ad : a ≤ d) (ok : J (i ⋆ b) d ≤ H)
    (xr : x < r) (ry : r < y) (yd : y < d) (s : σ (i ⋆ b) = r) : False := by
  have le : d ≤ H := by
    have f := (le_act Q5Bounds.tables C.m (i ⋆ b) C.m le_rfl)
    by_cases e : d ≤ C.m
    · exact (le_act Q5Bounds.tables C.m (i ⋆ b) d e).trans ok
    exact False.elim (C.belowH.not_ge
      (f.trans ((act_mono Q5Bounds.tables C.m _ (lt_of_not_ge e).le).trans ok)))
  rcases ps with ⟨l,h⟩|⟨l,h⟩|⟨⟨w,v,t,gt,e⟩,h⟩
  · have p := C.holds8 lo hi ((act_mono Q5Bounds.tables C.m _ (h.trans ad)).trans ok)
    exact (ry.trans l).not_ge (p.trans_eq s)
  · have p := C.holds12 lo hi ((act_mono Q5Bounds.tables C.m _ (h.trans ad)).trans ok)
    exact (ry.trans l).not_ge (p.trans_eq s)
  have k := gt.trans (xr.trans (ry.trans (yd.trans_le le)))
  rcases eq_or_lt_of_le lo with hn|hn
  · subst i
    have q := ry.trans (e.trans_lt (C.nineImage t k.le))
    rw [act_application] at gt
    exact C.Jband (gt.trans xr) q s
  have rle := ry.trans (yd.trans_le le)
  by_cases p : j 9 ≤ d
  · exact rle.not_ge ((C.head2 hn hi ((act_mono Q5Bounds.tables C.m _ p).trans ok)).le.trans_eq s)
  rw [act_application] at gt
  have high : 8 < σ w := by
    by_contra! h'
    have u := act_gt_input Q5Bounds.tables C.m w 8 h' (C.earlier (by decide))
    exact p ((act_mono Q5Bounds.tables C.m 1 u).trans
      (gt.trans (xr.trans (ry.trans yd))).le)
  have f : v < σ (1 ⋆ w) := by
    rw [signature_mul]
    exact (t.trans C.b12j9).trans_le (act_mono Q5Bounds.tables C.m 1 high)
  rw [fixes_below_signature Q5Bounds.tables C.m _ _ f] at e
  have st := C.holdsB hn hi ((act_mono Q5Bounds.tables C.m _ (h.trans ad)).trans ok)
  exact (ry.trans (e.trans_lt t)).not_ge (st.trans_eq s)

theorem noWalk {c g y x d r : Nat}
    (cl : Walk Q5Bounds.tables C.m c) (gl : Walk Q5Bounds.tables C.m g)
    (e : y = c ⋆ 1) (src : J c 2 < x) (dst : x < J c 4)
    (link : J y x = r) (lift : J c 4 < r) (pay : J y r ≤ d)
    (top : d ≤ H) (sig : σ g = r) : H < J g d := by
  apply lt_of_not_ge
  intro ok
  have ev (t : Nat) : J y (J c t) = J c (j t) := by rw [e,act_application]
  have paid : J c C.K ≤ d :=
    (ev 4).ge.trans ((act_mono Q5Bounds.tables C.m y lift.le).trans pay)
  have cut := paid.trans top
  have base : C.K ≤ d := (le_act Q5Bounds.tables C.m _ _ C.hK.le).trans paid
  have rm : r < C.m := by
    by_contra! h
    exact C.belowH.not_ge ((le_act Q5Bounds.tables C.m y _ le_rfl).trans
      ((act_mono Q5Bounds.tables C.m y h).trans (pay.trans top)))
  obtain ⟨i,b,lo,hi,s,p⟩ := firstMover gl (sig.trans_lt rm)
  have f := (p d).trans ok
  rcases C.classifyWalk cl cut with fix|⟨cost,w⟩
  · have t : j 3 = 8 := aux17 C.h17.le (by decide) (by decide) (by decide +kernel) (by decide)
    have l := ev 3
    rw [fix 3 (by decide),t,fix 8 le_rfl] at l
    rw [fix 2 (by decide)] at src
    rw [fix 4 (by decide)] at dst
    rw [show x = 3 by omega] at link
    have r8 := (s.trans sig).trans (link.symm.trans l)
    have b8 := C.kTop
    have h := C.obstruct (b:=b) lo hi (by omega) (by omega)
    exact h.not_ge ((act_mono Q5Bounds.tables C.m _ base).trans f)
  have small : r < J c 8 := by
    by_contra! u
    exact cost.not_ge ((ev 8).ge.trans ((act_mono Q5Bounds.tables C.m _ u).trans (pay.trans top)))
  have cap := (act_strict_below_cap Q5Bounds.tables C.m c 8 C.K
    ((by decide : 8 < 16).trans C.kTop) (cut.trans_lt C.belowH)).trans_le paid
  exact C.activeObstruct lo hi w paid f lift small cap (s.trans sig)
#print axioms noWalk

end Chart
end ThreeHuge.Tree
