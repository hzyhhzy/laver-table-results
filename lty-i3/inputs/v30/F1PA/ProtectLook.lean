import F1PA.ProtectCut
/-! The witness W in §10.1 is chosen before the arrow D. A
single surviving coordinate gives a simultaneous copy of the
whole retained tail for *every* such arrow. -/
namespace F1PA.Protect
open LTF.A.Model
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {M W X Y : Type} [Ops M]
variable {k n m g d h t : M} {x y z u : W}
variable {P Q R T U V : W → Prop}

open F1PA.Reading F1PA.Reading.Rays

structure Look (M : Type) [Ops M] where
  rays : Rays M
  H : M
  O : M → M
  PO : M → M
  T : M → M
  b : M
  above : lt b H
  two : le (S (num 1)) b
  edge : rays.Edge H O T
  asDir : rays.Row → rays.Dir
  local_survive : ∀ q i, lt i rays.cap → lt (rays.row q i) rays.cap → rays.survives (asDir q) i
  box : rays.Row → rays.Dir → Box

namespace Look
variable (L : Look M)

def valid (w : L.rays.Row) := L.rays.fixes w (L.O (num 0)) ∧
   (∀ j, le j (num 1) → L.rays.row w (L.O j) = L.T j) ∧
    lt (L.rays.row w (L.PO L.b)) (L.T (S (num 1)))

def test : Test where
  Candidate := { w // L.valid w }
  Allowed := fun _ => { D // L.rays.survives D (L.T (S (num 1))) }
  atImage := fun w d => L.box w.val d.val

abbrev result := L.test.read

variable [IsPA M]
theorem two_le : le (S (num 1)) L.H := le_trans L.two (le_of_lt L.above)
theorem one_lt : lt (num 1) L.H := lt_of_lt_of_le (lt_succ_self (num 1)) L.two_le

theorem forward {top : M} (p : le (L.PO L.b) top) (a : lt top (L.T (num 0))) :
    ∃ w : { w // L.valid w },
      ∀ D, L.rays.survives D (L.T (S (num 1))) → L.rays.survives (L.rays.pre D w.val) top := by
  obtain ⟨w,f,s,k⟩ := L.edge.lift _ L.one_lt
  have n := L.edge.inside L.two_le
  have b : lt (L.rays.row w (L.T (num 1))) L.rays.cap := lt_of_le_of_lt k n
  have h := lt_of_lt_of_le a (L.edge.rising _ _ (zero_le _) (le_of_lt L.one_lt))
  have v : lt (L.rays.row w top) (L.T (S (num 1))) := lt_of_lt_of_le (L.rays.strict_row _ _ _ h b) k
  have t := lt_trans v n
  have j : lt (L.rays.row w (L.PO L.b)) (L.T (S (num 1))) := by
    rcases p with m|m
    · exact lt_trans (L.rays.strict_row _ _ _ m t) v
    rw [m]
    exact v
  refine ⟨⟨w,f,s,j⟩,?_⟩
  intro D d
  have u := lt_trans a (L.edge.inside (zero_le _))
  change L.rays.survives (L.rays.pre D w) top
  unfold survives
  rw [L.rays.target_pre,L.rays.apply_pre D w _ u t]
  exact survives_le d (le_of_lt v)

theorem backward (w : { w // L.valid w }) :
    ∃ q, L.rays.fixes q (L.O (num 0)) ∧
      (∀ i, le i L.b → L.rays.row q (L.O i) = L.T i) ∧
      L.rays.survives (L.asDir q) (L.T (S (num 1))) ∧
      lt (L.rays.row q (L.rays.row w.val (L.PO L.b))) (L.T (S L.b)) := by
  obtain ⟨q,f,h,k⟩ := L.edge.lift _ L.above
  have a := L.edge.inside (succ_le_of_lt L.above)
  have t := L.edge.rising _ _ L.two (le_of_lt L.above)
  have b := lt_of_le_of_lt k a
  have p : lt (L.rays.row q (L.T (S (num 1)))) L.rays.cap := by
    rcases t with p|p
    · exact lt_trans (L.rays.strict_row q _ _ p b) b
    rw [p]
    exact b
  exact ⟨q,f,h,L.local_survive _ _ (L.edge.inside L.two_le) p,
    lt_of_lt_of_le (L.rays.strict_row _ _ _ (lt_of_lt_of_le w.property.2.2 t) b) k⟩

end Look
end
end F1PA.Protect
