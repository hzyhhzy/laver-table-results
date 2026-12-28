import F1PA.ReadLogic

namespace F1PA.Reading
open LTF.A.Model
open LTF.A.Model.Sequence (Prov Read Seen Good)
open LTF.B.FromTape.Source
noncomputable section
set_option maxHeartbeats 1100000
variable {M X : Type} [Ops M] {p q a b c h i j x y z m : M} {k : Kind}

namespace Interpretation
variable (V : Interpretation M X)

/-- Semantic requirements on the work model. The formulas p are outer
codes. No elementary diagram or correctness of proof checking is assumed. -/
structure ZFData (k : Kind) : Prop where
  fixed : ∀ p, Fixed p → V.TrueAtAll p
  cut : ∀ p h, F1PA.ZF.Row k 0 [p,h] → ∀ s, V.good s → ∀ a, ∃ b, ∀ u,
    V.mem u b ↔ V.mem u a ∧ V.holds p (put s (num 0) u)
  image : ∀ p h, F1PA.ZF.Row k 0 [p,h] → ∀ s, V.good s → ∀ a,
    let F := fun u v => V.holds p (put (put s (num 0) u) (num 1) v)
    (∀ u, V.mem u a → ∃ v, F u v ∧ ∀ t, F u t → t = v) →
       ∃ b, ∀ v, V.mem v b ↔ ∃ u, V.mem u a ∧ F u v

variable [IsPA M]

theorem diff {a b : M} (h : lt a b) : a ≠ b := fun e => lt_irrefl _ (e ▸ h : lt b b)

theorem oneA (h : M) : lt (num 1) (add h (num 2)) :=
  lt_of_lt_of_le (num_lt.mpr (by decide)) (le_add_left ..)

theorem separation_valid (Z : V.ZFData k) (w : F1PA.ZF.Row k 0 [p,h]) (bh : V.Below p h) :
    V.TrueAtAll (separation h p) := by
  intro s g
  let A := add h (num 2)
  let B := S A
  have zA := lt_trans zero_lt_one (oneA h)
  have AB : lt A B := lt_succ_self _
  have zB := lt_trans zA AB
  have hb : lt h B := lt_trans (lt_add_of_pos_right _ zero_lt_two) AB
  unfold separation
  apply (V.all g _ _).mpr
  intro a
  have ga := V.update g A a
  obtain ⟨b,hb'⟩ := Z.cut p h w _ ga a
  have gb := V.update ga B b
  refine (V.exists_ ga _ _).mpr ⟨b,(V.all gb _ _).mpr ?_⟩
  intro u
  have gu := V.update gb (num 0) u
  rw [V.equiv gu,V.elt gu,V.conj gu,V.elt gu,here,away _ _ (diff zB).symm,here,
      away _ _ (diff zA).symm,away _ _ (diff AB),here]
  rw [commute _ _ _ (diff zB).symm,bh B (lt_asymm hb) _ (V.update ga _ _)]
  exact hb' u

theorem replacement_valid (Z : V.ZFData k) (w : F1PA.ZF.Row k 0 [p,h]) (bh : V.Below p h) :
    V.TrueAtAll (replacement h p) := by
  intro s g
  let A := add h (num 2)
  let B := S A
  let T := S B
  let x : M := num 0
  let y : M := num 1
  have xy : x ≠ y := diff zero_lt_one
  have yA : lt y A := oneA h
  have xA := lt_trans zero_lt_one yA
  have AB : lt A B := lt_succ_self _
  have BT : lt B T := lt_succ_self _
  have xB := lt_trans xA AB
  have yB := lt_trans yA AB
  have yT := lt_trans yB BT
  have hB : lt h B := lt_trans (lt_add_of_pos_right _ zero_lt_two) AB
  have hT := lt_trans hB BT
  unfold replacement
  apply (V.all g _ _).mpr
  intro a
  have ga := V.update g A a
  rw [V.imp ga,V.all ga,V.exists_ ga]
  intro unique
  have det : ∀ u, V.mem u a → ∃ v, V.holds p (put (put (put s A a) x u) y v) ∧
      ∀ t, V.holds p (put (put (put s A a) x u) y t) → t = v := by
    intro u hu
    have gu := V.update ga x u
    have H := unique u
    rw [V.imp gu,V.elt gu,here,away _ _ (diff xA).symm,here,V.exists_ gu] at H
    obtain ⟨v,hv⟩ := H hu
    have gv := V.update gu y v
    rw [V.conj gv,V.exists_ gv] at hv
    obtain ⟨pv,t,ht⟩ := hv
    have gt := V.update gv T t
    rw [V.conj gt,V.eqn gt,here,away _ _ (diff yT),here,V.all gt] at ht
    refine ⟨v,pv,?_⟩
    intro z pz
    have uz := ht.2 z
    have gz := V.update gt y z
    rw [V.imp gz,V.eqn gz,here,away _ _ (diff yT).symm,here] at uz
    refine (uz ?_).trans ht.1
    rw [commute _ _ _ (diff yT).symm,shadow,bh T (lt_asymm hT) _ (V.update gu _ _)]
    exact pz
  obtain ⟨b,hb⟩ := Z.image p h w _ ga a det
  have gb := V.update ga B b
  refine ⟨b,(V.all gb _ _).mpr ?_⟩
  intro v
  have gv := V.update gb y v
  rw [V.equiv gv,V.elt gv,here,away _ _ (diff yB).symm,here,V.exists_ gv,hb v]
  apply exists_congr
  intro u
  have gu := V.update gv x u
  rw [V.conj gu,V.elt gu,here,away _ _ (diff xA).symm,away _ _ (diff yA).symm,
      away _ _ (diff AB),here]
  rw [commute _ _ _ xy.symm,commute _ _ _ (diff xB).symm,commute _ _ _ (diff yB).symm,
      bh B (lt_asymm hB) _ (V.update (V.update ga _ _) _ _)]

end Interpretation

end
end F1PA.Reading

