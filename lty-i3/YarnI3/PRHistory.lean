import YarnI3.PREngine

/-! Internal computation on arbitrary omega elements. For uniqueness, a least point of disagreement of two set graphs would give an earlier one. -/
namespace YarnI3
open F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B LTF.B.Fm
open LaverReflection (N T Z)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
variable {X Y U : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : U → U → Prop}

namespace Bounded
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl add mul pow DP DT Definable Definable₂
  dt_var dt_const dt_add dt_mul dt_pow dp_eq dp_lt dp_and dp_or dp_imp dp_all dp_ex dp_not)
open scoped F1PA.Sets.World LTF.HUGE.Finite
attribute [local instance] World.pa
variable {M : Type} [Ops M] [IsPA M] {n k : Nat}

variable (A : World X)

theorem iterate_world {B : X → Prop} {F : X → X → X → Prop}
    (a : A.NatIn → A.NatIn) (da : Definable₂ (fun i y => a i = y))
    (h0 : ∀ z, B z ↔ z = (a (num 0)).val)
    (hs : ∀ (i : A.NatIn) z, F i.val (a i).val z ↔ z = (a (S i)).val)
    (m : A.NatIn) (z : X) : Iterate A.rel B F m.val z ↔ z = (a m).val := by
  obtain ⟨g,G,p⟩ := history A a da m
  constructor
  · rintro ⟨d,f,o,md,H,O,⟨x,hx,fx⟩,fz,step⟩
    have eq := md.unique A.U (A.presentation.next m)
    subst d
    apply Classical.byContradiction
    intro ne
    obtain ⟨D,U⟩ := cut_Diff A.U (S m).val f g
    have fail := (U m.val).mpr ⟨md.self,z,_,fz,p m (le_refl _),ne⟩
    obtain ⟨j,hj,low⟩ := foundation A.U fail
    obtain ⟨jd,u,v,q,t,uv⟩ := (U j).mp hj
    let b : A.NatIn := ⟨j,(nice A.U A.W (A.nat (S m))).2.1 _ jd⟩
    have bm : le b m := LTF.A.Model.lt_succ.mp (show lt b (S m) from jd)
    have bad (e : At A.rel f b.val (a b).val) := uv ((H.unique q e).trans (G.unique (p b bm) t))
    apply bad
    rcases LTF.A.Model.zero_or_succ b with e|⟨i,e⟩
    · rw [e,← (h0 _).mp hx]
      rw [O.unique A.U A.zero_ok] at fx
      exact fx
    have im : lt i m := lt_of_lt_of_le (lt_succ_self i) (by rwa [e] at bm)
    obtain ⟨k,u',v',s,l,r',st⟩ := step i.val im
    have same : u' = (a i).val := by
      apply Classical.byContradiction
      exact fun c => low i.val (show A.rel i.val b.val from e.symm ▸ (A.presentation.next i).self)
        ((U _).mpr ⟨md.sub _ im,u',_,l,p _ (le_of_lt im),c⟩)
    rw [same] at st
    rw [e,← (hs i _).mp st]
    rw [s.unique A.U (A.presentation.next i)] at r'
    exact r'
  rintro rfl
  refine ⟨_,_,_,A.presentation.next m,G,A.zero_ok,⟨_,(h0 _).mpr rfl,p _ (zero_le _)⟩,
    p _ (le_refl _),?_⟩
  intro t ht
  let i : A.NatIn := ⟨t,(nice A.U A.W (A.nat m)).2.1 _ ht⟩
  have h : lt i m := ht
  exact ⟨_,_,_,A.presentation.next i,p i (le_of_lt h),p _ (LTF.A.Model.succ_le_of_lt h),
    (hs i _).mpr rfl⟩

def world : Engine A.NatIn where
  run := Actual A
  zero x z := ⟨fun h => F1PA.Sets.Empty.unique A.U h A.zero_ok,fun e => e.symm ▸ A.zero_ok⟩
  arg x i z := eq_comm
  succ := by
    intro n x p u h z
    rw [PR.Graph]
    unfold Actual at h
    simp only [h,exists_eq_left]
    exact ⟨fun t => t.unique A.U (A.presentation.next u),fun e => e.symm ▸ A.presentation.next u⟩
  rename := by
    intro n k p x u f h z
    rw [graph_rename]
    exact h z
  loop := by
    intro n x p q d m a da hp hq step z
    rw [PR.Graph]
    unfold Actual at hp hq step
    simp only [hp,exists_eq_left]
    apply iterate_world A a da hq
    intro i y
    have h := step i y
    rw [Inner.values_cons,Inner.values_cons] at h
    exact h

end Bounded

end
end YarnI3
