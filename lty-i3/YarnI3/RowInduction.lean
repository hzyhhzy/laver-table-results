import YarnI3.Observed

/-! A single test for the truth condition on a row yields induction
on every internal proof tape, with no bound on its length assumed. -/
namespace YarnI3.Arithmetic
open YarnI3.Dyadic Scene
open LTF.A.Model (num lt S lt_succ lt_succ_self not_lt_zero)
open LTF.A.Model.Sequence (E V Read e_digit stable_slot)
open LTF.HUGE.Finite
open F1PA.Reading (Interpretation)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {H : Periods} {P Q : Domain H} {A : Arithmetic P} {p : A.X → Prop}

theorem Observed.strong (d : A.Observed p)
    (step : ∀ j, (∀ i, lt i j → p i) → p j) (z : A.X) : p z := by
  have h := d.prefix.induction (fun i l => (not_lt_zero i l).elim) (by
    intro j g i l
    rcases lt_succ.mp l with b|rfl
    · exact g i b
    exact step _ g) (S z)
  exact h z (lt_succ_self _)

def input := LaverReflection.digit (LaverReflection.slot 0) (LaverReflection.slot 1)
  (LaverReflection.slot 2) (LaverReflection.slot 3)

theorem input_iff {M : Type} [LTF.A.Model.Ops M] (e : Fin 4 → M) :
    E e input ↔ Read (e 3) (e 2) (e 1) (e 0) :=
  e_digit e (stable_slot (by decide : 0 < 4)) (stable_slot (by decide : 1 < 4))
    (stable_slot (by decide : 2 < 4)) (stable_slot (by decide : 3 < 4))

theorem Real.read {B c i r : A.X} {f g h k}
    (fb : A.Real B f) (gc : A.Real c g) (hi : A.Real i h) (kr : A.Real r k) :
    Read B c i r ↔ A.u.yes (fun a => Read (f a) (g a) (h a) (k a)) := by
  let v := fun {M : Type} (b c i r : M) => LTF.A.Model.ext r (LTF.A.Model.ext i
    (LTF.A.Model.ext c (LTF.A.Model.ext b Fin.elim0)))
  have t := ((((Env.nil A).extend fb).extend gc).extend hi).extend kr
  exact (input_iff (v B c i r)).symm.trans
    ((t.transfer (input 4)).trans (A.u.congr fun a => input_iff (v (f a) (g a) (h a) (k a))))

abbrev Info (H : Periods) := ((N H).prod (N H)).prod (N H)

def rowFail (D : Digits P) (T : Request (Q.prod (N H))) :
    Request (((Q.prod (Info H)).prod (N H)).prod (P.Vec 1)) :=
  let B : Request (((Q.prod (Info H)).prod (N H)).prod (P.Vec 1)) := ⟨0,fun W => {
    holds := fun _ _ x =>
      let b := x.1.1.2
      Nat.lt x.1.2 b.1.2 ∧ Read (M := Nat) b.1.1 b.2 x.1.2 ((D.get W).fn (x.2 0))
    transfer := by
      intro i j E U V x g s h
      let b := x.1.1.2
      exact ⟨h.1,((congrArg (Read (M := Nat) b.1.1 b.2 x.1.2)
        (D.stable (g.2 0) s.slot)).symm.mp h.2)⟩ }⟩
  let f : Domain.Map (((Q.prod (Info H)).prod (N H)).prod (P.Vec 1)) (Q.prod (N H)) :=
    fun W => ⟨fun x => (x.1.1.1,(D.get W).fn (x.2 0)),
      fun h => ⟨h.1.1.1,(D.get W).valid (h.2 0)⟩,
      fun h s => Prod.ext rfl (D.stable (h.2 0) s)⟩
  B.both (T.reject.pull f)

theorem Observed.row (d : A.Observed p) (B l c : A.X) :
    A.Observed fun i => lt i l → ∀ r, Read B c i r → p r := by
  obtain ⟨Q,v,T,h⟩ := d
  let info := ((A.digit B).pair (A.digit l)).pair (A.digit c)
  let args := v.pair info
  let F := rowFail A.D T
  refine ⟨_,args,Request.forbid F,fun j => ?_⟩
  rw [A.holds_iff,A.u.check_forbid]
  have event (w : Fin 1 → Name P) :
      A.u.yes (fun a => (F.test a.W).holds a.i a.U
        ((args.pair (A.digit j)).value a,a.values w)) ↔
        (lt j l ∧ Read B c j (A.point (w 0))) ∧ ¬ p (A.point (w 0)) := by
    rw [h,← A.holds_neg,A.holds_at v T.reject (A.point_real (w 0)),
      (A.refl B).read (A.refl c) (A.refl j) (A.point_real _),
      (A.refl j).lt (A.refl l),← A.u.iff_and,← A.u.iff_and]
    apply A.u.congr
    intro a
    simp only [args,info,Argument.pair_value]
    exact Iff.rfl
  constructor
  · rintro g ⟨w,k⟩
    have b := (event w).mp k
    exact b.2 (g b.1.1 _ b.1.2)
  intro g b r k
  obtain ⟨x,rfl⟩ := A.onto r
  exact Classical.byContradiction fun no => g ⟨fun _ => x,(event _).mpr ⟨⟨b,k⟩,no⟩⟩

theorem tape {Y : Type} (V : Interpretation A.X Y) (d : A.Observed (V.CheckRow .seg)) :
    Universal.TapeInduction V :=
  fun B l c => (d.row B l c).strong

end
end YarnI3.Arithmetic
