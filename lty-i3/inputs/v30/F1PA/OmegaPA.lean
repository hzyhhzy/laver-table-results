import F1PA.InternalOmega

namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.A.Model (Ops IsPA num S add mul pow lt val sat)
open Laver.Arith (Term Form)
open LaverReflection (T Z N inc exZ ex₂ allZ eqZ memZ joinZ andS impS notZ natZ finiteZ addZ mulZ powZ)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
variable {X M : Type} [Ops M] {r : X → X → Prop} {w l v j k p : X} {n : Nat}
variable {i a b c : T} {s : Nat → X} {x y z : X}

namespace World
open LTF.A.Model (Definable Definable₂ app₁ dt_var dt_const dt_add dp_lt dp_eq dp_imp dp_ex
  sat_inst sat_iff sat_ex sat_sub val_lift)
variable (A : World X)

/-- The separation proof of induction is prior to, and independent of,
the IsPA instance for NatIn. -/
theorem induct (P : A.NatIn → Prop) (D : Definable P) (base : P A.zero)
    (step : ∀ x, P x → P (A.next x)) : ∀ x, P x := by
  have D₂ : Definable₂ (fun _ y => P y : A.NatIn → A.NatIn → Prop) := app₁ D (dt_var 1)
  obtain ⟨g,hg⟩ := A.presentation.binary _ D₂
  obtain ⟨d,hd⟩ := cut_fiber A.U A.w g A.zero.val
  have pred (x : A.NatIn) : A.rel x.val d ↔ P x :=
    (hd x.val).trans ⟨fun h => (hg A.zero x).mp h.2,
      fun h => ⟨x.property,(hg A.zero x).mpr h⟩⟩
  have closed : Ind A.rel d := by
    refine ⟨⟨_,(pred A.zero).mpr base,A.zero_ok⟩,?_⟩
    intro z zd
    let x : A.NatIn := ⟨z,((hd z).mp zd).1⟩
    exact ⟨_,(pred (A.next x)).mpr (step x ((pred x).mp zd)),A.next_ok x⟩
  exact fun x => (pred x).mp ((A.nat x) d closed)

theorem add_next (x y : A.NatIn) : add x (S y) = S (add x y) := by
  rw [A.succ_eq,A.succ_eq]
  exact A.plus_next x y

theorem lt_iff (x y : A.NatIn) : lt x y ↔ ∃ z, y = add x (S z) := by
  constructor
  · let P (y : A.NatIn) := lt x y → ∃ z, y = add x (S z)
    have d : Definable P := by
      unfold Definable P
      apply dp_imp
      · exact dp_lt (dt_const x) (dt_var 0)
      apply dp_ex
      exact dp_eq (dt_var 1) (dt_add (dt_const x) (dt_add (dt_var 0) (dt_const _)))
    apply A.induct P d _ _ y
    · exact fun h => False.elim (A.zero_ok x.val h)
    · intro i ih h
      rcases (A.next_ok i x.val).mp h with k|k
      · obtain ⟨t,e⟩ := ih k
        refine ⟨S t,?_⟩
        rw [A.add_next x (S t),A.succ_eq,← e]
      · have e := Subtype.ext k
        subst i
        refine ⟨A.zero,?_⟩
        rw [A.add_next,A.succ_eq]
        exact congrArg A.next (A.plus_zero x).symm
  · rintro ⟨z,rfl⟩
    let P := fun z : A.NatIn => lt x (add x (S z))
    have d : Definable P :=
      dp_lt (dt_const x) (dt_add (dt_const x) (dt_add (dt_var 0) (dt_const _)))
    apply A.induct P d _ _ z
    · change lt x (add x (S A.zero))
      rw [A.add_next,A.succ_eq]
      change lt x (A.next (A.plus x A.zero))
      rw [A.plus_zero]
      exact (A.next_ok x).self
    · intro i h
      change lt x (add x (S (A.next i)))
      rw [A.add_next,A.succ_eq]
      have q := (A.next_ok (add x (A.next i))).sub
      apply q
      change lt x (add x (S i)) at h
      rw [A.succ_eq] at h
      exact h

theorem pa : IsPA A.NatIn := by
  constructor
  intro n p h ρ
  cases h with
  | numeral j => exact A.num_next j
  | nz x =>
    change S (val ρ x) ≠ A.zero
    rw [A.succ_eq]
    intro e
    have mem := (A.next_ok (val ρ x)).self
    rw [e] at mem
    exact A.zero_ok _ mem
  | inj x y =>
    change S (val ρ x) = S (val ρ y) → val ρ x = val ρ y
    rw [A.succ_eq,A.succ_eq]
    intro e
    have f := A.next_ok (val ρ x)
    rw [e] at f
    exact Subtype.ext (f.inj A.U (A.next_ok _) (nice A.U A.W (A.nat _)).1)
  | add0 x => exact A.plus_zero _
  | addS x y => exact A.add_next _ _
  | mul0 x => exact A.times_zero _
  | mulS x y =>
    change A.times (val ρ x) (S (val ρ y)) = _
    rw [A.succ_eq,A.times_next]; rfl
  | pow0 x => exact A.power_zero _
  | powS x y =>
    change A.power (val ρ x) (S (val ρ y)) = _
    rw [A.succ_eq,A.power_next]; rfl
  | ldef x y =>
    rw [sat_iff,sat,sat_ex]
    simp only [sat,val,val_lift,Laver.Arith.next,LTF.A.Model.ext_zero]
    exact A.lt_iff _ _
  | induction q =>
    rw [sat,sat_inst,sat,sat,sat]
    intro base next
    let P := fun x => sat (LTF.A.Model.ext x ρ) q
    have d : Definable P := by
      apply LTF.A.Model.Cutoff.dp_sat q (fun e : Fin 1 → A.NatIn => LTF.A.Model.ext (e 0) ρ)
      intro i
      cases i using Fin.cases with
      | zero => exact dt_var 0
      | succ i => exact dt_const (ρ i)
    apply A.induct P d base
    intro i old
    have k := next i old
    rw [sat_sub] at k
    have eq : (fun t => val (LTF.A.Model.ext i ρ) (Laver.Arith.succSub _ t)) =
        LTF.A.Model.ext (S i) ρ := by
      funext t
      cases t using Fin.cases <;> rfl
    rw [eq,A.succ_eq] at k
    exact k

end World

theorem arithmetic_exists : ArithmeticExist := by
  intro X r U w W
  let A : World X := ⟨r,w,U,W⟩
  exact ⟨A.NatIn,World.ops A,A.pa,⟨A.presentation⟩⟩

theorem uniform_from_critical (d : Lemma24) : ZF.PureConsequence haltBody :=
  fixed_upper arithmetic_exists d

theorem lines_from_critical (d : Lemma24) :
    Laver.Arith.PA (.all (ZF.consequenceLine haltBody)) :=
  upper_lines arithmetic_exists d

end
end F1PA.Sets

