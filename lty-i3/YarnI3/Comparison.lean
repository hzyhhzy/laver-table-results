import YarnI3.Protection
import YarnI3.Certificate
import YarnI3.Standard

/-! The ordinal comparison, with the proof predicate and all quantifiers explicit.
The index family contains every proof, before any soundness premise is used.
-/
namespace YarnI3
open YarnI3.Dyadic
noncomputable section

structure Checked where
  D : Presentation
  code : Nat
  valid : D.Proves code

def Sound : Prop := ∀ p : Checked, p.D.sound

theorem sound_of_models (m : RealModels) : Sound :=
  fun p => real_sound m p.D p.valid

def orders (S : Sound) (p : Checked) : WO := p.D.order (S p)

def PTO (S : Sound) := WO.typeOf (WO.sup (orders S))

def LTY (H : Periods) (wf : WellFounded (yarn H).lt) :=
  WO.typeOf ((yarn H).order wf)

def Target : Prop :=
  ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound), PTO S < LTY H wf

theorem PTO_le_iff (S : Sound) (B : WO.Ordinal) :
    PTO S ≤ B ↔ ∀ p, WO.typeOf (orders S p) ≤ B :=
  WO.supremum_spec (orders S) B

theorem WO.cut_mono {A : WO} {x y : A.α} (h : A.rel x y) : A.cut x ≤ A.cut y :=
  ⟨⟨fun a => ⟨a.val,A.lin.trans a.property h⟩,fun p => p⟩⟩

variable (H : Periods) (wf : WellFounded (yarn H).lt)

theorem strict_iff_anchor (S : Sound) :
    PTO S < LTY H wf ↔ ∃ m : Nat, ∀ p,
      orders S p ≤ ((yarn H).order wf).cut (anchor H m) := by
  unfold PTO LTY
  rw [WO.type_lt, WO.sup_lt_iff]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨m,q⟩ := anchors_cofinal H x
    exact ⟨m,fun p => WO.le_trans (h p) (WO.cut_mono (A := (yarn H).order wf) q)⟩
  rintro ⟨m,h⟩
  exact ⟨_,h⟩

/-- The witness height and starting time may depend on the proof.
Only the orbit offset m has to work for all proofs. -/
def ExclusionAt (m : Nat) (D : Presentation) :=
  ∃ h s b, 6 ≤ h ∧ time h 0 ≤ s ∧ b ≤ c H (s+m) ∧
    ¬ (budget H h).Terminal D.lt D.need s b

def UniformExclusion := ∃ m, ∀ p : Checked, ExclusionAt H m p.D

theorem Tower.Budget.wf_of_exclusion {T : Tower} (P : T.Budget)
    (well : WellFounded T.lt) {X : Type} {r : X → X → Prop}
    {need : Nat → X → X → Nat} {s b₀ : Nat}
    (no : ¬ P.Terminal r need s b₀) : WellFounded r := by
  apply wf_by_chains
  intro f desc
  suffices ∀ x : T.Point, ∀ t b n, P.Trace r need s b₀ t b n f → x = T.pt t b → False from
    this _ s b₀ 0 (.start f) rfl
  intro x
  induction x using well.induction with
  | h x ih =>
    rintro t b n q rfl
    rcases Nat.lt_or_ge (P.floor t) b with l|l
    · obtain ⟨v,k⟩ := P.choose_later need f t
      exact ih _ (P.lower l (Nat.le_of_lt k.1)) v _ _
        (q.extend l (fun _ _ => rfl) (fun i _ => desc i) k) rfl
    exact no ⟨_,_,_,_,q,l⟩

include wf in
theorem sound_of_exclusion (linear : ∀ p : Checked, Linear p.D.lt)
    (e : UniformExclusion H) : Sound := by
  obtain ⟨_,k⟩ := e
  intro p
  obtain ⟨h,_,_,_,_,_,no⟩ := k p
  exact ⟨linear p,(budget H h).wf_of_exclusion wf no⟩

theorem bound_at {m : Nat} {D : Presentation} (q : D.sound) (e : ExclusionAt H m D) :
    D.order q ≤ ((yarn H).order wf).cut (anchor H m) := by
  obtain ⟨h,s,b,_,_,l,no⟩ := e
  have k := (budget H h).bound_of_exclusion wf (D.order q) D.need s b no
  rw [anchor_at H s m]
  rcases Nat.eq_or_lt_of_le l with rfl | g
  · exact k
  exact WO.le_trans k (WO.cut_mono (A := (yarn H).order wf) (((yarn H).at_lt _).mpr g))

theorem LTY_gt_PTO_of_exclusion (S : Sound) (e : UniformExclusion H) :
    PTO S < LTY H wf := by
  obtain ⟨m,q⟩ := e
  exact (strict_iff_anchor H wf S).mpr ⟨m,fun p => bound_at H wf (S p) (q p)⟩

include H wf in
/-- One model suffices for linearity on standard numbers. Well-foundedness
of each individual presentation is derived from the exclusion test. -/
theorem target_of_exclusion {X : Type} (A : F1PA.Sets.World X)
    (zf : LTF.B.Satisfies A.rel .zf) (ac : ChoiceIn A.rel) (large : I3 A.rel)
    (e : UniformExclusion H) : Target := by
  have l (p : Checked) : Linear p.D.lt :=
    Presentation.linear_standard A p.D (p.D.proof_sound p.valid zf ac large).1
  have S := sound_of_exclusion H wf l e
  exact ⟨H,wf,S,LTY_gt_PTO_of_exclusion H wf S e⟩

end
end YarnI3
