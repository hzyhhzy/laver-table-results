import YarnI3.NumericImages
import F1PA.OmegaPA

/-! Package the internal packet stream as a single map. The model used to read it may be a rank segment with an isomorphic rather than definitionally identical arithmetic. -/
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

namespace Numeric
open LTF.A.Model (Ops IsPA num add S mul lt le pair pow le_refl le_trans zero_le lt_succ_self)
open LTF.B.FromTape.Source (equal member impS negS allS)
open F1PA.Reading (Interpretation put here away)
variable {M I : Type} [Ops M] {w v k u b f g x y z l D V j a q : X} {Γ : Scope I X}
  {A : F1PA.Sets.Presentation r w M}

open Universal
open LTF.HUGE.Rows (plain TheoremAt)
open scoped F1PA.Sets.World

structure Challenge (M : Type) [Ops M] where
  q : M
  f : M → M
  proof : TheoremAt plain (denyCode q)
  edge : ∀ i, Confirm q (f i) (f (S i))

namespace Challenge

theorem from_real {W : World X} {R : W.NatIn → W.NatIn → Prop}
    (rep : Inner.Represented W R) (g : Good R) :
    ∃ (c : Challenge W.NatIn) (F : X), Maps W.rel F W.w W.w ∧
      ∀ i : W.NatIn, At W.rel F i.val (c.f i).val := by
  letI : IsPA W.NatIn := W.pa
  obtain ⟨q,f,d,e,t⟩ := g.extract
  obtain ⟨F,maps,hit⟩ := Inner.project W rep Packet.head_def f e
  exact ⟨⟨q,f,d,t⟩,F,maps,hit⟩

theorem unreadable [IsPA M] {P : Fm} (q : M) (f : M → M)
    (proof : TheoremAt plain (denyFrom P q))
    (edge : ∀ i, Confirm q (f i) (f (S i)))
    (V : Interpretation M X) (z : V.ZFData .seg) (ind : TapeInduction V)
    (start : ∃ s, V.good s)
    (valid : ∀ s : Nat → X, Omega V.mem (s 2) → Maps V.mem (s 3) (s 2) (s 2) → Holds V.mem s P)
    {Ω F : X} (W : Omega V.mem Ω) (maps : Maps V.mem F Ω Ω)
    (full : ∀ i, V.mem i Ω → ∃ k, i = V.name k)
    (hit : ∀ k, At V.mem F (V.name k) (V.name (f k))) : False := by
  have Zf := V.pure start z
  obtain ⟨s,gs⟩ := start
  let a := put (put s (num 2) Ω) (num 3) F
  have ga : V.good a := V.update (V.update gs _ _) _ _
  have h : Holds V.mem (restrict a) P := by
    apply valid
    · simp only [a,restrict_put]
      exact W
    simp only [a,restrict_put]
    exact maps
  apply denialFrom V ga (theorem_sound V z ind proof) h
  intro i j x y u guardH
  have gi := V.update ga (num 4) i
  have gj := V.update gi (num 5) j
  have gx := V.update gj (num 0) x
  have gy := V.update gx (num 1) y
  simp only [u,a,restrict_put] at guardH
  have hg : V.mem i Ω ∧ Succ V.mem i j ∧ At V.mem F i x ∧ At V.mem F j y := guardH
  obtain ⟨k,rfl⟩ := full i hg.1
  have eqj : j = V.name (S k) := hg.2.1.unique Zf (V.succ k)
  apply confirm_sound V z ind (edge k) gy
  · rw [away _ _ (show (num 0 : M) ≠ num 1 by simp [LTF.A.Model.num_inj]),here]
    exact maps.1.unique hg.2.2.1 (hit k)
  rw [here]
  exact maps.1.unique hg.2.2.2 (eqj.symm ▸ hit (S k))

variable [IsPA M] (C : Challenge M)
include C

theorem rules_out (V : Interpretation M X) (z : V.ZFData .seg) (ind : TapeInduction V)
    (start : ∃ s, V.good s) (ac : ChoiceIn V.mem) (large : I3 V.mem)
    {Ω F : X} (W : Omega V.mem Ω) (maps : Maps V.mem F Ω Ω)
    (full : ∀ i, V.mem i Ω → ∃ k, i = V.name k)
    (hit : ∀ k, At V.mem F (V.name k) (V.name (C.f k))) : False :=
  unreadable C.q C.f C.proof C.edge V z ind start
    (fun _ a m => head_true.mpr ⟨ac,large,a,m⟩) W maps full hit

end Challenge

theorem lower_omega (F : Frame r D) (W : Omega r w) (hw : r w D) :
    Omega (Rel r D) ⟨w,hw⟩ := by
  intro x
  constructor
  · intro l b v
    exact (W _).mp l b.val ((F.ind b).mp v)
  exact fun h => h _ ((F.ind _).mpr (omega_ind F.zf W))

theorem rank_pure [IsPA M] (A : F1PA.Sets.Presentation r w M) (F : Frame r D)
    (hw : r w D) (closed : Closed r D) : PureZF (Rel r D) := by
  obtain ⟨a,b,h⟩ := solution A D
  let n := fun i => F.trans _ hw _ (A.mem i)
  exact (h.model n).pure (h.start n) (h.data n F hw closed)

theorem rank_no_i3 [IsPA M] (A : F1PA.Sets.Presentation r w M) (F : Frame r D)
    (hw : r w D) (closed : Closed r D) (C : Challenge M)
    (maps : Maps r f w w) (hit : ∀ i, At r f (A.bar i) (A.bar (C.f i)))
    (ac : ChoiceIn (Rel r D)) : ¬ I3 (Rel r D) := by
  obtain ⟨a,b,h⟩ := solution A D
  let n := fun i => F.trans _ hw _ (A.mem i)
  intro i3
  have m := F.maps_mem hw hw maps
  refine C.rules_out (h.model n) (h.data n F hw closed) (h.induction n) (h.start n)
    ac i3 (lower_omega F A.omega hw) ((F.maps ⟨f,m⟩ _ _).mpr maps) ?_ ?_
  · intro i l
    obtain ⟨k,t⟩ := A.full i.val l
    exact ⟨k,Subtype.ext t⟩
  exact fun k => (F.graph ..).mpr (hit k)

end Numeric

end
end YarnI3
