import YarnI3.NumericClosure

/-! Separation and replacement at nonstandard formula codes. The image argument first collects a graph in the ambient model. -/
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

namespace Solution
variable [IsPA M] (h : Solution A D a b) (nat : ∀ i, r (A.bar i) D)
variable {e : M → InSet r D} {p q i j m l : M}
include h

def Value (A : F1PA.Sets.Presentation r w M) (D a f : X) (p : M) (x : X) :=
  ∃ g, Reset r w D f (A.bar (num 0)) x g ∧ At r a (A.bar p) g

def Image (A : F1PA.Sets.Presentation r w M) (D a f : X) (p : M) (x y : X) :=
  r y D ∧ ∃ g z, Reset r w D f (A.bar (num 0)) x g ∧
    Reset r w D g (A.bar (num 1)) y z ∧ At r a (A.bar p) z

omit h [IsPA M] in
theorem value_def : Local r (Root id) (Value A D a f p) := by
  unfold Value
  apply Local.ex
  exact (reset_def w D (.const _) (.const _) (Var.root id).wk (Var.top _)).both
    (Local.at_ (.const _) (.const _) (Var.top _))

omit h [IsPA M] in
theorem image_def : Def₂ r (Image A D a f p) := by
  intro I Γ x y u v
  unfold Image
  apply Local.both (Local.mem v (.const _))
  apply Local.ex; apply Local.ex
  apply Local.both (reset_def w D (.const _) (.const _) u.wk.wk (Var.top id).wk)
  exact (reset_def w D (Var.top id).wk (.const _) v.wk.wk (Var.top _)).both
    (Local.at_ (.const _) (.const _) (Var.top _))

theorem value_iff (m : Realizes A D f e) (p : M) (x : InSet r D) :
    Value A D a f p x.val ↔ (h.model nat).holds p (put e (num 0) x) := by
  constructor
  · rintro ⟨g,u,t⟩
    exact (h.at_code nat (m.changed u) p).mpr t
  intro t
  obtain ⟨g,u,v⟩ := m.change (num 0) x
  exact ⟨_,u,(h.at_code nat v p).mp t⟩

theorem image_iff (m : Realizes A D f e) (p : M) (x y : InSet r D) :
    Image A D a f p x.val y.val ↔
    (h.model nat).holds p (put (put e (num 0) x) (num 1) y) := by
  constructor
  · rintro ⟨_,g,z,u,v,t⟩
    exact (h.at_code nat ((m.changed u).changed v) p).mpr t
  intro t
  obtain ⟨g,u,v⟩ := m.change (num 0) x
  obtain ⟨z,w,q⟩ := v.change (num 1) y
  exact ⟨y.property,_,_,u,w,(h.at_code nat q p).mp t⟩

theorem data (F : Frame r D) (hw : r w D) (closed : Closed r D) :
    (h.model nat).ZFData .seg := by
  constructor
  · exact (h.model nat).fixed_ok (basic F A.omega hw)
  · rintro p _ _ e ⟨f,m⟩ c
    obtain ⟨z,t⟩ := Local.set F.zf c.val (value_def (A:=A) (D:=D) (a:=a) (f:=f) (p:=p))
    have u := F.sub c.property (x:=z) (fun x l => ((t x).mp l).1)
    exact ⟨⟨z,u⟩,fun x => (t x.val).trans (and_congr Iff.rfl (h.value_iff nat m p x))⟩
  rintro p _ _ e ⟨f,m⟩ c R single
  have one (x : X) (l : r x c.val) :
      ∃ y, r y D ∧ Image A D a f p x y ∧ ∀ z, Image A D a f p x z → y = z := by
    let u : InSet r D := ⟨x,F.trans _ c.property _ l⟩
    obtain ⟨y,v,q⟩ := single u l
    refine ⟨_,y.property,(h.image_iff nat m p u y).mpr v,fun z g => ?_⟩
    exact congrArg Subtype.val (q ⟨z,g.1⟩ ((h.image_iff nat m p u ⟨z,g.1⟩).mp g)).symm
  obtain ⟨g,z,t⟩ := graph_map F.zf c.val D (P:=Image A D a f p) image_def one
  have d : Local r (Root id) (fun y => ∃ x, At r g x y) := by
    apply Local.ex
    exact Local.at_ (.const _) (Var.top _) (Var.root id).wk
  obtain ⟨L,l⟩ := d.set F.zf D
  have mL := range_in F (closed c.property z) (b:=L) (fun _ u => ((l _).mp u).2)
  refine ⟨⟨L,mL⟩,fun y => (l y.val).trans ?_⟩
  constructor
  · rintro ⟨_,x,u⟩
    obtain ⟨a₀,g₀⟩ := (t _ _).mp u
    let X₀ : InSet r D := ⟨x,F.trans _ c.property _ a₀⟩
    exact ⟨X₀,a₀,(h.image_iff nat m p X₀ y).mp g₀⟩
  rintro ⟨x,a₀,v⟩
  exact ⟨y.property,_,(t _ _).mpr ⟨a₀,(h.image_iff nat m p x y).mpr v⟩⟩

end Solution

end Numeric

end
end YarnI3
