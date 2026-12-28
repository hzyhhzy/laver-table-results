import YarnI3.NumericInduct
import F1PA.InnerZF
import F1PA.FixedAxioms

/-! Rank closure for the reader. The only additional closure condition concerns functions from members of D with arbitrary values in D. -/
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

def Closed (r : X → X → Prop) (D : X) :=
  ∀ ⦃x f⦄, r x D → Maps r f x D → r f D

theorem union_in (F : Frame r D) (m : r x D)
    (u : ∀ z, r z b ↔ ∃ y, r y x ∧ r z y) : r b D := by
  obtain ⟨_,l,v⟩ := F.ht
  obtain ⟨a,t,i,h,p⟩ := v.down F.zf l m
  have tr := h.transitive (l.1.2.1 _ i)
  apply v.lift F.zf l.1 i h
  intro z k
  obtain ⟨y,e,s⟩ := (u z).mp k
  exact tr _ (tr _ p _ e) _ s

theorem power_in (F : Frame r D) (m : r x D)
    (u : ∀ z, r z b ↔ Sub r z x) : r b D := by
  obtain ⟨_,l,v⟩ := F.ht
  obtain ⟨a,t,i,h,p⟩ := v.down F.zf l m
  obtain ⟨j,jl,q⟩ := l.2.2 _ i
  obtain ⟨E,d⟩ := v.lower F.zf l.1 jl
  apply v.lift F.zf l.1 jl d
  intro z k
  apply d.lift F.zf (l.1.lower jl) q h
  exact fun _ e => h.transitive (l.1.2.1 _ i) _ p _ ((u z).mp k _ e)

theorem range_in (F : Frame r D) (m : r f D)
    (u : ∀ z, r z b → ∃ y, At r f y z) : r b D := by
  obtain ⟨_,l,v⟩ := F.ht
  obtain ⟨a,t,i,h,p⟩ := v.down F.zf l m
  apply v.lift F.zf l.1 i h
  intro z k
  obtain ⟨y,e⟩ := u z k
  exact (e.inside (h.transitive (l.1.2.1 _ i)) p).2

theorem omega_ind (U : PureZF r) (h : Omega r w) : Ind r w := by
  obtain ⟨x,hx⟩ := F1PA.Sets.empty U w
  refine ⟨⟨x,h.zero U hx,hx⟩,?_⟩
  intro y m
  obtain ⟨z,t⟩ := F1PA.Sets.succ U y
  exact ⟨z,h.next U m t,t⟩

theorem basic (F : Frame r D) (W : Omega r w) (hw : r w D) :
    Interpretation.Basic (Rel r D) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply F1PA.Sets.ext F.zf
    exact fun z => ⟨fun p => (h ⟨_,F.trans _ x.property _ p⟩).mp p,
      fun p => (h ⟨_,F.trans _ y.property _ p⟩).mpr p⟩
  · obtain ⟨z,k⟩ := F1PA.Sets.empty F.zf w
    exact ⟨⟨_,F.zero_mem k⟩,(F.empty _).mpr k⟩
  · intro x y
    obtain ⟨z,t⟩ := F1PA.Sets.pair F.zf x.val y.val
    exact ⟨⟨_,F.pair_mem x.property y.property t⟩,(F.pair ..).mpr t⟩
  · intro x
    obtain ⟨y,t⟩ := union F.zf x.val
    refine ⟨⟨y,union_in F x.property t⟩,fun z => (t z.val).trans ?_⟩
    exact ⟨fun ⟨u,m,q⟩ => ⟨⟨_,F.trans _ x.property _ m⟩,m,q⟩,fun ⟨u,m,q⟩ => ⟨_,m,q⟩⟩
  · intro x
    obtain ⟨y,t⟩ := power_set F.zf x.val
    exact ⟨⟨y,power_in F x.property t⟩,fun z => (t z.val).trans (F.subset z x).symm⟩
  · exact ⟨⟨w,hw⟩,(F.ind _).mpr (omega_ind F.zf W)⟩
  intro x n
  obtain ⟨z,m⟩ := Classical.not_forall.mp n
  have e := Classical.not_not.mp m
  obtain ⟨y,k,u⟩ := foundation F.zf e
  exact ⟨⟨_,F.trans _ x.property _ k⟩,k,fun _ l => u _ l⟩

end Numeric

end
end YarnI3
