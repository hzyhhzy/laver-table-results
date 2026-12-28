import YarnI3.UniformOracle
import F1PA.TruthPair
import F1PA.MixedArithmetic

/-! A separation construction for bounded relations on arbitrary sets and a bound for all assignments. -/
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

theorem pair_bound (Zf : PureZF r) (b D : X) : ∃ P, ∀ p x y,
    r x b → r y D → OP r p x y → r p P := by
  obtain ⟨C,h⟩ := F1PA.Sets.pair Zf b D
  obtain ⟨B,e⟩ := union Zf C
  obtain ⟨P,f⟩ := pair_space Zf B
  exact ⟨P,fun p x y hx hy => f p x y ((e x).mpr ⟨_,h.left,hx⟩) ((e y).mpr ⟨_,h.right,hy⟩)⟩

def Def₂ (r : X → X → Prop) (P : X → X → Prop) :=
  ∀ {I : Type} {Γ : Scope I X} {a b : I → X}, Var Γ a → Var Γ b →
    Local r Γ (fun e => P (a e) (b e))

theorem graph (Zf : PureZF r) (b D : X) {P : X → X → Prop} (d : Def₂ r P) :
    ∃ f, (∀ p, r p f → ∃ i, r i b ∧ ∃ x, OP r p i x) ∧
      ∀ i x, At r f i x ↔ r i b ∧ r x D ∧ P i x := by
  obtain ⟨e,space⟩ := pair_bound Zf b D
  have t : Local r (Root id) (fun p => ∃ i x, OP r p i x ∧ r i b ∧ r x D ∧ P i x) := by
    apply Local.ex; apply Local.ex
    have i := (Var.top (Γ:=Root (id : X → X)) id).wk (b:=id)
    apply Local.both (Local.op (Var.root id).wk.wk i (Var.top _))
    exact (Local.mem i (.const _)).both ((Local.mem (Var.top _) (.const _)).both (d i (Var.top _)))
  obtain ⟨f,h⟩ := t.set Zf e
  refine ⟨f,?_,fun i x => ?_⟩
  · intro p m
    obtain ⟨_,i,x,op,u,_⟩ := (h _).mp m
    exact ⟨i,u,x,op⟩
  constructor
  · rintro ⟨p,m,o⟩
    obtain ⟨_,j,y,op,u⟩ := (h _).mp m
    obtain ⟨rfl,rfl⟩ := op.inj o
    exact u
  · rintro ⟨a,c,g⟩
    obtain ⟨p,o⟩ := ordered Zf i x
    exact ⟨p,(h p).mpr ⟨space _ _ _ a c o,i,x,o,a,c,g⟩,o⟩

theorem graph_map (Zf : PureZF r) (b D : X) {P : X → X → Prop} (d : Def₂ r P)
    (u : ∀ i, r i b → ∃ x, r x D ∧ P i x ∧ ∀ y, P i y → x = y) :
    ∃ f, Maps r f b D ∧ ∀ i x, At r f i x ↔ r i b ∧ P i x := by
  obtain ⟨f,clean,e⟩ := graph Zf b D d
  refine ⟨f,⟨⟨clean,?_⟩,fun i y h => ((e i y).mp h).2.1⟩,fun i y => ?_⟩
  · intro i h
    obtain ⟨x,l,p,s⟩ := u i h
    exact ⟨x,(e _ _).mpr ⟨h,l,p⟩,fun y g => s _ ((e _ _).mp g).2.2⟩
  · rw [e]
    refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
    obtain ⟨x,l,_,s⟩ := u i h.1
    exact s _ h.2 ▸ l

theorem maps_bound (Zf : PureZF r) (b D : X) : ∃ B, ∀ f, Maps r f b D → r f B := by
  obtain ⟨P,h⟩ := pair_bound Zf b D
  obtain ⟨B,t⟩ := power_set Zf P
  refine ⟨B,fun f m => (t f).mpr ?_⟩
  intro p e
  obtain ⟨x,hx,y,o⟩ := m.1.1 p e
  exact h p x y hx (m.2 x y ⟨p,e,o⟩) o

end Numeric

end
end YarnI3
