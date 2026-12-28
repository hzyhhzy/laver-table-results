import F1PA.CutObserved
/-! A hierarchy below an ordinal with all earlier values bounded
by an existing set. Foundation is applied to definable sets in
the target model, never to the external membership relation. -/
namespace F1PA.Sets.OldRank
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B (Fm holds_iffF holds_exF holds_andF)
open LTF.B.Fm (Holds setAt)
open LaverReflection (T Z N)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
variable {X : Type} {r : X → X → Prop} {x y z a b c d e f g h k i j l m n o p s t u v w Y V : X}


def Prior (r : X → X → Prop) (Y l : X) :=
  ∀ i, r i l → ∃ a, r a Y ∧ Level r i a

theorem graph (U : PureZF r) (O : Ordinal r l) (B : Prior r Y l) :
    ∃ f, Fn r f l ∧ ∀ i a, At r f i a ↔ r i l ∧ Level r i a := by
  obtain ⟨p,k⟩ := pair U l Y
  obtain ⟨d,c⟩ := union U p
  obtain ⟨pool,cap⟩ := pair_space U d
  have localDef : Local r (Root id)
      (fun z => ∃ i a, OP r z i a ∧ r i l ∧ Level r i a) := by
    apply Local.ex
    apply Local.ex
    apply Local.both (Local.op (Var.root id).wk.wk (Var.top id).wk (Var.top id))
    exact (Local.mem (Var.top id).wk (Var.const l)).both (Local.level (Var.top id).wk (Var.top id))
  obtain ⟨f,q⟩ := localDef.set U pool
  have at_iff : ∀ i a, At r f i a ↔ r i l ∧ Level r i a := by
    intro i a
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨_,j,b,jb,e⟩ := (q _).mp m
      obtain ⟨rfl,rfl⟩ := h.inj jb
      exact e
    rintro ⟨h,t⟩
    obtain ⟨b,s,v⟩ := B i h
    have eq := t.unique U (O.2.1 i h) v
    obtain ⟨z,op⟩ := ordered U i a
    have m := (c i).mpr ⟨_,k.left,h⟩
    have n := (c a).mpr ⟨_,k.right,eq.symm ▸ s⟩
    exact ⟨z,(q _).mpr ⟨cap _ _ _ m n op,i,a,op,h,t⟩,op⟩
  refine ⟨f,⟨?_,?_⟩,at_iff⟩
  · intro z m
    obtain ⟨_,i,a,p,h,_⟩ := (q _).mp m
    exact ⟨i,h,a,p⟩
  intro i h
  obtain ⟨a,_,v⟩ := B i h
  exact ⟨a,(at_iff i a).mpr ⟨h,v⟩,fun b t => v.unique U (O.2.1 i h) ((at_iff i b).mp t).2⟩

theorem top (U : PureZF r) (O : Ordinal r l) (B : Prior r Y l) :
    ∃ v, ∀ x, r x v ↔ ∃ i, r i l ∧ ∃ b, Level r i b ∧ Sub r x b := by
  obtain ⟨d,c⟩ := union U Y
  obtain ⟨pool,cap⟩ := power_set U d
  have localDef : Local r (Root id)
      (fun x => ∃ i, r i l ∧ ∃ b, Level r i b ∧ Sub r x b) := by
    apply Local.ex
    apply Local.both (Local.mem (Var.top id) (Var.const l))
    apply Local.ex
    exact (Local.level (Var.top id).wk (Var.top id)).both
      (Local.sub (Var.root id).wk.wk (Var.top id))
  obtain ⟨v,q⟩ := localDef.set U pool
  refine ⟨v,fun x => ⟨fun h => ((q x).mp h).2,?_⟩⟩
  rintro ⟨i,h,b,t,s⟩
  obtain ⟨a,p,w⟩ := B i h
  have eq := t.unique U (O.2.1 i h) w
  apply (q x).mpr
  refine ⟨(cap x).mpr ?_,i,h,b,t,s⟩
  exact fun z m => (c z).mpr ⟨a,p,eq ▸ s z m⟩

end
end F1PA.Sets.OldRank
