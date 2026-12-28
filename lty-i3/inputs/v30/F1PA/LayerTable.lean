import F1PA.LayerSection
/-! Collection of the indexed family by separation from a fixed bound. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.A.Model (Ops IsPA num S add le lt lt_succ_self lt_succ le_of_lt le_trans le_refl
  le_of_not_lt lt_of_lt_of_le lt_of_le_of_lt zero_le add_zero zero_add add_succ succ_add
  add_comm lt_trans add_le_add_left le_add_left le_add_right lt_irrefl not_lt_of_le
  zero_or_succ succ_inj)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {X M I : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : Scope I X} [Ops M] {A : Presentation r w M}
variable {i n t m o d : M}


namespace Layer
variable (L : Layer A) {q D E F P B : X}




def entrySet (q : X) := ∃ i n s f, OP r s (A.bar i) (A.bar n) ∧
  OP r q s f ∧ L.active i n ∧ L.sectionAt i n f

theorem entry_def : Local r (Root id) L.entrySet := by
  unfold entrySet active
  apply Local.existsM A; apply Local.existsM A; apply Local.ex; apply Local.ex
  apply Local.both
  · exact Local.op (Var.top id).wk (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk
  apply Local.both (Local.op (Var.root id).wk.wk.wk.wk (Var.top id).wk (Var.top _))
  apply Local.both
  · have temp : ∀ {I} {Γ : Scope I X} {a b : I → M},
        Var Γ (fun e => A.bar (a e)) → Var Γ (fun e => A.bar (b e)) →
        Local r Γ (fun e => le L.start (add (a e) (b e))) := by
      intro I Γ a b u v
      have d : Local r Γ (fun e => ∃ z, add (a e) (b e) = z ∧ le L.start z) := by
        apply Local.existsM A
        exact (Local.plusEq A u.wk v.wk (Var.top _)).both (Local.leM A (.const _) (Var.top _))
      exact d.change (fun e => by simp)
    exact temp (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk
  exact L.section_def (Var.top A.bar).wk.wk.wk (Var.top A.bar).wk.wk (Var.top id)


theorem entry_bound : ∃ B, ∀ q, L.entrySet q → r q B := by
  obtain ⟨W,k⟩ := pair_space A.U w
  obtain ⟨B,b⟩ := L.bound
  obtain ⟨H,h⟩ := power_set A.U B
  obtain ⟨p,d⟩ := pair A.U W H
  obtain ⟨s,u⟩ := union A.U p
  obtain ⟨C,e⟩ := pair_space A.U s
  refine ⟨C,?_⟩
  rintro q ⟨i,n,z,f,o,l,_,a⟩
  have m := k _ _ _ (A.mem i) (A.mem n) o
  have j := (h f).mpr (fun t v => b _ _ _ ((a _).mp v))
  exact e _ _ _ ((u _).mpr ⟨_,d.left,m⟩) ((u _).mpr ⟨_,d.right,j⟩) l

structure Compiled (L : Layer A) (G : Grid A) : Prop where
  start : G.start = L.start
  high : G.high = L.high
  entries : ∀ i n f, G.entry i n f ↔ L.active i n ∧ L.sectionAt i n f

theorem compile : ∃ G, L.Compiled G := by
  obtain ⟨B,t⟩ := L.entry_bound
  obtain ⟨h,b⟩ := L.entry_def.set A.U B
  refine ⟨⟨L.start,L.high,h⟩,rfl,rfl,?_⟩
  intro i n f
  constructor
  · rintro ⟨s,o,q,v,w⟩
    obtain ⟨_,u,j,z,g,p,l,k,d⟩ := (b _).mp v
    obtain ⟨rfl,rfl⟩ := w.inj l
    obtain ⟨a,c⟩ := o.inj p
    have e := A.inj a
    have y := A.inj c
    subst u j
    exact ⟨k,d⟩
  rintro ⟨e,g⟩
  obtain ⟨s,p⟩ := ordered A.U (A.bar i) (A.bar n)
  obtain ⟨q,o⟩ := ordered A.U s f
  have d : L.entrySet q := ⟨_,_,_,_,p,o,e,g⟩
  exact ⟨_,p,_,(b _).mpr ⟨t _ d,d⟩,o⟩

end Layer

end
end F1PA.Sets

