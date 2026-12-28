import YarnI3.UpperPadding

/-! Order and transport of finite tails. These inductions use the entire omega of the given model, with the embedding as a parameter. -/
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

namespace Upper
open LTF.A.Model (Ops IsPA num S le lt zero_le lt_succ_self le_refl lt_of_le_of_lt
  lt_of_lt_of_le lt_trans le_trans le_of_lt lt_irrefl)
open F1PA.Machine (size)
variable {M : Type} [Ops M] [IsPA M] {w l v j k p g x y z : X}
  {A : F1PA.Sets.Presentation r w M} {i a b m n : M}

variable (A : F1PA.Sets.Presentation r w M)
open LTF.A.Model (lt_succ not_lt_zero)

omit [IsPA M] in
theorem pad_sub (x : X) (m : M) : F1PA.Sets.Sub r x (pad A x m) := by
  apply A.induct (P:=fun i => F1PA.Sets.Sub r x (pad A x i)) _ _ _ m
  · unfold F1PA.Sets.Sub
    apply Local.all
    apply Local.imp (Local.mem (.top _) (.const _))
    apply Local.change (P:=fun e => ∃ y, pad A x e.1 = y ∧ r e.2 y)
    · apply Local.ex
      exact (pad_local A (.const _) (Var.root _).wk.wk (.top _)).both
        (Local.mem (Var.top _).wk (.top _))
    exact fun _ => ⟨fun ⟨_,e,s⟩ => e.symm ▸ s,fun q => ⟨_,rfl,q⟩⟩
  · rw [pad_zero]; exact fun _ h => h
  exact fun i h y g => (pad_next A x i).sub _ (h _ g)

theorem pad_lt (x : X) (h : lt a b) : r (pad A x a) (pad A x b) := by
  let P := fun j => lt a j → r (pad A x a) (pad A x j)
  suffices P b from this h
  apply A.induct (P:=P) _ (fun g => (not_lt_zero _ g).elim) _ b
  · apply Local.imp (Local.lt A (.const _) (Var.root _))
    apply Local.change (P:=fun j => ∃ y, pad A x j = y ∧ r (pad A x a) y)
    · apply Local.ex
      exact (pad_local A (.const _) (Var.root _).wk (.top _)).both (Local.mem (.const _) (.top _))
    exact fun _ => ⟨fun ⟨_,e,s⟩ => e.symm ▸ s,fun q => ⟨_,rfl,q⟩⟩
  intro j ih g
  rcases lt_succ.mp g with l|e
  · exact (pad_next A x j).sub _ (ih l)
  rw [e]
  exact (pad_next A x j).self

theorem pad_image (L : Limit r l) (V : Level r l v) (E : Elem r g v v)
    (h : r x l) (p : At r g x y) (n : M) : At r g (pad A x n) (pad A y n) := by
  have T : Frame r v := ⟨A.U,l,L,V⟩
  have Q : RankMap r g v v := ⟨T,T,E⟩
  apply A.induct (P:=fun i => At r g (pad A x i) (pad A y i)) _ _ _ n
  · apply Local.change (P:=fun i => ∃ a b, pad A x i = a ∧ pad A y i = b ∧ At r g a b)
    · apply Local.ex
      apply Local.ex
      exact (pad_local A (.const _) (Var.root _).wk.wk (Var.top _).wk).both
        ((pad_local A (.const _) (Var.root _).wk.wk (.top _)).both
          (Local.at_ (.const _) (Var.top _).wk (.top _)))
    exact fun _ => ⟨fun ⟨_,_,e,f,s⟩ => e.symm ▸ f.symm ▸ s,fun q => ⟨_,_,rfl,rfl,q⟩⟩
  · rwa [pad_zero,pad_zero]
  intro i ih
  obtain ⟨z,b⟩ := E.1.1.get (V.contains A.U L.1.1 _ (pad_under A L h (S i)))
  have d := (Q.succ A ih b).mp (pad_next A x i)
  rwa [← d.unique A.U (pad_next A y i)]

end Upper

end
end YarnI3
