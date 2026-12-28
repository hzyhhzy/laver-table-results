import F1PA.RayAlgebra

/-! Cyclic predecessor defines composition. Injectivity of evaluation at 1
is an arithmetic fact about row numbers, independent of their point actions. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

open F1PA.Reading (dp_change)
open Classical
variable [IsPA M]

theorem first_inj (va : Valid d a) (vb : Valid d b)
    (eq : star d a (num 1) = star d b (num 1)) : a = b := by
  rcases va.2 with l|l <;> rcases vb.2 with r|r
  · rw [one va l,one vb r] at eq; exact succ_inj eq
  · subst b; rw [one va l,top (Valid.one va.pos)] at eq; exact (not_one va.1 eq).elim
  · subst a; rw [one vb r,top (Valid.one vb.pos)] at eq; exact (not_one vb.1 eq.symm).elim
  · exact l.trans r.symm

theorem backward (va : Valid d a) : ∃ b, Valid d b ∧ Next d b a := by
  obtain ⟨b,rfl⟩ := pos_is_succ va.1
  rcases zero_le b with h|h
  · have l := lt_of_lt_of_le (lt_succ_self _) va.2
    exact ⟨b,⟨h,.inl l⟩,.inl ⟨l,rfl⟩⟩
  subst b
  exact ⟨d,Valid.top va.pos,.inr ⟨rfl,(numeral 0).symm⟩⟩

def back (d a : M) := if h : Valid d a then Classical.choose (backward h) else d
theorem back_ok (va : Valid d a) : Valid d (back d a) ∧ Next d (back d a) a := by
  rw [back,dite_eq_left va]
  exact Classical.choose_spec (backward va)

theorem Graph.back {F : Env M n → M} (d : M) (f : Graph F) :
    Graph (fun e => Ray.back d (F e)) := by
  apply Graph.op (R:=fun x _ => Ray.back d x) f f
  intro k x y z a _ c
  apply dp_change (P:=fun e => (Valid d (z e) ∧ Next d (z e) (x e)) ∨
    (¬ Valid d (x e)) ∧ d = z e)
  · exact dp_or (dp_and (dp_valid (dt_const _) c) (dp_or
      (dp_and (dp_lt c (dt_const _)) (dp_eq a (dt_add c (dt_const _))))
      (dp_and (dp_eq c (dt_const _)) (dp_eq a (dt_const _)))))
      (dp_and (dp_not (dp_valid (dt_const _) a)) (dp_eq (dt_const _) c))
  intro e
  constructor
  · rintro (⟨v,h⟩|⟨h,q⟩)
    · have g := first_col v.1 h
      obtain ⟨w,r⟩ := back_ok g.bounds
      apply first_inj w v
      exact ((lookup w (Valid.one w.pos)).unique (first_col w.1 r)).trans
        ((lookup v (Valid.one w.pos)).unique g).symm
    rw [Ray.back,dite_eq_right h,q]
  intro eq
  by_cases h : Valid d (x e)
  · exact .inl (eq ▸ back_ok h)
  rw [Ray.back,dite_eq_right h] at eq
  exact .inr ⟨h,eq⟩

def comp (d a b : M) := back d (star d a (star d b (num 1)))
theorem Graph.comp {F G : Env M n → M} (d : M) (f : Graph F) (g : Graph G) :
    Graph (fun e => Ray.comp d (F e) (G e)) :=
  Graph.back d (Graph.star d f (Graph.star d g (con _)))

theorem cvalid (va : Valid d a) (vb : Valid d b) : Valid d (comp d a b) :=
  (back_ok (legal va (legal vb (Valid.one va.pos)))).1

theorem comp_one (va : Valid d a) (vb : Valid d b) :
    star d (comp d a b) (num 1) = star d a (star d b (num 1)) :=
  (lookup (cvalid va vb) (Valid.one va.pos)).unique
    (first_col (cvalid va vb).1 (back_ok (legal va (legal vb (Valid.one va.pos)))).2)

theorem comp_act (L : Last d) (va : Valid d a) (vb : Valid d b) (vc : Valid d c) :
    star d (comp d a b) c = star d a (star d b c) := by
  let P := fun x => star d (comp d a b) x = star d a (star d b x)
  have dp : Definable P := (Graph.star d (con _) (var 0)).eq
    (Graph.star d (con _) (Graph.star d (con _) (var 0)))
  apply up dp (comp_one va vb) _ vc
  intro x w h ih
  unfold P at ih ⊢
  rw [stepR L (cvalid va vb) w h,ih,comp_one va vb,stepR L vb w h,
      ld L va (legal vb w) (legal vb (Valid.one va.pos))]

theorem assoc (L : Last d) (va : Valid d a) (vb : Valid d b) (vc : Valid d c) :
    comp d (comp d a b) c = comp d a (comp d b c) := by
  apply first_inj (cvalid (cvalid va vb) vc) (cvalid va (cvalid vb vc))
  rw [comp_one (cvalid va vb) vc,comp_act L va vb (legal vc (Valid.one va.pos)),
    comp_one va (cvalid vb vc),comp_one vb vc]

theorem unitL (va : Valid d a) : comp d d a = a := by
  apply first_inj (cvalid (Valid.top va.pos) va) va
  rw [comp_one (Valid.top va.pos) va,top (legal va (Valid.one va.pos))]

theorem unitR (va : Valid d a) : comp d a d = a := by
  apply first_inj (cvalid va (Valid.top va.pos)) va
  rw [comp_one va (Valid.top va.pos),top (Valid.one va.pos)]

theorem swap (L : Last d) (va : Valid d a) (vb : Valid d b) :
    comp d (star d a b) a = comp d a b := by
  apply first_inj (cvalid (legal va vb) va) (cvalid va vb)
  rw [comp_one (legal va vb) va,comp_one va vb,recurrence L va vb]

theorem map (L : Last d) (va : Valid d a) (vb : Valid d b) (vc : Valid d c) :
    star d a (comp d b c) = comp d (star d a b) (star d a c) := by
  let P := fun x => ∀ y, Valid d y → star d a (comp d x y) =
    comp d (star d a x) (star d a y)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_imp (dp_valid (dt_const _) (dt_var 0))
    exact (Graph.star d (con _) (Graph.comp d (var 1) (var 0))).eq
      (Graph.comp d (Graph.star d (con _) (var 1)) (Graph.star d (con _) (var 0)))
  suffices P b from this c vc
  apply down dp _ vb
  intro x u ih y v
  rcases u.2 with r|r
  · rw [← swap L u v,ih _ (legal u v) (grow u v r) x u,ld L va u v,
      swap L (legal va u) (legal va v)]
  subst x
  rw [unitL v,to_top L va,unitL (legal va v)]

end
end F1PA.Machine.Ray

