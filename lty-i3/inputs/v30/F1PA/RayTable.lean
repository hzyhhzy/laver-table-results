import F1PA.RayCompose
/-! Every dyadic table in any PA model carries the concrete row algebra
of §4. The stage z and the power indices range over M. -/
namespace F1PA.Machine.Ray
open LTF.A.Model hiding slot
open LTF.A.Model.Sequence
open F1PA.Internal (dt_tag2 dt_tag4)
open F1PA.Reading (dt_tag3)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {M : Type} [Ops M] {a b c d e f g h i j k l m o p q s t u v w x y z : M} {n : Nat}

variable [IsPA M]

abbrev Row (z : M) := {x : M // Valid (size z) x}

instance table (z : M) : F1.Rows (Row z) where
  mul a b := ⟨comp _ a b,cvalid a.2 b.2⟩
  ofNat := ⟨size z,Valid.top (two_pow_pos _)⟩
  app a b := ⟨star _ a b,legal a.2 b.2⟩
  assoc a b c := Subtype.ext (assoc (last z) a.2 b.2 c.2)
  unitL a := Subtype.ext (unitL a.2)
  unitR a := Subtype.ext (unitR a.2)
  idApp a := Subtype.ext (top a.2)
  appId a := Subtype.ext (to_top (last z) a.2)
  comp a b c := Subtype.ext (comp_act (last z) a.2 b.2 c.2)
  map a b c := Subtype.ext (map (last z) a.2 b.2 c.2)
  ld a b c := Subtype.ext (ld (last z) a.2 b.2 c.2)
  swap a b := Subtype.ext (swap (last z) a.2 b.2)

theorem vpow (l : le i z) : Valid (size z) (size i) :=
  ⟨two_pow_pos _,pow_le_pow_two l⟩

def K (z i : M) := Classical.choose (power_total (size z) i (two_pow_pos _))

theorem power (z i : M) : Power (size z) i (K z i) :=
  (Classical.choose_spec (power_total (size z) i (two_pow_pos _))).1

theorem vk (z i : M) : Valid (size z) (K z i) := by
  have h := (Classical.choose_spec (power_total (size z) i (two_pow_pos _))).2
  exact ⟨h.1,lt_succ.mp h.2⟩

theorem K0 (z : M) : K z (num 0) = num 1 :=
  (power z _).unique (Power.make (.inl ⟨rfl,rfl⟩))

theorem KS (z i : M) : K z (S i) = star (size z) (num 1) (K z i) :=
  (power z _).unique (Power.make (.inr ⟨i,_,rfl,power z i,lookup
    (Valid.one (two_pow_pos z)) (vk z i)⟩))

open F1PA.Reading (dp_change)

theorem Graph.K {F : Env M n → M} (z : M) (f : Graph F) :
    Graph (fun e => Ray.K z (F e)) := by
  apply Graph.op (R:=fun x _ => Ray.K z x) f f
  intro k x y v a _ b
  apply dp_change (P:=fun e => Power (size z) (x e) (v e))
    (app₁ prov_def (dt_tag3 1 (dt_const _) a b))
  intro e
  exact ⟨fun h => (power z _).unique h,fun h => h ▸ power z _⟩

omit [IsPA M] in
theorem Graph.add {F G : Env M n → M} (f : Graph F) (g : Graph G) :
    Graph (fun e => add (F e) (G e)) :=
  Graph.op (R:=LTF.A.Model.add) f g (fun _ _ _ _ x y => dp_eq (dt_add x y))

omit [IsPA M] in
theorem Graph.succ {F : Env M n → M} (f : Graph F) : Graph (fun e => S (F e)) :=
  f.add (con _)

theorem shift_K (z : M) (h : le i j) : star (size z) (K z i) (K z j) = K z (S j) := by
  let P := fun i => ∀ j, le i j → star (size z) (K z i) (K z j) = K z (S j)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_imp (dp_le (dt_var 1) (dt_var 0))
    exact (Graph.star _ (Graph.K z (var 1)) (Graph.K z (var 0))).eq (Graph.K z (var 0).succ)
  suffices P i from this _ h
  apply induction_on i dp
  · intro j _; rw [K0,KS]
  intro i ih j g
  obtain ⟨u,e⟩ := pos_is_succ (lt_of_lt_of_le (zero_lt_succ _) g)
  subst j
  have l : le i u := lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) g)
  rw [KS z i,KS z (S u),KS z u,
    ← ld (last z) (Valid.one (two_pow_pos z)) (vk z i) (vk z u),ih _ l,KS z u]

theorem K_query (i : M) (h : le b z) : Query i b z (star (size z) (K z i) (size b)) :=
  Query.make ⟨lt_succ.mpr h,_,power z i,lookup (vk z i) (vpow h)⟩

end
end F1PA.Machine.Ray

