import F1PA.RayShort
/-! A definable time-dependent recurrence over a PA model.
Stages are witnessed by histories internal to the model, even when
the length and the starting time are both nonstandard. -/
namespace F1PA.Machine.Ray
open LTF.A.Model
open F1PA.Reading (Update dp_change)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
variable {M : Type} [Ops M]

def Definable₃ (P : M → M → M → Prop) :=
  DP (n:=3) (fun e => P (e 0) (e 1) (e 2))

theorem app₃ {n : Nat} {A B C : Env M n → M} {R : M → M → M → Prop}
    (d : Definable₃ R) (a : DT A) (b : DT B) (c : DT C) :
    DP (fun e => R (A e) (B e) (C e)) := by
  obtain ⟨ks,u⟩ := d
  obtain ⟨ka,v⟩ := a
  obtain ⟨kb,w⟩ := b
  obtain ⟨kc,z⟩ := c
  refine ⟨ks ++ (ka ++ (kb ++ kc)),fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h.left
  obtain ⟨ta,ha⟩ := v ρ h.right.left
  obtain ⟨tb,hb⟩ := w ρ h.right.right.left
  obtain ⟨tc,hc⟩ := z ρ h.right.right.right
  let s : Laver.Arith.Sub (_+3) (_+n) := Fin.cases ta (fun i =>
    Fin.cases tb (fun j => Fin.cases tc (fun k => .var (param n k)) j) i)
  refine ⟨p.sub s,fun e => ?_⟩
  rw [sat_sub]
  have eq : (fun i => val (join ρ e) (s i)) = ext (A e) (ext (B e) (ext (C e) ρ)) := by
    funext i
    refine Fin.cases (ha e) (fun j => ?_) i
    refine Fin.cases (hb e) (fun k => ?_) j
    refine Fin.cases (hc e) (fun r => ?_) k
    exact join_param ρ e r
  rw [eq]
  exact hp (ext (A e) (ext (B e) (fun _ => C e)))

variable (f : M → M → M) (df : Definable₃ (fun i x y => f i x = y)) (t x : M)

def trajectory : Update M where
  start := x
  next p y := ∃ d a, p = pair d a ∧ f (add t d) a = y
  code := by
    unfold Definable₂
    apply dp_ex; apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₃ (R:=fun i x y => f i x = y) df (dt_add (dt_const t) (dt_var 1))
        (dt_var 0) (dt_var 3))

variable [IsPA M]
theorem trajectory_total (d : M) : ∃ y, (trajectory f df t x).Stage d y := by
  let T := trajectory f df t x
  let P := fun d => ∃ y, T.Stage d y
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    exact app₂ T.defined (dt_var 1) (dt_var 0)
  apply induction_on d dp
  · exact ⟨_,T.initial⟩
  rintro i ⟨a,h⟩
  exact ⟨_,T.advance h ⟨i,a,rfl,rfl⟩⟩

theorem trajectory_unique (d a b : M) (p : (trajectory f df t x).Stage d a)
    (q : (trajectory f df t x).Stage d b) : a = b := by
  let T := trajectory f df t x
  let P := fun d => ∀ a b, T.Stage d a → T.Stage d b → a = b
  have dp : Definable P := by
    unfold Definable P
    apply dp_all; apply dp_all
    apply dp_imp (app₂ T.defined (dt_var 2) (dt_var 1))
    apply dp_imp (app₂ T.defined (dt_var 2) (dt_var 0))
    exact dp_eq (dt_var 1) (dt_var 0)
  suffices P d from this _ _ p q
  apply induction_on d dp
  · intro a b u v; exact (T.zero u).trans (T.zero v).symm
  intro i ih a b u v
  obtain ⟨r,hr,j,y,e,h⟩ := T.pred u
  obtain ⟨s,hs,k,z,g,l⟩ := T.pred v
  obtain ⟨rfl,rfl⟩ := pair_inj e
  obtain ⟨rfl,rfl⟩ := pair_inj g
  rw [← h,← l,ih _ _ hr hs]

def walk (d : M) := Classical.choose (trajectory_total f df t x d)

theorem walk_stage (d : M) : (trajectory f df t x).Stage d (walk f df t x d) :=
  Classical.choose_spec (trajectory_total f df t x d)

theorem walk_def : Definable₂ (fun d y => walk f df t x d = y) := by
  unfold Definable₂
  apply dp_change (app₂ (trajectory f df t x).defined (dt_var 0) (dt_var 1))
  intro e
  exact ⟨trajectory_unique f df t x _ _ _ (walk_stage f df t x _),
    fun h => h ▸ walk_stage f df t x _⟩

theorem walk_zero : walk f df t x (num 0) = x :=
  (trajectory f df t x).zero (walk_stage f df t x _)

theorem walk_succ (d : M) : walk f df t x (S d) = f (add t d) (walk f df t x d) :=
  trajectory_unique f df t x _ _ _ (walk_stage f df t x _)
    ((trajectory f df t x).advance (walk_stage f df t x d) ⟨d,_,rfl,rfl⟩)

end
end F1PA.Machine.Ray

