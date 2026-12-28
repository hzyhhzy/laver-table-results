import F1PA.TraceIteration

/-! The marker is the first diagonal point, with the height itself
as a default. There is no list of critical points in the input. -/
namespace F1PA.Sets
open LTF.HUGE.Standard (PureZF)
open LTF.HUGE.Standard.Template
open LTF.B.Fm (setAt)
open LaverReflection (T Z N allZ exZ eqZ atZ memZ)
open LTF.A.Model (Ops IsPA num S le lt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {X M I J : Type} {r : X → X → Prop} {w v l k p g f u x y z a b c e j : X}
variable {Γ : (I → X) → Prop} {P Q : I → Prop}

open LTF.A.Model (add mul lt_irrefl le_refl zero_le lt_succ lt_of_lt_of_le
 lt_of_le_of_lt le_of_lt lt_succ_self zero_lt_succ le_trans le_of_not_lt not_lt_of_le lt_trans)
variable [Ops M] {A : Presentation r w M}

open Machine (Look Power Valid size Last)
open LTF.A.Model (num_lt le_antisymm zero_lt_one lt_iff_add succ_le_of_lt add_comm
  add_right_cancel add_left_cancel add_assoc add_zero add_succ zero_add le_add_left
  le_add_right lt_add_of_pos_right lt_add_of_pos_left lt_trichotomy lt_asymm)
variable {D : Algebra r} {m n i d : M}

variable {θ δ η U V W R T' G H Y q o s t : X}


def Quiet (r : X → X → Prop) (θ R : X) := ∀ x, r x θ → ¬At r R x x
def Mark (r : X → X → Prop) (θ R a : X) :=
  FirstDiagonal r θ R a ∨ (a = θ ∧ Quiet r θ R)

theorem Local.quiet {Θ B : I → X} (a : Var Γ Θ) (v : Var Γ B) :
    Local r Γ (fun e => Quiet r (Θ e) (B e)) := by
  unfold Quiet
  apply Local.all
  exact (Local.mem (Var.top _) a.wk).imp (Local.at_ v.wk (Var.top _) (Var.top _)).neg

theorem Local.mark {Θ B S : I → X} (a : Var Γ Θ) (v : Var Γ B) (p : Var Γ S) :
    Local r Γ (fun e => Mark r (Θ e) (B e) (S e)) :=
  ((Local.mem p a).both ((Local.at_ v p p).both (Local.quiet p v))).either
    ((Local.eq p a).both (Local.quiet a v))

theorem mark_exists (Zf : PureZF r) (o : Ordinal r θ) (R : X) : ∃ a, Mark r θ R a := by
  by_cases q : Quiet r θ R
  · exact ⟨θ,.inr ⟨rfl,q⟩⟩
  obtain ⟨t,ht⟩ := Local.set Zf θ (P:=fun x => At r R x x)
    (Local.at_ (.const _) (Var.root id) (Var.root id))
  have b : ∃ x, r x t := by
    apply Classical.byContradiction
    exact fun n => q fun x h k => n ⟨x,(ht _).mpr ⟨h,k⟩⟩
  obtain ⟨_,u⟩ := b
  obtain ⟨x,m,v⟩ := foundation Zf u
  obtain ⟨h,d⟩ := (ht _).mp m
  exact ⟨x,.inl ⟨h,d,fun y z w => v y z ((ht _).mpr ⟨o.1 _ h _ z,w⟩)⟩⟩

theorem Mark.unique (o : Ordinal r θ) (p : Mark r θ R a) (q : Mark r θ R b) : a = b := by
  rcases p with p|⟨rfl,h⟩ <;> rcases q with q|⟨rfl,t⟩
  · rcases o.2.2 _ p.1 _ q.1 with k|k|k
    · exact (q.2.2 _ k p.2.1).elim
    · exact k
    exact (p.2.2 _ k q.2.1).elim
  · exact (t _ p.1 p.2.1).elim
  · exact (h _ q.1 q.2.1).elim
  rfl

theorem Mark.sub (o : Ordinal r θ) (p : Mark r θ R a) : Sub r a θ := by
  rcases p with h|⟨rfl,_⟩
  · exact o.1 _ h.1
  exact fun _ t => t

theorem Mark.cut (Zf : PureZF r) (o : Ordinal r θ) (p : Mark r θ R a)
    (tr : Trans r δ) (s : Sub r δ θ) : ¬r a δ ↔ Quiet r δ R := by
  rcases p with p|⟨rfl,q⟩
  · constructor
    · intro t x h k
      rcases o.2.2 _ p.1 _ (s _ h) with l|l|l
      · exact t (tr _ h _ l)
      · exact t (l.symm ▸ h)
      · exact p.2.2 _ l k
    exact fun h u => h _ u p.2.1
  exact ⟨fun _ _ h => q _ (s _ h),fun _ h => irreflexive Zf _ (s _ h)⟩

theorem Match.quiet (Zf : PureZF r) (tr : Trans r δ) (v : Level r δ W)
    (h : Match r W R T') : Quiet r δ R ↔ Quiet r δ T' := by
  have a (x : X) (p : r x δ) := h.at_ (v.contains Zf tr _ p) (v.contains Zf tr _ p)
  exact ⟨fun q x h m => q _ h ((a _ h).mpr m),fun q x h m => q _ h ((a _ h).mp m)⟩

structure Geometry (D : Algebra r) (θ U : X) : Prop extends OnLevel D θ U where
  critical : ∀ {R a}, r R D.carrier → FirstDiagonal r θ R a → Limit r a
  fixes : ∀ {R δ W}, r R D.carrier → Limit r δ → Sub r δ θ → Level r δ W →
    Quiet r δ R → Match r W R D.one
  image : ∀ {R T' a b}, r R D.carrier → r T' D.carrier → FirstDiagonal r θ T' a →
    Mark r θ (D.op R T') b → ∀ x, r x θ → (At r R a x ↔ r x b)

namespace Geometry
variable (B : Geometry D θ U) (Zf : PureZF r)
include B Zf

theorem one_quiet : Quiet r θ D.one := by
  intro x hx h
  have m := B.rank.contains Zf B.lim.1.1 _ hx
  exact irreflexive Zf x ((B.id.at_ Zf m m).mp h)

omit Zf in
theorem clean (a : r x D.carrier) : Clean r U x := by
  have h := (B.law D.mem a).1
  rw [D.unit a] at h
  exact h

theorem first (a : r x D.carrier) (n : x ≠ D.one) (p : Mark r θ x y) :
    FirstDiagonal r θ x y := by
  rcases p with h|⟨_,h⟩
  · exact h
  exact (n (Match.eq Zf (B.fixes a B.lim (fun _ h => h) B.rank h)
    (B.clean a) (B.clean D.mem))).elim

def point (R : X) : X := Classical.choose (mark_exists Zf B.lim.1 R)

theorem spec (R : X) : Mark r θ R (B.point Zf R) :=
  Classical.choose_spec (mark_exists Zf B.lim.1 R)

theorem cap : B.point Zf D.one = θ :=
  (B.spec Zf _).unique B.lim.1 (.inr ⟨rfl,B.one_quiet Zf⟩)

theorem cut_rank (a : r x D.carrier) : Limit r (B.point Zf x) ∧ ∃ W, Level r (B.point Zf x) W := by
  rcases B.spec Zf x with q|⟨e,_⟩
  · exact ⟨B.critical a q,B.rank.lower Zf B.lim.1 q.1⟩
  rw [e]
  exact ⟨B.lim,U,B.rank⟩

end Geometry
end
end F1PA.Sets
