import F1PA.InnerZF
/-! External induction in M puts every numeral of M in the internal
omega. No assumption that the external numerals exhaust omega. -/
namespace F1PA.Reading.Interpretation
open LTF.A.Model
open LTF.HUGE.Standard (PureZF TrueIn)
open LTF.HUGE.Standard.Template (ix View)
open LTF.B (Fm)
open LTF.B.FromTape.Source
open LTF.B.ZFHelpers (span above)
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 2500000
variable {M X : Type} [Ops M] [IsPA M] {k : Kind}
variable (V : Interpretation M X)

open LaverReflection (N natZ)
open F1PA.Sets (NatSet Empty Succ)
open LTF.HUGE.Standard.Template (Slot)
def natCode : M := closedCode (natZ (N 0) (N 1))

theorem nat_view {s : M → X} (d : V.good s) :
    V.holds natCode s ↔ NatSet V.mem (s (num 0)) := by
  have t : Slot (N 1) (standard s) (N 0) (s (num 0)) := ⟨by decide,rfl⟩
  exact V.view d (Sets.view_NatSet t)

variable {V} (C : Codes V)
include C
theorem nat_def : Definable (fun j => NatSet V.mem (V.name j)) := by
  have e : Definable (fun j => ∃ a, C.env a (num 0) = V.name j ∧ V.holds natCode (C.env a)) := by
    apply dp_ex
    exact dp_and (C.dp_named (dt_var 0) (dt_const (num 0)) (dt_var 1))
      (app₂ C.truthDef (dt_const natCode) (dt_var 0))
  apply dp_change e
  intro v
  constructor
  · rintro ⟨a,h,u⟩
    rw [V.nat_view (C.good _),h] at u
    exact u
  intro t
  obtain ⟨a,h⟩ := C.any (V.name (v 0))
  exact ⟨a,h,(V.nat_view (C.good _)).mpr (h.symm ▸ t)⟩

theorem natural (U : PureZF V.mem) (m : M) : NatSet V.mem (V.name m) := by
  apply induction_on m (nat_def C)
  · intro a h
    obtain ⟨x,u,t⟩ := h.1
    exact (t.unique U V.zero) ▸ u
  exact fun i g => g.succ U (V.succ i)

omit C in
theorem positive {m : M} (h : lt (num 0) m) : ¬Empty V.mem (V.name m) := by
  rcases zero_or_succ m with rfl|⟨i,rfl⟩
  · exact (lt_irrefl _ h).elim
  exact fun e => e _ ((V.succ i _).mpr (.inr rfl))

theorem mem_def (i : M) : Definable (fun j => V.mem (V.name i) (V.name j)) := by
  have d : Definable (fun j => ∃ a b, C.env a (num 0) = V.name i ∧ C.env b (num 0) = V.name j ∧
      V.holds (member (num 0) (num 1)) (put (C.env a) (num 1) (C.env b (num 0)))) := by
    apply dp_ex; apply dp_ex
    apply dp_and (C.dp_named (dt_var 1) (dt_const _) (dt_const _))
    apply dp_and (C.dp_named (dt_var 0) (dt_const _) (dt_var 2))
    apply dp_change (P:=fun v => ∃ c, C.Edit (v 1) (num 1) (v 0) (num 0) c ∧
      V.holds (member (num 0) (num 1)) (C.env c))
    · apply dp_ex
      exact dp_and (C.dp_edit (dt_var 2) (dt_const _) (dt_var 1) (dt_const _) (dt_var 0))
        (app₂ C.truthDef (dt_const _) (dt_var 0))
    intro v
    constructor
    · rintro ⟨c,k,e⟩
      rw [show C.env c = _ from k] at e
      exact e
    intro u
    obtain ⟨c,k⟩ := C.full _ (V.update (C.good (v 1)) (num 1) (C.env (v 0) (num 0)))
    exact ⟨c,k,by rwa [k]⟩
  have k : Definable (fun j => V.mem (V.name i) (V.name j)) := by
    apply dp_change d
    intro v
    have w (a b : M) := V.elt (V.update (C.good a) (num 1) (C.env b (num 0))) (num 0) (num 1)
    simp only [here,away _ _ (Internal.zero_ne_one (M:=M))] at w
    constructor
    · rintro ⟨a,b,t,u,l⟩
      rw [w,t,u] at l
      exact l
    intro m
    obtain ⟨a,t⟩ := C.any (V.name i)
    obtain ⟨b,u⟩ := C.any (V.name (v 0))
    exact ⟨a,b,t,u,by rwa [w,t,u]⟩
  exact k

theorem lt_mem : ∀ a b : M, lt a b → V.mem (V.name a) (V.name b) := by
    intro a b l
    obtain ⟨n,rfl⟩ := lt_iff_add.mp l
    have D : Definable (fun n => V.mem (V.name a) (V.name (add a (S n)))) := by
      exact app₁ (mem_def C a) (dt_add (dt_const a) (by unfold S; exact dt_add (dt_var 0) (dt_const _)))
    apply induction_on n D
    · rw [add_succ,add_zero]
      exact (V.succ _ _).mpr (.inr rfl)
    intro m e
    rw [add_succ]
    exact (V.succ _ _).mpr (.inl e)

theorem name_mem (U : PureZF V.mem) (a b : M) :
    V.mem (V.name a) (V.name b) ↔ lt a b := by
  refine ⟨fun h => Classical.byContradiction ?_,lt_mem C _ _⟩
  intro l
  rcases le_of_not_lt l with q|rfl
  · obtain ⟨d,p⟩ := Sets.pair U (V.name a) (V.name b)
    obtain ⟨x,u,v⟩ := Sets.foundation U p.left
    rcases (p x).mp u with rfl|rfl
    · exact v _ (lt_mem C _ _ q) p.right
    exact v _ h p.left
  exact Sets.no_self U _ h

theorem name_inj (U : PureZF V.mem) {a b : M} (e : V.name a = V.name b) : a = b := by
  have l : ¬lt a b := fun t => Sets.no_self U _ (e ▸ lt_mem C _ _ t)
  rcases le_of_not_lt l with t|rfl
  · exact (Sets.no_self U _ (e ▸ lt_mem C _ _ t)).elim
  rfl


end
end F1PA.Reading.Interpretation

